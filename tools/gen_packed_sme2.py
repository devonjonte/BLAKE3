#!/usr/bin/env python3
"""Generate direct-load AArch64 SME2 (SVL=512-bit, 16 lanes/group) kernels for
Packed<16>, Packed<32>, Packed<48>, and Packed<64> (#501, #639).

AArch64 ABI:
  fn(input: *const u8, key: *const u32, flags: u32, out: *mut u8, groups: u64) -> u64
     x0                x1               w2          x3            x4
Returns SVL in 32-bit lanes (16 on Apple M4/M6; does work only when == 16 and groups > 0).
Zero 8 KiB stack buffer, zero pointer table, persistent key in ZA3.S and IV in ZA2.S,
contiguous predicated ld1w directly into ZA0.S pipelined inside rounds 0..3,
and all zero-word message adds omitted at generation time.
"""
IV = [0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A]
SCHEDULE = [
    [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15],
    [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8],
    [3, 4, 10, 12, 13, 2, 7, 14, 6, 5, 9, 0, 11, 15, 8, 1],
    [10, 7, 12, 9, 14, 3, 13, 15, 4, 0, 11, 2, 5, 8, 1, 6],
    [12, 13, 9, 11, 15, 10, 14, 8, 7, 2, 5, 3, 0, 1, 6, 4],
    [9, 14, 11, 5, 8, 12, 15, 1, 13, 3, 0, 10, 2, 6, 4, 7],
    [11, 15, 5, 0, 1, 9, 8, 6, 14, 10, 2, 12, 3, 4, 7, 13],
]
COLS = [(0, 4, 8, 12), (1, 5, 9, 13), (2, 6, 10, 14), (3, 7, 11, 15)]
DIAGS = [(0, 5, 10, 15), (1, 6, 11, 12), (2, 7, 8, 13), (3, 4, 9, 14)]
ZA_SELS = ["w12", "w13", "w14", "w15"]


def emit_load_row(row_idx, nbytes):
    sel = ZA_SELS[row_idx // 4]
    sl = row_idx % 4
    off = row_idx * nbytes
    if off == 0:
        return [f"    ld1w {{ za0h.s[{sel}, {sl}] }}, p1/z, [x0]"]
    return [
        f"    add x8, x0, #{off}",
        f"    ld1w {{ za0h.s[{sel}, {sl}] }}, p1/z, [x8]",
    ]


def emit_half_round(quads, sched, base, nwords, prefetch_rows=()):
    cols = [(ai, bi, ci, di, sched[base + k], sched[base + k + 1])
            for (ai, bi, ci, di), k in zip(quads, range(0, 8, 2))]
    L = []
    e = lambda s: L.append(f"    {s}")
    for a, b, _, _, _, _ in cols:
        e(f"add z{a}.s, z{a}.s, z{b}.s")
    for a, _, _, _, mx, _ in cols:
        if mx < nwords:
            e(f"add z{a}.s, z{a}.s, z{16 + mx}.s")
    for a, _, _, d, _, _ in cols:
        e(f"xar z{d}.s, z{d}.s, z{a}.s, #16")
    for _, _, c, d, _, _ in cols:
        e(f"add z{c}.s, z{c}.s, z{d}.s")
    for _, b, c, _, _, _ in cols:
        e(f"xar z{b}.s, z{b}.s, z{c}.s, #12")
    if prefetch_rows:
        for r_idx, nb in prefetch_rows[:len(prefetch_rows) // 2]:
            L.extend(emit_load_row(r_idx, nb))
    for a, b, _, _, _, _ in cols:
        e(f"add z{a}.s, z{a}.s, z{b}.s")
    for a, _, _, _, _, my in cols:
        if my < nwords:
            e(f"add z{a}.s, z{a}.s, z{16 + my}.s")
    for a, _, _, d, _, _ in cols:
        e(f"xar z{d}.s, z{d}.s, z{a}.s, #8")
    for _, _, c, d, _, _ in cols:
        e(f"add z{c}.s, z{c}.s, z{d}.s")
    for _, b, c, _, _, _ in cols:
        e(f"xar z{b}.s, z{b}.s, z{c}.s, #7")
    if prefetch_rows:
        for r_idx, nb in prefetch_rows[len(prefetch_rows) // 2:]:
            L.extend(emit_load_row(r_idx, nb))
    return L


def emit_kernel(name, nbytes, tweak=False):
    nwords = nbytes // 4
    L = [
        f".globl _{name}",
        f".globl {name}",
        ".p2align 4",
        f"_{name}:",
        f"{name}:",
    ]
    e = lambda s: L.append(f"    {s}")

    # Check SVL == 16 lanes (64 B) and groups > 0 before touching SME state.
    e("rdsvl x8, #1")
    e("lsr x8, x8, #2")
    e("cmp x8, #16")
    e(f"b.ne L_{name}_early")
    e(f"cbz x4, L_{name}_early")

    # Respect AAPCS64 TPIDR2_EL0 reserved bytes [10..15]: if nonzero, decline
    # with 0 without touching stack, TPIDR2_EL0, or ZA so the wrapper falls
    # back to NEON.
    e("mrs x16, tpidr2_el0")
    e(f"cbz x16, L_{name}_tpidr2_ok")
    e("ldrh w15, [x16, #10]")
    e("ldr w14, [x16, #12]")
    e("orr w15, w15, w14")
    e(f"cbz w15, L_{name}_tpidr2_ok")
    e("mov x8, #0")
    e(f"b L_{name}_early")
    L.append(f"L_{name}_tpidr2_ok:")

    e("sub sp, sp, #64")
    e("stp d8, d9, [sp, #0]")
    e("stp d10, d11, [sp, #16]")
    e("stp d12, d13, [sp, #32]")
    e("stp d14, d15, [sp, #48]")

    # AAPCS64 SME private-ZA lazy-saving protocol.
    e("mrs x16, tpidr2_el0")
    e(f"cbz x16, L_{name}_za_ok")
    e("ldr x14, [x16]")
    e(f"cbz x14, L_{name}_za_clr")
    e("ldrh w15, [x16, #8]")
    e(f"cbz w15, L_{name}_za_clr")
    e("mov w12, #0")
    L.append(f"L_{name}_za_save:")
    e("str za[w12, 0], [x14]")
    e("addsvl x14, x14, #1")
    e("add w12, w12, #1")
    e("cmp w12, w15")
    e(f"b.lo L_{name}_za_save")
    L.append(f"L_{name}_za_clr:")
    e("msr tpidr2_el0, xzr")
    L.append(f"L_{name}_za_ok:")

    e("smstart sm")
    e("smstart za")

    e("ptrue p0.s")
    if nbytes > 0:
        e(f"mov x8, #{nwords}")
        e("whilelo p1.s, xzr, x8")

    e("mov w12, #0")
    e("mov w13, #4")
    e("mov w14, #8")
    e("mov w15, #12")

    # Persistent IV in ZA2 rows 0..3.
    for i in range(4):
        e(f"mov w8, #{IV[i] & 0xffff}")
        e(f"movk w8, #{IV[i] >> 16}, lsl #16")
        e(f"dup z{16 + i}.s, w8")
    e("mov za2h.s[w12, 0:3], { z16.s - z19.s }")

    # Persistent key in ZA3 rows 0..7.
    for i in range(8):
        e(f"ldr w8, [x1, #{4 * i}]")
        e(f"dup z{16 + i}.s, w8")
    e("mov za3h.s[w12, 0:3], { z16.s - z19.s }")
    e("mov za3h.s[w13, 0:3], { z20.s - z23.s }")

    if nbytes > 0:
        for r_idx in range(16):
            L.extend(emit_load_row(r_idx, nbytes))

    loop_lbl = f"L_{name}_loop"
    last_lbl = f"L_{name}_last"
    ff_lbl = f"L_{name}_ff"
    L.append(f"{loop_lbl}:")

    e("mov { z0.s - z3.s }, za3h.s[w12, 0:3]")
    e("mov { z4.s - z7.s }, za3h.s[w13, 0:3]")
    e("mov { z8.s - z11.s }, za2h.s[w12, 0:3]")
    if tweak:
        e("ld1w { z14.s }, p0/z, [x5]")
        e("add x8, x5, #64")
        e("ld1w { z15.s }, p0/z, [x8]")
        e("uzp1 z12.s, z14.s, z15.s")
        e("uzp2 z13.s, z14.s, z15.s")
        e("add x5, x5, #128")
    else:
        e("mov z12.s, #0")
        e("mov z13.s, #0")
    e(f"mov z14.s, #{nbytes}")
    e("and w8, w2, #0xff")
    e("dup z15.s, w8")

    if nwords >= 4:
        e("mov { z16.s - z19.s }, za0v.s[w12, 0:3]")
    if nwords >= 8:
        e("mov { z20.s - z23.s }, za0v.s[w13, 0:3]")
    if nwords >= 12:
        e("mov { z24.s - z27.s }, za0v.s[w14, 0:3]")
    if nwords >= 16:
        e("mov { z28.s - z31.s }, za0v.s[w15, 0:3]")

    if nbytes > 0:
        e(f"add x0, x0, #{16 * nbytes}")
        e("cmp x4, #1")
        e(f"b.eq {last_lbl}")

        row_cursor = 0
        for r in range(7):
            sched = SCHEDULE[r]
            for quads, base in ((COLS, 0), (DIAGS, 8)):
                pf = []
                if row_cursor < 16:
                    pf = [(row_cursor, nbytes), (row_cursor + 1, nbytes)]
                    row_cursor += 2
                L.extend(emit_half_round(quads, sched, base, nwords, pf))
        e(f"b {ff_lbl}")

        L.append(f"{last_lbl}:")
    for r in range(7):
        sched = SCHEDULE[r]
        for quads, base in ((COLS, 0), (DIAGS, 8)):
            L.extend(emit_half_round(quads, sched, base, nwords))

    L.append(f"{ff_lbl}:")
    for i in range(4):
        e(f"eor z{i}.d, z{i}.d, z{8 + i}.d")
    e(f"tbnz w2, #8, L_{name}_t16")
    for i in range(4, 8):
        e(f"eor z{i}.d, z{i}.d, z{8 + i}.d")

    # Mirror z0..z7 into both halves of ZA1 (cols 0..7 and 8..15), pack
    # adjacent 32-byte lanes with `ext #32`, and emit 8 full-line 64-byte
    # unmasked `st1w p0` stores (eliminating 16 partial `st1w za1h, p2` stores).
    e("mov za1v.s[w12, 0:3], { z0.s - z3.s }")
    e("mov za1v.s[w13, 0:3], { z4.s - z7.s }")
    e("mov za1v.s[w14, 0:3], { z0.s - z3.s }")
    e("mov za1v.s[w15, 0:3], { z4.s - z7.s }")
    for q, sel in enumerate(ZA_SELS):
        e(f"mov {{ z0.s - z3.s }}, za1h.s[{sel}, 0:3]")
        e("ext z0.b, z0.b, z1.b, #32")
        e("ext z2.b, z2.b, z3.b, #32")
        off0 = 128 * q
        if off0 == 0:
            e("st1w { z0.s }, p0, [x3]")
        else:
            e(f"add x8, x3, #{off0}")
            e("st1w { z0.s }, p0, [x8]")
        e(f"add x8, x3, #{off0 + 64}")
        e("st1w { z2.s }, p0, [x8]")
    e("add x3, x3, #512")
    e(f"b L_{name}_next")

    # 16-byte truncated output (256 B/group): in-register transpose z0..z3
    # into 4 full-line 64-byte `st1w p0` stores (zero ZA tile traffic).
    L.append(f"L_{name}_t16:")
    e("zip1 z4.s, z0.s, z1.s")
    e("zip2 z5.s, z0.s, z1.s")
    e("zip1 z6.s, z2.s, z3.s")
    e("zip2 z7.s, z2.s, z3.s")
    e("zip1 z0.d, z4.d, z6.d")
    e("zip2 z1.d, z4.d, z6.d")
    e("zip1 z2.d, z5.d, z7.d")
    e("zip2 z3.d, z5.d, z7.d")
    e("st1w { z0.s }, p0, [x3]")
    e("add x8, x3, #64")
    e("st1w { z1.s }, p0, [x8]")
    e("add x8, x3, #128")
    e("st1w { z2.s }, p0, [x8]")
    e("add x8, x3, #192")
    e("st1w { z3.s }, p0, [x8]")
    e("add x3, x3, #256")

    L.append(f"L_{name}_next:")
    e("subs x4, x4, #1")
    e(f"b.ne {loop_lbl}")

    e("mov x0, #16")
    e("smstop za")
    e("smstop sm")
    e("ldp d8, d9, [sp, #0]")
    e("ldp d10, d11, [sp, #16]")
    e("ldp d12, d13, [sp, #32]")
    e("ldp d14, d15, [sp, #48]")
    e("add sp, sp, #64")
    e("ret")

    L.append(f"L_{name}_early:")
    e("mov x0, x8")
    e("ret")
    L.append(f".globl _{name}_end")
    L.append(f".globl {name}_end")
    L.append(f"_{name}_end:")
    L.append(f"{name}_end:")
    return "\n".join(L)


def interleave(a, b):
    if not b:
        return list(a)
    if not a:
        return list(b)
    out, j = [], 0
    for i, ins in enumerate(a):
        out.append(ins)
        target = (i + 1) * len(b) // len(a)
        while j < target:
            out.append(b[j])
            j += 1
    out += b[j:]
    return out


def emit_tpidr2_and_za_save(L, name, decline_lbl, decline_val, save_x19_off=None, save_d8_off=0, frame=64):
    e = lambda s: L.append(f"    {s}")
    e("mrs x16, tpidr2_el0")
    e(f"cbz x16, L_{name}_tpidr2_ok")
    e("ldrh w15, [x16, #10]")
    e("ldr w14, [x16, #12]")
    e("orr w15, w15, w14")
    e(f"cbz w15, L_{name}_tpidr2_ok")
    if decline_val is not None:
        e(f"mov x8, #{decline_val}")
    e(f"b {decline_lbl}")
    L.append(f"L_{name}_tpidr2_ok:")

    e(f"sub sp, sp, #{frame}")
    for n in range(8, 16, 2):
        e(f"stp d{n}, d{n + 1}, [sp, #{save_d8_off + 8 * (n - 8)}]")
    if save_x19_off is not None:
        for n in range(19, 31, 2):
            e(f"stp x{n}, x{n + 1}, [sp, #{save_x19_off + 8 * (n - 19)}]")

    e("mrs x16, tpidr2_el0")
    e(f"cbz x16, L_{name}_za_ok")
    e("ldr x14, [x16]")
    e(f"cbz x14, L_{name}_za_clr")
    e("ldrh w15, [x16, #8]")
    e(f"cbz w15, L_{name}_za_clr")
    e("mov w12, #0")
    L.append(f"L_{name}_za_save:")
    e("str za[w12, 0], [x14]")
    e("addsvl x14, x14, #1")
    e("add w12, w12, #1")
    e("cmp w12, w15")
    e(f"b.lo L_{name}_za_save")
    L.append(f"L_{name}_za_clr:")
    e("msr tpidr2_el0, xzr")
    L.append(f"L_{name}_za_ok:")


def emit_scalar_col_hoist(L, col, key_reg, d_init_insns, mx_insn=None, my_insn=None, dst_off=None, dst_z_base=None):
    """Run Round-0 quarter-round for `col` in scalar w8..w11 (a=w8, b=w9, d=w10, c=w11).
    Optionally stores to `[sp, #dst_off + 4*{col, col+4, col+8, col+12}]` and/or
    broadcasts into `z{dst_z_base + col}`, `z{dst_z_base + col + 4}`, etc."""
    e = lambda s: L.append(f"    {s}")
    e(f"ldr w8, [{key_reg}, #{4 * col}]")
    e(f"ldr w9, [{key_reg}, #{4 * (col + 4)}]")
    e("add w8, w8, w9")
    if mx_insn:
        e(mx_insn)
        e("add w8, w8, w11")
    for ins in d_init_insns:
        e(ins)
    e("eor w10, w10, w8")
    e("ror w10, w10, #16")
    e(f"mov w11, #{IV[col] & 0xffff}")
    e(f"movk w11, #{IV[col] >> 16}, lsl #16")
    e("add w11, w11, w10")
    e("eor w9, w9, w11")
    e("ror w9, w9, #12")
    e("add w8, w8, w9")
    if my_insn:
        e(my_insn)
        e("add w8, w8, w7")
    e("eor w10, w10, w8")
    e("ror w10, w10, #8")
    e("add w11, w11, w10")
    e("eor w9, w9, w11")
    e("ror w9, w9, #7")
    if dst_off is not None:
        e(f"str w8, [sp, #{dst_off + 4 * col}]")
        e(f"str w9, [sp, #{dst_off + 4 * (col + 4)}]")
        e(f"str w11, [sp, #{dst_off + 4 * (col + 8)}]")
        e(f"str w10, [sp, #{dst_off + 4 * (col + 12)}]")
    if dst_z_base is not None:
        e(f"dup z{dst_z_base + col}.s, w8")
        e(f"dup z{dst_z_base + col + 4}.s, w9")
        e(f"dup z{dst_z_base + col + 8}.s, w11")
        e(f"dup z{dst_z_base + col + 12}.s, w10")


def emit_sme2_tweak_chain16(name):
    """19-lane (16 SME2 + 3 P-core int) fused multi-step 16-byte counter-tweak chain.
    ABI: fn(inputs: *const u8, groups: u64, key: *const u32, flags_and_steps: u64, out: *mut u8, counters: *const u64) -> u64
    Returns 16 when work ran (or groups==0/steps==0); != 16 if declined.
    Hoists Round-0 Cols 2 & 3 once in prologue; exact branchless 64-bit counter carry across u32::MAX."""
    INT_STATE = ["w0", "w1", "w2", "w3", "w4", "w5", "w6", "w7", "w8", "w9", "w10", "w11", "w16", "w17", "w19", "w20"]
    INT_M = "w21"
    F_INT = 0    # 3 * 32 B = 96 B (each slot: +0..15 state, +16..23 t_lo/t_hi)
    F_R0 = 96    # 64 B hoisted S0[0..15] (max off 156 <= 252)
    F_D8 = 160   # 64 B d8..d15
    F_X19 = 224  # 96 B x19..x30
    FRAME = 320

    L = [f".globl _{name}", f".globl {name}", ".p2align 4", f"_{name}:", f"{name}:"]
    e = lambda s: L.append(f"    {s}")

    e("rdsvl x8, #1")
    e("lsr x8, x8, #2")
    e("cmp x8, #16")
    e(f"b.ne L_{name}_early")
    e(f"cbz x1, L_{name}_early")
    e("lsr x9, x3, #32")
    e(f"cbz x9, L_{name}_early")

    emit_tpidr2_and_za_save(L, name, f"L_{name}_early", 0, save_x19_off=F_X19, save_d8_off=F_D8, frame=FRAME)

    e("mov x22, x0")   # inputs
    e("mov x23, x4")   # out
    e("mov x24, x5")   # counters
    e("mov x25, x1")   # groups
    e("lsr x26, x3, #32")  # steps_total
    e("and w28, w3, #0xff")  # flags
    e("mov x29, x2")   # key (temporary for prologue)

    # Precompute hoisted R0 S0[0..15] (Cols 2 & 3 finished) into [sp, #F_R0] BEFORE smstart.
    for i, off in ((0, 0), (1, 4), (4, 16), (5, 20)):
        e(f"ldr w8, [x29, #{off}]")
        e(f"str w8, [sp, #{F_R0 + 4 * i}]")
    for i in (0, 1):
        e(f"mov w8, #{IV[i] & 0xffff}")
        e(f"movk w8, #{IV[i] >> 16}, lsl #16")
        e(f"str w8, [sp, #{F_R0 + 4 * (8 + i)}]")
    e(f"stp wzr, wzr, [sp, #{F_R0 + 48}]")
    emit_scalar_col_hoist(L, 2, "x29", ["mov w10, #16"], dst_off=F_R0)
    emit_scalar_col_hoist(L, 3, "x29", ["mov w10, w28"], dst_off=F_R0)

    e("smstart sm")
    e("smstart za")
    e("ptrue p0.s")
    e("mov w12, #0")
    e("mov w13, #4")
    e("mov w14, #8")
    e("mov w15, #12")

    # Broadcast S0[0..7] -> ZA3[0..7], S0[8..15] -> ZA2[0..7].
    for i in range(8):
        e(f"ldr w8, [sp, #{F_R0 + 4 * i}]")
        e(f"dup z{16 + i}.s, w8")
    e("mov za3h.s[w12, 0:3], { z16.s - z19.s }")
    e("mov za3h.s[w13, 0:3], { z20.s - z23.s }")
    for i in range(8):
        e(f"ldr w8, [sp, #{F_R0 + 32 + 4 * i}]")
        e(f"dup z{16 + i}.s, w8")
    e("mov za2h.s[w12, 0:3], { z16.s - z19.s }")
    e("mov za2h.s[w13, 0:3], { z20.s - z23.s }")

    e("mov z22.s, #1")
    e("mov z23.s, #0")

    grp_lbl = f"L_{name}_grp"
    step_lbl = f"L_{name}_step"
    L.append(f"{grp_lbl}:")

    # Load 16 SME2 inputs (256 B) via 4 full-line ld1w + 8 in-register uzp1/uzp2 -> z16..z19 (ZERO ZA0 traffic!).
    e("ld1w { z0.s }, p0/z, [x22]")
    e("add x8, x22, #64")
    e("ld1w { z1.s }, p0/z, [x8]")
    e("add x8, x22, #128")
    e("ld1w { z2.s }, p0/z, [x8]")
    e("add x8, x22, #192")
    e("ld1w { z3.s }, p0/z, [x8]")
    e("uzp1 z4.s, z0.s, z1.s")
    e("uzp2 z5.s, z0.s, z1.s")
    e("uzp1 z6.s, z2.s, z3.s")
    e("uzp2 z7.s, z2.s, z3.s")
    e("uzp1 z16.s, z4.s, z6.s")
    e("uzp2 z18.s, z4.s, z6.s")
    e("uzp1 z17.s, z5.s, z7.s")
    e("uzp2 z19.s, z5.s, z7.s")

    # Load 16 SME2 counters (128 B) -> z20 (t_lo), z21 (t_hi).
    e("ld1w { z0.s }, p0/z, [x24]")
    e("add x8, x24, #64")
    e("ld1w { z1.s }, p0/z, [x8]")
    e("uzp1 z20.s, z0.s, z1.s")
    e("uzp2 z21.s, z0.s, z1.s")

    # Load 3 P-core integer lanes (inputs +256..303, counters +128..151) into [sp, #F_INT + 32*s].
    for s in range(3):
        e(f"ldp x0, x1, [x22, #{256 + 16 * s}]")
        e(f"stp x0, x1, [sp, #{F_INT + 32 * s}]")
        e(f"ldp w0, w1, [x24, #{128 + 8 * s}]")
        e(f"stp w0, w1, [sp, #{F_INT + 32 * s + 16}]")
    e("add x22, x22, #304")
    e("add x24, x24, #152")

    e("mov w27, w26")
    L.append(f"{step_lbl}:")

    # Build SME2 1-step instruction stream.
    sme_ins = [
        "mov { z0.s - z3.s }, za3h.s[w12, 0:3]",
        "mov { z4.s - z7.s }, za3h.s[w13, 0:3]",
        "mov { z8.s - z11.s }, za2h.s[w12, 0:3]",
        "mov { z12.s - z15.s }, za2h.s[w13, 0:3]",
        "mov z12.d, z20.d",
        "mov z13.d, z21.d",
    ]
    for r in range(7):
        sched = SCHEDULE[r]
        for quads, base in ((COLS, 0), (DIAGS, 8)):
            active = quads[:2] if (r == 0 and base == 0) else quads
            cols = [(ai, bi, ci, di, sched[base + k], sched[base + k + 1])
                    for (ai, bi, ci, di), k in zip(active, range(0, 2 * len(active), 2))]
            for a, b, _, _, _, _ in cols:
                sme_ins.append(f"add z{a}.s, z{a}.s, z{b}.s")
            for a, _, _, _, mx, _ in cols:
                if mx < 4:
                    sme_ins.append(f"add z{a}.s, z{a}.s, z{16 + mx}.s")
            for a, _, _, d, _, _ in cols:
                sme_ins.append(f"xar z{d}.s, z{d}.s, z{a}.s, #16")
            for _, _, c, d, _, _ in cols:
                sme_ins.append(f"add z{c}.s, z{c}.s, z{d}.s")
            for _, b, c, _, _, _ in cols:
                sme_ins.append(f"xar z{b}.s, z{b}.s, z{c}.s, #12")
            for a, b, _, _, _, _ in cols:
                sme_ins.append(f"add z{a}.s, z{a}.s, z{b}.s")
            for a, _, _, _, _, my in cols:
                if my < 4:
                    sme_ins.append(f"add z{a}.s, z{a}.s, z{16 + my}.s")
            for a, _, _, d, _, _ in cols:
                sme_ins.append(f"xar z{d}.s, z{d}.s, z{a}.s, #8")
            for _, _, c, d, _, _ in cols:
                sme_ins.append(f"add z{c}.s, z{c}.s, z{d}.s")
            for _, b, c, _, _, _ in cols:
                sme_ins.append(f"xar z{b}.s, z{b}.s, z{c}.s, #7")
    for i in range(4):
        sme_ins.append(f"eor z{16 + i}.d, z{i}.d, z{8 + i}.d")
    sme_ins.extend([
        "add z20.s, z20.s, z22.s",
        "cmpeq p2.s, p0/z, z20.s, z23.s",
        "add z21.s, p2/m, z21.s, z22.s",
    ])

    # Build 3 P-core integer lanes (slots 0, 1, 2) 1-step stream.
    int_ins = []
    st = INT_STATE
    for slot in range(3):
        boff = F_INT + 32 * slot
        for i in range(0, 16, 2):
            int_ins.append(f"ldp {st[i]}, {st[i + 1]}, [sp, #{F_R0 + 4 * i}]")
        int_ins.append(f"ldp {st[12]}, {st[13]}, [sp, #{boff + 16}]")
        for r in range(7):
            sched = SCHEDULE[r]
            for quads, base in ((COLS, 0), (DIAGS, 8)):
                active = quads[:2] if (r == 0 and base == 0) else quads
                for half, (r1, r2) in ((0, (16, 12)), (1, (8, 7))):
                    for (ai, bi, ci, di), q in zip(active, range(len(active))):
                        a, b, c, d = st[ai], st[bi], st[ci], st[di]
                        word = sched[base + 2 * q + half]
                        if word < 4:
                            int_ins.append(f"ldr {INT_M}, [sp, #{boff + 4 * word}]")
                            int_ins.append(f"add {a}, {a}, {INT_M}")
                        int_ins.append(f"add {a}, {a}, {b}")
                        int_ins.append(f"eor {d}, {d}, {a}")
                        int_ins.append(f"ror {d}, {d}, #{r1}")
                        int_ins.append(f"add {c}, {c}, {d}")
                        int_ins.append(f"eor {b}, {b}, {c}")
                        int_ins.append(f"ror {b}, {b}, #{r2}")
        for i in range(4):
            int_ins.append(f"eor {st[i]}, {st[i]}, {st[8 + i]}")
        int_ins.append(f"stp {st[0]}, {st[1]}, [sp, #{boff}]")
        int_ins.append(f"stp {st[2]}, {st[3]}, [sp, #{boff + 8}]")
        int_ins.append(f"ldr x0, [sp, #{boff + 16}]")
        int_ins.append("add x0, x0, #1")
        int_ins.append(f"str x0, [sp, #{boff + 16}]")

    for ins in interleave(sme_ins, int_ins):
        e(ins)

    e("subs w27, w27, #1")
    e(f"b.ne {step_lbl}")

    # Store 16 SME2 16-byte outputs (256 B) via in-register zip + 4 st1w, plus 3 int lanes (+256..303).
    e("zip1 z4.s, z16.s, z17.s")
    e("zip2 z5.s, z16.s, z17.s")
    e("zip1 z6.s, z18.s, z19.s")
    e("zip2 z7.s, z18.s, z19.s")
    e("zip1 z0.d, z4.d, z6.d")
    e("zip2 z1.d, z4.d, z6.d")
    e("zip1 z2.d, z5.d, z7.d")
    e("zip2 z3.d, z5.d, z7.d")
    e("st1w { z0.s }, p0, [x23]")
    e("add x8, x23, #64")
    e("st1w { z1.s }, p0, [x8]")
    e("add x8, x23, #128")
    e("st1w { z2.s }, p0, [x8]")
    e("add x8, x23, #192")
    e("st1w { z3.s }, p0, [x8]")
    for s in range(3):
        e(f"ldp x0, x1, [sp, #{F_INT + 32 * s}]")
        e(f"stp x0, x1, [x23, #{256 + 16 * s}]")
    e("add x23, x23, #304")

    e("subs x25, x25, #1")
    e(f"b.ne {grp_lbl}")

    e("mov x0, #16")
    e("smstop za")
    e("smstop sm")
    for n in range(19, 31, 2):
        e(f"ldp x{n}, x{n + 1}, [sp, #{F_X19 + 8 * (n - 19)}]")
    for n in range(8, 16, 2):
        e(f"ldp d{n}, d{n + 1}, [sp, #{F_D8 + 8 * (n - 8)}]")
    e(f"add sp, sp, #{FRAME}")
    e("ret")

    L.append(f"L_{name}_early:")
    e("mov x0, x8")
    e("ret")
    L.append(f".globl _{name}_end")
    L.append(f".globl {name}_end")
    L.append(f"_{name}_end:")
    L.append(f"{name}_end:")
    return "\n".join(L)


def emit_sme2_tweak_range0(name):
    """Pure 16-lane SME2 sequential 0-byte counter-range PRF (zero scalar lanes -> zero
    Apple M6 coprocessor memory-ordering drains, Round-0 Cols 1, 2, AND 3 all hoisted,
    zero message adds, zero ZA0 traffic).
    ABI: fn(start_ctr: u64, groups: u64, key: *const u32, flags: u32, out: *mut u8) -> u64
    Bit 8 of flags selects 16-byte truncated output (256 B/group vs 512 B/group)."""
    L = [f".globl _{name}", f".globl {name}", ".p2align 4", f"_{name}:", f"{name}:"]
    e = lambda s: L.append(f"    {s}")

    e("rdsvl x8, #1")
    e("lsr x8, x8, #2")
    e("cmp x8, #16")
    e(f"b.ne L_{name}_early")
    e(f"cbz x1, L_{name}_early")

    emit_tpidr2_and_za_save(L, name, f"L_{name}_early", 0, save_x19_off=None, save_d8_off=0, frame=64)

    e("smstart sm")
    e("smstart za")
    e("ptrue p0.s")
    e("mov w12, #0")
    e("mov w13, #4")
    e("mov w14, #8")
    e("mov w15, #12")

    # Build hoisted S0[0..15] directly in z0..z15 (Col 0 initial, Cols 1, 2, 3 finished!).
    e("ldr w8, [x2, #0]")
    e("dup z0.s, w8")
    e("ldr w8, [x2, #16]")
    e("dup z4.s, w8")
    e(f"mov w8, #{IV[0] & 0xffff}")
    e(f"movk w8, #{IV[0] >> 16}, lsl #16")
    e("dup z8.s, w8")
    e("mov z12.s, #0")
    emit_scalar_col_hoist(L, 1, "x2", ["lsr x10, x0, #32"], dst_z_base=0)
    emit_scalar_col_hoist(L, 2, "x2", ["mov w10, #0"], dst_z_base=0)
    emit_scalar_col_hoist(L, 3, "x2", ["and w10, w3, #0xff"], dst_z_base=0)

    e("mov za3h.s[w12, 0:3], { z0.s - z3.s }")
    e("mov za3h.s[w13, 0:3], { z4.s - z7.s }")
    e("mov za2h.s[w12, 0:3], { z8.s - z11.s }")
    e("mov za2h.s[w13, 0:3], { z12.s - z15.s }")

    e("index z16.s, w0, #1")
    e("mov z17.s, #16")

    loop_lbl = f"L_{name}_loop"
    L.append(f"{loop_lbl}:")
    e("mov { z0.s - z3.s }, za3h.s[w12, 0:3]")
    e("mov { z4.s - z7.s }, za3h.s[w13, 0:3]")
    e("mov { z8.s - z11.s }, za2h.s[w12, 0:3]")
    e("mov { z12.s - z15.s }, za2h.s[w13, 0:3]")
    e("mov z12.d, z16.d")

    # Round 0: ONLY Col 0 (8 insns, zero msg adds) + Diags; Rounds 1..6: zero msg adds!
    for r in range(7):
        for quads, base in ((COLS, 0), (DIAGS, 8)):
            active = quads[:1] if (r == 0 and base == 0) else quads
            for a, b, _, _ in active:
                e(f"add z{a}.s, z{a}.s, z{b}.s")
            for a, _, _, d in active:
                e(f"xar z{d}.s, z{d}.s, z{a}.s, #16")
            for _, _, c, d in active:
                e(f"add z{c}.s, z{c}.s, z{d}.s")
            for _, b, c, _ in active:
                e(f"xar z{b}.s, z{b}.s, z{c}.s, #12")
            for a, b, _, _ in active:
                e(f"add z{a}.s, z{a}.s, z{b}.s")
            for a, _, _, d in active:
                e(f"xar z{d}.s, z{d}.s, z{a}.s, #8")
            for _, _, c, d in active:
                e(f"add z{c}.s, z{c}.s, z{d}.s")
            for _, b, c, _ in active:
                e(f"xar z{b}.s, z{b}.s, z{c}.s, #7")

    for i in range(4):
        e(f"eor z{i}.d, z{i}.d, z{8 + i}.d")
    e(f"tbnz w3, #8, L_{name}_t16")
    for i in range(4, 8):
        e(f"eor z{i}.d, z{i}.d, z{8 + i}.d")

    e("mov za1v.s[w12, 0:3], { z0.s - z3.s }")
    e("mov za1v.s[w13, 0:3], { z4.s - z7.s }")
    e("mov za1v.s[w14, 0:3], { z0.s - z3.s }")
    e("mov za1v.s[w15, 0:3], { z4.s - z7.s }")
    for q, sel in enumerate(ZA_SELS):
        e(f"mov {{ z0.s - z3.s }}, za1h.s[{sel}, 0:3]")
        e("ext z0.b, z0.b, z1.b, #32")
        e("ext z2.b, z2.b, z3.b, #32")
        off0 = 128 * q
        if off0 == 0:
            e("st1w { z0.s }, p0, [x4]")
        else:
            e(f"add x8, x4, #{off0}")
            e("st1w { z0.s }, p0, [x8]")
        e(f"add x8, x4, #{off0 + 64}")
        e("st1w { z2.s }, p0, [x8]")
    e("add x4, x4, #512")
    e(f"b L_{name}_next")

    L.append(f"L_{name}_t16:")
    e("zip1 z4.s, z0.s, z1.s")
    e("zip2 z5.s, z0.s, z1.s")
    e("zip1 z6.s, z2.s, z3.s")
    e("zip2 z7.s, z2.s, z3.s")
    e("zip1 z0.d, z4.d, z6.d")
    e("zip2 z1.d, z4.d, z6.d")
    e("zip1 z2.d, z5.d, z7.d")
    e("zip2 z3.d, z5.d, z7.d")
    e("st1w { z0.s }, p0, [x4]")
    e("add x8, x4, #64")
    e("st1w { z1.s }, p0, [x8]")
    e("add x8, x4, #128")
    e("st1w { z2.s }, p0, [x8]")
    e("add x8, x4, #192")
    e("st1w { z3.s }, p0, [x8]")
    e("add x4, x4, #256")

    L.append(f"L_{name}_next:")
    e("add z16.s, z16.s, z17.s")
    e("subs x1, x1, #1")
    e(f"b.ne {loop_lbl}")

    e("mov x0, #16")
    e("smstop za")
    e("smstop sm")
    e("ldp d8, d9, [sp, #0]")
    e("ldp d10, d11, [sp, #16]")
    e("ldp d12, d13, [sp, #32]")
    e("ldp d14, d15, [sp, #48]")
    e("add sp, sp, #64")
    e("ret")

    L.append(f"L_{name}_early:")
    e("mov x0, x8")
    e("ret")
    L.append(f".globl _{name}_end")
    L.append(f".globl {name}_end")
    L.append(f"_{name}_end:")
    L.append(f"{name}_end:")
    return "\n".join(L)


def emit_sme2_tweak_find32(name):
    """18-lane (16 SME2 + 2 P-core int) early-exit search for constant 32 B input over
    sequential 64-bit counters (Round-0 Cols 1, 2, AND 3 all hoisted, zero stores on miss).
    ABI: fn(input32: *const u32, start_ctr: u64, key: *const u32, flags: u32, masks_01: u64, groups: u64) -> u64
    Returns u64::MAX if declined, 0 if groups==0, else (groups_done << 18) | hit_mask_18."""
    INT_STATE = ["w0", "w1", "w2", "w3", "w4", "w5", "w6", "w7", "w8", "w9", "w10", "w11", "w16", "w17", "w19", "w20"]
    INT_M = "w21"
    F_W0 = 0     # 72 B: 16 SME2 diff words (+0..63), 2 int diff words (+64..71)
    F_R0 = 80    # 64 B: hoisted S0[0..15] (max off 140 <= 252)
    F_D8 = 144   # 64 B: d8..d15
    F_X19 = 208  # 96 B: x19..x30
    F_MAXG = 304 #  8 B: groups
    FRAME = 320

    L = [f".globl _{name}", f".globl {name}", ".p2align 4", f"_{name}:", f"{name}:"]
    e = lambda s: L.append(f"    {s}")

    e("rdsvl x8, #1")
    e("lsr x8, x8, #2")
    e("cmp x8, #16")
    e(f"b.ne L_{name}_decline")
    e(f"cbz x5, L_{name}_zero")

    emit_tpidr2_and_za_save(L, name, f"L_{name}_decline", None, save_x19_off=F_X19, save_d8_off=F_D8, frame=FRAME)

    e("mov x22, x0")   # input32
    e("mov x23, x2")   # key
    e("and w24, w3, #0xff")  # flags
    e("mov w25, w1")   # base_lo
    e("mov x26, x4")   # masks_01
    e("mov x27, #0")   # grp_done
    e("lsr x28, x1, #32")  # t_hi (w28)
    e(f"str x5, [sp, #{F_MAXG}]")

    # Precompute hoisted R0 S0[0..15] (Cols 1, 2, 3 finished!) into [sp, #F_R0].
    e("ldr w8, [x23, #0]")
    e(f"str w8, [sp, #{F_R0}]")
    e("ldr w8, [x23, #16]")
    e(f"str w8, [sp, #{F_R0 + 16}]")
    e(f"mov w8, #{IV[0] & 0xffff}")
    e(f"movk w8, #{IV[0] >> 16}, lsl #16")
    e(f"str w8, [sp, #{F_R0 + 32}]")
    e(f"str wzr, [sp, #{F_R0 + 48}]")
    emit_scalar_col_hoist(L, 1, "x23", ["mov w10, w28"], mx_insn="ldr w11, [x22, #8]", my_insn="ldr w7, [x22, #12]", dst_off=F_R0)
    emit_scalar_col_hoist(L, 2, "x23", ["mov w10, #32"], mx_insn="ldr w11, [x22, #16]", my_insn="ldr w7, [x22, #20]", dst_off=F_R0)
    emit_scalar_col_hoist(L, 3, "x23", ["mov w10, w24"], mx_insn="ldr w11, [x22, #24]", my_insn="ldr w7, [x22, #28]", dst_off=F_R0)

    e("smstart sm")
    e("smstart za")
    e("ptrue p0.s")
    e("mov w12, #0")
    e("mov w13, #4")
    e("mov w14, #8")
    e("mov w15, #12")

    for i in range(8):
        e(f"ldr w8, [sp, #{F_R0 + 4 * i}]")
        e(f"dup z{16 + i}.s, w8")
    e("mov za3h.s[w12, 0:3], { z16.s - z19.s }")
    e("mov za3h.s[w13, 0:3], { z20.s - z23.s }")
    for i in range(8):
        e(f"ldr w8, [sp, #{F_R0 + 32 + 4 * i}]")
        e(f"dup z{16 + i}.s, w8")
    e("mov za2h.s[w12, 0:3], { z16.s - z19.s }")
    e("mov za2h.s[w13, 0:3], { z20.s - z23.s }")

    # Constant broadcast input32[0..7] -> z16..z23.
    for i in range(8):
        e(f"ldr w8, [x22, #{4 * i}]")
        e(f"dup z{16 + i}.s, w8")
    e("index z24.s, w25, #1")  # t_lo
    e("mov z25.s, #18")
    e("dup z26.s, w26")        # mask0
    e("lsr x8, x26, #32")
    e("dup z27.s, w8")         # mask1
    e("mov z28.s, #0")

    loop_lbl = f"L_{name}_loop"
    L.append(f"{loop_lbl}:")

    sme_ins = [
        "mov { z0.s - z3.s }, za3h.s[w12, 0:3]",
        "mov { z4.s - z7.s }, za3h.s[w13, 0:3]",
        "mov { z8.s - z11.s }, za2h.s[w12, 0:3]",
        "mov { z12.s - z15.s }, za2h.s[w13, 0:3]",
        "mov z12.d, z24.d",
    ]
    for r in range(7):
        sched = SCHEDULE[r]
        for quads, base in ((COLS, 0), (DIAGS, 8)):
            active = quads[:1] if (r == 0 and base == 0) else quads
            cols = [(ai, bi, ci, di, sched[base + k], sched[base + k + 1])
                    for (ai, bi, ci, di), k in zip(active, range(0, 2 * len(active), 2))]
            for a, b, _, _, _, _ in cols:
                sme_ins.append(f"add z{a}.s, z{a}.s, z{b}.s")
            for a, _, _, _, mx, _ in cols:
                if mx < 8:
                    sme_ins.append(f"add z{a}.s, z{a}.s, z{16 + mx}.s")
            for a, _, _, d, _, _ in cols:
                sme_ins.append(f"xar z{d}.s, z{d}.s, z{a}.s, #16")
            for _, _, c, d, _, _ in cols:
                sme_ins.append(f"add z{c}.s, z{c}.s, z{d}.s")
            for _, b, c, _, _, _ in cols:
                sme_ins.append(f"xar z{b}.s, z{b}.s, z{c}.s, #12")
            for a, b, _, _, _, _ in cols:
                sme_ins.append(f"add z{a}.s, z{a}.s, z{b}.s")
            for a, _, _, _, _, my in cols:
                if my < 8:
                    sme_ins.append(f"add z{a}.s, z{a}.s, z{16 + my}.s")
            for a, _, _, d, _, _ in cols:
                sme_ins.append(f"xar z{d}.s, z{d}.s, z{a}.s, #8")
            for _, _, c, d, _, _ in cols:
                sme_ins.append(f"add z{c}.s, z{c}.s, z{d}.s")
            for _, b, c, _, _, _ in cols:
                sme_ins.append(f"xar z{b}.s, z{b}.s, z{c}.s, #7")

    int_ins = []
    st = INT_STATE
    for lane_off, dst_off in ((16, F_W0 + 64), (17, F_W0 + 68)):
        for i in range(0, 16, 2):
            int_ins.append(f"ldp {st[i]}, {st[i + 1]}, [sp, #{F_R0 + 4 * i}]")
        int_ins.append(f"add {st[12]}, w25, #{lane_off}")
        for r in range(7):
            sched = SCHEDULE[r]
            for quads, base in ((COLS, 0), (DIAGS, 8)):
                active = quads[:1] if (r == 0 and base == 0) else quads
                for half, (r1, r2) in ((0, (16, 12)), (1, (8, 7))):
                    for (ai, bi, ci, di), q in zip(active, range(len(active))):
                        a, b, c, d = st[ai], st[bi], st[ci], st[di]
                        word = sched[base + 2 * q + half]
                        if word < 8:
                            int_ins.append(f"ldr {INT_M}, [x22, #{4 * word}]")
                            int_ins.append(f"add {a}, {a}, {INT_M}")
                        int_ins.append(f"add {a}, {a}, {b}")
                        int_ins.append(f"eor {d}, {d}, {a}")
                        int_ins.append(f"ror {d}, {d}, #{r1}")
                        int_ins.append(f"add {c}, {c}, {d}")
                        int_ins.append(f"eor {b}, {b}, {c}")
                        int_ins.append(f"ror {b}, {b}, #{r2}")
        int_ins.extend([
            f"eor {st[0]}, {st[0]}, {st[8]}",
            f"eor {st[1]}, {st[1]}, {st[9]}",
            f"and {st[0]}, {st[0]}, w26",
            "lsr x21, x26, #32",
            f"and {st[1]}, {st[1]}, w21",
            f"orr {st[0]}, {st[0]}, {st[1]}",
            f"str {st[0]}, [sp, #{dst_off}]",
        ])

    for ins in interleave(sme_ins, int_ins):
        e(ins)

    # 2-word feedforward + mask + OR + cmpeq (ZERO RAM stores on miss!).
    e("eor z0.d, z0.d, z8.d")
    e("eor z1.d, z1.d, z9.d")
    e("and z0.d, z0.d, z26.d")
    e("and z1.d, z1.d, z27.d")
    e("orr z0.d, z0.d, z1.d")
    e("cmpeq p1.s, p0/z, z0.s, z28.s")
    e(f"b.ne L_{name}_hit")
    e(f"ldp w0, w1, [sp, #{F_W0 + 64}]")
    e(f"cbz w0, L_{name}_hit")
    e(f"cbz w1, L_{name}_hit")

    e("add z24.s, z24.s, z25.s")
    e("add w25, w25, #18")
    e("add x27, x27, #1")
    e(f"ldr x8, [sp, #{F_MAXG}]")
    e("cmp x27, x8")
    e(f"b.lo {loop_lbl}")

    e("smstop za")
    e("smstop sm")
    e("lsl x0, x27, #18")
    e(f"b L_{name}_restore")

    L.append(f"L_{name}_hit:")
    e("mov za1h.s[w12, 0], p0/m, z0.s")
    e(f"add x8, sp, #{F_W0}")
    e("st1w { za1h.s[w12, 0] }, p0, [x8]")
    e("smstop za")
    e("smstop sm")
    e("mov x10, #0")
    for lane in range(18):
        e(f"ldr w8, [sp, #{F_W0 + 4 * lane}]")
        e("sub w9, wzr, w8")
        e("orr w8, w8, w9")
        e("lsr w8, w8, #31")
        e("eor w8, w8, #1")
        if lane == 0:
            e("orr x10, x10, x8")
        else:
            e(f"orr x10, x10, x8, lsl #{lane}")
    e("orr x0, x10, x27, lsl #18")

    L.append(f"L_{name}_restore:")
    for n in range(19, 31, 2):
        e(f"ldp x{n}, x{n + 1}, [sp, #{F_X19 + 8 * (n - 19)}]")
    for n in range(8, 16, 2):
        e(f"ldp d{n}, d{n + 1}, [sp, #{F_D8 + 8 * (n - 8)}]")
    e(f"add sp, sp, #{FRAME}")
    e("ret")

    L.append(f"L_{name}_zero:")
    e("mov x0, #0")
    e("ret")
    L.append(f"L_{name}_decline:")
    e("mov x0, #-1")
    e("ret")
    L.append(f".globl _{name}_end")
    L.append(f".globl {name}_end")
    L.append(f"_{name}_end:")
    L.append(f"{name}_end:")
    return "\n".join(L)


def main():
    parts = [
        "// Generated by tools/gen_packed_sme2.py; direct-load SME2 Packed<16/32/48/64>, PackedTweak<0/16/32/64>, and tweak_{chain16,range0,find32} contracts in its header.",
        ".arch armv9-a+sme2\n.text",
    ]
    for n in (16, 32, 48, 64):
        parts.append(emit_kernel(f"blake3_servil_sme2_packed{n}", n))
    for n in (0, 16, 32, 64):
        parts.append(emit_kernel(f"blake3_servil_sme2_packed_tweak{n}", n, tweak=True))
    parts.append(emit_sme2_tweak_chain16("blake3_servil_sme2_tweak_chain16"))
    parts.append(emit_sme2_tweak_range0("blake3_servil_sme2_tweak_range0"))
    parts.append(emit_sme2_tweak_find32("blake3_servil_sme2_tweak_find32"))
    parts.append('#if defined(__ELF__) && defined(__linux__)\n.section .note.GNU-stack,"",@progbits\n#endif')
    print("\n\n".join(parts))


if __name__ == "__main__":
    main()
