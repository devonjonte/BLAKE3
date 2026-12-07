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
    """Pure 16-lane SME2 fused multi-step 16-byte counter-tweak chain (zero scalar lanes ->
    zero Apple M6 coprocessor memory-ordering drains and 3x fewer instructions than hybrid).
    ABI: fn(inputs: *const u8, groups: u64, key: *const u32, flags_and_steps: u64, out: *mut u8, counters: *const u64) -> u64
    Returns 16 when work ran (or groups==0/steps==0); != 16 if declined.
    Hoists Round-0 Cols 2 & 3 once in prologue; exact branchless 64-bit counter carry across u32::MAX."""
    L = [f".globl _{name}", f".globl {name}", ".p2align 4", f"_{name}:", f"{name}:"]
    e = lambda s: L.append(f"    {s}")

    e("rdsvl x8, #1")
    e("lsr x8, x8, #2")
    e("cmp x8, #16")
    e(f"b.ne L_{name}_early")
    e(f"cbz x1, L_{name}_early")
    e("lsr x9, x3, #32")
    e(f"cbz x9, L_{name}_early")

    emit_tpidr2_and_za_save(L, name, f"L_{name}_early", 0, save_x19_off=None, save_d8_off=0, frame=64)

    e("smstart sm")
    e("smstart za")
    e("ptrue p0.s")
    e("mov w12, #0")
    e("mov w13, #4")
    e("mov w14, #8")
    e("mov w15, #12")

    # Build hoisted S0[0..15] (Cols 2 & 3 finished) directly in z0..z15 -> ZA3/ZA2.
    for zi, off in ((0, 0), (1, 4), (4, 16), (5, 20)):
        e(f"ldr w8, [x2, #{off}]")
        e(f"dup z{zi}.s, w8")
    for i in (0, 1):
        e(f"mov w8, #{IV[i] & 0xffff}")
        e(f"movk w8, #{IV[i] >> 16}, lsl #16")
        e(f"dup z{8 + i}.s, w8")
    e("mov z12.s, #0")
    e("mov z13.s, #0")
    emit_scalar_col_hoist(L, 2, "x2", ["mov w10, #16"], dst_z_base=0)
    emit_scalar_col_hoist(L, 3, "x2", ["and w10, w3, #0xff"], dst_z_base=0)
    e("mov za3h.s[w12, 0:3], { z0.s - z3.s }")
    e("mov za3h.s[w13, 0:3], { z4.s - z7.s }")
    e("mov za2h.s[w12, 0:3], { z8.s - z11.s }")
    e("mov za2h.s[w13, 0:3], { z12.s - z15.s }")

    e("mov z22.s, #1")
    e("mov z23.s, #0")
    e("lsr x6, x3, #32")  # steps_total

    grp_lbl = f"L_{name}_grp"
    step_lbl = f"L_{name}_step"
    L.append(f"{grp_lbl}:")

    # Load 16 inputs (256 B) via 4 full-line ld1w + 8 uzp -> z16..z19 (ZERO ZA0 traffic!).
    e("ld1w { z0.s }, p0/z, [x0]")
    e("add x8, x0, #64")
    e("ld1w { z1.s }, p0/z, [x8]")
    e("add x8, x0, #128")
    e("ld1w { z2.s }, p0/z, [x8]")
    e("add x8, x0, #192")
    e("ld1w { z3.s }, p0/z, [x8]")
    e("add x0, x0, #256")
    e("uzp1 z4.s, z0.s, z1.s")
    e("uzp2 z5.s, z0.s, z1.s")
    e("uzp1 z6.s, z2.s, z3.s")
    e("uzp2 z7.s, z2.s, z3.s")
    e("uzp1 z16.s, z4.s, z6.s")
    e("uzp2 z18.s, z4.s, z6.s")
    e("uzp1 z17.s, z5.s, z7.s")
    e("uzp2 z19.s, z5.s, z7.s")

    # Load 16 u64 counters (128 B) -> z20 (t_lo), z21 (t_hi).
    e("ld1w { z0.s }, p0/z, [x5]")
    e("add x8, x5, #64")
    e("ld1w { z1.s }, p0/z, [x8]")
    e("add x5, x5, #128")
    e("uzp1 z20.s, z0.s, z1.s")
    e("uzp2 z21.s, z0.s, z1.s")

    e("mov w7, w6")
    L.append(f"{step_lbl}:")
    e("mov { z0.s - z3.s }, za3h.s[w12, 0:3]")
    e("mov { z4.s - z7.s }, za3h.s[w13, 0:3]")
    e("mov { z8.s - z11.s }, za2h.s[w12, 0:3]")
    e("mov { z12.s - z15.s }, za2h.s[w13, 0:3]")
    e("mov z12.d, z20.d")
    e("mov z13.d, z21.d")
    for r in range(7):
        sched = SCHEDULE[r]
        for quads, base in ((COLS, 0), (DIAGS, 8)):
            active = quads[:2] if (r == 0 and base == 0) else quads
            cols = [(ai, bi, ci, di, sched[base + k], sched[base + k + 1])
                    for (ai, bi, ci, di), k in zip(active, range(0, 2 * len(active), 2))]
            for a, b, _, _, _, _ in cols:
                e(f"add z{a}.s, z{a}.s, z{b}.s")
            for a, _, _, _, mx, _ in cols:
                if mx < 4:
                    e(f"add z{a}.s, z{a}.s, z{16 + mx}.s")
            for a, _, _, d, _, _ in cols:
                e(f"xar z{d}.s, z{d}.s, z{a}.s, #16")
            for _, _, c, d, _, _ in cols:
                e(f"add z{c}.s, z{c}.s, z{d}.s")
            for _, b, c, _, _, _ in cols:
                e(f"xar z{b}.s, z{b}.s, z{c}.s, #12")
            for a, b, _, _, _, _ in cols:
                e(f"add z{a}.s, z{a}.s, z{b}.s")
            for a, _, _, _, _, my in cols:
                if my < 4:
                    e(f"add z{a}.s, z{a}.s, z{16 + my}.s")
            for a, _, _, d, _, _ in cols:
                e(f"xar z{d}.s, z{d}.s, z{a}.s, #8")
            for _, _, c, d, _, _ in cols:
                e(f"add z{c}.s, z{c}.s, z{d}.s")
            for _, b, c, _, _, _ in cols:
                e(f"xar z{b}.s, z{b}.s, z{c}.s, #7")
    for i in range(4):
        e(f"eor z{16 + i}.d, z{i}.d, z{8 + i}.d")
    e("add z20.s, z20.s, z22.s")
    e("cmpeq p2.s, p0/z, z20.s, z23.s")
    e("add z21.s, p2/m, z21.s, z22.s")
    e("subs w7, w7, #1")
    e(f"b.ne {step_lbl}")

    e("zip1 z4.s, z16.s, z17.s")
    e("zip2 z5.s, z16.s, z17.s")
    e("zip1 z6.s, z18.s, z19.s")
    e("zip2 z7.s, z18.s, z19.s")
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

    e("subs x1, x1, #1")
    e(f"b.ne {grp_lbl}")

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


INT_S = ["w1", "w2", "w3", "w4", "w5", "w6", "w7", "w9", "w10", "w11", "w16", "w17", "w19", "w20", "w21", "w22"]
INT_M4 = ["w23", "w24", "w25", "w26"]

# Unified 416-byte stack frame for interleaved 16+k SME2+integer hybrid kernels:
#   [0,   64) : F_H0   (16 x u32 hoisted initial S0[0..15])
#   [64, 192) : F_SOUT (4 x 32 B scalar lane outputs or 4 x 16 B chain state)
#   [192,256) : F_ARGS (up to 8 x u64 saved arguments / counters)
#   [256,320) : F_D8   (d8..d15)
#   [320,416) : F_X19  (x19..x30)
HYB_F_H0 = 0
HYB_F_SOUT = 64
HYB_F_ARGS = 192
HYB_F_D8 = 256
HYB_F_X19 = 320
HYB_FRAME = 416


def emit_hyb_restore(L, ret_lbl=None):
    e = lambda s: L.append(f"    {s}")
    if ret_lbl is not None:
        L.append(f"{ret_lbl}:")
    for n in range(8, 16, 2):
        e(f"ldp d{n}, d{n + 1}, [sp, #{HYB_F_D8 + 8 * (n - 8)}]")
    for n in range(19, 31, 2):
        e(f"ldp x{n}, x{n + 1}, [sp, #{HYB_F_X19 + 8 * (n - 19)}]")
    e(f"add sp, sp, #{HYB_FRAME}")
    e("ret")


def emit_scalar_rounds_only(nwords, active_r0_cols, m_mode, ptr_reg="x24", tmp_reg="w23"):
    """Emit pure register-resident 7-round scalar BLAKE3 into INT_S[0..15].
    m_mode: 'zero' (nwords==0), 'regs' (m0..m3 in INT_M4), or 'mem' (load from [ptr_reg, #4*m])."""
    s = INT_S
    out = []
    for r in range(7):
        sched = SCHEDULE[r]
        for quads, base in ((COLS, 0), (DIAGS, 8)):
            active = quads[:active_r0_cols] if (r == 0 and base == 0) else quads
            for (ai, bi, ci, di), k in zip(active, range(0, 2 * len(active), 2)):
                a, b, c, d = s[ai], s[bi], s[ci], s[di]
                mx, my = sched[base + k], sched[base + k + 1]
                out.append(f"    add {a}, {a}, {b}")
                if mx < nwords:
                    if m_mode == "regs":
                        out.append(f"    add {a}, {a}, {INT_M4[mx]}")
                    else:
                        out.append(f"    ldr {tmp_reg}, [{ptr_reg}, #{4 * mx}]")
                        out.append(f"    add {a}, {a}, {tmp_reg}")
                out.append(f"    eor {d}, {d}, {a}")
                out.append(f"    ror {d}, {d}, #16")
                out.append(f"    add {c}, {c}, {d}")
                out.append(f"    eor {b}, {b}, {c}")
                out.append(f"    ror {b}, {b}, #12")
                out.append(f"    add {a}, {a}, {b}")
                if my < nwords:
                    if m_mode == "regs":
                        out.append(f"    add {a}, {a}, {INT_M4[my]}")
                    else:
                        out.append(f"    ldr {tmp_reg}, [{ptr_reg}, #{4 * my}]")
                        out.append(f"    add {a}, {a}, {tmp_reg}")
                out.append(f"    eor {d}, {d}, {a}")
                out.append(f"    ror {d}, {d}, #8")
                out.append(f"    add {c}, {c}, {d}")
                out.append(f"    eor {b}, {b}, {c}")
                out.append(f"    ror {b}, {b}, #7")
    return out


def emit_sme2_rounds_list(nwords, active_r0_cols):
    """Return SME2 7-round ALU instruction list over z0..z15 (msg words in z16..z(16+nwords-1))."""
    out = []
    for r in range(7):
        sched = SCHEDULE[r]
        for quads, base in ((COLS, 0), (DIAGS, 8)):
            active = quads[:active_r0_cols] if (r == 0 and base == 0) else quads
            cols = [(ai, bi, ci, di, sched[base + k], sched[base + k + 1])
                    for (ai, bi, ci, di), k in zip(active, range(0, 2 * len(active), 2))]
            for a, b, _, _, _, _ in cols:
                out.append(f"    add z{a}.s, z{a}.s, z{b}.s")
            for a, _, _, _, mx, _ in cols:
                if mx < nwords:
                    out.append(f"    add z{a}.s, z{a}.s, z{16 + mx}.s")
            for a, _, _, d, _, _ in cols:
                out.append(f"    xar z{d}.s, z{d}.s, z{a}.s, #16")
            for _, _, c, d, _, _ in cols:
                out.append(f"    add z{c}.s, z{c}.s, z{d}.s")
            for _, b, c, _, _, _ in cols:
                out.append(f"    xar z{b}.s, z{b}.s, z{c}.s, #12")
            for a, b, _, _, _, _ in cols:
                out.append(f"    add z{a}.s, z{a}.s, z{b}.s")
            for a, _, _, _, _, my in cols:
                if my < nwords:
                    out.append(f"    add z{a}.s, z{a}.s, z{16 + my}.s")
            for a, _, _, d, _, _ in cols:
                out.append(f"    xar z{d}.s, z{d}.s, z{a}.s, #8")
            for _, _, c, d, _, _ in cols:
                out.append(f"    add z{c}.s, z{c}.s, z{d}.s")
            for _, b, c, _, _, _ in cols:
                out.append(f"    xar z{b}.s, z{b}.s, z{c}.s, #7")
    return out


def emit_scalar_load_h0(out):
    for i in range(0, 16, 2):
        out.append(f"    ldp {INT_S[i]}, {INT_S[i + 1]}, [sp, #{HYB_F_H0 + 4 * i}]")


def emit_scalar_store_f32_to_sout(out, lane):
    base = HYB_F_SOUT + 32 * lane
    for i in range(8):
        out.append(f"    eor {INT_S[i]}, {INT_S[i]}, {INT_S[8 + i]}")
    for i in range(0, 8, 2):
        out.append(f"    stp {INT_S[i]}, {INT_S[i + 1]}, [sp, #{base + 4 * i}]")


def emit_copy_sout_to_out(L, out_reg, n_lanes, trunc16):
    """Copy `n_lanes` scalar results from [sp, #HYB_F_SOUT] to [out_reg + 256/512]."""
    e = lambda s: L.append(f"    {s}")
    base_dst = 256 if trunc16 else 512
    e(f"add x8, {out_reg}, #{base_dst}")
    for lane in range(n_lanes):
        src = HYB_F_SOUT + 32 * lane
        dst = (16 if trunc16 else 32) * lane
        e(f"ldp x9, x10, [sp, #{src}]")
        e(f"stp x9, x10, [x8, #{dst}]")
        if not trunc16:
            e(f"ldp x9, x10, [sp, #{src + 16}]")
            e(f"stp x9, x10, [x8, #{dst + 16}]")


def emit_sme2_tweak_chain16_strided(name):
    """Interleaved 20-lane (16 SME2 + 4 register-resident integer) fused multi-step 16-byte
    counter-tweak chain with arithmetic-strided initial counters (`start_ctr + lane * stride`,
    constant `t_hi`, zero counter array, zero carry!).
    ABI: fn(inputs: *const u8, groups: u64, key: *const u32, flags_steps_stride: u64, out: *mut u8, start_ctr: u64) -> u64
    flags_steps_stride = flags_u8 | (steps_u24 << 8) | (stride_u32 << 32)."""
    L = [f".globl _{name}", f".globl {name}", ".p2align 4", f"_{name}:", f"{name}:"]
    e = lambda s: L.append(f"    {s}")

    e("rdsvl x8, #1")
    e("lsr x8, x8, #2")
    e("cmp x8, #16")
    e(f"b.ne L_{name}_early")
    e(f"cbz x1, L_{name}_early")
    e("lsr w9, w3, #8")
    e(f"cbz w9, L_{name}_early")

    emit_tpidr2_and_za_save(L, name, f"L_{name}_early", 0, save_x19_off=HYB_F_X19, save_d8_off=HYB_F_D8, frame=HYB_FRAME)

    F_IN = HYB_F_ARGS + 0
    F_GRPS = HYB_F_ARGS + 8
    F_OUT = HYB_F_ARGS + 16
    F_STEPS = HYB_F_ARGS + 24
    F_STRIDE = HYB_F_ARGS + 32
    F_STEP_REM = HYB_F_ARGS + 40

    e(f"str x0, [sp, #{F_IN}]")
    e(f"str x1, [sp, #{F_GRPS}]")
    e(f"str x4, [sp, #{F_OUT}]")
    e("lsr w9, w3, #8")
    e(f"str w9, [sp, #{F_STEPS}]")
    e("lsr x10, x3, #32")          # stride_u32
    e(f"str w10, [sp, #{F_STRIDE}]")

    e("smstart sm")
    e("smstart za")
    e("ptrue p0.s")
    e("mov w12, #0")
    e("mov w13, #4")
    e("mov w14, #8")
    e("mov w15, #12")

    # Build hoisted S0[0..15] (Cols 2 & 3 finished, constant t_hi in slot 13) -> BOTH ZA3/ZA2 and [sp, #HYB_F_H0]!
    for zi, off in ((0, 0), (1, 4), (4, 16), (5, 20)):
        e(f"ldr w8, [x2, #{off}]")
        e(f"str w8, [sp, #{HYB_F_H0 + 4 * zi}]")
        e(f"dup z{zi}.s, w8")
    for i in (0, 1):
        e(f"mov w8, #{IV[i] & 0xffff}")
        e(f"movk w8, #{IV[i] >> 16}, lsl #16")
        e(f"str w8, [sp, #{HYB_F_H0 + 4 * (8 + i)}]")
        e(f"dup z{8 + i}.s, w8")
    e(f"str wzr, [sp, #{HYB_F_H0 + 48}]")
    e("mov z12.s, #0")
    e("lsr x8, x5, #32")
    e(f"str w8, [sp, #{HYB_F_H0 + 52}]")
    e("dup z13.s, w8")
    emit_scalar_col_hoist(L, 2, "x2", ["mov w10, #16"], dst_off=HYB_F_H0, dst_z_base=0)
    emit_scalar_col_hoist(L, 3, "x2", ["and w10, w3, #0xff"], dst_off=HYB_F_H0, dst_z_base=0)
    e("mov za3h.s[w12, 0:3], { z0.s - z3.s }")
    e("mov za3h.s[w13, 0:3], { z4.s - z7.s }")
    e("mov za2h.s[w12, 0:3], { z8.s - z11.s }")
    e("mov za2h.s[w13, 0:3], { z12.s - z15.s }")

    e(f"ldr w29, [sp, #{F_STRIDE}]")  # w29 = stride (persistent!)
    e("index z24.s, w5, w29")         # SME2 group base t_lo = start_lo + i * stride
    e("lsl w30, w29, #4")             # 16 * stride
    e("add w27, w5, w30")             # w27 = scalar lane 16 group base t_lo (persistent!)
    e("add w30, w30, w29, lsl #2")    # w30 = 20 * stride (persistent!)
    e("dup z25.s, w30")
    e("mov z22.s, #1")

    grp_lbl = f"L_{name}_grp"
    step_lbl = f"L_{name}_step"
    L.append(f"{grp_lbl}:")

    e(f"ldr x0, [sp, #{F_IN}]")
    # Load 16 SME2 inputs (256 B) -> z16..z19, and copy 4 scalar inputs (64 B) -> [sp, #HYB_F_SOUT].
    e("ld1w { z0.s }, p0/z, [x0]")
    e("add x8, x0, #64")
    e("ld1w { z1.s }, p0/z, [x8]")
    e("add x8, x0, #128")
    e("ld1w { z2.s }, p0/z, [x8]")
    e("add x8, x0, #192")
    e("ld1w { z3.s }, p0/z, [x8]")
    for lane in range(4):
        e(f"ldp x9, x10, [x0, #{256 + 16 * lane}]")
        e(f"stp x9, x10, [sp, #{HYB_F_SOUT + 16 * lane}]")
    e("add x0, x0, #320")
    e(f"str x0, [sp, #{F_IN}]")

    e("uzp1 z4.s, z0.s, z1.s")
    e("uzp2 z5.s, z0.s, z1.s")
    e("uzp1 z6.s, z2.s, z3.s")
    e("uzp2 z7.s, z2.s, z3.s")
    e("uzp1 z16.s, z4.s, z6.s")
    e("uzp2 z18.s, z4.s, z6.s")
    e("uzp1 z17.s, z5.s, z7.s")
    e("uzp2 z19.s, z5.s, z7.s")

    e("mov z20.d, z24.d")
    e("add z24.s, z24.s, z25.s")
    e("mov w28, w27")                 # w28 = current step t_lo for scalar lane 16
    e("add w27, w27, w30")            # advance scalar group base by 20 * stride
    e(f"ldr w8, [sp, #{F_STEPS}]")
    e(f"str w8, [sp, #{F_STEP_REM}]")

    L.append(f"{step_lbl}:")
    e("mov { z0.s - z3.s }, za3h.s[w12, 0:3]")
    e("mov { z4.s - z7.s }, za3h.s[w13, 0:3]")
    e("mov { z8.s - z11.s }, za2h.s[w12, 0:3]")
    e("mov { z12.s - z15.s }, za2h.s[w13, 0:3]")
    e("mov z12.d, z20.d")

    sme_ops = emit_sme2_rounds_list(4, 2)
    sc_ops = []
    for lane in range(4):
        off = HYB_F_SOUT + 16 * lane
        sc_ops.append(f"    ldp {INT_M4[0]}, {INT_M4[1]}, [sp, #{off}]")
        sc_ops.append(f"    ldp {INT_M4[2]}, {INT_M4[3]}, [sp, #{off + 8}]")
        emit_scalar_load_h0(sc_ops)
        if lane == 0:
            sc_ops.append(f"    mov {INT_S[12]}, w28")
        elif lane == 1:
            sc_ops.append(f"    add {INT_S[12]}, w28, w29")
        elif lane == 2:
            sc_ops.append(f"    add {INT_S[12]}, w28, w29, lsl #1")
        else:
            sc_ops.append(f"    add {INT_S[12]}, w28, w29")
            sc_ops.append(f"    add {INT_S[12]}, {INT_S[12]}, w29, lsl #1")
        sc_ops.extend(emit_scalar_rounds_only(4, 2, "regs"))
        for i in range(4):
            sc_ops.append(f"    eor {INT_S[i]}, {INT_S[i]}, {INT_S[8 + i]}")
        sc_ops.append(f"    stp {INT_S[0]}, {INT_S[1]}, [sp, #{off}]")
        sc_ops.append(f"    stp {INT_S[2]}, {INT_S[3]}, [sp, #{off + 8}]")

    L.extend(interleave(sme_ops, sc_ops))
    for i in range(4):
        e(f"eor z{16 + i}.d, z{i}.d, z{8 + i}.d")
    e("add z20.s, z20.s, z22.s")
    e("add w28, w28, #1")
    e(f"ldr w8, [sp, #{F_STEP_REM}]")
    e("subs w8, w8, #1")
    e(f"str w8, [sp, #{F_STEP_REM}]")
    e(f"b.ne {step_lbl}")

    e(f"ldr x4, [sp, #{F_OUT}]")
    e("zip1 z4.s, z16.s, z17.s")
    e("zip2 z5.s, z16.s, z17.s")
    e("zip1 z6.s, z18.s, z19.s")
    e("zip2 z7.s, z18.s, z19.s")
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
    for lane in range(4):
        e(f"ldp x9, x10, [sp, #{HYB_F_SOUT + 16 * lane}]")
        e(f"stp x9, x10, [x4, #{256 + 16 * lane}]")
    e("add x4, x4, #320")
    e(f"str x4, [sp, #{F_OUT}]")

    e(f"ldr x8, [sp, #{F_GRPS}]")
    e("subs x8, x8, #1")
    e(f"str x8, [sp, #{F_GRPS}]")
    e(f"b.ne {grp_lbl}")

    e("mov x0, #16")
    e("smstop za")
    e("smstop sm")
    emit_hyb_restore(L)

    L.append(f"L_{name}_early:")
    e("mov x0, x8")
    e("ret")
    L.append(f".globl _{name}_end")
    L.append(f".globl {name}_end")
    L.append(f"_{name}_end:")
    L.append(f"{name}_end:")
    return "\n".join(L)


def emit_sme2_tweak_range16(name):
    """Interleaved 20-lane (16 SME2 + 4 register-resident integer) constant-16B-input sequential
    counter-range kernel (Round-0 Cols 1, 2, AND 3 all hoisted, input16[0..3] live in z16..z19 and w23..w26).
    ABI: fn(input16: *const u32, start_ctr: u64, groups: u64, key: *const u32, flags: u32, out: *mut u8) -> u64
    Bit 8 of flags selects 16-byte truncated output (320 B/group vs 640 B/group)."""
    L = [f".globl _{name}", f".globl {name}", ".p2align 4", f"_{name}:", f"{name}:"]
    e = lambda s: L.append(f"    {s}")

    e("rdsvl x8, #1")
    e("lsr x8, x8, #2")
    e("cmp x8, #16")
    e(f"b.ne L_{name}_early")
    e(f"cbz x2, L_{name}_early")

    emit_tpidr2_and_za_save(L, name, f"L_{name}_early", 0, save_x19_off=HYB_F_X19, save_d8_off=HYB_F_D8, frame=HYB_FRAME)

    F_GRPS = HYB_F_ARGS + 0
    F_FLAGS = HYB_F_ARGS + 8
    F_OUT = HYB_F_ARGS + 16
    e(f"str x2, [sp, #{F_GRPS}]")
    e(f"str w4, [sp, #{F_FLAGS}]")
    e(f"str x5, [sp, #{F_OUT}]")

    e("smstart sm")
    e("smstart za")
    e("ptrue p0.s")
    e("mov w12, #0")
    e("mov w13, #4")
    e("mov w14, #8")
    e("mov w15, #12")

    e("ldr w8, [x3, #0]")
    e(f"str w8, [sp, #{HYB_F_H0 + 0}]")
    e("dup z0.s, w8")
    e("ldr w8, [x3, #16]")
    e(f"str w8, [sp, #{HYB_F_H0 + 16}]")
    e("dup z4.s, w8")
    e(f"mov w8, #{IV[0] & 0xffff}")
    e(f"movk w8, #{IV[0] >> 16}, lsl #16")
    e(f"str w8, [sp, #{HYB_F_H0 + 32}]")
    e("dup z8.s, w8")
    e(f"str wzr, [sp, #{HYB_F_H0 + 48}]")
    e("mov z12.s, #0")
    emit_scalar_col_hoist(L, 1, "x3", ["lsr x10, x1, #32"], mx_insn="ldr w11, [x0, #8]", my_insn="ldr w7, [x0, #12]", dst_off=HYB_F_H0, dst_z_base=0)
    emit_scalar_col_hoist(L, 2, "x3", ["mov w10, #16"], dst_off=HYB_F_H0, dst_z_base=0)
    emit_scalar_col_hoist(L, 3, "x3", ["and w10, w4, #0xff"], dst_off=HYB_F_H0, dst_z_base=0)
    e("mov za3h.s[w12, 0:3], { z0.s - z3.s }")
    e("mov za3h.s[w13, 0:3], { z4.s - z7.s }")
    e("mov za2h.s[w12, 0:3], { z8.s - z11.s }")
    e("mov za2h.s[w13, 0:3], { z12.s - z15.s }")

    for i in range(4):
        e(f"ldr {INT_M4[i]}, [x0, #{4 * i}]")
        e(f"dup z{16 + i}.s, {INT_M4[i]}")
    e("index z20.s, w1, #1")
    e("mov z21.s, #20")
    e("add w27, w1, #16")  # persistent scalar lane 16 t_lo!

    loop_lbl = f"L_{name}_loop"
    L.append(f"{loop_lbl}:")
    e("mov { z0.s - z3.s }, za3h.s[w12, 0:3]")
    e("mov { z4.s - z7.s }, za3h.s[w13, 0:3]")
    e("mov { z8.s - z11.s }, za2h.s[w12, 0:3]")
    e("mov { z12.s - z15.s }, za2h.s[w13, 0:3]")
    e("mov z12.d, z20.d")

    sme_ops = emit_sme2_rounds_list(4, 1)
    sc_ops = []
    for lane in range(4):
        emit_scalar_load_h0(sc_ops)
        if lane == 0:
            sc_ops.append(f"    mov {INT_S[12]}, w27")
        else:
            sc_ops.append(f"    add {INT_S[12]}, w27, #{lane}")
        sc_ops.extend(emit_scalar_rounds_only(4, 1, "regs"))
        emit_scalar_store_f32_to_sout(sc_ops, lane)
    L.extend(interleave(sme_ops, sc_ops))

    for i in range(4):
        e(f"eor z{i}.d, z{i}.d, z{8 + i}.d")
    e(f"ldr x5, [sp, #{F_OUT}]")
    e(f"ldr w4, [sp, #{F_FLAGS}]")
    e(f"tbnz w4, #8, L_{name}_t16")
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
            e("st1w { z0.s }, p0, [x5]")
        else:
            e(f"add x8, x5, #{off0}")
            e("st1w { z0.s }, p0, [x8]")
        e(f"add x8, x5, #{off0 + 64}")
        e("st1w { z2.s }, p0, [x8]")
    emit_copy_sout_to_out(L, "x5", 4, trunc16=False)
    e("add x5, x5, #640")
    e(f"str x5, [sp, #{F_OUT}]")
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
    e("st1w { z0.s }, p0, [x5]")
    e("add x8, x5, #64")
    e("st1w { z1.s }, p0, [x8]")
    e("add x8, x5, #128")
    e("st1w { z2.s }, p0, [x8]")
    e("add x8, x5, #192")
    e("st1w { z3.s }, p0, [x8]")
    emit_copy_sout_to_out(L, "x5", 4, trunc16=True)
    e("add x5, x5, #320")
    e(f"str x5, [sp, #{F_OUT}]")

    L.append(f"L_{name}_next:")
    e("add z20.s, z20.s, z21.s")
    e("add w27, w27, #20")
    e(f"ldr x8, [sp, #{F_GRPS}]")
    e("subs x8, x8, #1")
    e(f"str x8, [sp, #{F_GRPS}]")
    e(f"b.ne {loop_lbl}")

    e("mov x0, #16")
    e("smstop za")
    e("smstop sm")
    emit_hyb_restore(L)

    L.append(f"L_{name}_early:")
    e("mov x0, x8")
    e("ret")
    L.append(f".globl _{name}_end")
    L.append(f".globl {name}_end")
    L.append(f"_{name}_end:")
    L.append(f"{name}_end:")
    return "\n".join(L)


def emit_sme2_tweak_range0(name):
    """Interleaved 20-lane (16 SME2 + 4 register-resident integer) sequential 0-byte counter-range
    PRF (Round-0 Cols 1, 2, AND 3 all hoisted, zero message adds, zero loads inside rounds).
    ABI: fn(start_ctr: u64, groups: u64, key: *const u32, flags: u32, out: *mut u8) -> u64
    Bit 8 of flags selects 16-byte truncated output (320 B/group vs 640 B/group)."""
    L = [f".globl _{name}", f".globl {name}", ".p2align 4", f"_{name}:", f"{name}:"]
    e = lambda s: L.append(f"    {s}")

    e("rdsvl x8, #1")
    e("lsr x8, x8, #2")
    e("cmp x8, #16")
    e(f"b.ne L_{name}_early")
    e(f"cbz x1, L_{name}_early")

    emit_tpidr2_and_za_save(L, name, f"L_{name}_early", 0, save_x19_off=HYB_F_X19, save_d8_off=HYB_F_D8, frame=HYB_FRAME)

    F_GRPS = HYB_F_ARGS + 0
    F_FLAGS = HYB_F_ARGS + 8
    F_OUT = HYB_F_ARGS + 16
    e(f"str x1, [sp, #{F_GRPS}]")
    e(f"str w3, [sp, #{F_FLAGS}]")
    e(f"str x4, [sp, #{F_OUT}]")

    e("smstart sm")
    e("smstart za")
    e("ptrue p0.s")
    e("mov w12, #0")
    e("mov w13, #4")
    e("mov w14, #8")
    e("mov w15, #12")

    e("ldr w8, [x2, #0]")
    e(f"str w8, [sp, #{HYB_F_H0 + 0}]")
    e("dup z0.s, w8")
    e("ldr w8, [x2, #16]")
    e(f"str w8, [sp, #{HYB_F_H0 + 16}]")
    e("dup z4.s, w8")
    e(f"mov w8, #{IV[0] & 0xffff}")
    e(f"movk w8, #{IV[0] >> 16}, lsl #16")
    e(f"str w8, [sp, #{HYB_F_H0 + 32}]")
    e("dup z8.s, w8")
    e(f"str wzr, [sp, #{HYB_F_H0 + 48}]")
    e("mov z12.s, #0")
    emit_scalar_col_hoist(L, 1, "x2", ["lsr x10, x0, #32"], dst_off=HYB_F_H0, dst_z_base=0)
    emit_scalar_col_hoist(L, 2, "x2", ["mov w10, #0"], dst_off=HYB_F_H0, dst_z_base=0)
    emit_scalar_col_hoist(L, 3, "x2", ["and w10, w3, #0xff"], dst_off=HYB_F_H0, dst_z_base=0)

    e("mov za3h.s[w12, 0:3], { z0.s - z3.s }")
    e("mov za3h.s[w13, 0:3], { z4.s - z7.s }")
    e("mov za2h.s[w12, 0:3], { z8.s - z11.s }")
    e("mov za2h.s[w13, 0:3], { z12.s - z15.s }")

    e("index z16.s, w0, #1")
    e("mov z17.s, #20")
    e("add w27, w0, #16")

    loop_lbl = f"L_{name}_loop"
    L.append(f"{loop_lbl}:")
    e("mov { z0.s - z3.s }, za3h.s[w12, 0:3]")
    e("mov { z4.s - z7.s }, za3h.s[w13, 0:3]")
    e("mov { z8.s - z11.s }, za2h.s[w12, 0:3]")
    e("mov { z12.s - z15.s }, za2h.s[w13, 0:3]")
    e("mov z12.d, z16.d")

    sme_ops = emit_sme2_rounds_list(0, 1)
    sc_ops = []
    for lane in range(4):
        emit_scalar_load_h0(sc_ops)
        if lane == 0:
            sc_ops.append(f"    mov {INT_S[12]}, w27")
        else:
            sc_ops.append(f"    add {INT_S[12]}, w27, #{lane}")
        sc_ops.extend(emit_scalar_rounds_only(0, 1, "zero"))
        emit_scalar_store_f32_to_sout(sc_ops, lane)
    L.extend(interleave(sme_ops, sc_ops))

    for i in range(4):
        e(f"eor z{i}.d, z{i}.d, z{8 + i}.d")
    e(f"ldr x4, [sp, #{F_OUT}]")
    e(f"ldr w3, [sp, #{F_FLAGS}]")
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
    emit_copy_sout_to_out(L, "x4", 4, trunc16=False)
    e("add x4, x4, #640")
    e(f"str x4, [sp, #{F_OUT}]")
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
    emit_copy_sout_to_out(L, "x4", 4, trunc16=True)
    e("add x4, x4, #320")
    e(f"str x4, [sp, #{F_OUT}]")

    L.append(f"L_{name}_next:")
    e("add z16.s, z16.s, z17.s")
    e("add w27, w27, #20")
    e(f"ldr x8, [sp, #{F_GRPS}]")
    e("subs x8, x8, #1")
    e(f"str x8, [sp, #{F_GRPS}]")
    e(f"b.ne {loop_lbl}")

    e("mov x0, #16")
    e("smstop za")
    e("smstop sm")
    emit_hyb_restore(L)

    L.append(f"L_{name}_early:")
    e("mov x0, x8")
    e("ret")
    L.append(f".globl _{name}_end")
    L.append(f".globl {name}_end")
    L.append(f"_{name}_end:")
    L.append(f"{name}_end:")
    return "\n".join(L)


def emit_sme2_tweak_find32(name):
    """Interleaved 20-lane (16 SME2 + 4 register-resident integer) early-exit search for constant
    32 B input over sequential 64-bit counters (Round-0 Cols 1, 2, AND 3 all hoisted).
    ABI: fn(input32: *const u32, start_ctr: u64, key: *const u32, flags: u32, masks_01: u64, groups: u64) -> u64
    Returns u64::MAX if declined, 0 if groups==0, else (groups_done << 20) | hit_mask_20."""
    L = [f".globl _{name}", f".globl {name}", ".p2align 4", f"_{name}:", f"{name}:"]
    e = lambda s: L.append(f"    {s}")

    e("rdsvl x8, #1")
    e("lsr x8, x8, #2")
    e("cmp x8, #16")
    e(f"b.ne L_{name}_decline")
    e(f"cbz x5, L_{name}_zero")

    emit_tpidr2_and_za_save(L, name, f"L_{name}_decline", None, save_x19_off=HYB_F_X19, save_d8_off=HYB_F_D8, frame=HYB_FRAME)

    F_GRPS_TOT = HYB_F_ARGS + 0
    F_GRPS_DONE = HYB_F_ARGS + 8
    e(f"str x5, [sp, #{F_GRPS_TOT}]")
    e(f"str xzr, [sp, #{F_GRPS_DONE}]")

    e("smstart sm")
    e("smstart za")
    e("ptrue p0.s")
    e("mov w12, #0")
    e("mov w13, #4")
    e("mov w14, #8")
    e("mov w15, #12")

    e("ldr w8, [x2, #0]")
    e(f"str w8, [sp, #{HYB_F_H0 + 0}]")
    e("dup z0.s, w8")
    e("ldr w8, [x2, #16]")
    e(f"str w8, [sp, #{HYB_F_H0 + 16}]")
    e("dup z4.s, w8")
    e(f"mov w8, #{IV[0] & 0xffff}")
    e(f"movk w8, #{IV[0] >> 16}, lsl #16")
    e(f"str w8, [sp, #{HYB_F_H0 + 32}]")
    e("dup z8.s, w8")
    e(f"str wzr, [sp, #{HYB_F_H0 + 48}]")
    e("mov z12.s, #0")
    emit_scalar_col_hoist(L, 1, "x2", ["lsr x10, x1, #32"], mx_insn="ldr w11, [x0, #8]", my_insn="ldr w7, [x0, #12]", dst_off=HYB_F_H0, dst_z_base=0)
    emit_scalar_col_hoist(L, 2, "x2", ["mov w10, #32"], mx_insn="ldr w11, [x0, #16]", my_insn="ldr w7, [x0, #20]", dst_off=HYB_F_H0, dst_z_base=0)
    emit_scalar_col_hoist(L, 3, "x2", ["and w10, w3, #0xff"], mx_insn="ldr w11, [x0, #24]", my_insn="ldr w7, [x0, #28]", dst_off=HYB_F_H0, dst_z_base=0)
    e("mov za3h.s[w12, 0:3], { z0.s - z3.s }")
    e("mov za3h.s[w13, 0:3], { z4.s - z7.s }")
    e("mov za2h.s[w12, 0:3], { z8.s - z11.s }")
    e("mov za2h.s[w13, 0:3], { z12.s - z15.s }")

    for i in range(8):
        e(f"ldr w8, [x0, #{4 * i}]")
        e(f"dup z{16 + i}.s, w8")
    e("mov x24, x0")          # x24 = input32 (persistent across rounds!)
    e("mov w25, w4")          # w25 = mask0 (persistent!)
    e("lsr x26, x4, #32")     # w26 = mask1 (persistent!)
    e("index z24.s, w1, #1")  # t_lo
    e("mov z25.s, #20")
    e("dup z26.s, w25")       # mask0
    e("dup z27.s, w26")       # mask1
    e("mov z28.s, #0")
    e("add w27, w1, #16")     # w27 = scalar lane 16 t_lo (persistent!)

    loop_lbl = f"L_{name}_loop"
    L.append(f"{loop_lbl}:")
    e("mov { z0.s - z3.s }, za3h.s[w12, 0:3]")
    e("mov { z4.s - z7.s }, za3h.s[w13, 0:3]")
    e("mov { z8.s - z11.s }, za2h.s[w12, 0:3]")
    e("mov { z12.s - z15.s }, za2h.s[w13, 0:3]")
    e("mov z12.d, z24.d")
    e("mov x28, #0")          # x28 = 4-bit scalar hit mask at bits [19:16]

    sme_ops = emit_sme2_rounds_list(8, 1)
    sc_ops = []
    for lane in range(4):
        emit_scalar_load_h0(sc_ops)
        if lane == 0:
            sc_ops.append(f"    mov {INT_S[12]}, w27")
        else:
            sc_ops.append(f"    add {INT_S[12]}, w27, #{lane}")
        sc_ops.extend(emit_scalar_rounds_only(8, 1, "mem", ptr_reg="x24", tmp_reg="w23"))
        # Branchless diff == 0 -> bit (16 + lane) in x28!
        sc_ops.append(f"    eor w23, {INT_S[0]}, {INT_S[8]}")
        sc_ops.append("    and w23, w23, w25")
        sc_ops.append(f"    eor w29, {INT_S[1]}, {INT_S[9]}")
        sc_ops.append("    and w29, w29, w26")
        sc_ops.append("    orr w23, w23, w29")
        sc_ops.append(f"    str w23, [sp, #{HYB_F_SOUT + 64 + 4 * lane}]")
        sc_ops.append("    sub w29, wzr, w23")
        sc_ops.append("    orr w23, w23, w29")
        sc_ops.append("    lsr w23, w23, #31")
        sc_ops.append("    eor w23, w23, #1")
        sc_ops.append(f"    orr x28, x28, x23, lsl #{16 + lane}")
    L.extend(interleave(sme_ops, sc_ops))

    e("eor z0.d, z0.d, z8.d")
    e("eor z1.d, z1.d, z9.d")
    e("and z0.d, z0.d, z26.d")
    e("and z1.d, z1.d, z27.d")
    e("orr z0.d, z0.d, z1.d")
    e("cmpeq p1.s, p0/z, z0.s, z28.s")
    e(f"b.ne L_{name}_hit")
    e(f"cbnz x28, L_{name}_hit")

    e("add z24.s, z24.s, z25.s")
    e("add w27, w27, #20")
    e(f"ldr x8, [sp, #{F_GRPS_DONE}]")
    e("add x8, x8, #1")
    e(f"str x8, [sp, #{F_GRPS_DONE}]")
    e(f"ldr x9, [sp, #{F_GRPS_TOT}]")
    e("cmp x8, x9")
    e(f"b.lo {loop_lbl}")

    e("smstop za")
    e("smstop sm")
    e("lsl x0, x8, #20")
    e(f"b L_{name}_restore")

    L.append(f"L_{name}_hit:")
    e("mov za1h.s[w12, 0], p0/m, z0.s")
    e(f"add x8, sp, #{HYB_F_SOUT}")
    e("st1w { za1h.s[w12, 0] }, p0, [x8]")
    e("smstop za")
    e("smstop sm")
    e("mov x10, x28")
    for lane in range(16):
        e(f"ldr w8, [sp, #{HYB_F_SOUT + 4 * lane}]")
        e("sub w9, wzr, w8")
        e("orr w8, w8, w9")
        e("lsr w8, w8, #31")
        e("eor w8, w8, #1")
        if lane == 0:
            e("orr x10, x10, x8")
        else:
            e(f"orr x10, x10, x8, lsl #{lane}")
    e(f"ldr x8, [sp, #{F_GRPS_DONE}]")
    e("orr x0, x10, x8, lsl #20")

    emit_hyb_restore(L, ret_lbl=f"L_{name}_restore")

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


def emit_sme2_tweak_seq32(name):
    """Interleaved 20-lane (16 SME2 + 4 register-resident integer) sequential-counter 32-byte
    message kernel (zero counter array, constant t_hi, bit 8 of flags -> trunc16).
    ABI: fn(inputs: *const u8, start_ctr: u64, groups: u64, key: *const u32, flags: u32, out: *mut u8) -> u64"""
    L = [f".globl _{name}", f".globl {name}", ".p2align 4", f"_{name}:", f"{name}:"]
    e = lambda s: L.append(f"    {s}")

    e("rdsvl x8, #1")
    e("lsr x8, x8, #2")
    e("cmp x8, #16")
    e(f"b.ne L_{name}_early")
    e(f"cbz x2, L_{name}_early")

    emit_tpidr2_and_za_save(L, name, f"L_{name}_early", 0, save_x19_off=HYB_F_X19, save_d8_off=HYB_F_D8, frame=HYB_FRAME)

    F_IN = HYB_F_ARGS + 0
    F_GRPS = HYB_F_ARGS + 8
    F_FLAGS = HYB_F_ARGS + 16
    F_OUT = HYB_F_ARGS + 24
    e(f"str x0, [sp, #{F_IN}]")
    e(f"str x2, [sp, #{F_GRPS}]")
    e(f"str w4, [sp, #{F_FLAGS}]")
    e(f"str x5, [sp, #{F_OUT}]")

    e("smstart sm")
    e("smstart za")
    e("ptrue p0.s")
    e("mov x8, #8")
    e("whilelo p1.s, xzr, x8")
    e("mov w12, #0")
    e("mov w13, #4")
    e("mov w14, #8")
    e("mov w15, #12")

    # Initial S0[0..15] (key, IV, t_lo=0, constant t_hi, bl=32, flags&0xff) in ZA3/ZA2 AND [sp, #HYB_F_H0]!
    for i in range(8):
        e(f"ldr w8, [x3, #{4 * i}]")
        e(f"str w8, [sp, #{HYB_F_H0 + 4 * i}]")
        e(f"dup z{i}.s, w8")
    for i in range(4):
        e(f"mov w8, #{IV[i] & 0xffff}")
        e(f"movk w8, #{IV[i] >> 16}, lsl #16")
        e(f"str w8, [sp, #{HYB_F_H0 + 4 * (8 + i)}]")
        e(f"dup z{8 + i}.s, w8")
    e(f"str wzr, [sp, #{HYB_F_H0 + 48}]")
    e("mov z12.s, #0")
    e("lsr x8, x1, #32")
    e(f"str w8, [sp, #{HYB_F_H0 + 52}]")
    e("dup z13.s, w8")
    e("mov w8, #32")
    e(f"str w8, [sp, #{HYB_F_H0 + 56}]")
    e("mov z14.s, #32")
    e("and w8, w4, #0xff")
    e(f"str w8, [sp, #{HYB_F_H0 + 60}]")
    e("dup z15.s, w8")
    e("mov za3h.s[w12, 0:3], { z0.s - z3.s }")
    e("mov za3h.s[w13, 0:3], { z4.s - z7.s }")
    e("mov za2h.s[w12, 0:3], { z8.s - z11.s }")
    e("mov za2h.s[w13, 0:3], { z12.s - z15.s }")

    e("index z24.s, w1, #1")
    e("mov z25.s, #20")
    e("add w27, w1, #16")

    loop_lbl = f"L_{name}_loop"
    L.append(f"{loop_lbl}:")
    e(f"ldr x0, [sp, #{F_IN}]")
    for r_idx in range(16):
        L.extend(emit_load_row(r_idx, 32))
    e("add x24, x0, #512")      # x24 = scalar lane 16 input pointer!
    e("add x0, x0, #640")       # 20 * 32 B
    e(f"str x0, [sp, #{F_IN}]")

    e("mov { z0.s - z3.s }, za3h.s[w12, 0:3]")
    e("mov { z4.s - z7.s }, za3h.s[w13, 0:3]")
    e("mov { z8.s - z11.s }, za2h.s[w12, 0:3]")
    e("mov { z12.s - z15.s }, za2h.s[w13, 0:3]")
    e("mov z12.d, z24.d")
    e("mov { z16.s - z19.s }, za0v.s[w12, 0:3]")
    e("mov { z20.s - z23.s }, za0v.s[w13, 0:3]")

    sme_ops = emit_sme2_rounds_list(8, 4)
    sc_ops = []
    for lane in range(4):
        emit_scalar_load_h0(sc_ops)
        if lane == 0:
            sc_ops.append(f"    mov {INT_S[12]}, w27")
        else:
            sc_ops.append(f"    add {INT_S[12]}, w27, #{lane}")
        sc_ops.extend(emit_scalar_rounds_only(8, 4, "mem", ptr_reg="x24", tmp_reg="w23"))
        emit_scalar_store_f32_to_sout(sc_ops, lane)
        if lane + 1 < 4:
            sc_ops.append("    add x24, x24, #32")
    L.extend(interleave(sme_ops, sc_ops))

    for i in range(4):
        e(f"eor z{i}.d, z{i}.d, z{8 + i}.d")
    e(f"ldr x5, [sp, #{F_OUT}]")
    e(f"ldr w4, [sp, #{F_FLAGS}]")
    e(f"tbnz w4, #8, L_{name}_t16")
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
            e("st1w { z0.s }, p0, [x5]")
        else:
            e(f"add x8, x5, #{off0}")
            e("st1w { z0.s }, p0, [x8]")
        e(f"add x8, x5, #{off0 + 64}")
        e("st1w { z2.s }, p0, [x8]")
    emit_copy_sout_to_out(L, "x5", 4, trunc16=False)
    e("add x5, x5, #640")
    e(f"str x5, [sp, #{F_OUT}]")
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
    e("st1w { z0.s }, p0, [x5]")
    e("add x8, x5, #64")
    e("st1w { z1.s }, p0, [x8]")
    e("add x8, x5, #128")
    e("st1w { z2.s }, p0, [x8]")
    e("add x8, x5, #192")
    e("st1w { z3.s }, p0, [x8]")
    emit_copy_sout_to_out(L, "x5", 4, trunc16=True)
    e("add x5, x5, #320")
    e(f"str x5, [sp, #{F_OUT}]")

    L.append(f"L_{name}_next:")
    e("add z24.s, z24.s, z25.s")
    e("add w27, w27, #20")
    e(f"ldr x8, [sp, #{F_GRPS}]")
    e("subs x8, x8, #1")
    e(f"str x8, [sp, #{F_GRPS}]")
    e(f"b.ne {loop_lbl}")

    e("mov x0, #16")
    e("smstop za")
    e("smstop sm")
    emit_hyb_restore(L)

    L.append(f"L_{name}_early:")
    e("mov x0, x8")
    e("ret")
    L.append(f".globl _{name}_end")
    L.append(f".globl {name}_end")
    L.append(f"_{name}_end:")
    L.append(f"{name}_end:")
    return "\n".join(L)


def emit_sme2_packed_tweak64_hybrid(name):
    """Interleaved 19-lane (16 SME2 + 3 register-resident integer) direct-load 64-byte per-lane
    counter-tweak kernel (WOTS_OTK hot path: 19/16 = +18.75% free throughput on Apple M4/M6!).
    ABI: fn(input: *const u8, key: *const u32, flags: u32, out: *mut u8, groups: u64, counters: *const u64) -> u64"""
    L = [f".globl _{name}", f".globl {name}", ".p2align 4", f"_{name}:", f"{name}:"]
    e = lambda s: L.append(f"    {s}")

    e("rdsvl x8, #1")
    e("lsr x8, x8, #2")
    e("cmp x8, #16")
    e(f"b.ne L_{name}_early")
    e(f"cbz x4, L_{name}_early")

    emit_tpidr2_and_za_save(L, name, f"L_{name}_early", 0, save_x19_off=HYB_F_X19, save_d8_off=HYB_F_D8, frame=HYB_FRAME)

    F_IN = HYB_F_ARGS + 0
    F_FLAGS = HYB_F_ARGS + 8
    F_OUT = HYB_F_ARGS + 16
    F_GRPS = HYB_F_ARGS + 24
    F_CTRS = HYB_F_ARGS + 32
    e(f"str x0, [sp, #{F_IN}]")
    e(f"str w2, [sp, #{F_FLAGS}]")
    e(f"str x3, [sp, #{F_OUT}]")
    e(f"str x4, [sp, #{F_GRPS}]")
    e(f"str x5, [sp, #{F_CTRS}]")

    e("smstart sm")
    e("smstart za")
    e("ptrue p0.s")
    e("mov w12, #0")
    e("mov w13, #4")
    e("mov w14, #8")
    e("mov w15, #12")

    for i in range(8):
        e(f"ldr w8, [x1, #{4 * i}]")
        e(f"str w8, [sp, #{HYB_F_H0 + 4 * i}]")
        e(f"dup z{i}.s, w8")
    for i in range(4):
        e(f"mov w8, #{IV[i] & 0xffff}")
        e(f"movk w8, #{IV[i] >> 16}, lsl #16")
        e(f"str w8, [sp, #{HYB_F_H0 + 4 * (8 + i)}]")
        e(f"dup z{8 + i}.s, w8")
    e(f"str wzr, [sp, #{HYB_F_H0 + 48}]")
    e(f"str wzr, [sp, #{HYB_F_H0 + 52}]")
    e("mov w8, #64")
    e(f"str w8, [sp, #{HYB_F_H0 + 56}]")
    e("and w8, w2, #0xff")
    e(f"str w8, [sp, #{HYB_F_H0 + 60}]")
    e("mov za3h.s[w12, 0:3], { z0.s - z3.s }")
    e("mov za3h.s[w13, 0:3], { z4.s - z7.s }")
    e("mov za2h.s[w12, 0:3], { z8.s - z11.s }")

    loop_lbl = f"L_{name}_loop"
    L.append(f"{loop_lbl}:")
    e(f"ldr x0, [sp, #{F_IN}]")
    for r_idx in range(16):
        sel = ZA_SELS[r_idx // 4]
        sl = r_idx % 4
        off = r_idx * 64
        if off == 0:
            e(f"ld1w {{ za0h.s[{sel}, {sl}] }}, p0/z, [x0]")
        else:
            e(f"add x8, x0, #{off}")
            e(f"ld1w {{ za0h.s[{sel}, {sl}] }}, p0/z, [x8]")
    e("add x24, x0, #1024")     # scalar lane 16 input pointer
    e("add x0, x0, #1216")      # 19 * 64 B
    e(f"str x0, [sp, #{F_IN}]")

    e(f"ldr x5, [sp, #{F_CTRS}]")
    e("ld1w { z14.s }, p0/z, [x5]")
    e("add x8, x5, #64")
    e("ld1w { z15.s }, p0/z, [x8]")
    e("uzp1 z12.s, z14.s, z15.s")
    e("uzp2 z13.s, z14.s, z15.s")
    e("add x26, x5, #128")      # scalar lane 16 counter pointer!
    e("add x5, x5, #152")       # 19 * 8 B
    e(f"str x5, [sp, #{F_CTRS}]")

    e("mov { z0.s - z3.s }, za3h.s[w12, 0:3]")
    e("mov { z4.s - z7.s }, za3h.s[w13, 0:3]")
    e("mov { z8.s - z11.s }, za2h.s[w12, 0:3]")
    e("mov z14.s, #64")
    e(f"ldr w8, [sp, #{HYB_F_H0 + 60}]")
    e("dup z15.s, w8")
    e("mov { z16.s - z19.s }, za0v.s[w12, 0:3]")
    e("mov { z20.s - z23.s }, za0v.s[w13, 0:3]")
    e("mov { z24.s - z27.s }, za0v.s[w14, 0:3]")
    e("mov { z28.s - z31.s }, za0v.s[w15, 0:3]")

    sme_ops = emit_sme2_rounds_list(16, 4)
    sc_ops = []
    for lane in range(3):
        emit_scalar_load_h0(sc_ops)
        sc_ops.append(f"    ldp {INT_S[12]}, {INT_S[13]}, [x26, #{8 * lane}]")
        sc_ops.extend(emit_scalar_rounds_only(16, 4, "mem", ptr_reg="x24", tmp_reg="w23"))
        emit_scalar_store_f32_to_sout(sc_ops, lane)
        if lane + 1 < 3:
            sc_ops.append("    add x24, x24, #64")
    L.extend(interleave(sme_ops, sc_ops))

    for i in range(4):
        e(f"eor z{i}.d, z{i}.d, z{8 + i}.d")
    e(f"ldr x3, [sp, #{F_OUT}]")
    e(f"ldr w2, [sp, #{F_FLAGS}]")
    e(f"tbnz w2, #8, L_{name}_t16")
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
            e("st1w { z0.s }, p0, [x3]")
        else:
            e(f"add x8, x3, #{off0}")
            e("st1w { z0.s }, p0, [x8]")
        e(f"add x8, x3, #{off0 + 64}")
        e("st1w { z2.s }, p0, [x8]")
    emit_copy_sout_to_out(L, "x3", 3, trunc16=False)
    e("add x3, x3, #608")
    e(f"str x3, [sp, #{F_OUT}]")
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
    e("st1w { z0.s }, p0, [x3]")
    e("add x8, x3, #64")
    e("st1w { z1.s }, p0, [x8]")
    e("add x8, x3, #128")
    e("st1w { z2.s }, p0, [x8]")
    e("add x8, x3, #192")
    e("st1w { z3.s }, p0, [x8]")
    emit_copy_sout_to_out(L, "x3", 3, trunc16=True)
    e("add x3, x3, #304")
    e(f"str x3, [sp, #{F_OUT}]")

    L.append(f"L_{name}_next:")
    e(f"ldr x8, [sp, #{F_GRPS}]")
    e("subs x8, x8, #1")
    e(f"str x8, [sp, #{F_GRPS}]")
    e(f"b.ne {loop_lbl}")

    e("mov x0, #16")
    e("smstop za")
    e("smstop sm")
    emit_hyb_restore(L)

    L.append(f"L_{name}_early:")
    e("mov x0, x8")
    e("ret")
    L.append(f".globl _{name}_end")
    L.append(f".globl {name}_end")
    L.append(f"_{name}_end:")
    L.append(f"{name}_end:")
    return "\n".join(L)


def main():
    parts = [
        "// Generated by tools/gen_packed_sme2.py; direct-load SME2 Packed<16/32/48/64>, PackedTweak<0/16/32/64>,",
        "// and interleaved 16+4 SME2+integer hybrid tweak_{chain16_strided,range0,range16,seq32,find32} contracts in its header.",
        ".arch armv9-a+sme2\n.text",
    ]
    for n in (16, 32, 48, 64):
        parts.append(emit_kernel(f"blake3_servil_sme2_packed{n}", n))
    for n in (0, 16, 32):
        parts.append(emit_kernel(f"blake3_servil_sme2_packed_tweak{n}", n, tweak=True))
    parts.append(emit_sme2_packed_tweak64_hybrid("blake3_servil_sme2_packed_tweak64"))
    parts.append(emit_sme2_tweak_chain16("blake3_servil_sme2_tweak_chain16"))
    parts.append(emit_sme2_tweak_chain16_strided("blake3_servil_sme2_tweak_chain16_strided"))
    parts.append(emit_sme2_tweak_range0("blake3_servil_sme2_tweak_range0"))
    parts.append(emit_sme2_tweak_range16("blake3_servil_sme2_tweak_range16"))
    parts.append(emit_sme2_tweak_seq32("blake3_servil_sme2_tweak_seq32"))
    parts.append(emit_sme2_tweak_find32("blake3_servil_sme2_tweak_find32"))
    parts.append('#if defined(__ELF__) && defined(__linux__)\n.section .note.GNU-stack,"",@progbits\n#endif')
    print("\n\n".join(parts))


if __name__ == "__main__":
    main()
