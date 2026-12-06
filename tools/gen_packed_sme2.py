#!/usr/bin/env python3
"""Generate direct-load AArch64 SME2 (SVL=512-bit, 16 lanes/group) kernels for
Packed<16>, Packed<32>, Packed<48>, Packed<56>, and Packed<64> (#501, N=20/24).

AArch64 ABI:
  fn(input: *const u8, key: *const u32, flags: u32, out: *mut u8, groups: u64) -> u64
     x0                x1               w2          x3            x4
Returns SVL in 32-bit lanes (16 on Apple M4/M6; does work only when == 16 and groups > 0).
`flags` bits `0..7` carry BLAKE3 root flags; mutually exclusive output mode bits:
  - `0`     : 32-byte digests
  - `0x100` : 16-byte truncated digests (`trunc16`)
  - `0x200` : 20-byte truncated digests (`trunc20`)
  - `0x400` : 40-byte single-block XOF digests (`xof40`)
  - `0x800` : 24-byte truncated digests (`trunc24`)
  - `0x1000`: 48-byte single-block XOF digests (`xof48`)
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

# 19-lane (16 SME2 + 3 scalar) hybrid register map for packed{16,32,48}:
INT_STATE = ["w0", "w1", "w2", "w3", "w4", "w5", "w6", "w7", "w8", "w9", "w10", "w11", "w16", "w17", "w19", "w20"]
INT_M = "w21"
IN_SME = "x22"
IN_SC = "x23"
KEY_REG = "x24"
FL_REG = "w25"
OUT_REG = "x26"
GRP_REG = "x27"
ADDR_TMP = "x28"

F_SC = 0     # 144 B: 3 x 48 B scalar lane digests (max stp w offset 136 <= 252)
F_D8 = 144   #  64 B: saved d8..d15
F_X19 = 208  #  96 B: saved x19..x30 (x29 at 288 <= 504)
FRAME_19 = 304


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


def emit_load_row(row_idx, nbytes, base_reg="x0", tmp_reg="x8"):
    sel = ZA_SELS[row_idx // 4]
    sl = row_idx % 4
    off = row_idx * nbytes
    if off == 0:
        return [f"    ld1w {{ za0h.s[{sel}, {sl}] }}, p1/z, [{base_reg}]"]
    return [
        f"    add {tmp_reg}, {base_reg}, #{off}",
        f"    ld1w {{ za0h.s[{sel}, {sl}] }}, p1/z, [{tmp_reg}]",
    ]


def emit_store_za1_rows(out_stride, pred="p2", out_reg="x3", tmp_reg="x8"):
    L = []
    for row_idx in range(16):
        sel = ZA_SELS[row_idx // 4]
        sl = row_idx % 4
        off = row_idx * out_stride
        if off == 0:
            L.append(f"    st1w {{ za1h.s[{sel}, {sl}] }}, {pred}, [{out_reg}]")
        else:
            L.append(f"    add {tmp_reg}, {out_reg}, #{off}")
            L.append(f"    st1w {{ za1h.s[{sel}, {sl}] }}, {pred}, [{tmp_reg}]")
    return L


def emit_half_round(quads, sched, base, nwords, prefetch_rows=(), base_reg="x0", tmp_reg="x8"):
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
            L.extend(emit_load_row(r_idx, nb, base_reg, tmp_reg))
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
            L.extend(emit_load_row(r_idx, nb, base_reg, tmp_reg))
    return L


def scalar_packed_lane_insns(nbytes, lane_idx):
    """One zero-word-pruned scalar compression for packed lane 16 + lane_idx (0..2).
    Reads message from `[IN_SC, #lane_idx * nbytes]` and writes 48 B XOF digest to
    `[sp, #F_SC + 48 * lane_idx]`."""
    nwords = nbytes // 4
    in_off = lane_idx * nbytes
    out_off = F_SC + 48 * lane_idx
    s = INT_STATE
    L = []
    for i in range(0, 8, 2):
        L.append(f"    ldp {s[i]}, {s[i + 1]}, [{KEY_REG}, #{4 * i}]")
    for i in range(4):
        L.append(f"    mov {s[8 + i]}, #{IV[i] & 0xffff}")
        L.append(f"    movk {s[8 + i]}, #{IV[i] >> 16}, lsl #16")
    L.append(f"    mov {s[12]}, #0")
    L.append(f"    mov {s[13]}, #0")
    L.append(f"    mov {s[14]}, #{nbytes}")
    L.append(f"    and {s[15]}, {FL_REG}, #0xff")
    for r in range(7):
        for quads, base in ((COLS, 0), (DIAGS, 8)):
            for half in (0, 1):
                rot1, rot2 = (16, 12) if half == 0 else (8, 7)
                for (ai, bi, ci, di), q in zip(quads, range(4)):
                    a, b, c, d = s[ai], s[bi], s[ci], s[di]
                    word = SCHEDULE[r][base + 2 * q + half]
                    if word < nwords:
                        L.append(f"    ldr {INT_M}, [{IN_SC}, #{in_off + 4 * word}]")
                        L.append(f"    add {a}, {a}, {INT_M}")
                    L.append(f"    add {a}, {a}, {b}")
                    L.append(f"    eor {d}, {d}, {a}")
                    L.append(f"    ror {d}, {d}, #{rot1}")
                    L.append(f"    add {c}, {c}, {d}")
                    L.append(f"    eor {b}, {b}, {c}")
                    L.append(f"    ror {b}, {b}, #{rot2}")
    for i in range(8):
        L.append(f"    eor {s[i]}, {s[i]}, {s[8 + i]}")
    for i in range(4):
        L.append(f"    ldr {INT_M}, [{KEY_REG}, #{4 * i}]")
        L.append(f"    eor {s[8 + i]}, {s[8 + i]}, {INT_M}")
    for i in range(0, 12, 2):
        L.append(f"    stp {s[i]}, {s[i + 1]}, [sp, #{out_off + 4 * i}]")
    return L


def emit_kernel_19(name, nbytes):
    """19-lane (16 SME2 + 3 P-core scalar) hybrid kernel for Packed<16/32/48>."""
    nwords = nbytes // 4
    L = [
        f".globl _{name}",
        f".globl {name}",
        ".p2align 4",
        f"_{name}:",
        f"{name}:",
    ]
    e = lambda s: L.append(f"    {s}")

    e("rdsvl x8, #1")
    e("lsr x8, x8, #2")
    e("cmp x8, #16")
    e(f"b.ne L_{name}_early")
    e(f"cbz x4, L_{name}_early")

    # Respect AAPCS64 TPIDR2_EL0 reserved bytes [10..15]: decline cleanly if nonzero.
    e("mrs x16, tpidr2_el0")
    e(f"cbz x16, L_{name}_tpidr2_ok")
    e("ldrh w15, [x16, #10]")
    e("ldr w14, [x16, #12]")
    e("orr w15, w15, w14")
    e(f"cbz w15, L_{name}_tpidr2_ok")
    e("mov x8, #0")
    e(f"b L_{name}_early")
    L.append(f"L_{name}_tpidr2_ok:")

    e(f"sub sp, sp, #{FRAME_19}")
    for n in range(8, 16, 2):
        e(f"stp d{n}, d{n + 1}, [sp, #{F_D8 + 8 * (n - 8)}]")
    for n in range(19, 31, 2):
        e(f"stp x{n}, x{n + 1}, [sp, #{F_X19 + 8 * (n - 19)}]")
    e(f"add x29, sp, #{F_X19 + 80}")

    e(f"mov {IN_SME}, x0")
    e(f"mov {KEY_REG}, x1")
    e(f"mov {FL_REG}, w2")
    e(f"mov {OUT_REG}, x3")
    e(f"mov {GRP_REG}, x4")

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
    e(f"mov x8, #{nwords}")
    e("whilelo p1.s, xzr, x8")
    e("mov x8, #5")
    e("whilelo p2.s, xzr, x8")
    e("mov x8, #10")
    e("whilelo p3.s, xzr, x8")
    e("mov x8, #6")
    e("whilelo p4.s, xzr, x8")
    e("mov x8, #12")
    e("whilelo p5.s, xzr, x8")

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
        e(f"ldr w8, [{KEY_REG}, #{4 * i}]")
        e(f"dup z{16 + i}.s, w8")
    e("mov za3h.s[w12, 0:3], { z16.s - z19.s }")
    e("mov za3h.s[w13, 0:3], { z20.s - z23.s }")

    for r_idx in range(16):
        L.extend(emit_load_row(r_idx, nbytes, IN_SME, ADDR_TMP))

    loop_lbl = f"L_{name}_loop"
    last_lbl = f"L_{name}_last"
    ff_lbl = f"L_{name}_ff"
    L.append(f"{loop_lbl}:")

    e("mov { z0.s - z3.s }, za3h.s[w12, 0:3]")
    e("mov { z4.s - z7.s }, za3h.s[w13, 0:3]")
    e("mov { z8.s - z11.s }, za2h.s[w12, 0:3]")
    e("mov z12.s, #0")
    e("mov z13.s, #0")
    e(f"mov z14.s, #{nbytes}")
    e(f"and w8, {FL_REG}, #0xff")
    e("dup z15.s, w8")

    e("mov { z16.s - z19.s }, za0v.s[w12, 0:3]")
    if nwords >= 8:
        e("mov { z20.s - z23.s }, za0v.s[w13, 0:3]")
    if nwords >= 12:
        e("mov { z24.s - z27.s }, za0v.s[w14, 0:3]")

    # Current group's 3 scalar messages start at IN_SME + 16*nbytes; next group starts at +19*nbytes.
    e(f"add {IN_SC}, {IN_SME}, #{16 * nbytes}")
    e(f"add {IN_SME}, {IN_SME}, #{19 * nbytes}")
    e(f"cmp {GRP_REG}, #1")
    e(f"b.eq {last_lbl}")

    int_insns = (
        scalar_packed_lane_insns(nbytes, 0)
        + scalar_packed_lane_insns(nbytes, 1)
        + scalar_packed_lane_insns(nbytes, 2)
    )

    sme_pipe = []
    row_cursor = 0
    for r in range(7):
        sched = SCHEDULE[r]
        for quads, base in ((COLS, 0), (DIAGS, 8)):
            pf = []
            if row_cursor < 16:
                pf = [(row_cursor, nbytes), (row_cursor + 1, nbytes)]
                row_cursor += 2
            sme_pipe.extend(emit_half_round(quads, sched, base, nwords, pf, IN_SME, ADDR_TMP))
    L.extend(interleave(sme_pipe, int_insns))
    e(f"b {ff_lbl}")

    L.append(f"{last_lbl}:")
    sme_last = []
    for r in range(7):
        sched = SCHEDULE[r]
        for quads, base in ((COLS, 0), (DIAGS, 8)):
            sme_last.extend(emit_half_round(quads, sched, base, nwords))
    L.extend(interleave(sme_last, int_insns))

    L.append(f"{ff_lbl}:")
    for i in range(4):
        e(f"eor z{i}.d, z{i}.d, z{8 + i}.d")
    e(f"tbnz {FL_REG}, #8, L_{name}_t16")
    e(f"tbnz {FL_REG}, #9, L_{name}_t20")
    e(f"tbnz {FL_REG}, #10, L_{name}_x40")
    e(f"tbnz {FL_REG}, #11, L_{name}_t24")
    e(f"tbnz {FL_REG}, #12, L_{name}_x48")

    # 32-byte output (19 * 32 = 608 B/group):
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
            e(f"st1w {{ z0.s }}, p0, [{OUT_REG}]")
        else:
            e(f"add {ADDR_TMP}, {OUT_REG}, #{off0}")
            e(f"st1w {{ z0.s }}, p0, [{ADDR_TMP}]")
        e(f"add {ADDR_TMP}, {OUT_REG}, #{off0 + 64}")
        e(f"st1w {{ z2.s }}, p0, [{ADDR_TMP}]")
    e(f"add {ADDR_TMP}, {OUT_REG}, #512")
    for s_lane in range(3):
        for off in (0, 16):
            e(f"ldp x0, x1, [sp, #{F_SC + 48 * s_lane + off}]")
            e(f"stp x0, x1, [{ADDR_TMP}, #{32 * s_lane + off}]")
    e(f"add {OUT_REG}, {OUT_REG}, #608")
    e(f"b L_{name}_next")

    # 16-byte truncated output (19 * 16 = 304 B/group):
    L.append(f"L_{name}_t16:")
    e("zip1 z4.s, z0.s, z1.s")
    e("zip2 z5.s, z0.s, z1.s")
    e("zip1 z6.s, z2.s, z3.s")
    e("zip2 z7.s, z2.s, z3.s")
    e("zip1 z0.d, z4.d, z6.d")
    e("zip2 z1.d, z4.d, z6.d")
    e("zip1 z2.d, z5.d, z7.d")
    e("zip2 z3.d, z5.d, z7.d")
    e(f"st1w {{ z0.s }}, p0, [{OUT_REG}]")
    e(f"add {ADDR_TMP}, {OUT_REG}, #64")
    e(f"st1w {{ z1.s }}, p0, [{ADDR_TMP}]")
    e(f"add {ADDR_TMP}, {OUT_REG}, #128")
    e(f"st1w {{ z2.s }}, p0, [{ADDR_TMP}]")
    e(f"add {ADDR_TMP}, {OUT_REG}, #192")
    e(f"st1w {{ z3.s }}, p0, [{ADDR_TMP}]")
    e(f"add {ADDR_TMP}, {OUT_REG}, #256")
    for s_lane in range(3):
        e(f"ldp x0, x1, [sp, #{F_SC + 48 * s_lane}]")
        e(f"stp x0, x1, [{ADDR_TMP}, #{16 * s_lane}]")
    e(f"add {OUT_REG}, {OUT_REG}, #304")
    e(f"b L_{name}_next")

    # 20-byte truncated output (19 * 20 = 380 B/group):
    L.append(f"L_{name}_t20:")
    e("eor z4.d, z4.d, z12.d")
    e("mov za1v.s[w12, 0:3], { z0.s - z3.s }")
    e("mov za1v.s[w13, 0:3], { z4.s - z7.s }")
    L.extend(emit_store_za1_rows(20, "p2", OUT_REG, ADDR_TMP))
    e(f"add {ADDR_TMP}, {OUT_REG}, #320")
    for s_lane in range(3):
        dst_b = 20 * s_lane
        src_b = F_SC + 48 * s_lane
        e(f"ldp w0, w1, [sp, #{src_b}]")
        e(f"stp w0, w1, [{ADDR_TMP}, #{dst_b}]")
        e(f"ldp w0, w1, [sp, #{src_b + 8}]")
        e(f"stp w0, w1, [{ADDR_TMP}, #{dst_b + 8}]")
        e(f"ldr w0, [sp, #{src_b + 16}]")
        e(f"str w0, [{ADDR_TMP}, #{dst_b + 16}]")
    e(f"add {OUT_REG}, {OUT_REG}, #380")
    e(f"b L_{name}_next")

    # 40-byte single-block XOF output (19 * 40 = 760 B/group):
    L.append(f"L_{name}_x40:")
    for i in range(4, 8):
        e(f"eor z{i}.d, z{i}.d, z{8 + i}.d")
    e("mov { z16.s - z19.s }, za3h.s[w12, 0:3]")
    e("eor z8.d, z8.d, z16.d")
    e("eor z9.d, z9.d, z17.d")
    e("mov za1v.s[w12, 0:3], { z0.s - z3.s }")
    e("mov za1v.s[w13, 0:3], { z4.s - z7.s }")
    e("mov za1v.s[w14, 0:3], { z8.s - z11.s }")
    L.extend(emit_store_za1_rows(40, "p3", OUT_REG, ADDR_TMP))
    e(f"add {ADDR_TMP}, {OUT_REG}, #640")
    for s_lane in range(3):
        e(f"ldp x0, x1, [sp, #{F_SC + 48 * s_lane}]")
        e(f"stp x0, x1, [{ADDR_TMP}, #{40 * s_lane}]")
        e(f"ldp x0, x1, [sp, #{F_SC + 48 * s_lane + 16}]")
        e(f"stp x0, x1, [{ADDR_TMP}, #{40 * s_lane + 16}]")
        e(f"ldr x0, [sp, #{F_SC + 48 * s_lane + 32}]")
        e(f"str x0, [{ADDR_TMP}, #{40 * s_lane + 32}]")
    e(f"add {OUT_REG}, {OUT_REG}, #760")
    e(f"b L_{name}_next")

    # 24-byte truncated output (19 * 24 = 456 B/group):
    L.append(f"L_{name}_t24:")
    e("eor z4.d, z4.d, z12.d")
    e("eor z5.d, z5.d, z13.d")
    e("mov za1v.s[w12, 0:3], { z0.s - z3.s }")
    e("mov za1v.s[w13, 0:3], { z4.s - z7.s }")
    L.extend(emit_store_za1_rows(24, "p4", OUT_REG, ADDR_TMP))
    e(f"add {ADDR_TMP}, {OUT_REG}, #384")
    for s_lane in range(3):
        e(f"ldp x0, x1, [sp, #{F_SC + 48 * s_lane}]")
        e(f"stp x0, x1, [{ADDR_TMP}, #{24 * s_lane}]")
        e(f"ldr x0, [sp, #{F_SC + 48 * s_lane + 16}]")
        e(f"str x0, [{ADDR_TMP}, #{24 * s_lane + 16}]")
    e(f"add {OUT_REG}, {OUT_REG}, #456")
    e(f"b L_{name}_next")

    # 48-byte single-block XOF output (19 * 48 = 912 B/group):
    L.append(f"L_{name}_x48:")
    for i in range(4, 8):
        e(f"eor z{i}.d, z{i}.d, z{8 + i}.d")
    e("mov { z16.s - z19.s }, za3h.s[w12, 0:3]")
    for i in range(4):
        e(f"eor z{8 + i}.d, z{8 + i}.d, z{16 + i}.d")
    e("mov za1v.s[w12, 0:3], { z0.s - z3.s }")
    e("mov za1v.s[w13, 0:3], { z4.s - z7.s }")
    e("mov za1v.s[w14, 0:3], { z8.s - z11.s }")
    L.extend(emit_store_za1_rows(48, "p5", OUT_REG, ADDR_TMP))
    e(f"add {ADDR_TMP}, {OUT_REG}, #768")
    for s_lane in range(3):
        for off in (0, 16, 32):
            e(f"ldp x0, x1, [sp, #{F_SC + 48 * s_lane + off}]")
            e(f"stp x0, x1, [{ADDR_TMP}, #{48 * s_lane + off}]")
    e(f"add {OUT_REG}, {OUT_REG}, #912")

    L.append(f"L_{name}_next:")
    e(f"subs {GRP_REG}, {GRP_REG}, #1")
    e(f"b.ne {loop_lbl}")

    e("mov x0, #16")
    e("smstop za")
    e("smstop sm")
    for n in range(19, 31, 2):
        e(f"ldp x{n}, x{n + 1}, [sp, #{F_X19 + 8 * (n - 19)}]")
    for n in range(8, 16, 2):
        e(f"ldp d{n}, d{n + 1}, [sp, #{F_D8 + 8 * (n - 8)}]")
    e(f"add sp, sp, #{FRAME_19}")
    e("ret")

    L.append(f"L_{name}_early:")
    e("mov x0, x8")
    e("ret")
    L.append(f".globl _{name}_end")
    L.append(f".globl {name}_end")
    L.append(f"_{name}_end:")
    L.append(f"{name}_end:")
    return "\n".join(L)


def emit_kernel(name, nbytes):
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

    # Respect AAPCS64 TPIDR2_EL0 reserved bytes [10..15]: decline cleanly if nonzero.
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
    e(f"mov x8, #{nwords}")
    e("whilelo p1.s, xzr, x8")
    e("mov x8, #5")
    e("whilelo p2.s, xzr, x8")
    e("mov x8, #10")
    e("whilelo p3.s, xzr, x8")
    e("mov x8, #6")
    e("whilelo p4.s, xzr, x8")
    e("mov x8, #12")
    e("whilelo p5.s, xzr, x8")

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

    for r_idx in range(16):
        L.extend(emit_load_row(r_idx, nbytes))

    loop_lbl = f"L_{name}_loop"
    last_lbl = f"L_{name}_last"
    ff_lbl = f"L_{name}_ff"
    L.append(f"{loop_lbl}:")

    e("mov { z0.s - z3.s }, za3h.s[w12, 0:3]")
    e("mov { z4.s - z7.s }, za3h.s[w13, 0:3]")
    e("mov { z8.s - z11.s }, za2h.s[w12, 0:3]")
    e("mov z12.s, #0")
    e("mov z13.s, #0")
    e(f"mov z14.s, #{nbytes}")
    e("and w8, w2, #0xff")
    e("dup z15.s, w8")

    e("mov { z16.s - z19.s }, za0v.s[w12, 0:3]")
    if nwords >= 8:
        e("mov { z20.s - z23.s }, za0v.s[w13, 0:3]")
    if nwords >= 12:
        e("mov { z24.s - z27.s }, za0v.s[w14, 0:3]")
    if nwords >= 14:
        e("mov { z28.s - z31.s }, za0v.s[w15, 0:3]")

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
    e(f"tbnz w2, #9, L_{name}_t20")
    e(f"tbnz w2, #10, L_{name}_x40")
    e(f"tbnz w2, #11, L_{name}_t24")
    e(f"tbnz w2, #12, L_{name}_x48")

    for i in range(4, 8):
        e(f"eor z{i}.d, z{i}.d, z{8 + i}.d")

    # Mirror z0..z7 into both halves of ZA1 (cols 0..7 and 8..15), pack
    # adjacent 32-byte lanes with `ext #32`, and emit 8 full-line 64-byte
    # unmasked `st1w p0` stores.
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

    # 16-byte truncated output (256 B/group): in-register transpose into 4 `st1w p0`.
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
    e(f"b L_{name}_next")

    # 20-byte truncated output (320 B/group): ZA1 transpose + predicated 5-word stores (p2).
    L.append(f"L_{name}_t20:")
    e("eor z4.d, z4.d, z12.d")
    e("mov za1v.s[w12, 0:3], { z0.s - z3.s }")
    e("mov za1v.s[w13, 0:3], { z4.s - z7.s }")
    L.extend(emit_store_za1_rows(20, "p2"))
    e("add x3, x3, #320")
    e(f"b L_{name}_next")

    # 40-byte single-block XOF output (640 B/group): ZA1 transpose + predicated 10-word stores (p3).
    L.append(f"L_{name}_x40:")
    for i in range(4, 8):
        e(f"eor z{i}.d, z{i}.d, z{8 + i}.d")
    e("mov { z16.s - z19.s }, za3h.s[w12, 0:3]")
    e("eor z8.d, z8.d, z16.d")
    e("eor z9.d, z9.d, z17.d")
    e("mov za1v.s[w12, 0:3], { z0.s - z3.s }")
    e("mov za1v.s[w13, 0:3], { z4.s - z7.s }")
    e("mov za1v.s[w14, 0:3], { z8.s - z11.s }")
    L.extend(emit_store_za1_rows(40, "p3"))
    e("add x3, x3, #640")
    e(f"b L_{name}_next")

    # 24-byte truncated output (384 B/group): ZA1 transpose + predicated 6-word stores (p4).
    L.append(f"L_{name}_t24:")
    e("eor z4.d, z4.d, z12.d")
    e("eor z5.d, z5.d, z13.d")
    e("mov za1v.s[w12, 0:3], { z0.s - z3.s }")
    e("mov za1v.s[w13, 0:3], { z4.s - z7.s }")
    L.extend(emit_store_za1_rows(24, "p4"))
    e("add x3, x3, #384")
    e(f"b L_{name}_next")

    # 48-byte single-block XOF output (768 B/group): ZA1 transpose + predicated 12-word stores (p5).
    L.append(f"L_{name}_x48:")
    for i in range(4, 8):
        e(f"eor z{i}.d, z{i}.d, z{8 + i}.d")
    e("mov { z16.s - z19.s }, za3h.s[w12, 0:3]")
    for i in range(4):
        e(f"eor z{8 + i}.d, z{8 + i}.d, z{16 + i}.d")
    e("mov za1v.s[w12, 0:3], { z0.s - z3.s }")
    e("mov za1v.s[w13, 0:3], { z4.s - z7.s }")
    e("mov za1v.s[w14, 0:3], { z8.s - z11.s }")
    L.extend(emit_store_za1_rows(48, "p5"))
    e("add x3, x3, #768")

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


def main():
    parts = [
        "// Generated by tools/gen_packed_sme2.py; direct-load SME2 Packed<16/32/48/56/64> contract in its header.",
        ".arch armv9-a+sme2\n.text",
    ]
    for n in (16, 32, 48):
        parts.append(emit_kernel_19(f"blake3_servil_sme2_packed{n}", n))
    for n in (56, 64):
        parts.append(emit_kernel(f"blake3_servil_sme2_packed{n}", n))
    parts.append('#if defined(__ELF__) && defined(__linux__)\n.section .note.GNU-stack,"",@progbits\n#endif')
    print("\n\n".join(parts))


if __name__ == "__main__":
    main()
