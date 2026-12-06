#!/usr/bin/env python3
"""Generate direct-load 16-lane AArch64 Apple/ARMv9 SME2 in-place Merkle
pair-folding kernels:
  - `blake3_servil_sme2_pairs16_trunc16` (16 B children -> 48 B input -> 16 B output)
  - `blake3_servil_sme2_pairs20_trunc20` (20 B children -> 56 B input -> 20 B output)
  - `blake3_servil_sme2_pairs24_trunc24` (24 B children -> 64 B input -> 24 B output)

AArch64 ABI:
  fn(
      children: *const u8,  // x0: 16 * (2 * N) * groups bytes
      prefix: *const u32,   // x1: 3 x u32 (12-byte domain prefix)
      key: *const u32,      // x2: 8 x u32 key words
      start_and_flags: u64, // x3: (start_u as u32) | ((root_flags as u64) << 32)
      out: *mut u8,         // x4: 16 * N * groups bytes
      groups: u64,          // x5: number of 16-pair groups
  ) -> u64                  // 16 when work ran; != 16 if declined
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

# 19-pair (16 SME2 + 3 P-core scalar) hybrid register map for pairs16_trunc16:
INT_STATE = ["w0", "w1", "w2", "w3", "w4", "w5", "w6", "w7", "w8", "w9", "w10", "w11", "w16", "w17", "w19", "w20"]
INT_M = "w21"
INT_MX = "x21"
IN_SME = "x22"
IN_SC = "x23"
U_REG = "w24"
OUT_REG = "x25"
GRP_REG = "x26"
ADDR_TMP = "x27"
SC_U = "w28"

F_S0 = 0      # 64 B: hoisted S0[0..15] (max ldp w offset 56 <= 252)
F_PFX = 64    # 16 B: prefix[0..2]
F_D8 = 80     # 64 B: saved d8..d15
F_X19 = 144   # 96 B: saved x19..x30 (x29 at 224 <= 504)
FRAME_19 = 240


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


def emit_load_row(row_idx, pair_bytes, base_reg="x0", tmp_reg="x8"):
    sel = ZA_SELS[row_idx // 4]
    sl = row_idx % 4
    off = pair_bytes * row_idx
    if off == 0:
        return [f"    ld1w {{ za0h.s[{sel}, {sl}] }}, p1/z, [{base_reg}]"]
    return [
        f"    add {tmp_reg}, {base_reg}, #{off}",
        f"    ld1w {{ za0h.s[{sel}, {sl}] }}, p1/z, [{tmp_reg}]",
    ]


def emit_half_round(quads, sched, base, msg_words, pair_bytes, prefetch_rows=(), base_reg="x0", tmp_reg="x8"):
    L = []
    e = lambda s: L.append(f"    {s}")
    cols = [(f"z{ai}", f"z{bi}", f"z{ci}", f"z{di}", sched[base + k], sched[base + k + 1])
            for (ai, bi, ci, di), k in zip(quads, range(0, 8, 2))]

    for a, b, _, _, _, _ in cols:
        e(f"add {a}.s, {a}.s, {b}.s")
    for a, _, _, _, mx, _ in cols:
        if mx < msg_words:
            e(f"add {a}.s, {a}.s, z{16 + mx}.s")
    for a, _, _, d, _, _ in cols:
        e(f"xar {d}.s, {d}.s, {a}.s, #16")
    for _, _, c, d, _, _ in cols:
        e(f"add {c}.s, {c}.s, {d}.s")
    for _, b, c, _, _, _ in cols:
        e(f"xar {b}.s, {b}.s, {c}.s, #12")

    if prefetch_rows:
        L.extend(emit_load_row(prefetch_rows[0], pair_bytes, base_reg, tmp_reg))

    for a, b, _, _, _, _ in cols:
        e(f"add {a}.s, {a}.s, {b}.s")
    for a, _, _, _, _, my in cols:
        if my < msg_words:
            e(f"add {a}.s, {a}.s, z{16 + my}.s")
    for a, _, _, d, _, _ in cols:
        e(f"xar {d}.s, {d}.s, {a}.s, #8")
    for _, _, c, d, _, _ in cols:
        e(f"add {c}.s, {c}.s, {d}.s")
    for _, b, c, _, _, _ in cols:
        e(f"xar {b}.s, {b}.s, {c}.s, #7")

    if len(prefetch_rows) > 1:
        L.extend(emit_load_row(prefetch_rows[1], pair_bytes, base_reg, tmp_reg))

    return L


def emit_r0_cols(pair_bytes, prefetch_rows=(), base_reg="x0", tmp_reg="x8"):
    """Round-0 Column step starting from hoisted S0[0..15] (Col 0, Col 1 half-1,
    and k2+k6 / k3+k7 already precomputed in ZA2/ZA3)."""
    L = []
    e = lambda s: L.append(f"    {s}")
    h1 = [("z2", "z6", "z10", "z14", 4), ("z3", "z7", "z11", "z15", 6)]
    for a, _, _, _, mx in h1:
        e(f"add {a}.s, {a}.s, z{16 + mx}.s")
    for a, _, _, d, _ in h1:
        e(f"xar {d}.s, {d}.s, {a}.s, #16")
    for _, _, c, d, _ in h1:
        e(f"add {c}.s, {c}.s, {d}.s")
    for _, b, c, _, _ in h1:
        e(f"xar {b}.s, {b}.s, {c}.s, #12")
    if prefetch_rows:
        L.extend(emit_load_row(prefetch_rows[0], pair_bytes, base_reg, tmp_reg))
    h2 = [("z1", "z5", "z9", "z13", 3), ("z2", "z6", "z10", "z14", 5), ("z3", "z7", "z11", "z15", 7)]
    for a, b, _, _, _ in h2:
        e(f"add {a}.s, {a}.s, {b}.s")
    for a, _, _, _, my in h2:
        e(f"add {a}.s, {a}.s, z{16 + my}.s")
    for a, _, _, d, _ in h2:
        e(f"xar {d}.s, {d}.s, {a}.s, #8")
    for _, _, c, d, _ in h2:
        e(f"add {c}.s, {c}.s, {d}.s")
    for _, b, c, _, _ in h2:
        e(f"xar {b}.s, {b}.s, {c}.s, #7")
    if len(prefetch_rows) > 1:
        L.extend(emit_load_row(prefetch_rows[1], pair_bytes, base_reg, tmp_reg))
    return L


def scalar_pairs16_lane_insns(lane_idx):
    """One zero-word-pruned, S0-hoisted scalar pair compression for lane 16 + lane_idx (0..2).
    Reads 32 B pair from `[IN_SC, #32 * lane_idx]`, uses `SC_U = U_REG + 16 + lane_idx`,
    and stores 16 B digest directly to `[OUT_REG + 256 + 16 * lane_idx]`."""
    s = INT_STATE
    in_off = 32 * lane_idx
    L = [f"    add {SC_U}, {U_REG}, #{16 + lane_idx}"]
    for i in range(0, 16, 2):
        L.append(f"    ldp {s[i]}, {s[i + 1]}, [sp, #{F_S0 + 4 * i}]")

    def add_msg(a, word):
        if word < 3:
            L.append(f"    ldr {INT_M}, [sp, #{F_PFX + 4 * word}]")
            L.append(f"    add {a}, {a}, {INT_M}")
        elif word == 3:
            L.append(f"    add {a}, {a}, {SC_U}")
        elif word < 12:
            L.append(f"    ldr {INT_M}, [{IN_SC}, #{in_off + 4 * (word - 4)}]")
            L.append(f"    add {a}, {a}, {INT_M}")

    # Round 0 Cols from hoisted S0:
    # Half-1 of Cols 2 & 3 (k2+k6 and k3+k7 already added in S0[2], S0[3]):
    for ai, bi, ci, di, mx in ((2, 6, 10, 14, 4), (3, 7, 11, 15, 6)):
        a, b, c, d = s[ai], s[bi], s[ci], s[di]
        add_msg(a, mx)
        L.extend([f"    eor {d}, {d}, {a}", f"    ror {d}, {d}, #16", f"    add {c}, {c}, {d}", f"    eor {b}, {b}, {c}", f"    ror {b}, {b}, #12"])
    # Half-2 of Cols 1, 2, 3:
    for ai, bi, ci, di, my in ((1, 5, 9, 13, 3), (2, 6, 10, 14, 5), (3, 7, 11, 15, 7)):
        a, b, c, d = s[ai], s[bi], s[ci], s[di]
        L.append(f"    add {a}, {a}, {b}")
        add_msg(a, my)
        L.extend([f"    eor {d}, {d}, {a}", f"    ror {d}, {d}, #8", f"    add {c}, {c}, {d}", f"    eor {b}, {b}, {c}", f"    ror {b}, {b}, #7"])

    # Remaining 6.5 rounds (r=0 DIAGS, r=1..6 COLS+DIAGS):
    for r in range(7):
        steps = ((DIAGS, 8),) if r == 0 else ((COLS, 0), (DIAGS, 8))
        for quads, base in steps:
            for half in (0, 1):
                rot1, rot2 = (16, 12) if half == 0 else (8, 7)
                for (ai, bi, ci, di), q in zip(quads, range(4)):
                    a, b, c, d = s[ai], s[bi], s[ci], s[di]
                    word = SCHEDULE[r][base + 2 * q + half]
                    add_msg(a, word)
                    L.extend([
                        f"    add {a}, {a}, {b}",
                        f"    eor {d}, {d}, {a}",
                        f"    ror {d}, {d}, #{rot1}",
                        f"    add {c}, {c}, {d}",
                        f"    eor {b}, {b}, {c}",
                        f"    ror {b}, {b}, #{rot2}",
                    ])

    for i in range(4):
        L.append(f"    eor {s[i]}, {s[i]}, {s[8 + i]}")
    # Store 16 B directly to [OUT_REG + 256 + 16 * lane_idx] via scalar-owned INT_MX (x21)!
    L.append(f"    add {INT_MX}, {OUT_REG}, #256")
    L.append(f"    stp {s[0]}, {s[1]}, [{INT_MX}, #{16 * lane_idx}]")
    L.append(f"    stp {s[2]}, {s[3]}, [{INT_MX}, #{16 * lane_idx + 8}]")
    return L


def emit_kernel_pairs16_19(name):
    """19-pair (16 SME2 + 3 P-core scalar) hybrid kernel for pairs16_trunc16."""
    pair_bytes = 32
    pair_words = 8
    msg_bytes = 48
    msg_words = 12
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
    e(f"cbz x5, L_{name}_early")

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
    e(f"mov {U_REG}, w3")
    e(f"mov {OUT_REG}, x4")
    e(f"mov {GRP_REG}, x5")

    # Save prefix[0..2] on stack for scalar lanes.
    e("ldp w8, w9, [x1, #0]")
    e("ldr w10, [x1, #8]")
    e(f"stp w8, w9, [sp, #{F_PFX}]")
    e(f"str w10, [sp, #{F_PFX + 8}]")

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
    e(f"mov x8, #{pair_words}")
    e("whilelo p1.s, xzr, x8")

    e("mov w12, #0")
    e("mov w13, #4")
    e("mov w14, #8")
    e("mov w15, #12")

    # Hoist S0[0..15] ONCE in scalar GPRs into BOTH ZA2/ZA3 AND [sp, #F_S0]:
    e("lsr x9, x3, #32")
    # Col 0 (0, 4, 8, 12) with prefix[0..1]:
    e("ldr w8, [x2, #0]")
    e("ldr w10, [x2, #16]")
    e("ldr w11, [x1, #0]")
    e("add w8, w8, w10")
    e("add w8, w8, w11")
    e("ror w16, w8, #16")
    e(f"mov w17, #{IV[0] & 0xffff}")
    e(f"movk w17, #{IV[0] >> 16}, lsl #16")
    e("add w17, w17, w16")
    e("eor w10, w10, w17")
    e("ror w10, w10, #12")
    e("ldr w11, [x1, #4]")
    e("add w8, w8, w10")
    e("add w8, w8, w11")
    e("eor w16, w16, w8")
    e("ror w16, w16, #8")
    e("add w17, w17, w16")
    e("eor w10, w10, w17")
    e("ror w10, w10, #7")
    e(f"str w8, [sp, #{F_S0 + 0}]")
    e(f"str w10, [sp, #{F_S0 + 16}]")
    e(f"str w17, [sp, #{F_S0 + 32}]")
    e(f"str w16, [sp, #{F_S0 + 48}]")
    e("dup z16.s, w8")
    e("dup z20.s, w10")
    e("dup z24.s, w17")
    e("dup z28.s, w16")

    # Col 1 half-1 (1, 5, 9, 13) with prefix[2]:
    e("ldr w8, [x2, #4]")
    e("ldr w10, [x2, #20]")
    e("ldr w11, [x1, #8]")
    e("add w8, w8, w10")
    e("add w8, w8, w11")
    e("ror w16, w8, #16")
    e(f"mov w17, #{IV[1] & 0xffff}")
    e(f"movk w17, #{IV[1] >> 16}, lsl #16")
    e("add w17, w17, w16")
    e("eor w10, w10, w17")
    e("ror w10, w10, #12")
    e(f"str w8, [sp, #{F_S0 + 4}]")
    e(f"str w10, [sp, #{F_S0 + 20}]")
    e(f"str w17, [sp, #{F_S0 + 36}]")
    e(f"str w16, [sp, #{F_S0 + 52}]")
    e("dup z17.s, w8")
    e("dup z21.s, w10")
    e("dup z25.s, w17")
    e("dup z29.s, w16")

    # Cols 2 & 3 pre-adds + k6, k7, IV[2..3], msg_bytes, flags:
    e("ldr w8, [x2, #8]")
    e("ldr w10, [x2, #24]")
    e("add w8, w8, w10")
    e(f"str w8, [sp, #{F_S0 + 8}]")
    e(f"str w10, [sp, #{F_S0 + 24}]")
    e("dup z18.s, w8")
    e("dup z22.s, w10")
    e("ldr w8, [x2, #12]")
    e("ldr w10, [x2, #28]")
    e("add w8, w8, w10")
    e(f"str w8, [sp, #{F_S0 + 12}]")
    e(f"str w10, [sp, #{F_S0 + 28}]")
    e("dup z19.s, w8")
    e("dup z23.s, w10")
    for idx, zreg in ((2, 26), (3, 27)):
        e(f"mov w8, #{IV[idx] & 0xffff}")
        e(f"movk w8, #{IV[idx] >> 16}, lsl #16")
        e(f"str w8, [sp, #{F_S0 + 4 * (8 + idx)}]")
        e(f"dup z{zreg}.s, w8")
    e(f"mov w8, #{msg_bytes}")
    e(f"str w8, [sp, #{F_S0 + 56}]")
    e(f"str w9, [sp, #{F_S0 + 60}]")
    e("dup z30.s, w8")
    e("dup z31.s, w9")

    e("mov za3h.s[w12, 0:3], { z16.s - z19.s }")
    e("mov za3h.s[w13, 0:3], { z20.s - z23.s }")
    e("mov za2h.s[w12, 0:3], { z24.s - z27.s }")
    e("mov za2h.s[w13, 0:3], { z28.s - z31.s }")

    # Persistent prefix[0..2] in z16..18, u + [0..15] in z19, and +19 in z28!
    for i in range(3):
        e(f"ldr w8, [sp, #{F_PFX + 4 * i}]")
        e(f"dup z{16 + i}.s, w8")
    e(f"index z19.s, {U_REG}, #1")
    e("mov w8, #19")
    e("dup z28.s, w8")

    for r_idx in range(16):
        L.extend(emit_load_row(r_idx, pair_bytes, IN_SME, ADDR_TMP))

    loop_lbl = f"L_{name}_loop"
    last_lbl = f"L_{name}_last"
    ff_lbl = f"L_{name}_ff"
    L.append(f"{loop_lbl}:")

    e("mov { z0.s - z3.s }, za3h.s[w12, 0:3]")
    e("mov { z4.s - z7.s }, za3h.s[w13, 0:3]")
    e("mov { z8.s - z11.s }, za2h.s[w12, 0:3]")
    e("mov { z12.s - z15.s }, za2h.s[w13, 0:3]")
    e("mov { z20.s - z23.s }, za0v.s[w12, 0:3]")
    e("mov { z24.s - z27.s }, za0v.s[w13, 0:3]")

    e(f"add {IN_SC}, {IN_SME}, #512")
    e(f"add {IN_SME}, {IN_SME}, #608")
    e(f"cmp {GRP_REG}, #1")
    e(f"b.eq {last_lbl}")

    int_insns = (
        scalar_pairs16_lane_insns(0)
        + scalar_pairs16_lane_insns(1)
        + scalar_pairs16_lane_insns(2)
    )

    sme_pipe = []
    sme_pipe.extend(emit_r0_cols(pair_bytes, [0, 1], IN_SME, ADDR_TMP))
    row_cursor = 2
    for r in range(7):
        sched = SCHEDULE[r]
        steps = ((DIAGS, 8),) if r == 0 else ((COLS, 0), (DIAGS, 8))
        for quads, base in steps:
            pf = []
            if row_cursor < 16:
                pf = [row_cursor, row_cursor + 1]
                row_cursor += 2
            sme_pipe.extend(emit_half_round(quads, sched, base, msg_words, pair_bytes, pf, IN_SME, ADDR_TMP))
    L.extend(interleave(sme_pipe, int_insns))
    e(f"b {ff_lbl}")

    L.append(f"{last_lbl}:")
    sme_last = []
    sme_last.extend(emit_r0_cols(pair_bytes))
    for r in range(7):
        sched = SCHEDULE[r]
        steps = ((DIAGS, 8),) if r == 0 else ((COLS, 0), (DIAGS, 8))
        for quads, base in steps:
            sme_last.extend(emit_half_round(quads, sched, base, msg_words, pair_bytes))
    L.extend(interleave(sme_last, int_insns))

    L.append(f"{ff_lbl}:")
    for i in range(4):
        e(f"eor z{i}.d, z{i}.d, z{8 + i}.d")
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

    e("add z19.s, z19.s, z28.s")
    e(f"add {U_REG}, {U_REG}, #19")
    e(f"add {OUT_REG}, {OUT_REG}, #304")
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


def emit_kernel(name, child_len):
    pair_bytes = 2 * child_len
    pair_words = pair_bytes // 4
    msg_bytes = 16 + pair_bytes
    msg_words = msg_bytes // 4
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
    e(f"cbz x5, L_{name}_early")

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
    e(f"mov x8, #{pair_words}")
    e("whilelo p1.s, xzr, x8")
    if child_len >= 20:
        e(f"mov x8, #{child_len // 4}")
        e("whilelo p2.s, xzr, x8")

    e("mov w12, #0")
    e("mov w13, #4")
    e("mov w14, #8")
    e("mov w15, #12")

    # Hoist S0[0..15] ONCE in scalar GPRs:
    # ZA3 rows 0..3 = S0[0..3], ZA3 rows 4..7 = S0[4..7],
    # ZA2 rows 0..3 = S0[8..11], ZA2 rows 4..7 = S0[12..15].
    e("lsr x9, x3, #32")
    # Col 0 (0, 4, 8, 12) with prefix[0..1].
    e("ldr w8, [x2, #0]")
    e("ldr w10, [x2, #16]")
    e("ldr w11, [x1, #0]")
    e("add w8, w8, w10")
    e("add w8, w8, w11")
    e("ror w16, w8, #16")
    e(f"mov w17, #{IV[0] & 0xffff}")
    e(f"movk w17, #{IV[0] >> 16}, lsl #16")
    e("add w17, w17, w16")
    e("eor w10, w10, w17")
    e("ror w10, w10, #12")
    e("ldr w11, [x1, #4]")
    e("add w8, w8, w10")
    e("add w8, w8, w11")
    e("eor w16, w16, w8")
    e("ror w16, w16, #8")
    e("add w17, w17, w16")
    e("eor w10, w10, w17")
    e("ror w10, w10, #7")
    e("dup z16.s, w8")   # S0[0]
    e("dup z20.s, w10")  # S0[4]
    e("dup z24.s, w17")  # S0[8]
    e("dup z28.s, w16")  # S0[12]

    # Col 1 half-1 (1, 5, 9, 13) with prefix[2].
    e("ldr w8, [x2, #4]")
    e("ldr w10, [x2, #20]")
    e("ldr w11, [x1, #8]")
    e("add w8, w8, w10")
    e("add w8, w8, w11")
    e("ror w16, w8, #16")
    e(f"mov w17, #{IV[1] & 0xffff}")
    e(f"movk w17, #{IV[1] >> 16}, lsl #16")
    e("add w17, w17, w16")
    e("eor w10, w10, w17")
    e("ror w10, w10, #12")
    e("dup z17.s, w8")   # S0[1]
    e("dup z21.s, w10")  # S0[5]
    e("dup z25.s, w17")  # S0[9]
    e("dup z29.s, w16")  # S0[13]

    # Cols 2 & 3 pre-adds + k6, k7, IV[2..3], msg_bytes, flags.
    e("ldr w8, [x2, #8]")
    e("ldr w10, [x2, #24]")
    e("add w8, w8, w10")
    e("dup z18.s, w8")   # S0[2]
    e("dup z22.s, w10")  # S0[6]
    e("ldr w8, [x2, #12]")
    e("ldr w10, [x2, #28]")
    e("add w8, w8, w10")
    e("dup z19.s, w8")   # S0[3]
    e("dup z23.s, w10")  # S0[7]
    for idx, zreg in ((2, 26), (3, 27)):
        e(f"mov w8, #{IV[idx] & 0xffff}")
        e(f"movk w8, #{IV[idx] >> 16}, lsl #16")
        e(f"dup z{zreg}.s, w8")
    e(f"mov w8, #{msg_bytes}")
    e("dup z30.s, w8")   # S0[14]
    e("dup z31.s, w9")   # S0[15]

    e("mov za3h.s[w12, 0:3], { z16.s - z19.s }")
    e("mov za3h.s[w13, 0:3], { z20.s - z23.s }")
    e("mov za2h.s[w12, 0:3], { z24.s - z27.s }")
    e("mov za2h.s[w13, 0:3], { z28.s - z31.s }")

    # Persistent prefix[0..2] in z16..18 and u + [0..15] in z19!
    for i in range(3):
        e(f"ldr w8, [x1, #{4 * i}]")
        e(f"dup z{16 + i}.s, w8")
    e("index z19.s, w3, #1")

    for r_idx in range(16):
        L.extend(emit_load_row(r_idx, pair_bytes))

    loop_lbl = f"L_{name}_loop"
    last_lbl = f"L_{name}_last"
    ff_lbl = f"L_{name}_ff"
    L.append(f"{loop_lbl}:")

    e("mov { z0.s - z3.s }, za3h.s[w12, 0:3]")
    e("mov { z4.s - z7.s }, za3h.s[w13, 0:3]")
    e("mov { z8.s - z11.s }, za2h.s[w12, 0:3]")
    e("mov { z12.s - z15.s }, za2h.s[w13, 0:3]")

    # Transpose child words from ZA0 into z20..27 (and z28..31 for child_len >= 20).
    e("mov { z20.s - z23.s }, za0v.s[w12, 0:3]")
    e("mov { z24.s - z27.s }, za0v.s[w13, 0:3]")
    if child_len >= 20:
        e("mov { z28.s - z31.s }, za0v.s[w14, 0:3]")

    e(f"add x0, x0, #{16 * pair_bytes}")
    e("cmp x5, #1")
    e(f"b.eq {last_lbl}")

    L.extend(emit_r0_cols(pair_bytes, [0, 1]))
    row_cursor = 2
    for r in range(7):
        sched = SCHEDULE[r]
        steps = ((DIAGS, 8),) if r == 0 else ((COLS, 0), (DIAGS, 8))
        for quads, base in steps:
            pf = []
            if row_cursor < 16:
                pf = [row_cursor, row_cursor + 1]
                row_cursor += 2
            L.extend(emit_half_round(quads, sched, base, msg_words, pair_bytes, pf))
    e(f"b {ff_lbl}")

    L.append(f"{last_lbl}:")
    L.extend(emit_r0_cols(pair_bytes))
    for r in range(7):
        sched = SCHEDULE[r]
        steps = ((DIAGS, 8),) if r == 0 else ((COLS, 0), (DIAGS, 8))
        for quads, base in steps:
            L.extend(emit_half_round(quads, sched, base, msg_words, pair_bytes))

    L.append(f"{ff_lbl}:")
    if child_len == 16:
        for i in range(4):
            e(f"eor z{i}.d, z{i}.d, z{8 + i}.d")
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
    else:
        for i in range(child_len // 4):
            e(f"eor z{i}.d, z{i}.d, z{8 + i}.d")
        e("mov za1v.s[w12, 0:3], { z0.s - z3.s }")
        e("mov za1v.s[w13, 0:3], { z4.s - z7.s }")
        for row_idx in range(16):
            sel = ZA_SELS[row_idx // 4]
            sl = row_idx % 4
            off = child_len * row_idx
            if off == 0:
                e(f"st1w {{ za1h.s[{sel}, {sl}] }}, p2, [x4]")
            else:
                e(f"add x8, x4, #{off}")
                e(f"st1w {{ za1h.s[{sel}, {sl}] }}, p2, [x8]")

    e("mov w8, #16")
    e("dup z28.s, w8")
    e("add z19.s, z19.s, z28.s")
    e(f"add x4, x4, #{16 * child_len}")
    e("subs x5, x5, #1")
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
        "// Generated by tools/gen_pairs_sme2.py; direct-load SME2 pairs{16,20,24}_trunc{16,20,24} contract in its header.",
        ".arch armv9-a+sme2\n.text",
        emit_kernel_pairs16_19("blake3_servil_sme2_pairs16_trunc16"),
        emit_kernel("blake3_servil_sme2_pairs20_trunc20", 20),
        emit_kernel("blake3_servil_sme2_pairs24_trunc24", 24),
        '#if defined(__ELF__) && defined(__linux__)\n.section .note.GNU-stack,"",@progbits\n#endif',
    ]
    print("\n\n".join(parts))


if __name__ == "__main__":
    main()
