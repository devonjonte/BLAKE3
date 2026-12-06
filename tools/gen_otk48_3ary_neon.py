#!/usr/bin/env python3
"""Generate c/blake3_otk48_3ary_neon_aarch64.S: on-core AArch64 NEON+scalar p11 64-byte
3-ary Merkle folders for BLINCS-128-q10A (PID = 0x5F), ZERO `smstart` (keeps Apple M6 at 4.65 GHz!).

Exports two entry points sharing ONE `L_p11_64_step` subroutine (`8` dual-quad NEON + `3` scalar):
  1. blake3_servil_neon_otk48_3ary_trunc16(endpoints, prefix, key, rflags, out6):
       Wave 1 (p11, 11/11 full): h=0 u=0..10 (endpoints[0..33]) -> b16[0..10]
       Wave 2 (p11, 8/11 causal): h=0 u=11..15 (endpoints[33..48]) + h=1 u=0..2 (b16[0..9]) -> b16[11..15], b6[0..2]
       Writes [b6[0], b6[1], b6[2], b16[9], b16[10], b16[11], b16[12], b16[13], b16[14], b16[15]]?
       Even cleaner: writes 10 x 16 B (`160 B`): out[0..3] = b6[0..3], out[3..10] = b16[9..16]
       so caller runs ONLY the 5 scalar blocks:
         h=1 u=3 (b16[9..12] -> b6[3]), h=1 u=4 (b16[12..15] -> b6[4]),
         h=2 u=0 (b6[0..3] -> b2[0]), h=2 u=1 (b6[3], b6[4], b16[15] -> b2[1]),
         h=3 u=0 (b2[0], b2[1] -> out16)!
  2. blake3_servil_neon_fold16_3ary_trunc16(roots, prefix, key, rflags, out6):
       Wave 1 (p11, 5 live lanes: Q0 = u=0..3, SC0 = u=4, zero over-read past roots[15]):
       Writes out6[0..5] = b6[0..5], out6[5] = roots[15] (`96 B`) so caller runs ONLY 3 scalar blocks!

x18 untouched; d8-d15 and x19-x30 preserved.

    python3 tools/gen_otk48_3ary_neon.py > c/blake3_otk48_3ary_neon_aarch64.S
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
ROT8_TABLE = [1, 2, 3, 0, 5, 6, 7, 4, 9, 10, 11, 8, 13, 14, 15, 12]

SC_REGS = [f"w{i}" for i in list(range(6, 18)) + list(range(19, 23))]

# Stack layout (16-byte aligned, 1,504 B):
F_SC = 0          # 192 B: 3 x 64 B scalar lanes m0..m15 (max w off 188 <= 252)
F_IVT = 192       # 16 B: scalar IV0..IV3 (max ldp w off 200 <= 252)
F_KSC = 208       # 32 B: scalar [k0+k4..k3+k7, k4..k7] (max ldp w off 232 <= 252)
F_ROT8 = 240      # 16 B: ROT8_TABLE
F_X19 = 256       # 96 B: x19..x30 (max stp x off 336 <= 504)
F_D8 = 352        # 64 B: d8..d15 (max stp d off 400 <= 504)
F_KVEC = 416      # 128 B: NEON [k0+k4..k3+k7, k4..k7] (max ldp q off 512 <= 1008)
F_IVVEC = 544     # 96 B: NEON [IV0..IV3, len64_vec, rflags_vec] (max ldp q off 576 <= 1008)
F_DSPILL = 640    # 64 B: Quad 1 spilled d row
F_MSG0 = 704      # 256 B: Quad 0 transposed m0..m15 (16 x q)
F_MSG1 = 960      # 256 B: Quad 1 transposed m0..m15 (16 x q)
F_B16 = 1216      # 256 B: 16 x 16 B height-0 outputs
F_SCR = 1472      # 32 B: scratch [pfx0_h0, pfx1, pfx2, pfx0_h1, ...]
FRAME_SIZE = 1504

assert F_KSC + 24 <= 252
assert F_D8 + 48 <= 504
assert F_KVEC + 96 <= 1008
assert F_IVVEC + 64 <= 1008
assert FRAME_SIZE % 16 == 0


def interleave(a, b):
    if not a:
        return list(b)
    if not b:
        return list(a)
    out = []
    na, nb = len(a), len(b)
    ia = ib = 0
    while ia < na or ib < nb:
        if ia < na and (ib == nb or ia * nb <= ib * na):
            out.append(a[ia])
            ia += 1
        else:
            out.append(b[ib])
            ib += 1
    return out


def emit_transpose4x4(L, r0, r1, r2, r3, t0, t1, t2, t3, o0, o1, o2, o3):
    e = lambda inst: L.append(f"    {inst}")
    e(f"trn1 v{t0}.4s, v{r0}.4s, v{r1}.4s")
    e(f"trn2 v{t1}.4s, v{r0}.4s, v{r1}.4s")
    e(f"trn1 v{t2}.4s, v{r2}.4s, v{r3}.4s")
    e(f"trn2 v{t3}.4s, v{r2}.4s, v{r3}.4s")
    e(f"trn1 v{o0}.2d, v{t0}.2d, v{t2}.2d")
    e(f"trn1 v{o1}.2d, v{t1}.2d, v{t3}.2d")
    e(f"trn2 v{o2}.2d, v{t0}.2d, v{t2}.2d")
    e(f"trn2 v{o3}.2d, v{t1}.2d, v{t3}.2d")


def neon_quad_g(base_reg, ai, bi, ci, di, msg_base, mx, my):
    a = f"v{base_reg + ai}"
    b = f"v{base_reg + bi}"
    c = f"v{base_reg + ci}"
    doff = F_DSPILL + 16 * (di - 12)
    t = "v30"
    L = []
    e = lambda inst: L.append(f"    {inst}")
    e(f"ldr q29, [sp, #{doff}]")
    e(f"ldr q28, [sp, #{msg_base + 16 * mx}]")
    e(f"add {a}.4s, {a}.4s, v28.4s")
    e(f"add {a}.4s, {a}.4s, {b}.4s")
    e(f"eor v29.16b, v29.16b, {a}.16b")
    e("rev32 v29.8h, v29.8h")
    e(f"add {c}.4s, {c}.4s, v29.4s")
    e(f"eor {b}.16b, {b}.16b, {c}.16b")
    e(f"shl {t}.4s, {b}.4s, #20")
    e(f"sri {t}.4s, {b}.4s, #12")
    e(f"ldr q28, [sp, #{msg_base + 16 * my}]")
    e(f"add {a}.4s, {a}.4s, v28.4s")
    e(f"add {a}.4s, {a}.4s, {t}.4s")
    e(f"eor v29.16b, v29.16b, {a}.16b")
    e("tbl v29.16b, {v29.16b}, v31.16b")
    e(f"add {c}.4s, {c}.4s, v29.4s")
    e(f"str q29, [sp, #{doff}]")
    e(f"eor {t}.16b, {t}.16b, {c}.16b")
    e(f"shl {b}.4s, {t}.4s, #25")
    e(f"sri {b}.4s, {t}.4s, #7")
    return L


def neon_quad_half_step(base_reg, spill_d, quads, sched, base, msg_base):
    if spill_d:
        out = []
        for (ai, bi, ci, di), k in zip(quads, range(0, 8, 2)):
            out.extend(neon_quad_g(base_reg, ai, bi, ci, di, msg_base, sched[base + k], sched[base + k + 1]))
        return out
    cols = [(f"v{base_reg + ai}", f"v{base_reg + bi}", f"v{base_reg + ci}", f"v{base_reg + di}", sched[base + k], sched[base + k + 1])
            for (ai, bi, ci, di), k in zip(quads, range(0, 8, 2))]
    home = [b for _, b, _, _, _, _ in cols]
    at, spare = list(home), "v30"
    out = []
    e = lambda inst: out.append(f"    {inst}")
    for a, _, _, _, mx, _ in cols:
        e(f"ldr q28, [sp, #{msg_base + 16 * mx}]")
        e(f"add {a}.4s, {a}.4s, v28.4s")
    for a, b, _, _, _, _ in cols:
        e(f"add {a}.4s, {a}.4s, {b}.4s")
    for a, _, _, d, _, _ in cols:
        e(f"eor {d}.16b, {d}.16b, {a}.16b")
    for _, _, _, d, _, _ in cols:
        e(f"rev32 {d}.8h, {d}.8h")
    for _, _, c, d, _, _ in cols:
        e(f"add {c}.4s, {c}.4s, {d}.4s")
    for _, b, c, _, _, _ in cols:
        e(f"eor {b}.16b, {b}.16b, {c}.16b")
    for j in range(4):
        e(f"shl {spare}.4s, {at[j]}.4s, #20")
        e(f"sri {spare}.4s, {at[j]}.4s, #12")
        at[j], spare = spare, at[j]
    for a, _, _, _, _, my in cols:
        e(f"ldr q28, [sp, #{msg_base + 16 * my}]")
        e(f"add {a}.4s, {a}.4s, v28.4s")
    for j in range(4):
        e(f"add {cols[j][0]}.4s, {cols[j][0]}.4s, {at[j]}.4s")
    for a, _, _, d, _, _ in cols:
        e(f"eor {d}.16b, {d}.16b, {a}.16b")
    for _, _, _, d, _, _ in cols:
        e(f"tbl {d}.16b, {{{d}.16b}}, v31.16b")
    for _, _, c, d, _, _ in cols:
        e(f"add {c}.4s, {c}.4s, {d}.4s")
    for j in range(4):
        e(f"eor {at[j]}.16b, {at[j]}.16b, {cols[j][2]}.16b")
    for j in reversed(range(4)):
        e(f"shl {spare}.4s, {at[j]}.4s, #25")
        e(f"sri {spare}.4s, {at[j]}.4s, #7")
        at[j], spare = spare, at[j]
    assert at == home and spare == "v30"
    return out


def neon_quad_r0_cols(base_reg, spill_d, msg_base):
    out = []
    e = lambda inst: out.append(f"    {inst}")
    e(f"ldp q{base_reg + 0}, q{base_reg + 1}, [sp, #{F_KVEC}]")
    e(f"ldp q{base_reg + 2}, q{base_reg + 3}, [sp, #{F_KVEC + 32}]")
    e(f"ldp q{base_reg + 4}, q{base_reg + 5}, [sp, #{F_KVEC + 64}]")
    e(f"ldp q{base_reg + 6}, q{base_reg + 7}, [sp, #{F_KVEC + 96}]")
    e(f"ldp q{base_reg + 8}, q{base_reg + 9}, [sp, #{F_IVVEC}]")
    e(f"ldp q{base_reg + 10}, q{base_reg + 11}, [sp, #{F_IVVEC + 32}]")
    if spill_d:
        t = "v30"
        for col in range(4):
            a = f"v{base_reg + col}"
            b = f"v{base_reg + 4 + col}"
            c = f"v{base_reg + 8 + col}"
            doff = F_DSPILL + 16 * col
            e(f"ldr q28, [sp, #{msg_base + 16 * (2 * col)}]")
            e(f"add {a}.4s, {a}.4s, v28.4s")
            if col < 2:
                e(f"rev32 v29.8h, {a}.8h")
            elif col == 2:
                e(f"ldr q29, [sp, #{F_IVVEC + 64}]")
                e(f"eor v29.16b, v29.16b, {a}.16b")
                e("rev32 v29.8h, v29.8h")
            else:
                e(f"ldr q29, [sp, #{F_IVVEC + 80}]")
                e(f"eor v29.16b, v29.16b, {a}.16b")
                e("rev32 v29.8h, v29.8h")
            e(f"add {c}.4s, {c}.4s, v29.4s")
            e(f"eor {b}.16b, {b}.16b, {c}.16b")
            e(f"shl {t}.4s, {b}.4s, #20")
            e(f"sri {t}.4s, {b}.4s, #12")
            e(f"ldr q28, [sp, #{msg_base + 16 * (2 * col + 1)}]")
            e(f"add {a}.4s, {a}.4s, v28.4s")
            e(f"add {a}.4s, {a}.4s, {t}.4s")
            e(f"eor v29.16b, v29.16b, {a}.16b")
            e("tbl v29.16b, {v29.16b}, v31.16b")
            e(f"add {c}.4s, {c}.4s, v29.4s")
            e(f"str q29, [sp, #{doff}]")
            e(f"eor {t}.16b, {t}.16b, {c}.16b")
            e(f"shl {b}.4s, {t}.4s, #25")
            e(f"sri {b}.4s, {t}.4s, #7")
        return out

    e(f"ldp q{base_reg + 14}, q{base_reg + 15}, [sp, #{F_IVVEC + 64}]")
    for col in range(4):
        e(f"ldr q28, [sp, #{msg_base + 16 * (2 * col)}]")
        e(f"add v{base_reg + col}.4s, v{base_reg + col}.4s, v28.4s")
    e(f"rev32 v{base_reg + 12}.8h, v{base_reg + 0}.8h")
    e(f"rev32 v{base_reg + 13}.8h, v{base_reg + 1}.8h")
    e(f"eor v{base_reg + 14}.16b, v{base_reg + 14}.16b, v{base_reg + 2}.16b")
    e(f"eor v{base_reg + 15}.16b, v{base_reg + 15}.16b, v{base_reg + 3}.16b")
    e(f"rev32 v{base_reg + 14}.8h, v{base_reg + 14}.8h")
    e(f"rev32 v{base_reg + 15}.8h, v{base_reg + 15}.8h")
    for col in range(4):
        e(f"add v{base_reg + 8 + col}.4s, v{base_reg + 8 + col}.4s, v{base_reg + 12 + col}.4s")
    for col in range(4):
        e(f"eor v{base_reg + 4 + col}.16b, v{base_reg + 4 + col}.16b, v{base_reg + 8 + col}.16b")
    home = [f"v{base_reg + 4 + col}" for col in range(4)]
    at, spare = list(home), "v30"
    for j in range(4):
        e(f"shl {spare}.4s, {at[j]}.4s, #20")
        e(f"sri {spare}.4s, {at[j]}.4s, #12")
        at[j], spare = spare, at[j]
    for col in range(4):
        e(f"ldr q28, [sp, #{msg_base + 16 * (2 * col + 1)}]")
        e(f"add v{base_reg + col}.4s, v{base_reg + col}.4s, v28.4s")
    for j in range(4):
        e(f"add v{base_reg + j}.4s, v{base_reg + j}.4s, {at[j]}.4s")
    for col in range(4):
        e(f"eor v{base_reg + 12 + col}.16b, v{base_reg + 12 + col}.16b, v{base_reg + col}.16b")
    for col in range(4):
        e(f"tbl v{base_reg + 12 + col}.16b, {{v{base_reg + 12 + col}.16b}}, v31.16b")
    for col in range(4):
        e(f"add v{base_reg + 8 + col}.4s, v{base_reg + 8 + col}.4s, v{base_reg + 12 + col}.4s")
    for j in range(4):
        e(f"eor {at[j]}.16b, {at[j]}.16b, v{base_reg + 8 + j}.16b")
    for j in reversed(range(4)):
        e(f"shl {spare}.4s, {at[j]}.4s, #25")
        e(f"sri {spare}.4s, {at[j]}.4s, #7")
        at[j], spare = spare, at[j]
    assert at == home and spare == "v30"
    return out


def scalar_one_step_64(slot):
    s = SC_REGS
    m_off = F_SC + 64 * slot
    L = []
    e = lambda inst: L.append(f"    {inst}")
    for i in range(0, 8, 2):
        e(f"ldp {s[i]}, {s[i + 1]}, [sp, #{F_KSC + 4 * i}]")
    e(f"ldp {s[8]}, {s[9]}, [sp, #{F_IVT}]")
    e(f"ldp {s[10]}, {s[11]}, [sp, #{F_IVT + 8}]")
    e(f"mov {s[14]}, #64")
    e(f"mov {s[15]}, w28")

    for col in range(4):
        a, b, c, d = s[col], s[col + 4], s[col + 8], s[col + 12]
        e(f"ldr w23, [sp, #{m_off + 4 * (2 * col)}]")
        e(f"add {a}, {a}, w23")
        if col < 2:
            e(f"ror {d}, {a}, #16")
        else:
            e(f"eor {d}, {d}, {a}")
            e(f"ror {d}, {d}, #16")
        e(f"add {c}, {c}, {d}")
        e(f"eor {b}, {b}, {c}")
        e(f"ror {b}, {b}, #12")
        e(f"ldr w23, [sp, #{m_off + 4 * (2 * col + 1)}]")
        e(f"add {a}, {a}, {b}")
        e(f"add {a}, {a}, w23")
        e(f"eor {d}, {d}, {a}")
        e(f"ror {d}, {d}, #8")
        e(f"add {c}, {c}, {d}")
        e(f"eor {b}, {b}, {c}")
        e(f"ror {b}, {b}, #7")

    for r in range(7):
        sched = SCHEDULE[r]
        halves = ((DIAGS, 8),) if r == 0 else ((COLS, 0), (DIAGS, 8))
        for quads, base in halves:
            for (ai, bi, ci, di), k in zip(quads, range(0, 8, 2)):
                a, b, c, d = s[ai], s[bi], s[ci], s[di]
                mx, my = sched[base + k], sched[base + k + 1]
                e(f"add {a}, {a}, {b}")
                e(f"ldr w23, [sp, #{m_off + 4 * mx}]")
                e(f"add {a}, {a}, w23")
                e(f"eor {d}, {d}, {a}")
                e(f"ror {d}, {d}, #16")
                e(f"add {c}, {c}, {d}")
                e(f"eor {b}, {b}, {c}")
                e(f"ror {b}, {b}, #12")
                e(f"add {a}, {a}, {b}")
                e(f"ldr w23, [sp, #{m_off + 4 * my}]")
                e(f"add {a}, {a}, w23")
                e(f"eor {d}, {d}, {a}")
                e(f"ror {d}, {d}, #8")
                e(f"add {c}, {c}, {d}")
                e(f"eor {b}, {b}, {c}")
                e(f"ror {b}, {b}, #7")

    for w in range(4):
        e(f"eor {s[w]}, {s[w]}, {s[8 + w]}")
    e(f"stp {s[0]}, {s[1]}, [sp, #{m_off}]")
    e(f"stp {s[2]}, {s[3]}, [sp, #{m_off + 8}]")
    return L


def emit_common_init(L, key_reg):
    e = lambda inst: L.append(f"    {inst}")
    lo = sum(ROT8_TABLE[i] << (8 * i) for i in range(8))
    hi = sum(ROT8_TABLE[8 + i] << (8 * i) for i in range(8))
    for reg, val in (("x7", lo), ("x8", hi)):
        e(f"mov {reg}, #{val & 0xffff}")
        for sh in range(1, 4):
            e(f"movk {reg}, #{(val >> (16 * sh)) & 0xffff}, lsl #{16 * sh}")
    e(f"stp x7, x8, [sp, #{F_ROT8}]")
    e(f"ldr q31, [sp, #{F_ROT8}]")

    for i in range(0, 4, 2):
        e(f"mov w7, #{IV[i] & 0xffff}")
        e(f"movk w7, #{IV[i] >> 16}, lsl #16")
        e(f"mov w8, #{IV[i + 1] & 0xffff}")
        e(f"movk w8, #{IV[i + 1] >> 16}, lsl #16")
        e(f"stp w7, w8, [sp, #{F_IVT + 4 * i}]")
        e("dup v0.4s, w7")
        e("dup v1.4s, w8")
        e(f"stp q0, q1, [sp, #{F_IVVEC + 16 * i}]")
    e("mov w7, #64")
    e("dup v0.4s, w7")
    e("dup v1.4s, w28")
    e(f"stp q0, q1, [sp, #{F_IVVEC + 64}]")

    for col in range(0, 4, 2):
        e(f"ldp w7, w8, [{key_reg}, #{4 * col}]")
        e(f"ldp w9, w10, [{key_reg}, #{4 * (col + 4)}]")
        e("add w7, w7, w9")
        e("add w8, w8, w10")
        e(f"stp w7, w8, [sp, #{F_KSC + 4 * col}]")
        e(f"stp w9, w10, [sp, #{F_KSC + 16 + 4 * col}]")
        e("dup v0.4s, w7")
        e("dup v1.4s, w8")
        e(f"stp q0, q1, [sp, #{F_KVEC + 16 * col}]")
        e("dup v0.4s, w9")
        e("dup v1.4s, w10")
        e(f"stp q0, q1, [sp, #{F_KVEC + 64 + 16 * col}]")


def emit_pack_quad_triples(L, msg_base, lanes):
    """Pack 4 triples into F_MSG{0,1}:
    `lanes` is a list of 4 tuples `(pfx0_reg, u_imm, base_ptr_reg, byte_off)`.
    Assumes pfx1 is in w26, pfx2 is in w27!"""
    e = lambda inst: L.append(f"    {inst}")
    # m0: 4 x pfx0
    for idx, (p0r, _, _, _) in enumerate(lanes):
        e(f"ins v0.s[{idx}], {p0r}")
    e(f"str q0, [sp, #{msg_base + 0}]")
    # m1, m2: broadcast pfx1, pfx2
    e("dup v1.4s, w26")
    e("dup v2.4s, w27")
    e(f"str q1, [sp, #{msg_base + 16}]")
    e(f"str q2, [sp, #{msg_base + 32}]")
    # m3: 4 x u_imm
    for idx, (_, u, _, _) in enumerate(lanes):
        e(f"mov w7, #{u}")
        e(f"ins v3.s[{idx}], w7")
    e(f"str q3, [sp, #{msg_base + 48}]")
    # Child c0, c1, c2 (3 x transpose4x4)
    for child in range(3):
        for idx, (_, _, base_r, off) in enumerate(lanes):
            e(f"ldr q{idx}, [{base_r}, #{off + 16 * child}]")
        emit_transpose4x4(L, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11)
        for w in range(4):
            e(f"str q{8 + w}, [sp, #{msg_base + 16 * (4 + 4 * child + w)}]")


def emit_pack_scalar_triple(L, slot, pfx0_reg, u_imm, base_ptr_reg, byte_off):
    """Pack 1 triple (64 B) into F_SC + 64 * slot (pfx1 in w26, pfx2 in w27)."""
    e = lambda inst: L.append(f"    {inst}")
    off = F_SC + 64 * slot
    e(f"mov w7, #{u_imm}")
    e(f"stp {pfx0_reg}, w26, [sp, #{off + 0}]")
    e(f"stp w27, w7, [sp, #{off + 8}]")
    e(f"ldr q0, [{base_ptr_reg}, #{byte_off + 0}]")
    e(f"ldr q1, [{base_ptr_reg}, #{byte_off + 16}]")
    e(f"ldr q2, [{base_ptr_reg}, #{byte_off + 32}]")
    e(f"str q0, [sp, #{off + 16}]")
    e(f"str q1, [sp, #{off + 32}]")
    e(f"str q2, [sp, #{off + 48}]")


def emit_store_quad_out(L, msg_base, dests):
    """Transpose 4 digest words from [sp + msg_base + 0..64) into 4 x 16 B digests and store to `dests` [(ptr_reg, off), ...]."""
    e = lambda inst: L.append(f"    {inst}")
    for w in range(4):
        e(f"ldr q{w}, [sp, #{msg_base + 16 * w}]")
    emit_transpose4x4(L, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11)
    for idx, (ptr_r, off) in enumerate(dests):
        e(f"str q{8 + idx}, [{ptr_r}, #{off}]")


def emit_prologue(L):
    e = lambda inst: L.append(f"    {inst}")
    e(f"sub sp, sp, #{FRAME_SIZE}")
    for i, r in enumerate(range(19, 31, 2)):
        e(f"stp x{r}, x{r + 1}, [sp, #{F_X19 + 16 * i}]")
    e(f"add x29, sp, #{F_X19 + 16 * 5}")
    for i, r in enumerate(range(8, 16, 2)):
        e(f"stp d{r}, d{r + 1}, [sp, #{F_D8 + 16 * i}]")
    # Save args: x24 = input, x25 = out, w28 = rflags; load pfx[0..2] into w20(h0), w26(pfx1), w27(pfx2)
    e("mov x24, x0")
    e("mov x25, x4")
    e("mov w28, w3")
    e("ldp w0, w26, [x1, #0]")
    e("ldr w27, [x1, #8]")
    e("movz w7, #0x0100, lsl #16")
    e("add w1, w0, w7")  # w1 = pfx0 with h+1 in byte 3
    e(f"str w0, [sp, #{F_SCR}]")
    e(f"str w1, [sp, #{F_SCR + 4}]")
    emit_common_init(L, "x2")


def emit_epilogue(L):
    e = lambda inst: L.append(f"    {inst}")
    for i, r in enumerate(range(8, 16, 2)):
        e(f"ldp d{r}, d{r + 1}, [sp, #{F_D8 + 16 * i}]")
    for i, r in enumerate(range(19, 31, 2)):
        e(f"ldp x{r}, x{r + 1}, [sp, #{F_X19 + 16 * i}]")
    e(f"add sp, sp, #{FRAME_SIZE}")
    e("ret")


def emit_file():
    L = [
        "/* Generated by tools/gen_otk48_3ary_neon.py -- do not edit by hand. */",
        ".text",
        "",
        # ---- Shared 11-lane 64 B p11 subroutine (preserves x0..x5, x24..x28, x29, x30, v31) ----
        ".p2align 4",
        "L_otk3_p11_64_step:",
    ]
    neon = []
    neon.extend(neon_quad_r0_cols(0, False, F_MSG0))
    neon.extend(neon_quad_r0_cols(16, True, F_MSG1))
    for r in range(7):
        sched = SCHEDULE[r]
        halves = ((DIAGS, 8),) if r == 0 else ((COLS, 0), (DIAGS, 8))
        for quads, base in halves:
            neon.extend(neon_quad_half_step(0, False, quads, sched, base, F_MSG0))
            neon.extend(neon_quad_half_step(16, True, quads, sched, base, F_MSG1))
    for w in range(4):
        neon.append(f"    eor v{w}.16b, v{w}.16b, v{8 + w}.16b")
        neon.append(f"    str q{w}, [sp, #{F_MSG0 + 16 * w}]")
    for w in range(4):
        neon.append(f"    eor v{16 + w}.16b, v{16 + w}.16b, v{24 + w}.16b")
        neon.append(f"    str q{16 + w}, [sp, #{F_MSG1 + 16 * w}]")

    scalar = []
    for slot in range(3):
        scalar.extend(scalar_one_step_64(slot))
    L.extend(interleave(neon, scalar))
    L.append("    ret")
    L.append("")

    # ---- Entry 1: blake3_servil_neon_otk48_3ary_trunc16 ----
    # Outputs 10 x 16 B (`160 B`) to out10:
    #   out10[0..3]  = b6[0..3]   (h=1, u=0..2)
    #   out10[3..10] = b16[9..16] (h=0, u=9..15)
    L.extend([
        ".globl _blake3_servil_neon_otk48_3ary_trunc16",
        ".globl blake3_servil_neon_otk48_3ary_trunc16",
        ".p2align 4",
        "_blake3_servil_neon_otk48_3ary_trunc16:",
        "blake3_servil_neon_otk48_3ary_trunc16:",
    ])
    e = lambda inst: L.append(f"    {inst}")
    emit_prologue(L)
    e(f"ldr w0, [sp, #{F_SCR}]")      # w0 = pfx0(h=0)
    e(f"ldr w1, [sp, #{F_SCR + 4}]")  # w1 = pfx0(h=1)
    e(f"add x2, sp, #{F_B16}")        # x2 = &b16[0]

    # Wave 1 (11/11 full): h=0 u=0..10 (endpoints[0..33]) -> b16[0..10]
    emit_pack_quad_triples(L, F_MSG0, [("w0", u, "x24", 48 * u) for u in range(0, 4)])
    emit_pack_quad_triples(L, F_MSG1, [("w0", u, "x24", 48 * u) for u in range(4, 8)])
    for s, u in enumerate((8, 9, 10)):
        emit_pack_scalar_triple(L, s, "w0", u, "x24", 48 * u)
    e("bl L_otk3_p11_64_step")
    emit_store_quad_out(L, F_MSG0, [("x2", 16 * u) for u in range(0, 4)])
    emit_store_quad_out(L, F_MSG1, [("x2", 16 * u) for u in range(4, 8)])
    for s, u in enumerate((8, 9, 10)):
        e(f"ldr q0, [sp, #{F_SC + 64 * s}]")
        e(f"str q0, [x2, #{16 * u}]")

    # Wave 2 (8/11 causal!):
    #   Q0: h=0 u=11..14 (endpoints[33..45]) -> out10[5..9] (b16[11..14])
    #   Q1: h=0 u=15 (endpoints[45..48]) -> out10[9] (b16[15]),
    #       h=1 u=0,1,2 (b16[0..9]) -> out10[0..3] (b6[0..3])!
    #   SC0..2: dummy (safe zero-overread inputs from b16[0..3])
    emit_pack_quad_triples(L, F_MSG0, [("w0", u, "x24", 48 * u) for u in range(11, 15)])
    emit_pack_quad_triples(L, F_MSG1, [
        ("w0", 15, "x24", 48 * 15),
        ("w1", 0, "x2", 0),
        ("w1", 1, "x2", 48),
        ("w1", 2, "x2", 96),
    ])
    for s in range(3):
        emit_pack_scalar_triple(L, s, "w1", 0, "x2", 0)
    e("bl L_otk3_p11_64_step")
    # Copy b16[9..11] -> out10[3..5]
    e("ldr q0, [x2, #144]")
    e("ldr q1, [x2, #160]")
    e("str q0, [x25, #48]")
    e("str q1, [x25, #64]")
    # Store Q0 (b16[11..14]) -> out10[5..9] (offsets 80, 96, 112, 128)
    emit_store_quad_out(L, F_MSG0, [("x25", 80), ("x25", 96), ("x25", 112), ("x25", 128)])
    # Store Q1 (b16[15], b6[0], b6[1], b6[2]) -> out10[9] (144), out10[0..3] (0, 16, 32)
    emit_store_quad_out(L, F_MSG1, [("x25", 144), ("x25", 0), ("x25", 16), ("x25", 32)])

    emit_epilogue(L)
    L.append("")

    # ---- Entry 2: blake3_servil_neon_fold16_3ary_trunc16 ----
    # Folds 16 x 16 B roots -> out6[0..6] (`96 B`: 5 triples + promoted roots[15], zero over-read!).
    L.extend([
        ".globl _blake3_servil_neon_fold16_3ary_trunc16",
        ".globl blake3_servil_neon_fold16_3ary_trunc16",
        ".p2align 4",
        "_blake3_servil_neon_fold16_3ary_trunc16:",
        "blake3_servil_neon_fold16_3ary_trunc16:",
    ])
    emit_prologue(L)
    e(f"ldr w0, [sp, #{F_SCR}]")  # w0 = pfx0(h=0)
    # Q0 = u=0..3 (roots[0..12]), Q1 = u=4 (roots[12..15]) + 3 dummies from roots[0..3], SC0..2 = dummies
    emit_pack_quad_triples(L, F_MSG0, [("w0", u, "x24", 48 * u) for u in range(0, 4)])
    emit_pack_quad_triples(L, F_MSG1, [
        ("w0", 4, "x24", 48 * 4),
        ("w0", 0, "x24", 0),
        ("w0", 0, "x24", 0),
        ("w0", 0, "x24", 0),
    ])
    for s in range(3):
        emit_pack_scalar_triple(L, s, "w0", 0, "x24", 0)
    e("bl L_otk3_p11_64_step")
    emit_store_quad_out(L, F_MSG0, [("x25", 0), ("x25", 16), ("x25", 32), ("x25", 48)])
    # Extract lane 0 of Q1 (u = 4) -> out6[4] (offset 64)
    for w in range(4):
        e(f"ldr q{w}, [sp, #{F_MSG1 + 16 * w}]")
    emit_transpose4x4(L, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11)
    e("str q8, [x25, #64]")
    # Promoted roots[15] -> out6[5] (offset 80)
    e("ldr q0, [x24, #240]")
    e("str q0, [x25, #80]")
    emit_epilogue(L)
    L.append("")
    L.append("#if defined(__ELF__) && defined(__linux__)")
    L.append('.section .note.GNU-stack,"",@progbits')
    L.append("#endif")
    return "\n".join(L) + "\n"


if __name__ == "__main__":
    print(emit_file(), end="")
