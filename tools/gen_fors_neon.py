#!/usr/bin/env python3
"""Generate c/blake3_fors_neon_aarch64.S: on-core AArch64 NEON+scalar p11 kernels
for `BLINCS-128-C123` sharing ONE single `L_p11_step` compression subroutine:

1. `blake3_servil_neon_fors_soa_16x10`: 17-step causal McNaughton p11 (8 dual-quad
   NEON + 3 interleaved scalar = 11 lanes, 94.1% utilization) with fast NEON
   4x4 `trn1`/`trn2` quad packing, ZERO `smstart` (keeps Apple M6 at 4.65 GHz!).
2. `blake3_servil_neon_otk48_trunc16`: contiguous 6-step causal p11 + q4 + scalar
   WOTS_OTK L=48 Merkle folder (`48 -> 24 -> 12 -> 6 -> 3 -> 2 -> 1`, odd promotion
   at h=4), cutting 6 p11 + 1 q4 + 5 FFI entries down to 4 p11 + 2 q4 + 1 scalar
   in a single FFI call!

x18 untouched; d8-d15 and x19-x30 preserved.

    python3 tools/gen_fors_neon.py > c/blake3_fors_neon_aarch64.S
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

# Shared bottom stack frame (0..1088) used by L_p11_step, L_q4_step, and L_sc1_step:
F_SC = 0         # 144 B: 3 x 48 B scalar lanes m0..m11 (max w off 140 <= 252)
F_SC_LEN = 144   # 16 B: [len_sc0, len_sc1, len_sc2, pad]
F_IVT = 160      # 16 B: scalar IV0..IV3
F_KSC = 176      # 32 B: scalar [k0+k4..k3+k7, k4..k7]
F_ROT8 = 208     # 16 B: ROT8_TABLE
F_X19 = 224      # 96 B: x19..x30
F_D8 = 320       # 64 B: d8..d15
F_KVEC = 384     # 128 B: NEON [k0+k4..k3+k7, k4..k7]
F_IVVEC = 512    # 96 B: NEON [IV0..IV3, unused, rflags]
F_DSPILL = 608   # 64 B: Quad 1 spilled d row
F_LEN0 = 672     # 16 B: Quad 0 in_len vector (4 x u32)
F_LEN1 = 688     # 16 B: Quad 1 in_len vector (4 x u32)
F_MSG0 = 704     # 192 B: Quad 0 transposed m0..m11 (12 x q)
F_MSG1 = 896     # 192 B: Quad 1 transposed m0..m11 (12 x q)
SHARED_END = 1088

# Caller-specific upper stack for fors_soa_16x10:
F_CUR = SHARED_END        # 272 B: 17 x 16 B (trees 0..15 + dummy slot 16)
F_G = F_CUR + 272         # 64 B: 16 x 4 B (g[0..15])
F_LANE_R = F_G + 64       # 16 B: 11 bytes of tree index (0..15, or 16 for dummy)
F_PFX = F_LANE_R + 16     # 32 B: [leaf_pfx(12), pad(4), node_pfx(12), pad(4)]
F_QBUF = F_PFX + 32       # 128 B: scratch for 4x16 B left + 4x16 B right NEON transpose
FORS_FRAME = F_QBUF + 128  # 1600 B

# Caller-specific upper stack for otk48_trunc16:
OTK_N = SHARED_END        # 736 B: 46 x 16 B internal nodes F_N[0..46]
OTK_PFX12 = OTK_N + 736   # 32 B: broadcast [pfx1_vec, pfx2_vec] at [x5, #736]
OTK_FRAME = OTK_PFX12 + 32  # 1856 B

assert F_KSC + 28 <= 252
assert F_D8 + 48 <= 504
assert F_DSPILL + 48 <= 1008
assert FORS_FRAME % 16 == 0 and OTK_FRAME % 16 == 0


def build_causal_schedule():
    """Return 17 x 11 byte table: entry = r | (lv << 4), or 0xFF for dummy."""
    sched = []
    for t in range(6):
        sched.append([(r, t) for r in range(11)])
    for i in range(5):
        sched.append([(r, 6 + i) for r in range(6)] + [(11 + j, i) for j in range(5)])
    for i in range(5):
        sched.append([(6 + j, 6 + i) for j in range(5)] + [(11 + j, 5 + i) for j in range(5)] + [(16, 15)])
    sched.append([(11 + j, 10) for j in range(5)] + [(16, 15)] * 6)

    seen = {}
    flat = []
    for row in sched:
        assert len(row) == 11
        in_step = set()
        for r, lv in row:
            if r == 16:
                flat.append(0xFF)
                continue
            assert 0 <= r < 16 and 0 <= lv < 11 and r not in in_step
            in_step.add(r)
            assert lv == seen.get(r, -1) + 1
            seen[r] = lv
            flat.append(r | (lv << 4))
    assert len(seen) == 16 and all(v == 10 for v in seen.values())
    return flat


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


def neon_quad_g(base_reg, ai, bi, ci, di, msg_base, mx, my):
    a = f"v{base_reg + ai}"
    b = f"v{base_reg + bi}"
    c = f"v{base_reg + ci}"
    doff = F_DSPILL + 16 * (di - 12)
    t = "v30"
    L = []
    e = lambda inst: L.append(f"    {inst}")
    e(f"ldr q29, [sp, #{doff}]")
    if mx < 12:
        e(f"ldr q28, [sp, #{msg_base + 16 * mx}]")
        e(f"add {a}.4s, {a}.4s, v28.4s")
    e(f"add {a}.4s, {a}.4s, {b}.4s")
    e(f"eor v29.16b, v29.16b, {a}.16b")
    e("rev32 v29.8h, v29.8h")
    e(f"add {c}.4s, {c}.4s, v29.4s")
    e(f"eor {b}.16b, {b}.16b, {c}.16b")
    e(f"shl {t}.4s, {b}.4s, #20")
    e(f"sri {t}.4s, {b}.4s, #12")
    if my < 12:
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
        if mx < 12:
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
        if my < 12:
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


def neon_quad_r0_cols(base_reg, spill_d, msg_base, len_off):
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
                e(f"ldr q29, [sp, #{len_off}]")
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

    e(f"ldr q{base_reg + 14}, [sp, #{len_off}]")
    e(f"ldr q{base_reg + 15}, [sp, #{F_IVVEC + 80}]")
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


def scalar_one_step(slot):
    s = SC_REGS
    m_off = F_SC + 48 * slot
    L = []
    e = lambda inst: L.append(f"    {inst}")
    for i in range(0, 8, 2):
        e(f"ldp {s[i]}, {s[i + 1]}, [sp, #{F_KSC + 4 * i}]")
    e(f"ldp {s[8]}, {s[9]}, [sp, #{F_IVT}]")
    e(f"ldp {s[10]}, {s[11]}, [sp, #{F_IVT + 8}]")
    e(f"ldr {s[14]}, [sp, #{F_SC_LEN + 4 * slot}]")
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
                if mx < 12:
                    e(f"ldr w23, [sp, #{m_off + 4 * mx}]")
                    e(f"add {a}, {a}, w23")
                e(f"eor {d}, {d}, {a}")
                e(f"ror {d}, {d}, #16")
                e(f"add {c}, {c}, {d}")
                e(f"eor {b}, {b}, {c}")
                e(f"ror {b}, {b}, #12")
                e(f"add {a}, {a}, {b}")
                if my < 12:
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


def emit_common_init(L, key_reg):
    """Initialize ROT8_TABLE (v31), IVT/IVVEC, and KSC/KVEC in the shared bottom stack."""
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
    e("dup v1.4s, w28")
    e(f"str q1, [sp, #{F_IVVEC + 80}]")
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


def emit_shared_subroutines():
    L = []
    # ---- Shared 11-lane p11 subroutine (preserves x0..x5, x24..x28, x29, x30, v31) ----
    L.append(".p2align 4")
    L.append("L_shared_p11_step:")
    neon = []
    neon.extend(neon_quad_r0_cols(0, False, F_MSG0, F_LEN0))
    neon.extend(neon_quad_r0_cols(16, True, F_MSG1, F_LEN1))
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
        scalar.extend(scalar_one_step(slot))
    L.extend(interleave(neon, scalar))
    L.append("    ret")

    # ---- Shared 4-lane Quad 0 subroutine (for otk48 Step 4 & Step 5) ----
    L.append(".p2align 4")
    L.append("L_shared_q4_step:")
    L.extend(neon_quad_r0_cols(0, False, F_MSG0, F_LEN0))
    for r in range(7):
        sched = SCHEDULE[r]
        halves = ((DIAGS, 8),) if r == 0 else ((COLS, 0), (DIAGS, 8))
        for quads, base in halves:
            L.extend(neon_quad_half_step(0, False, quads, sched, base, F_MSG0))
    for w in range(4):
        L.append(f"    eor v{w}.16b, v{w}.16b, v{8 + w}.16b")
    emit_transpose4x4(L, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11)
    L.append("    ret")

    # ---- Shared 1-lane scalar subroutine (slot 0 -> F_SC[0..16], for otk48 h=5) ----
    L.append(".p2align 4")
    L.append("L_shared_sc1_step:")
    L.extend(scalar_one_step(0))
    L.append("    ret")
    return L


def emit_fors_soa():
    sched_bytes = build_causal_schedule()
    L = [
        ".globl _blake3_servil_neon_fors_soa_16x10",
        ".globl blake3_servil_neon_fors_soa_16x10",
        ".p2align 4",
        "_blake3_servil_neon_fors_soa_16x10:",
        "blake3_servil_neon_fors_soa_16x10:",
    ]
    e = lambda inst: L.append(f"    {inst}")

    e(f"sub sp, sp, #{FORS_FRAME}")
    for i, r in enumerate(range(19, 31, 2)):
        e(f"stp x{r}, x{r + 1}, [sp, #{F_X19 + 16 * i}]")
    e(f"add x29, sp, #{F_X19 + 16 * 5}")
    for i, r in enumerate(range(8, 16, 2)):
        e(f"stp d{r}, d{r + 1}, [sp, #{F_D8 + 16 * i}]")

    e("mov x24, x0")
    e("mov x25, x6")
    e("mov w28, w5")

    e(f"add x7, sp, #{F_PFX}")
    e("ldp w8, w9, [x1, #0]")
    e("ldr w10, [x1, #8]")
    e("stp w8, w9, [x7, #0]")
    e("str w10, [x7, #8]")
    e("ldp w8, w9, [x2, #0]")
    e("ldr w10, [x2, #8]")
    e("stp w8, w9, [x7, #16]")
    e("str w10, [x7, #24]")

    e(f"add x7, sp, #{F_G}")
    e("ldp q0, q1, [x4, #0]")
    e("ldp q2, q3, [x4, #32]")
    e("stp q0, q1, [x7, #0]")
    e("stp q2, q3, [x7, #32]")

    emit_common_init(L, "x3")

    e("adr x26, L_fors_p11_sched")
    e("mov w27, #17")

    L.append("L_fors_p11_step:")
    e(f"add x1, sp, #{F_CUR}")
    e(f"add x2, sp, #{F_G}")
    e(f"add x3, sp, #{F_PFX}")
    e(f"add x4, sp, #{F_LANE_R}")
    e(f"add x19, sp, #{F_QBUF}")
    e("mov x0, #0")

    L.append("L_fors_pack_lane:")
    e("ldrb w5, [x26, x0]")
    e("cmp w5, #0xff")
    e("b.eq L_fors_pack_dummy")
    e("and w6, w5, #15")
    e("lsr w7, w5, #4")
    e("strb w6, [x4, x0]")

    e("cbnz w7, L_fors_pack_node")
    e("ldp w8, w9, [x3, #0]")
    e("ldr w10, [x3, #8]")
    e("ldr w11, [x2, x6, lsl #2]")
    e("add x17, x24, x6, lsl #4")
    e("ldr q0, [x17]")
    e("movi v1.16b, #0")
    e("mov w16, #32")
    e("b L_fors_store_lane")

    L.append("L_fors_pack_node:")
    e("sub w17, w7, #1")
    e("ldp w8, w9, [x3, #16]")
    e("ldr w10, [x3, #24]")
    e("orr w8, w8, w17, lsl #24")
    e("ldr w11, [x2, x6, lsl #2]")
    e("tst w11, #1")
    e("lsr w11, w11, #1")
    e("str w11, [x2, x6, lsl #2]")
    e("add x17, x1, x6, lsl #4")
    e("ldr q0, [x17]")
    e("lsl x17, x7, #8")
    e("add x17, x17, x6, lsl #4")
    e("add x17, x24, x17")
    e("ldr q1, [x17]")
    e("b.eq L_fors_noswap")
    e("mov v2.16b, v0.16b")
    e("mov v0.16b, v1.16b")
    e("mov v1.16b, v2.16b")
    L.append("L_fors_noswap:")
    e("mov w16, #48")
    e("b L_fors_store_lane")

    L.append("L_fors_pack_dummy:")
    e("mov w6, #16")
    e("strb w6, [x4, x0]")
    e("mov w8, #0")
    e("mov w9, #0")
    e("mov w10, #0")
    e("mov w11, #0")
    e("movi v0.16b, #0")
    e("movi v1.16b, #0")
    e("mov w16, #48")

    L.append("L_fors_store_lane:")
    e("cmp x0, #8")
    e("b.hs L_fors_store_scalar")
    e("and x6, x0, #3")
    e("lsr x7, x0, #2")
    e(f"add x17, sp, #{F_LEN0}")
    e("add x17, x17, x7, lsl #4")
    e("str w16, [x17, x6, lsl #2]")
    e(f"add x17, sp, #{F_MSG0}")
    e("mov x5, #192")
    e("madd x17, x7, x5, x17")
    e("add x17, x17, x6, lsl #2")
    e("str w8, [x17, #0]")
    e("str w9, [x17, #16]")
    e("str w10, [x17, #32]")
    e("str w11, [x17, #48]")
    # Store 16 B left (q0) & 16 B right (q1) into F_QBUF for fast NEON 4x4 transpose!
    e("add x17, x19, x6, lsl #4")
    e("str q0, [x17, #0]")
    e("str q1, [x17, #64]")
    e("cmp x6, #3")
    e("b.ne L_fors_pack_next")
    # Transpose 4x4 left (q0..q3) -> F_MSG{q} + 64..128, and 4x4 right -> + 128..192!
    e(f"add x17, sp, #{F_MSG0}")
    e("madd x17, x7, x5, x17")
    e("ldp q0, q1, [x19, #0]")
    e("ldp q2, q3, [x19, #32]")
    emit_transpose4x4(L, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11)
    e("stp q8, q9, [x17, #64]")
    e("stp q10, q11, [x17, #96]")
    e("ldp q0, q1, [x19, #64]")
    e("ldp q2, q3, [x19, #96]")
    emit_transpose4x4(L, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11)
    e("stp q8, q9, [x17, #128]")
    e("stp q10, q11, [x17, #160]")
    e("b L_fors_pack_next")

    L.append("L_fors_store_scalar:")
    e("sub x6, x0, #8")
    e(f"add x17, sp, #{F_SC_LEN}")
    e("str w16, [x17, x6, lsl #2]")
    e("mov x5, #48")
    e("mul x17, x6, x5")
    e("add x17, sp, x17")
    e("stp w8, w9, [x17, #0]")
    e("stp w10, w11, [x17, #8]")
    e("stp q0, q1, [x17, #16]")

    L.append("L_fors_pack_next:")
    e("add x0, x0, #1")
    e("cmp x0, #11")
    e("b.lo L_fors_pack_lane")

    # Call shared p11 compression body!
    e("bl L_shared_p11_step")

    # Scatter 11 digests to F_CUR[r] (x1 = F_CUR, x4 = F_LANE_R preserved across bl!)
    e(f"ldp q0, q1, [sp, #{F_MSG0}]")
    e(f"ldp q2, q3, [sp, #{F_MSG0 + 32}]")
    emit_transpose4x4(L, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11)
    for lane in range(4):
        e(f"ldrb w6, [x4, #{lane}]")
        e("add x7, x1, x6, lsl #4")
        e(f"str q{8 + lane}, [x7]")

    e(f"ldr q0, [sp, #{F_MSG1}]")
    e(f"ldr q1, [sp, #{F_MSG1 + 16}]")
    e(f"ldr q2, [sp, #{F_MSG1 + 32}]")
    e(f"ldr q3, [sp, #{F_MSG1 + 48}]")
    emit_transpose4x4(L, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11)
    for j in range(4):
        e(f"ldrb w6, [x4, #{4 + j}]")
        e("add x7, x1, x6, lsl #4")
        e(f"str q{8 + j}, [x7]")

    for s in range(3):
        e(f"ldrb w6, [x4, #{8 + s}]")
        e("add x7, x1, x6, lsl #4")
        e(f"ldr q0, [sp, #{F_SC + 48 * s}]")
        e("str q0, [x7]")

    e("add x26, x26, #11")
    e("subs w27, w27, #1")
    e("b.ne L_fors_p11_step")

    for off in range(0, 256, 32):
        e(f"ldp q0, q1, [x1, #{off}]")
        e(f"stp q0, q1, [x25, #{off}]")

    for i, r in enumerate(range(8, 16, 2)):
        e(f"ldp d{r}, d{r + 1}, [sp, #{F_D8 + 16 * i}]")
    for i, r in enumerate(range(19, 31, 2)):
        e(f"ldp x{r}, x{r + 1}, [sp, #{F_X19 + 16 * i}]")
    e(f"add sp, sp, #{FORS_FRAME}")
    e("ret")

    L.append(".p2align 4")
    L.append("L_fors_p11_sched:")
    for t in range(17):
        row = sched_bytes[11 * t : 11 * (t + 1)]
        L.append("    .byte " + ", ".join(f"0x{b:02x}" for b in row))
    return L


def emit_otk48():
    """Contiguous causal p11 + q4 + scalar WOTS_OTK L=48 Merkle folder:
      fn blake3_servil_neon_otk48_trunc16(
          endpoints: *const u8,   // x0: 48 * 16 B = 768 B
          prefix:    *const u32,  // x1: 3 x u32 (WOTS_OTK_NODE prefix, h=0 in byte 3)
          key:       *const u32,  // x2: 8 x u32
          rflags:    u32,         // w3: root flags
          out:       *mut u8,     // x4: 16 B WOTS public key
      )
    """
    L = [
        ".globl _blake3_servil_neon_otk48_trunc16",
        ".globl blake3_servil_neon_otk48_trunc16",
        ".p2align 4",
        "_blake3_servil_neon_otk48_trunc16:",
        "blake3_servil_neon_otk48_trunc16:",
    ]
    e = lambda inst: L.append(f"    {inst}")

    e(f"sub sp, sp, #{OTK_FRAME}")
    for i, r in enumerate(range(19, 31, 2)):
        e(f"stp x{r}, x{r + 1}, [sp, #{F_X19 + 16 * i}]")
    e(f"add x29, sp, #{F_X19 + 16 * 5}")
    for i, r in enumerate(range(8, 16, 2)):
        e(f"stp d{r}, d{r + 1}, [sp, #{F_D8 + 16 * i}]")

    # Persistent across bl L_shared_*:
    # x24 = endpoints, x25 = out, w26 = pfx[0], x27 = (pfx[1] | (pfx[2] << 32)), w28 = rflags, x5 = F_N base
    e("mov x24, x0")
    e("mov x25, x4")
    e("mov w28, w3")
    e("ldr w26, [x1, #0]")
    e("ldur x27, [x1, #4]")
    e("ldp w6, w7, [x1, #4]")

    # Pre-populate broadcast [pfx1_vec, pfx2_vec] at [x5, #736] and in_len = 48 in Q0/Q1/Sc0..2 ONCE!
    e(f"add x5, sp, #{OTK_N}")
    e("dup v0.4s, w6")
    e("dup v1.4s, w7")
    e("stp q0, q1, [x5, #736]")
    e("mov w6, #48")
    e("dup v2.4s, w6")
    e(f"stp q2, q2, [sp, #{F_LEN0}]")
    for s in range(3):
        e(f"str w6, [sp, #{F_SC_LEN + 4 * s}]")

    emit_common_init(L, "x2")

    def pack_quad(q_idx, items):
        """Pack 4 pairs `[(base_reg, byte_off, h, u), ...]` into F_MSG{q_idx} (m0, m3, m4..m11)."""
        msg = F_MSG0 if q_idx == 0 else F_MSG1
        hs = [it[2] for it in items]
        us = [it[3] for it in items]
        if len(set(hs)) == 1:
            h = hs[0]
            if h == 0:
                e("dup v0.4s, w26")
            else:
                e(f"mov w6, #{h}")
                e("orr w6, w26, w6, lsl #24")
                e("dup v0.4s, w6")
            e(f"str q0, [sp, #{msg}]")
        else:
            e(f"add x6, sp, #{msg}")
            for i, h in enumerate(hs):
                if h == 0:
                    e(f"str w26, [x6, #{4 * i}]")
                else:
                    e(f"mov w7, #{h}")
                    e("orr w7, w26, w7, lsl #24")
                    e(f"str w7, [x6, #{4 * i}]")
        e("ldp q0, q1, [x5, #736]")
        e(f"stp q0, q1, [sp, #{msg + 16}]")
        e(f"add x6, sp, #{msg + 48}")
        for i in range(0, 4, 2):
            e(f"mov w7, #{us[i]}")
            e(f"mov w8, #{us[i + 1]}")
            e(f"stp w7, w8, [x6, #{4 * i}]")
        for i, (base_reg, byte_off, _, _) in enumerate(items):
            e(f"ldp q{i}, q{4 + i}, [{base_reg}, #{byte_off}]")
        emit_transpose4x4(L, 0, 1, 2, 3, 8, 9, 10, 11, 12, 13, 14, 15)
        for w in range(4):
            e(f"str q{12 + w}, [sp, #{msg + 64 + 16 * w}]")
        emit_transpose4x4(L, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15)
        for w in range(4):
            e(f"str q{12 + w}, [sp, #{msg + 128 + 16 * w}]")

    def pack_scalars(items):
        """Pack up to 3 scalar pairs `[(base_reg, byte_off, h, u), ...]` into F_SC."""
        for s, (base_reg, byte_off, h, u) in enumerate(items):
            off = F_SC + 48 * s
            if h == 0:
                e(f"str w26, [sp, #{off}]")
            else:
                e(f"mov w6, #{h}")
                e("orr w6, w26, w6, lsl #24")
                e(f"str w6, [sp, #{off}]")
            e(f"stur x27, [sp, #{off + 4}]")
            e(f"mov w7, #{u}")
            e(f"str w7, [sp, #{off + 12}]")
            e(f"ldp q0, q1, [{base_reg}, #{byte_off}]")
            e(f"stp q0, q1, [sp, #{off + 16}]")

    def store_p11_to_fn(start_node, store_q1=True):
        """Inverse-transpose Quad 0 (and Quad 1 if store_q1) + copy 3 scalar digests contiguously to F_N[start_node..]."""
        base_off = start_node * 16
        e(f"ldp q0, q1, [sp, #{F_MSG0}]")
        e(f"ldp q2, q3, [sp, #{F_MSG0 + 32}]")
        emit_transpose4x4(L, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11)
        e(f"stp q8, q9, [x5, #{base_off}]")
        e(f"stp q10, q11, [x5, #{base_off + 32}]")
        if store_q1:
            e(f"ldr q0, [sp, #{F_MSG1}]")
            e(f"ldr q1, [sp, #{F_MSG1 + 16}]")
            e(f"ldr q2, [sp, #{F_MSG1 + 32}]")
            e(f"ldr q3, [sp, #{F_MSG1 + 48}]")
            emit_transpose4x4(L, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11)
            e(f"stp q8, q9, [x5, #{base_off + 64}]")
            e(f"stp q10, q11, [x5, #{base_off + 96}]")
            sc_off = base_off + 128
        else:
            sc_off = base_off + 64
        for s in range(3):
            e(f"ldr q0, [sp, #{F_SC + 48 * s}]")
            e(f"str q0, [x5, #{sc_off + 16 * s}]")

    # ---- Step 0: h=0 pairs 0..10 (endpoints[0..22]) -> F_N[0..11] ----
    pack_quad(0, [("x24", 32 * u, 0, u) for u in range(0, 4)])
    pack_quad(1, [("x24", 32 * u, 0, u) for u in range(4, 8)])
    pack_scalars([("x24", 32 * u, 0, u) for u in range(8, 11)])
    e("bl L_shared_p11_step")
    store_p11_to_fn(0, store_q1=True)

    # ---- Step 1: h=0 pairs 11..21 (endpoints[22..44]) -> F_N[11..22] ----
    pack_quad(0, [("x24", 32 * u, 0, u) for u in range(11, 15)])
    pack_quad(1, [("x24", 32 * u, 0, u) for u in range(15, 19)])
    pack_scalars([("x24", 32 * u, 0, u) for u in range(19, 22)])
    e("bl L_shared_p11_step")
    store_p11_to_fn(11, store_q1=True)

    # ---- Step 2: h=0 pairs 22..23 + h=1 pairs 0..8 -> F_N[22..33] ----
    pack_quad(0, [("x24", 32 * 22, 0, 22), ("x24", 32 * 23, 0, 23), ("x5", 0, 1, 0), ("x5", 32, 1, 1)])
    pack_quad(1, [("x5", 32 * u, 1, u) for u in range(2, 6)])
    pack_scalars([("x5", 32 * u, 1, u) for u in range(6, 9)])
    e("bl L_shared_p11_step")
    store_p11_to_fn(22, store_q1=True)

    # ---- Step 3: h=1 pairs 9..11 + h=2 pairs 0..3 -> F_N[33..40] (7 active lanes: Q0 + Sc0..2!) ----
    pack_quad(0, [("x5", 32 * 9, 1, 9), ("x5", 32 * 10, 1, 10), ("x5", 32 * 11, 1, 11), ("x5", 24 * 16, 2, 0)])
    pack_scalars([("x5", 24 * 16 + 32 * u, 2, u) for u in range(1, 4)])
    e("bl L_shared_p11_step")
    store_p11_to_fn(33, store_q1=False)

    # ---- Step 4: h=2 pairs 4..5 + h=3 pairs 0..1 -> F_N[40..44] (100% full 4-lane q4!) ----
    pack_quad(0, [
        ("x5", 32 * 16, 2, 4),
        ("x5", 34 * 16, 2, 5),
        ("x5", 36 * 16, 3, 0),
        ("x5", 38 * 16, 3, 1),
    ])
    e("bl L_shared_q4_step")
    e(f"stp q8, q9, [x5, #{40 * 16}]")
    e(f"stp q10, q11, [x5, #{42 * 16}]")

    # ---- Step 5: h=4 u=0 (F_N[42..44] -> F_N[44] left!) || h=3 u=2 (F_N[40..42] -> F_N[45] right!) ----
    pack_quad(0, [
        ("x5", 42 * 16, 4, 0),
        ("x5", 40 * 16, 3, 2),
        ("x5", 40 * 16, 3, 2),
        ("x5", 40 * 16, 3, 2),
    ])
    e("bl L_shared_q4_step")
    e(f"stp q8, q9, [x5, #{44 * 16}]")

    # ---- Step 6: h=5 u=0 from (F_N[44] = h4[0], F_N[45] = h3[2]) -> out [x25]! ----
    pack_scalars([("x5", 44 * 16, 5, 0)])
    e("bl L_shared_sc1_step")
    e(f"ldr q0, [sp, #{F_SC}]")
    e("str q0, [x25]")

    for i, r in enumerate(range(8, 16, 2)):
        e(f"ldp d{r}, d{r + 1}, [sp, #{F_D8 + 16 * i}]")
    for i, r in enumerate(range(19, 31, 2)):
        e(f"ldp x{r}, x{r + 1}, [sp, #{F_X19 + 16 * i}]")
    e(f"add sp, sp, #{OTK_FRAME}")
    e("ret")
    return L


def emit_file():
    L = [
        "/* Generated by tools/gen_fors_neon.py -- do not edit by hand. */",
        ".text",
    ]
    L.extend(emit_shared_subroutines())
    L.append("")
    L.extend(emit_fors_soa())
    L.append("")
    L.extend(emit_otk48())
    L.append("")
    L.append("#if defined(__ELF__) && defined(__linux__)")
    L.append('.section .note.GNU-stack,"",@progbits')
    L.append("#endif")
    return "\n".join(L) + "\n"


if __name__ == "__main__":
    print(emit_file(), end="")
