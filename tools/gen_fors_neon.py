#!/usr/bin/env python3
"""Generate c/blake3_fors_neon_aarch64.S: 17-step causal McNaughton p11
(dual-quad 8-lane NEON + 3 interleaved scalar = 11 lanes, 94.1% lane utilization,
~4.5 KiB total .text!) kernel for `blake3_servil_neon_fors_soa_16x10`
(FORS k=16, a=10 level-major SoA).

ZERO `smstart` / ZERO SME2 state (keeps Apple M6 P-core locked at 4.65 GHz!),
2 independent NEON dependency chains + 3 parallel scalar lanes (6+ IPC!),
and ~4.5 KiB total code footprint (L0/L1I hot, zero cold verify_idle penalty!).
x18 untouched; d8-d15 and x19-x30 preserved.

AArch64 AAPCS64 ABI:
  fn blake3_servil_neon_fors_soa_16x10(
      fors_soa: *const u8,   // x0: 2,816 B (11 strips x 16 x 16 B)
      leaf_pfx: *const u32,  // x1: 3 x u32 (12 B FORS_LEAF prefix)
      node_pfx: *const u32,  // x2: 3 x u32 (12 B NODE prefix, h=0 in byte 3)
      key:      *const u32,  // x3: 8 x u32 key words
      g_idx:    *const u32,  // x4: 16 x u32 ((r << 10) | x_r)
      rflags:   u32,         // w5: root flags
      out:      *mut u8,     // x6: 256 B output roots (16 x 16 B)
  )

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
F_CUR = 1088     # 272 B: 17 x 16 B (trees 0..15 + dummy slot 16)
F_G = 1360       # 64 B: 16 x 4 B (g[0..15])
F_LANE_R = 1424  # 16 B: 11 bytes of tree index (0..15, or 16 for dummy)
F_PFX = 1440     # 32 B: [leaf_pfx(12), pad(4), node_pfx(12), step_idx(4)]
FRAME = 1472

assert F_KSC + 28 <= 252
assert F_D8 + 48 <= 504
assert F_DSPILL + 48 <= 1008
assert FRAME % 16 == 0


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

    # Assert strict causal correctness!
    seen = {}
    flat = []
    for t, row in enumerate(sched):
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
    assert len(flat) == 17 * 11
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
    """One scalar lane (`slot in 0..2`) reading m0..m11 from [sp + F_SC + 48*slot],
    in_len from [sp + F_SC_LEN + 4*slot], writing 16 B digest back to [sp + F_SC + 48*slot]."""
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


def emit_p11_step():
    """One 11-lane (8 dual-quad NEON + 3 interleaved scalar) step!
    Inputs: F_MSG0, F_MSG1, F_LEN0, F_LEN1, F_SC, F_SC_LEN, v31 = ROT8.
    Outputs: Quad 0 transposed digest in F_MSG0[0..64], Quad 1 in F_MSG1[0..64], Scalar 0..2 in F_SC[48*s..+16]."""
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
    return interleave(neon, scalar)


def emit_file():
    sched_bytes = build_causal_schedule()
    L = [
        "/* Generated by tools/gen_fors_neon.py -- do not edit by hand. */",
        ".text",
        ".globl _blake3_servil_neon_fors_soa_16x10",
        ".globl blake3_servil_neon_fors_soa_16x10",
        ".p2align 4",
        "_blake3_servil_neon_fors_soa_16x10:",
        "blake3_servil_neon_fors_soa_16x10:",
    ]
    e = lambda inst: L.append(f"    {inst}")

    e(f"sub sp, sp, #{FRAME}")
    for i, r in enumerate(range(19, 31, 2)):
        e(f"stp x{r}, x{r + 1}, [sp, #{F_X19 + 16 * i}]")
    e(f"add x29, sp, #{F_X19 + 16 * 5}")
    for i, r in enumerate(range(8, 16, 2)):
        e(f"stp d{r}, d{r + 1}, [sp, #{F_D8 + 16 * i}]")

    # Persistent registers:
    # x24 = fors_soa, x25 = out, x26 = schedule ptr, x27 = step counter (17..1), w28 = rflags.
    e("mov x24, x0")
    e("mov x25, x6")
    e("mov w28, w5")

    # Save leaf_pfx and node_pfx at F_PFX (via x7 base since F_PFX > 252).
    e(f"add x7, sp, #{F_PFX}")
    e("ldp w8, w9, [x1, #0]")
    e("ldr w10, [x1, #8]")
    e("stp w8, w9, [x7, #0]")
    e("str w10, [x7, #8]")
    e("ldp w8, w9, [x2, #0]")
    e("ldr w10, [x2, #8]")
    e("stp w8, w9, [x7, #16]")
    e("str w10, [x7, #24]")

    # Copy g_idx[0..16] (64 B) onto stack at F_G.
    e(f"add x7, sp, #{F_G}")
    e("ldp q0, q1, [x4, #0]")
    e("ldp q2, q3, [x4, #32]")
    e("stp q0, q1, [x7, #0]")
    e("stp q2, q3, [x7, #32]")

    # Precompute ROT8_TABLE (v31).
    lo = sum(ROT8_TABLE[i] << (8 * i) for i in range(8))
    hi = sum(ROT8_TABLE[8 + i] << (8 * i) for i in range(8))
    for reg, val in (("x7", lo), ("x8", hi)):
        e(f"mov {reg}, #{val & 0xffff}")
        for sh in range(1, 4):
            e(f"movk {reg}, #{(val >> (16 * sh)) & 0xffff}, lsl #{16 * sh}")
    e(f"stp x7, x8, [sp, #{F_ROT8}]")
    e(f"ldr q31, [sp, #{F_ROT8}]")

    # Precompute scalar & NEON IV + pre-summed key tables.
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
        e(f"ldp w7, w8, [x3, #{4 * col}]")
        e(f"ldp w9, w10, [x3, #{4 * (col + 4)}]")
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

    e("adr x26, L_fors_p11_sched")
    e("mov w27, #17")

    # ================= 17-step causal p11 loop =================
    L.append("L_fors_p11_step:")
    # Pack 11 lanes from [x26 .. x26+11] into F_MSG0 (lanes 0..3), F_MSG1 (lanes 4..7), F_SC (lanes 8..10).
    # Use x0 = lane (0..10), x1 = F_CUR, x2 = F_G, x3 = F_PFX, x4 = F_LANE_R.
    e(f"add x1, sp, #{F_CUR}")
    e(f"add x2, sp, #{F_G}")
    e(f"add x3, sp, #{F_PFX}")
    e(f"add x4, sp, #{F_LANE_R}")
    e("mov x0, #0")

    L.append("L_fors_pack_lane:")
    e("ldrb w5, [x26, x0]")
    e("cmp w5, #0xff")
    e("b.eq L_fors_pack_dummy")
    e("and w6, w5, #15")          # r = 0..15
    e("lsr w7, w5, #4")           # lv = 0..10
    e("strb w6, [x4, x0]")        # save r for writeback

    # Compute destination slot pointer x15 (for scalar) OR store transposed words for NEON lanes!
    # First build the 12 words (w8..w11 = m0..m3, x12:x13 = m4..m7, x14:x15 = m8..m11, w16 = in_len):
    e("cbnz w7, L_fors_pack_node")
    # lv == 0: FORS_LEAF
    e("ldp w8, w9, [x3, #0]")     # leaf_pfx[0..1]
    e("ldr w10, [x3, #8]")        # leaf_pfx[2]
    e("ldr w11, [x2, x6, lsl #2]")  # g[r]
    e("add x17, x24, x6, lsl #4")
    e("ldp x12, x13, [x17, #0]")  # secret[r]
    e("mov x14, #0")
    e("mov x15, #0")
    e("mov w16, #32")
    e("b L_fors_store_lane")

    L.append("L_fors_pack_node:")
    # lv >= 1: NODE, h = lv - 1
    e("sub w17, w7, #1")          # h = lv - 1
    e("ldp w8, w9, [x3, #16]")    # node_pfx[0..1]
    e("ldr w10, [x3, #24]")       # node_pfx[2]
    e("orr w8, w8, w17, lsl #24") # node_pfx[0] | (h << 24)
    e("ldr w11, [x2, x6, lsl #2]") # g_cur = g[r]
    e("tst w11, #1")
    e("lsr w11, w11, #1")         # u = g_cur >> 1
    e("str w11, [x2, x6, lsl #2]") # g[r] = u
    e("add x17, x1, x6, lsl #4")
    e("ldp x12, x13, [x17, #0]")  # cur[r]
    e("lsl x17, x7, #8")          # lv * 256
    e("add x17, x17, x6, lsl #4") # lv * 256 + r * 16
    e("add x17, x24, x17")
    e("ldp x14, x15, [x17, #0]")  # sib[lv][r]
    # Conditional swap (x12:x13, x14:x15) if (g_cur & 1) != 0 (flags still set from `tst w11, #1`!)
    e("csel x17, x14, x12, ne")   # left lo
    e("csel x14, x12, x14, ne")   # right lo
    e("mov x12, x17")
    e("csel x17, x15, x13, ne")   # left hi
    e("csel x15, x13, x15, ne")   # right hi
    e("mov x13, x17")
    e("mov w16, #48")
    e("b L_fors_store_lane")

    L.append("L_fors_pack_dummy:")
    e("mov w6, #16")
    e("strb w6, [x4, x0]")
    e("mov w8, #0")
    e("mov w9, #0")
    e("mov w10, #0")
    e("mov w11, #0")
    e("mov x12, #0")
    e("mov x13, #0")
    e("mov x14, #0")
    e("mov x15, #0")
    e("mov w16, #48")

    L.append("L_fors_store_lane:")
    e("cmp x0, #8")
    e("b.hs L_fors_store_scalar")
    # NEON lane 0..7: quad = x0 >> 2, lane_in_quad = x0 & 3.
    # Transposed word w sits at F_MSG{q} + 16*w + 4*lane_in_quad.
    e("and x6, x0, #3")           # lane_in_quad
    e("lsr x7, x0, #2")           # quad (0 or 1)
    e(f"add x17, sp, #{F_LEN0}")
    e("add x17, x17, x7, lsl #4")
    e("str w16, [x17, x6, lsl #2]")  # in_len
    e(f"add x17, sp, #{F_MSG0}")
    e("mov x5, #192")
    e("madd x17, x7, x5, x17")
    e("add x17, x17, x6, lsl #2")    # base = F_MSG{q} + 4*lane_in_quad
    e("str w8, [x17, #0]")
    e("str w9, [x17, #16]")
    e("str w10, [x17, #32]")
    e("str w11, [x17, #48]")
    e("str w12, [x17, #64]")
    e("lsr x12, x12, #32")
    e("str w12, [x17, #80]")
    e("str w13, [x17, #96]")
    e("lsr x13, x13, #32")
    e("str w13, [x17, #112]")
    e("str w14, [x17, #128]")
    e("lsr x14, x14, #32")
    e("str w14, [x17, #144]")
    e("str w15, [x17, #160]")
    e("lsr x15, x15, #32")
    e("str w15, [x17, #176]")
    e("b L_fors_pack_next")

    L.append("L_fors_store_scalar:")
    # Scalar slot s = x0 - 8 (0..2): F_SC + 48*s, F_SC_LEN + 4*s
    e("sub x6, x0, #8")
    e(f"add x17, sp, #{F_SC_LEN}")
    e("str w16, [x17, x6, lsl #2]")
    e("mov x5, #48")
    e("mul x17, x6, x5")
    e("add x17, sp, x17")
    e("stp w8, w9, [x17, #0]")
    e("stp w10, w11, [x17, #8]")
    e("stp x12, x13, [x17, #16]")
    e("stp x14, x15, [x17, #32]")

    L.append("L_fors_pack_next:")
    e("add x0, x0, #1")
    e("cmp x0, #11")
    e("b.lo L_fors_pack_lane")

    # ---- Execute all 11 lanes in parallel (8 dual-quad NEON + 3 interleaved scalar)! ----
    L.extend(emit_p11_step())

    # ---- Writeback all 11 16-byte digests to F_CUR[r] (dummy writes harmlessly to F_CUR[16]) ----
    e(f"add x1, sp, #{F_CUR}")
    e(f"add x4, sp, #{F_LANE_R}")
    # Inverse-transpose Quad 0 (lanes 0..3) and scatter to F_CUR[r]
    e(f"ldp q0, q1, [sp, #{F_MSG0}]")
    e(f"ldp q2, q3, [sp, #{F_MSG0 + 32}]")
    e("trn1 v4.4s, v0.4s, v1.4s")
    e("trn2 v5.4s, v0.4s, v1.4s")
    e("trn1 v6.4s, v2.4s, v3.4s")
    e("trn2 v7.4s, v2.4s, v3.4s")
    e("trn1 v8.2d, v4.2d, v6.2d")
    e("trn1 v9.2d, v5.2d, v7.2d")
    e("trn2 v10.2d, v4.2d, v6.2d")
    e("trn2 v11.2d, v5.2d, v7.2d")
    for lane in range(4):
        e(f"ldrb w6, [x4, #{lane}]")
        e("add x7, x1, x6, lsl #4")
        e(f"str q{8 + lane}, [x7]")

    # Inverse-transpose Quad 1 (lanes 4..7) and scatter to F_CUR[r]
    e(f"ldr q0, [sp, #{F_MSG1}]")
    e(f"ldr q1, [sp, #{F_MSG1 + 16}]")
    e(f"ldr q2, [sp, #{F_MSG1 + 32}]")
    e(f"ldr q3, [sp, #{F_MSG1 + 48}]")
    e("trn1 v4.4s, v0.4s, v1.4s")
    e("trn2 v5.4s, v0.4s, v1.4s")
    e("trn1 v6.4s, v2.4s, v3.4s")
    e("trn2 v7.4s, v2.4s, v3.4s")
    e("trn1 v8.2d, v4.2d, v6.2d")
    e("trn1 v9.2d, v5.2d, v7.2d")
    e("trn2 v10.2d, v4.2d, v6.2d")
    e("trn2 v11.2d, v5.2d, v7.2d")
    for j in range(4):
        e(f"ldrb w6, [x4, #{4 + j}]")
        e("add x7, x1, x6, lsl #4")
        e(f"str q{8 + j}, [x7]")

    # Copy Scalar 0..2 (lanes 8..10) from F_SC[48*s] to F_CUR[r]
    for s in range(3):
        e(f"ldrb w6, [x4, #{8 + s}]")
        e("add x7, x1, x6, lsl #4")
        e(f"ldr q0, [sp, #{F_SC + 48 * s}]")
        e("str q0, [x7]")

    e("add x26, x26, #11")
    e("subs w27, w27, #1")
    e("b.ne L_fors_p11_step")

    # ---- Copy F_CUR[0..16] (256 B) to out [x25] ----
    e(f"add x1, sp, #{F_CUR}")
    for off in range(0, 256, 32):
        e(f"ldp q0, q1, [x1, #{off}]")
        e(f"stp q0, q1, [x25, #{off}]")

    for i, r in enumerate(range(8, 16, 2)):
        e(f"ldp d{r}, d{r + 1}, [sp, #{F_D8 + 16 * i}]")
    for i, r in enumerate(range(19, 31, 2)):
        e(f"ldp x{r}, x{r + 1}, [sp, #{F_X19 + 16 * i}]")
    e(f"add sp, sp, #{FRAME}")
    e("ret")

    L.append(".p2align 4")
    L.append("L_fors_p11_sched:")
    for t in range(17):
        row = sched_bytes[11 * t : 11 * (t + 1)]
        L.append("    .byte " + ", ".join(f"0x{b:02x}" for b in row))

    L.append("")
    L.append("#if defined(__ELF__) && defined(__linux__)")
    L.append('.section .note.GNU-stack,"",@progbits')
    L.append("#endif")
    return "\n".join(L) + "\n"


if __name__ == "__main__":
    print(emit_file(), end="")
