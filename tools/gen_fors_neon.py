#!/usr/bin/env python3
"""Generate c/blake3_fors_neon_aarch64.S: 100% on-core AArch64 NEON (3 zero-spill
quads = 12 lanes) + 4 interleaved scalar integer lanes = 16 lanes in ONE pass
for `blake3_servil_neon_fors_soa_16x10` (FORS k=16, a=10 level-major SoA).

ZERO `smstart` / ZERO SME2 state (keeps Apple M6 P-core locked at 4.63 GHz!),
ZERO register spills inside all 7 BLAKE3 rounds of every NEON quad, ZERO
intermediate b32/b48 staging buffers, and 1:1 NEON/ALU interleaving.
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

# Scalar BLAKE3 state registers (16 GPRs, skipping x18!).
SC_REGS = [f"w{i}" for i in list(range(6, 18)) + list(range(19, 23))]

# Stack frame layout (all offsets 16-byte aligned and within immediate range):
F_KSC = 0        # 32 B: scalar [k0+k4..k3+k7, k4..k7]  (<= 252 for ldp/stp w)
F_IV = 32        # 16 B: scalar [IV0..IV3]
F_PFX = 48       # 16 B: scalar [m0, m1, m2, h_rem]
F_SC_MSG = 64    # 32 B: current scalar lane's m4..m11 ([left(16), right(16)])
F_G = 96         # 64 B: g[0..16] (16 x u32: quads 0..2 at +0/+16/+32, scalar 12..15 at +48)
F_SC_CUR = 160   # 64 B: scalar lanes 12..15 linear 16 B states (max off 216 <= 252!)
F_ROT8 = 224     # 16 B: ROT8_TABLE
F_ONE = 240      # 16 B: [1, 1, 1, 1]
F_X19 = 256      # 96 B: x19..x30
F_D8 = 352       # 64 B: d8..d15
F_KVEC = 416     # 128 B: NEON [k0+k4..k3+k7, k4..k7] (8 x q)
F_IVVEC = 544    # 96 B: NEON [IV0..IV3, in_len, rflags] (6 x q)
F_CUR_Q = 640    # 192 B: cur quads 0..2 transposed at +0/+64/+128 (max off 800 <= 1008!)
FRAME = 832

assert F_SC_CUR + 56 <= 252
assert F_D8 + 48 <= 504
assert F_CUR_Q + 192 == FRAME and FRAME % 16 == 0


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


def neon_transpose4x4(a, b, c, d, t0, t1, t2, t3):
    return [
        f"    trn1 {t0}.4s, {a}.4s, {b}.4s",
        f"    trn2 {t1}.4s, {a}.4s, {b}.4s",
        f"    trn1 {t2}.4s, {c}.4s, {d}.4s",
        f"    trn2 {t3}.4s, {c}.4s, {d}.4s",
        f"    trn1 {a}.2d, {t0}.2d, {t2}.2d",
        f"    trn1 {b}.2d, {t1}.2d, {t3}.2d",
        f"    trn2 {c}.2d, {t0}.2d, {t2}.2d",
        f"    trn2 {d}.2d, {t1}.2d, {t3}.2d",
    ]


def neon_quad_compress(nwords):
    """Emit zero-spill 7-round 4-lane NEON BLAKE3 compression.
    Inputs: m[0..nwords-1] already resident in v16..v{16+nwords-1}, v31 = ROT8.
    Outputs: trunc16 digest in v20..v23 (`v0..3 ^ v8..11`)."""
    L = []
    e = lambda inst: L.append(f"    {inst}")

    # Round 0 Columns: load pre-summed F_KVEC / F_IVVEC (eliminates initial add a,b and d=0^a).
    e(f"ldp q0, q1, [sp, #{F_KVEC}]")
    e(f"ldp q2, q3, [sp, #{F_KVEC + 32}]")
    e(f"ldp q4, q5, [sp, #{F_KVEC + 64}]")
    e(f"ldp q6, q7, [sp, #{F_KVEC + 96}]")
    e(f"ldp q8, q9, [sp, #{F_IVVEC}]")
    e(f"ldp q10, q11, [sp, #{F_IVVEC + 32}]")
    e(f"ldp q14, q15, [sp, #{F_IVVEC + 64}]")

    for col in range(4):
        e(f"add v{col}.4s, v{col}.4s, v{16 + 2 * col}.4s")
    e("rev32 v12.8h, v0.8h")
    e("rev32 v13.8h, v1.8h")
    e("eor v14.16b, v14.16b, v2.16b")
    e("eor v15.16b, v15.16b, v3.16b")
    e("rev32 v14.8h, v14.8h")
    e("rev32 v15.8h, v15.8h")
    for col in range(4):
        e(f"add v{8 + col}.4s, v{8 + col}.4s, v{12 + col}.4s")
    for col in range(4):
        e(f"eor v{4 + col}.16b, v{4 + col}.16b, v{8 + col}.16b")
    home = [f"v{4 + col}" for col in range(4)]
    at, spare = list(home), "v30"
    for j in range(4):
        e(f"shl {spare}.4s, {at[j]}.4s, #20")
        e(f"sri {spare}.4s, {at[j]}.4s, #12")
        at[j], spare = spare, at[j]
    for col in range(4):
        e(f"add v{col}.4s, v{col}.4s, v{16 + 2 * col + 1}.4s")
    for j in range(4):
        e(f"add v{j}.4s, v{j}.4s, {at[j]}.4s")
    for col in range(4):
        e(f"eor v{12 + col}.16b, v{12 + col}.16b, v{col}.16b")
    for col in range(4):
        e(f"tbl v{12 + col}.16b, {{v{12 + col}.16b}}, v31.16b")
    for col in range(4):
        e(f"add v{8 + col}.4s, v{8 + col}.4s, v{12 + col}.4s")
    for j in range(4):
        e(f"eor {at[j]}.16b, {at[j]}.16b, v{8 + j}.16b")
    for j in reversed(range(4)):
        e(f"shl {spare}.4s, {at[j]}.4s, #25")
        e(f"sri {spare}.4s, {at[j]}.4s, #7")
        at[j], spare = spare, at[j]
    assert at == home and spare == "v30"

    # Remaining half-rounds: r=0 DIAGS, then r=1..6 COLS & DIAGS.
    for r in range(7):
        sched = SCHEDULE[r]
        halves = ((DIAGS, 8),) if r == 0 else ((COLS, 0), (DIAGS, 8))
        for quads, base in halves:
            cols = [(f"v{ai}", f"v{bi}", f"v{ci}", f"v{di}", sched[base + k], sched[base + k + 1])
                    for (ai, bi, ci, di), k in zip(quads, range(0, 8, 2))]
            home = [b for _, b, _, _, _, _ in cols]
            at, spare = list(home), "v30"
            for a, _, _, _, mx, _ in cols:
                if mx < nwords:
                    e(f"add {a}.4s, {a}.4s, v{16 + mx}.4s")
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
                if my < nwords:
                    e(f"add {a}.4s, {a}.4s, v{16 + my}.4s")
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

    for w in range(4):
        e(f"eor v{20 + w}.16b, v{w}.16b, v{8 + w}.16b")
    return L


def scalar_lane_step(lane_idx, is_leaf):
    """Emit one scalar FORS lane (`lane_idx in 12..15`) completely disjoint from
    NEON registers (`v0..v31`)! Uses GPRs `w6..w17, w19..w22` for BLAKE3 state
    and `x0..x5, x23` as scratch (`x18` untouched, `x25` = strip ptr, `w28` = rflags)."""
    s = SC_REGS
    nwords = 8 if is_leaf else 12
    in_bytes = 32 if is_leaf else 48
    cur_off = F_SC_CUR + 16 * (lane_idx - 12)
    g_off = F_G + 4 * lane_idx
    strip_off = 16 * lane_idx

    L = []
    e = lambda inst: L.append(f"    {inst}")

    # Load m3 (`g` for leaf; `u = g >> 1` for node) into w4, and stage m4..m{nwords-1} at F_SC_MSG.
    if is_leaf:
        e(f"ldr w4, [sp, #{g_off}]")
        e(f"ldp x0, x1, [x25, #{strip_off}]")
        e(f"stp x0, x1, [sp, #{F_SC_MSG}]")
    else:
        e(f"ldr w4, [sp, #{g_off}]")
        e(f"ldp x0, x1, [sp, #{cur_off}]")
        e(f"ldp x2, x3, [x25, #{strip_off}]")
        e("tst w4, #1")
        e("lsr w4, w4, #1")
        e(f"str w4, [sp, #{g_off}]")
        # Branchless csel swap of (x0:x1 = cur) and (x2:x3 = sib) -> left = (x5:x23)?
        # We have x0, x1, x2, x3, x5, x23 free:
        e("csel x5, x2, x0, ne")      # left lo
        e("csel x23, x3, x1, ne")     # left hi
        e("stp x5, x23, [sp, #" + str(F_SC_MSG) + "]")
        e("csel x5, x0, x2, ne")      # right lo
        e("csel x23, x1, x3, ne")     # right hi
        e("stp x5, x23, [sp, #" + str(F_SC_MSG + 16) + "]")

    # Load pre-summed F_KSC, F_IV, and (0, 0, in_bytes, rflags).
    for i in range(0, 8, 2):
        e(f"ldp {s[i]}, {s[i + 1]}, [sp, #{F_KSC + 4 * i}]")
    e(f"ldp {s[8]}, {s[9]}, [sp, #{F_IV}]")
    e(f"ldp {s[10]}, {s[11]}, [sp, #{F_IV + 8}]")
    e(f"mov {s[14]}, #{in_bytes}")
    e(f"mov {s[15]}, w28")

    def load_word(word):
        if word < 3:
            e(f"ldr w23, [sp, #{F_PFX + 4 * word}]")
            return "w23"
        if word == 3:
            return "w4"
        e(f"ldr w23, [sp, #{F_SC_MSG + 4 * (word - 4)}]")
        return "w23"

    # Round 0 Columns (d12 = d13 = 0, a already holds k[c] + k[c+4]):
    for col in range(4):
        a, b, c, d = s[col], s[col + 4], s[col + 8], s[col + 12]
        wreg = load_word(2 * col)
        e(f"add {a}, {a}, {wreg}")
        if col < 2:
            e(f"ror {d}, {a}, #16")
        else:
            e(f"eor {d}, {d}, {a}")
            e(f"ror {d}, {d}, #16")
        e(f"add {c}, {c}, {d}")
        e(f"eor {b}, {b}, {c}")
        e(f"ror {b}, {b}, #12")
        wreg = load_word(2 * col + 1)
        e(f"add {a}, {a}, {b}")
        e(f"add {a}, {a}, {wreg}")
        e(f"eor {d}, {d}, {a}")
        e(f"ror {d}, {d}, #8")
        e(f"add {c}, {c}, {d}")
        e(f"eor {b}, {b}, {c}")
        e(f"ror {b}, {b}, #7")

    # Remaining half-rounds: r=0 DIAGS, then r=1..6 COLS & DIAGS.
    for r in range(7):
        sched = SCHEDULE[r]
        halves = ((DIAGS, 8),) if r == 0 else ((COLS, 0), (DIAGS, 8))
        for quads, base in halves:
            for (ai, bi, ci, di), k in zip(quads, range(0, 8, 2)):
                a, b, c, d = s[ai], s[bi], s[ci], s[di]
                mx, my = sched[base + k], sched[base + k + 1]
                e(f"add {a}, {a}, {b}")
                if mx < nwords:
                    wreg = load_word(mx)
                    e(f"add {a}, {a}, {wreg}")
                e(f"eor {d}, {d}, {a}")
                e(f"ror {d}, {d}, #16")
                e(f"add {c}, {c}, {d}")
                e(f"eor {b}, {b}, {c}")
                e(f"ror {b}, {b}, #12")
                e(f"add {a}, {a}, {b}")
                if my < nwords:
                    wreg = load_word(my)
                    e(f"add {a}, {a}, {wreg}")
                e(f"eor {d}, {d}, {a}")
                e(f"ror {d}, {d}, #8")
                e(f"add {c}, {c}, {d}")
                e(f"eor {b}, {b}, {c}")
                e(f"ror {b}, {b}, #7")

    for w in range(4):
        e(f"eor {s[w]}, {s[w]}, {s[8 + w]}")
    e(f"stp {s[0]}, {s[1]}, [sp, #{cur_off}]")
    e(f"stp {s[2]}, {s[3]}, [sp, #{cur_off + 8}]")
    return L


def neon_level_body(is_leaf):
    """Emit all 3 NEON quads (`q = 0, 1, 2` = trees 0..11) for one FORS level."""
    L = []
    e = lambda inst: L.append(f"    {inst}")
    nwords = 8 if is_leaf else 12
    # Load broadcast m0, m1, m2 once for all 3 quads!
    e(f"ld1r {{v16.4s}}, [sp, #{F_PFX}]" if False else f"ldr w29, [sp, #{F_PFX}]")
    # Wait: NEVER touch GPRs inside neon_level_body so it is 100% register-disjoint from scalar_lane_step!
    # Use `ldr s16, [sp, #F_PFX]; dup v16.4s, v16.s[0]` -> PURE NEON, ZERO GPRs!
    L.pop()
    e(f"ldr s16, [sp, #{F_PFX}]")
    e("dup v16.4s, v16.s[0]")
    e(f"ldr s17, [sp, #{F_PFX + 4}]")
    e("dup v17.4s, v17.s[0]")
    e(f"ldr s18, [sp, #{F_PFX + 8}]")
    e("dup v18.4s, v18.s[0]")

    for q in range(3):
        strip_off = 64 * q
        cur_off = F_CUR_Q + 64 * q
        g_off = F_G + 16 * q
        if is_leaf:
            e(f"ldr q19, [sp, #{g_off}]")
            e(f"ldp q20, q21, [x25, #{strip_off}]")
            e(f"ldp q22, q23, [x25, #{strip_off + 32}]")
            L.extend(neon_transpose4x4("v20", "v21", "v22", "v23", "v0", "v1", "v2", "v3"))
        else:
            e(f"ldr q19, [sp, #{g_off}]")
            e(f"ldr q28, [sp, #{F_ONE}]")
            e("cmtst v28.4s, v19.4s, v28.4s")
            e("ushr v19.4s, v19.4s, #1")
            e(f"str q19, [sp, #{g_off}]")
            e(f"ldp q20, q21, [sp, #{cur_off}]")
            e(f"ldp q22, q23, [sp, #{cur_off + 32}]")
            e(f"ldp q24, q25, [x25, #{strip_off}]")
            e(f"ldp q26, q27, [x25, #{strip_off + 32}]")
            L.extend(neon_transpose4x4("v24", "v25", "v26", "v27", "v0", "v1", "v2", "v3"))
            for w in range(4):
                e(f"eor v29.16b, v{20 + w}.16b, v{24 + w}.16b")
                e(f"and v29.16b, v29.16b, v28.16b")
                e(f"eor v{20 + w}.16b, v{20 + w}.16b, v29.16b")
                e(f"eor v{24 + w}.16b, v{24 + w}.16b, v29.16b")

        L.extend(neon_quad_compress(nwords))
        e(f"stp q20, q21, [sp, #{cur_off}]")
        e(f"stp q22, q23, [sp, #{cur_off + 32}]")
    return L


def emit_file():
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

    # Persistent registers: x25 = fors_soa strip ptr, x26 = out, x27 = node_pfx, w28 = rflags.
    e("mov x25, x0")
    e("mov x26, x6")
    e("mov x27, x2")
    e("mov w28, w5")

    # Copy g_idx[0..16] (64 B) onto stack at F_G.
    e("ldp q0, q1, [x4, #0]")
    e("ldp q2, q3, [x4, #32]")
    e(f"stp q0, q1, [sp, #{F_G}]")
    e(f"stp q2, q3, [sp, #{F_G + 32}]")

    # Precompute ROT8_TABLE (v31) and ONE vector (F_ONE).
    lo = sum(ROT8_TABLE[i] << (8 * i) for i in range(8))
    hi = sum(ROT8_TABLE[8 + i] << (8 * i) for i in range(8))
    for reg, val in (("x7", lo), ("x8", hi)):
        e(f"mov {reg}, #{val & 0xffff}")
        for sh in range(1, 4):
            e(f"movk {reg}, #{(val >> (16 * sh)) & 0xffff}, lsl #{16 * sh}")
    e(f"stp x7, x8, [sp, #{F_ROT8}]")
    e(f"ldr q31, [sp, #{F_ROT8}]")
    e("mov w7, #1")
    e("dup v0.4s, w7")
    e(f"str q0, [sp, #{F_ONE}]")

    # Precompute scalar & NEON IV + pre-summed key tables.
    for i in range(0, 4, 2):
        e(f"mov w7, #{IV[i] & 0xffff}")
        e(f"movk w7, #{IV[i] >> 16}, lsl #16")
        e(f"mov w8, #{IV[i + 1] & 0xffff}")
        e(f"movk w8, #{IV[i + 1] >> 16}, lsl #16")
        e(f"stp w7, w8, [sp, #{F_IV + 4 * i}]")
        e("dup v0.4s, w7")
        e("dup v1.4s, w8")
        e(f"stp q0, q1, [sp, #{F_IVVEC + 16 * i}]")
    e("mov w7, #32")
    e("dup v0.4s, w7")
    e("dup v1.4s, w28")
    e(f"stp q0, q1, [sp, #{F_IVVEC + 64}]")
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

    # ---- Level 0: FORS_LEAF (32 B input) ----
    e("ldp w7, w8, [x1, #0]")
    e("ldr w9, [x1, #8]")
    e(f"stp w7, w8, [sp, #{F_PFX}]")
    e(f"str w9, [sp, #{F_PFX + 8}]")

    leaf_neon = neon_level_body(is_leaf=True)
    leaf_scalar = []
    for lane in range(12, 16):
        leaf_scalar.extend(scalar_lane_step(lane, is_leaf=True))
    L.extend(interleave(leaf_neon, leaf_scalar))

    # ---- Levels h = 0..9: FORS NODE (48 B input) ----
    e("add x25, x25, #256")
    e("ldp w7, w8, [x27, #0]")
    e("ldr w9, [x27, #8]")
    e("mov w10, #10")
    e(f"stp w7, w8, [sp, #{F_PFX}]")
    e(f"stp w9, w10, [sp, #{F_PFX + 8}]")
    e("mov w7, #48")
    e("dup v0.4s, w7")
    e(f"str q0, [sp, #{F_IVVEC + 64}]")

    node_neon = neon_level_body(is_leaf=False)
    node_scalar = []
    for lane in range(12, 16):
        node_scalar.extend(scalar_lane_step(lane, is_leaf=False))

    L.append("L_fors_neon_loop:")
    L.extend(interleave(node_neon, node_scalar))
    e("add x25, x25, #256")
    e(f"ldr w7, [sp, #{F_PFX}]")
    e("movz w8, #0x100, lsl #16")
    e("add w7, w7, w8")
    e(f"str w7, [sp, #{F_PFX}]")
    e(f"ldr w10, [sp, #{F_PFX + 12}]")
    e("subs w10, w10, #1")
    e(f"str w10, [sp, #{F_PFX + 12}]")
    e("b.ne L_fors_neon_loop")

    # ---- Epilogue: inverse-transpose Quads 0..2 -> out[0..192] and copy scalar 12..15 -> out[192..256] ----
    for q in range(3):
        cur_off = F_CUR_Q + 64 * q
        out_off = 64 * q
        e(f"ldp q0, q1, [sp, #{cur_off}]")
        e(f"ldp q2, q3, [sp, #{cur_off + 32}]")
        L.extend(neon_transpose4x4("v0", "v1", "v2", "v3", "v4", "v5", "v6", "v7"))
        e(f"stp q0, q1, [x26, #{out_off}]")
        e(f"stp q2, q3, [x26, #{out_off + 32}]")
    e(f"ldp q0, q1, [sp, #{F_SC_CUR}]")
    e(f"ldp q2, q3, [sp, #{F_SC_CUR + 32}]")
    e("stp q0, q1, [x26, #192]")
    e("stp q2, q3, [x26, #224]")

    for i, r in enumerate(range(8, 16, 2)):
        e(f"ldp d{r}, d{r + 1}, [sp, #{F_D8 + 16 * i}]")
    for i, r in enumerate(range(19, 31, 2)):
        e(f"ldp x{r}, x{r + 1}, [sp, #{F_X19 + 16 * i}]")
    e(f"add sp, sp, #{FRAME}")
    e("ret")
    L.append("")
    L.append("#if defined(__ELF__) && defined(__linux__)")
    L.append('.section .note.GNU-stack,"",@progbits')
    L.append("#endif")
    return "\n".join(L) + "\n"


if __name__ == "__main__":
    print(emit_file(), end="")
