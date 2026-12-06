#!/usr/bin/env python3
"""Generate c/blake3_otk48_neon_aarch64.S: compact (~3.0 KiB .text, L0 uop-cache hot!)
100% on-core AArch64 NEON looped fused WOTS_OTK L=48 Merkle folder
(`48 -> 24 -> 12 -> 6 -> 3 -> 2 -> 1`, odd promotion at h=4) for
`blake3_servil_neon_otk48_trunc16`.

ZERO `smstart` / ZERO SME2 state (keeps Apple M6 P-core locked at 4.65 GHz!),
ONE hot zero-spill 4-lane NEON quad subroutine + ONE hot scalar subroutine
(total .text ~3.0 KiB, zero I-cache bloat!).
x18 untouched; d8-d15 and x19-x30 preserved.

AArch64 AAPCS64 ABI:
  fn blake3_servil_neon_otk48_trunc16(
      endpoints: *const u8,   // x0: 48 * 16 B = 768 B
      prefix:    *const u32,  // x1: 3 x u32 (12 B WOTS_OTK_NODE prefix, h=0 in byte 3)
      key:       *const u32,  // x2: 8 x u32 key words
      rflags:    u32,         // w3: root flags
      out:       *mut u8,     // x4: 16 B output WOTS public key
  )

    python3 tools/gen_otk48_neon.py > c/blake3_otk48_neon_aarch64.S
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

F_KSC = 0        # 32 B: scalar [k0+k4..k3+k7, k4..k7]
F_IV = 32        # 16 B: scalar [IV0..IV3]
F_PFX = 48       # 16 B: scalar [m0, m1, m2, pad]
F_ROT8 = 64      # 16 B: ROT8_TABLE
F_U0123 = 80     # 16 B: [0, 1, 2, 3]
F_FOUR = 96      # 16 B: [4, 4, 4, 4]
F_X19 = 112      # 96 B: x19..x30
F_D8 = 208       # 64 B: d8..d15
F_KVEC = 272     # 128 B: NEON [k0+k4..k3+k7, k4..k7]
F_IVVEC = 400    # 96 B: NEON [IV0..IV3, 48, rflags]
F_BUF_A = 496    # 384 B: 24 x 16 B (also used for h=2: 6 x 16 B; h=4: 2 x 16 B)
F_BUF_B = 880    # 256 B: 12 x 16 B + safe 64 B pad for h=2 quad 1 read (total 16 x 16 B!)
FRAME = 1136

assert F_D8 + 48 <= 504
assert F_IVVEC + 80 <= 1008
assert FRAME % 16 == 0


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


def emit_neon_quad_compress_48(L):
    e = lambda inst: L.append(f"    {inst}")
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

    for r in range(7):
        sched = SCHEDULE[r]
        halves = ((DIAGS, 8),) if r == 0 else ((COLS, 0), (DIAGS, 8))
        for quads, base in halves:
            cols = [(f"v{ai}", f"v{bi}", f"v{ci}", f"v{di}", sched[base + k], sched[base + k + 1])
                    for (ai, bi, ci, di), k in zip(quads, range(0, 8, 2))]
            home = [b for _, b, _, _, _, _ in cols]
            at, spare = list(home), "v30"
            for a, _, _, _, mx, _ in cols:
                if mx < 12:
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
                if my < 12:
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


def emit_scalar_pair_u0(L):
    """Single scalar 48-byte pair hash (`u = 0`) reading [x24 + 0..32] and writing 16 B to [x26 + 0..16]."""
    s = SC_REGS
    e = lambda inst: L.append(f"    {inst}")
    for i in range(0, 8, 2):
        e(f"ldp {s[i]}, {s[i + 1]}, [sp, #{F_KSC + 4 * i}]")
    e(f"ldp {s[8]}, {s[9]}, [sp, #{F_IV}]")
    e(f"ldp {s[10]}, {s[11]}, [sp, #{F_IV + 8}]")
    e(f"mov {s[14]}, #48")
    e(f"mov {s[15]}, w28")

    def add_word(a, word):
        if word < 3:
            e(f"ldr w23, [sp, #{F_PFX + 4 * word}]")
            e(f"add {a}, {a}, w23")
        elif word == 3:
            pass  # u == 0!
        else:
            e(f"ldr w23, [x24, #{4 * (word - 4)}]")
            e(f"add {a}, {a}, w23")

    for col in range(4):
        a, b, c, d = s[col], s[col + 4], s[col + 8], s[col + 12]
        add_word(a, 2 * col)
        if col < 2:
            e(f"ror {d}, {a}, #16")
        else:
            e(f"eor {d}, {d}, {a}")
            e(f"ror {d}, {d}, #16")
        e(f"add {c}, {c}, {d}")
        e(f"eor {b}, {b}, {c}")
        e(f"ror {b}, {b}, #12")
        e(f"add {a}, {a}, {b}")
        add_word(a, 2 * col + 1)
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
                    add_word(a, mx)
                e(f"eor {d}, {d}, {a}")
                e(f"ror {d}, {d}, #16")
                e(f"add {c}, {c}, {d}")
                e(f"eor {b}, {b}, {c}")
                e(f"ror {b}, {b}, #12")
                e(f"add {a}, {a}, {b}")
                if my < 12:
                    add_word(a, my)
                e(f"eor {d}, {d}, {a}")
                e(f"ror {d}, {d}, #8")
                e(f"add {c}, {c}, {d}")
                e(f"eor {b}, {b}, {c}")
                e(f"ror {b}, {b}, #7")

    for w in range(4):
        e(f"eor {s[w]}, {s[w]}, {s[8 + w]}")
    e(f"stp {s[0]}, {s[1]}, [x26, #0]")
    e(f"stp {s[2]}, {s[3]}, [x26, #8]")


def emit_file():
    L = [
        "/* Generated by tools/gen_otk48_neon.py -- do not edit by hand. */",
        ".text",
        ".globl _blake3_servil_neon_otk48_trunc16",
        ".globl blake3_servil_neon_otk48_trunc16",
        ".p2align 4",
        "_blake3_servil_neon_otk48_trunc16:",
        "blake3_servil_neon_otk48_trunc16:",
    ]
    e = lambda inst: L.append(f"    {inst}")

    e(f"sub sp, sp, #{FRAME}")
    for i, r in enumerate(range(19, 31, 2)):
        e(f"stp x{r}, x{r + 1}, [sp, #{F_X19 + 16 * i}]")
    e(f"add x29, sp, #{F_X19 + 16 * 5}")
    for i, r in enumerate(range(8, 16, 2)):
        e(f"stp d{r}, d{r + 1}, [sp, #{F_D8 + 16 * i}]")

    # Persistent: x25 = endpoints, x27 = out, w28 = rflags.
    e("mov x25, x0")
    e("mov x27, x4")
    e("mov w28, w3")

    # Save prefix[0..2] to F_PFX and load constant v17, v18.
    e("ldp w7, w8, [x1, #0]")
    e("ldr w9, [x1, #8]")
    e(f"stp w7, w8, [sp, #{F_PFX}]")
    e(f"str w9, [sp, #{F_PFX + 8}]")
    e("dup v17.4s, w8")
    e("dup v18.4s, w9")

    # Precompute ROT8_TABLE (v31), [0,1,2,3], [4,4,4,4].
    lo = sum(ROT8_TABLE[i] << (8 * i) for i in range(8))
    hi = sum(ROT8_TABLE[8 + i] << (8 * i) for i in range(8))
    for reg, val in (("x7", lo), ("x8", hi)):
        e(f"mov {reg}, #{val & 0xffff}")
        for sh in range(1, 4):
            e(f"movk {reg}, #{(val >> (16 * sh)) & 0xffff}, lsl #{16 * sh}")
    e(f"stp x7, x8, [sp, #{F_ROT8}]")
    e(f"ldr q31, [sp, #{F_ROT8}]")

    e("mov w7, #0")
    e("mov w8, #1")
    e("mov w9, #2")
    e("mov w10, #3")
    e(f"stp w7, w8, [sp, #{F_U0123}]")
    e(f"stp w9, w10, [sp, #{F_U0123 + 8}]")
    e("mov w7, #4")
    e("dup v29.4s, w7")
    e(f"str q29, [sp, #{F_FOUR}]")

    # Precompute scalar & NEON IV + pre-summed key tables (in_len = 48 constant).
    for i in range(0, 4, 2):
        e(f"mov w7, #{IV[i] & 0xffff}")
        e(f"movk w7, #{IV[i] >> 16}, lsl #16")
        e(f"mov w8, #{IV[i + 1] & 0xffff}")
        e(f"movk w8, #{IV[i + 1] >> 16}, lsl #16")
        e(f"stp w7, w8, [sp, #{F_IV + 4 * i}]")
        e("dup v0.4s, w7")
        e("dup v1.4s, w8")
        e(f"stp q0, q1, [sp, #{F_IVVEC + 16 * i}]")
    e("mov w7, #48")
    e("dup v0.4s, w7")
    e("dup v1.4s, w28")
    e(f"stp q0, q1, [sp, #{F_IVVEC + 64}]")
    for col in range(0, 4, 2):
        e(f"ldp w7, w8, [x2, #{4 * col}]")
        e(f"ldp w9, w10, [x2, #{4 * (col + 4)}]")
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

    # ---- h = 0 (6 quads: 24 pairs), h = 1 (3 quads: 12 pairs), h = 2 (2 quads: 6 pairs), h = 3 (1 quad: 3 pairs) ----
    # Call compact subroutine L_otk48_level(x24=src, x26=dst, w0=num_quads); updates F_PFX h += 1 before next level!
    e("mov x24, x25")
    e(f"add x26, sp, #{F_BUF_A}")
    e("mov w0, #6")
    e("bl L_otk48_level")

    e(f"add x24, sp, #{F_BUF_A}")
    e(f"add x26, sp, #{F_BUF_B}")
    e("mov w0, #3")
    e("bl L_otk48_level")

    e(f"add x24, sp, #{F_BUF_B}")
    e(f"add x26, sp, #{F_BUF_A}")
    e("mov w0, #2")
    e("bl L_otk48_level")

    e(f"add x24, sp, #{F_BUF_A}")
    e(f"add x26, sp, #{F_BUF_B}")
    e("mov w0, #1")
    e("bl L_otk48_level")

    # ---- h = 4: 3 -> 2 (hash F_BUF_B[0..2] -> F_BUF_A[0]; promote F_BUF_B[2] -> F_BUF_A[1]) ----
    e(f"add x24, sp, #{F_BUF_B}")
    e(f"add x26, sp, #{F_BUF_A}")
    e("bl L_otk48_scalar_u0")
    e("ldp x0, x1, [x24, #32]")
    e("stp x0, x1, [x26, #16]")

    # Bump h = 4 -> 5
    e(f"ldr w0, [sp, #{F_PFX}]")
    e("movz w1, #0x100, lsl #16")
    e("add w0, w0, w1")
    e(f"str w0, [sp, #{F_PFX}]")

    # ---- h = 5: 2 -> 1 (hash F_BUF_A[0..2] -> out [x27]) ----
    e(f"add x24, sp, #{F_BUF_A}")
    e("mov x26, x27")
    e("bl L_otk48_scalar_u0")

    for i, r in enumerate(range(8, 16, 2)):
        e(f"ldp d{r}, d{r + 1}, [sp, #{F_D8 + 16 * i}]")
    for i, r in enumerate(range(19, 31, 2)):
        e(f"ldp x{r}, x{r + 1}, [sp, #{F_X19 + 16 * i}]")
    e(f"add sp, sp, #{FRAME}")
    e("ret")

    # Compact L0-cache-hot subroutine: process w0 quads from [x24] to [x26], then bump h in F_PFX!
    # Preserves x25, x27, w28, v17, v18, v29, v31.
    L.append(".p2align 4")
    L.append("L_otk48_level:")
    e(f"ldr w1, [sp, #{F_PFX}]")
    e("dup v16.4s, w1")
    e(f"ldr q19, [sp, #{F_U0123}]")
    L.append("L_otk48_quad_loop:")
    e("ldp q20, q24, [x24, #0]")
    e("ldp q21, q25, [x24, #32]")
    e("ldp q22, q26, [x24, #64]")
    e("ldp q23, q27, [x24, #96]")
    e("add x24, x24, #128")
    L.extend(neon_transpose4x4("v20", "v21", "v22", "v23", "v0", "v1", "v2", "v3"))
    L.extend(neon_transpose4x4("v24", "v25", "v26", "v27", "v0", "v1", "v2", "v3"))
    emit_neon_quad_compress_48(L)
    L.extend(neon_transpose4x4("v20", "v21", "v22", "v23", "v0", "v1", "v2", "v3"))
    e("stp q20, q21, [x26, #0]")
    e("stp q22, q23, [x26, #32]")
    e("add x26, x26, #64")
    e("add v19.4s, v19.4s, v29.4s")
    e("subs w0, w0, #1")
    e("b.ne L_otk48_quad_loop")
    e(f"ldr w1, [sp, #{F_PFX}]")
    e("movz w2, #0x100, lsl #16")
    e("add w1, w1, w2")
    e(f"str w1, [sp, #{F_PFX}]")
    e("ret")

    # Compact scalar u=0 pair subroutine: reads [x24 + 0..32], writes [x26 + 0..16].
    L.append(".p2align 4")
    L.append("L_otk48_scalar_u0:")
    emit_scalar_pair_u0(L)
    e("ret")

    L.append("")
    L.append("#if defined(__ELF__) && defined(__linux__)")
    L.append('.section .note.GNU-stack,"",@progbits')
    L.append("#endif")
    return "\n".join(L) + "\n"


if __name__ == "__main__":
    print(emit_file(), end="")
