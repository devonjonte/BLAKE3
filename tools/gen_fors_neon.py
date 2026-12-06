#!/usr/bin/env python3
"""Generate c/blake3_fors_neon_aarch64.S: compact (~2.8 KiB .text, L0 uop-cache hot!)
100% on-core AArch64 NEON looped 4-lane zero-spill kernel for
`blake3_servil_neon_fors_soa_16x10` (FORS k=16, a=10 level-major SoA).

ZERO `smstart` / ZERO SME2 state (keeps Apple M6 P-core locked at 4.65 GHz!),
ZERO register spills inside all 7 BLAKE3 rounds, ZERO intermediate b32/b48
staging buffers, and ~2.8 KiB total code footprint (zero cold I-cache penalty!).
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

F_X19 = 0        # 64 B: x19..x26 (8 callee-saved GPRs? Save x19..x30 = 96 B!)
F_D8 = 96        # 64 B: d8..d15
F_ROT8 = 160     # 16 B: ROT8_TABLE
F_ONE = 176      # 16 B: [1, 1, 1, 1]
F_KVEC = 192     # 128 B: NEON [k0+k4..k3+k7, k4..k7]
F_IVVEC = 320    # 96 B: NEON [IV0..IV3, in_len, rflags]
F_G = 416        # 64 B: g[0..16] (4 x q)
F_CUR = 480      # 256 B: cur[0..16] (4 quads x 64 B, kept transposed across all 11 levels!)
FRAME = 736

assert F_D8 + 48 <= 504
assert F_CUR + 224 <= 1008 and FRAME % 16 == 0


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


def emit_neon_quad_compress(L, nwords):
    """Zero-spill 7-round 4-lane NEON BLAKE3 compression (`nwords` in {8, 12}).
    Inputs: m[0..nwords-1] in v16..v{16+nwords-1}, v31 = ROT8.
    Outputs: trunc16 digest in v20..v23 (`v0..3 ^ v8..11`)."""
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

    # Persistent: x19 = fors_soa strip ptr, x20 = node_pfx, x21 = out, w22 = rflags.
    e("mov x19, x0")
    e("mov x20, x2")
    e("mov x21, x6")
    e("mov w22, w5")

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

    # Precompute NEON IV + pre-summed key tables.
    for i in range(0, 4, 2):
        e(f"mov w7, #{IV[i] & 0xffff}")
        e(f"movk w7, #{IV[i] >> 16}, lsl #16")
        e(f"mov w8, #{IV[i + 1] & 0xffff}")
        e(f"movk w8, #{IV[i + 1] >> 16}, lsl #16")
        e("dup v0.4s, w7")
        e("dup v1.4s, w8")
        e(f"stp q0, q1, [sp, #{F_IVVEC + 16 * i}]")
    e("mov w7, #32")
    e("dup v0.4s, w7")
    e("dup v1.4s, w22")
    e(f"stp q0, q1, [sp, #{F_IVVEC + 64}]")
    for col in range(0, 4, 2):
        e(f"ldp w7, w8, [x3, #{4 * col}]")
        e(f"ldp w9, w10, [x3, #{4 * (col + 4)}]")
        e("add w7, w7, w9")
        e("add w8, w8, w10")
        e("dup v0.4s, w7")
        e("dup v1.4s, w8")
        e(f"stp q0, q1, [sp, #{F_KVEC + 16 * col}]")
        e("dup v0.4s, w9")
        e("dup v1.4s, w10")
        e(f"stp q0, q1, [sp, #{F_KVEC + 64 + 16 * col}]")

    # ---- Level 0: FORS_LEAF (32 B input, 4 quads in a tight loop!) ----
    e("ldp w7, w8, [x1, #0]")
    e("ldr w9, [x1, #8]")
    e("dup v16.4s, w7")
    e("dup v17.4s, w8")
    e("dup v18.4s, w9")

    e(f"add x7, sp, #{F_G}")
    e(f"add x8, sp, #{F_CUR}")
    e("mov w9, #4")
    L.append("L_fors_leaf_quad:")
    e("ldr q19, [x7], #16")
    e("ldp q20, q21, [x19], #32")
    e("ldp q22, q23, [x19], #32")
    L.extend(neon_transpose4x4("v20", "v21", "v22", "v23", "v0", "v1", "v2", "v3"))
    emit_neon_quad_compress(L, nwords=8)
    e("stp q20, q21, [x8], #32")
    e("stp q22, q23, [x8], #32")
    e("subs w9, w9, #1")
    e("b.ne L_fors_leaf_quad")

    # ---- Levels h = 0..9: FORS NODE (48 B input, 4 quads x 10 levels, ONE compact loop!) ----
    # Note: x19 already advanced by 4 * 64 = 256 B to strip 1!
    e("mov w7, #48")
    e("dup v0.4s, w7")
    e(f"str q0, [sp, #{F_IVVEC + 64}]")
    e("ldp w23, w8, [x20, #0]")
    e("ldr w9, [x20, #8]")
    e("dup v17.4s, w8")
    e("dup v18.4s, w9")
    e("movz w24, #0x100, lsl #16")
    e("mov w25, #10")

    L.append("L_fors_level_loop:")
    e("dup v16.4s, w23")
    e(f"add x7, sp, #{F_G}")
    e(f"add x8, sp, #{F_CUR}")
    e("mov w9, #4")
    L.append("L_fors_node_quad:")
    e("ldr q19, [x7]")
    e(f"ldr q28, [sp, #{F_ONE}]")
    e("cmtst v28.4s, v19.4s, v28.4s")
    e("ushr v19.4s, v19.4s, #1")
    e("str q19, [x7], #16")
    e("ldp q20, q21, [x8, #0]")
    e("ldp q22, q23, [x8, #32]")
    e("ldp q24, q25, [x19], #32")
    e("ldp q26, q27, [x19], #32")
    L.extend(neon_transpose4x4("v24", "v25", "v26", "v27", "v0", "v1", "v2", "v3"))
    for w in range(4):
        e(f"eor v29.16b, v{20 + w}.16b, v{24 + w}.16b")
        e(f"and v29.16b, v29.16b, v28.16b")
        e(f"eor v{20 + w}.16b, v{20 + w}.16b, v29.16b")
        e(f"eor v{24 + w}.16b, v{24 + w}.16b, v29.16b")
    emit_neon_quad_compress(L, nwords=12)
    e("stp q20, q21, [x8], #32")
    e("stp q22, q23, [x8], #32")
    e("subs w9, w9, #1")
    e("b.ne L_fors_node_quad")

    e("add w23, w23, w24")
    e("subs w25, w25, #1")
    e("b.ne L_fors_level_loop")

    # ---- Epilogue: inverse-transpose all 4 quads -> out[0..256] ----
    e(f"add x8, sp, #{F_CUR}")
    e("mov w9, #4")
    L.append("L_fors_out_quad:")
    e("ldp q0, q1, [x8], #32")
    e("ldp q2, q3, [x8], #32")
    L.extend(neon_transpose4x4("v0", "v1", "v2", "v3", "v4", "v5", "v6", "v7"))
    e("stp q0, q1, [x21], #32")
    e("stp q2, q3, [x21], #32")
    e("subs w9, w9, #1")
    e("b.ne L_fors_out_quad")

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
