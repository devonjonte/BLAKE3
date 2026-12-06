#!/usr/bin/env python3
"""Generate c/blake3_fors_x86-64_unix.S: fused 16-lane AVX-512 FORS SoA (k=16, a=10)
verifier kernel `blake3_servil_avx512_fors_soa_16x10` with scalar Round-0 hoisting
(Col 0 + Col 1 half-1 + k2+k6 + k3+k7 hoisted in scalar GPRs!).

System V x86-64 ABI:
  fn blake3_servil_avx512_fors_soa_16x10(
      fors_soa: *const u8,   // rdi: 2,816 B (11 strips x 16 x 16 B)
      leaf_pfx: *const u32,  // rsi: 3 x u32 (12 B FORS_LEAF prefix)
      node_pfx: *const u32,  // rdx: 3 x u32 (12 B NODE prefix, h=0 in byte 3)
      indices:  *const u16,  // rcx: 16 x u16 (10-bit x_r in 0..1023)
      key:      *const u32,  // r8:  8 x u32 key words
      rflags:   u32,         // r9d: root flags
      out:      *mut u8,     // [rsp + 8]: 256 B output roots (16 x 16 B)
  )

    python3 tools/gen_fors_x86.py > c/blake3_fors_x86-64_unix.S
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
LANE_PERM = [0, 4, 8, 12, 1, 5, 9, 13, 2, 6, 10, 14, 3, 7, 11, 15]

MSG_REG = {
    0: "zmm25",
    1: "zmm26",
    2: "zmm27",
    3: "zmm24",
    4: "zmm16",
    5: "zmm17",
    6: "zmm18",
    7: "zmm19",
    8: "zmm20",
    9: "zmm21",
    10: "zmm22",
    11: "zmm23",
}


def transpose4x4(a, b, c, d, t0, t1, t2, t3):
    return [
        f"    vpunpckldq {t0}, {a}, {b}",
        f"    vpunpckhdq {t1}, {a}, {b}",
        f"    vpunpckldq {t2}, {c}, {d}",
        f"    vpunpckhdq {t3}, {c}, {d}",
        f"    vpunpcklqdq {a}, {t0}, {t2}",
        f"    vpunpckhqdq {b}, {t0}, {t2}",
        f"    vpunpcklqdq {c}, {t1}, {t3}",
        f"    vpunpckhqdq {d}, {t1}, {t3}",
    ]


def emit_hoist_col0(L, pfx0_reg, pfx1_mem, key_reg):
    """Compute Round-0 Column 0 (v0, v4, v8, v12) in scalar GPRs (clobbers eax, ecx, rdx, esi)
    and broadcast directly into zmm0, zmm4, zmm8, zmm12!"""
    e = lambda s: L.append(f"    {s}")
    e(f"mov eax, dword ptr [{key_reg}]")
    e(f"mov ecx, dword ptr [{key_reg} + 16]")
    e("add eax, ecx")
    e(f"add eax, {pfx0_reg}")
    e("mov edx, eax")
    e("ror edx, 16")
    e(f"mov esi, {IV[0]}")
    e("add esi, edx")
    e("xor ecx, esi")
    e("ror ecx, 12")
    e("add eax, ecx")
    e(f"add eax, dword ptr [{pfx1_mem}]")
    e("xor edx, eax")
    e("ror edx, 8")
    e("add esi, edx")
    e("xor ecx, esi")
    e("ror ecx, 7")
    e("vpbroadcastd zmm0, eax")
    e("vpbroadcastd zmm4, ecx")
    e("vpbroadcastd zmm8, esi")
    e("vpbroadcastd zmm12, edx")


def emit_hoist_col1_half1(L, pfx2_mem, key_reg, stack_off):
    """Precompute Round-0 Column 1 half-1 (s1, s5, s9, s13) + k2+k6 + k3+k7 into [rsp + stack_off..+24]."""
    e = lambda s: L.append(f"    {s}")
    e(f"mov eax, dword ptr [{key_reg} + 4]")
    e(f"mov ecx, dword ptr [{key_reg} + 20]")
    e("add eax, ecx")
    e(f"add eax, dword ptr [{pfx2_mem}]")
    e("mov edx, eax")
    e("ror edx, 16")
    e(f"mov esi, {IV[1]}")
    e("add esi, edx")
    e("xor ecx, esi")
    e("ror ecx, 12")
    e(f"mov dword ptr [rsp + {stack_off + 0}], eax")
    e(f"mov dword ptr [rsp + {stack_off + 4}], ecx")
    e(f"mov dword ptr [rsp + {stack_off + 8}], esi")
    e(f"mov dword ptr [rsp + {stack_off + 12}], edx")
    e(f"mov eax, dword ptr [{key_reg} + 8]")
    e(f"add eax, dword ptr [{key_reg} + 24]")
    e(f"mov dword ptr [rsp + {stack_off + 16}], eax")
    e(f"mov eax, dword ptr [{key_reg} + 12]")
    e(f"add eax, dword ptr [{key_reg} + 28]")
    e(f"mov dword ptr [rsp + {stack_off + 20}], eax")


def emit_r0_cols_hoisted(L, stack_off, in_len_reg):
    """Complete Round 0 Columns using precomputed Col 0 (zmm0,4,8,12) and
    [rsp + stack_off] = [s1, s5, s9, s13, k2+k6, k3+k7]."""
    e = lambda s: L.append(f"    {s}")
    # Load Col 1 (half-1 done!), Col 2 & 3 (k+k+4 done!)
    e(f"vpbroadcastd zmm1, dword ptr [rsp + {stack_off + 0}]")
    e(f"vpbroadcastd zmm5, dword ptr [rsp + {stack_off + 4}]")
    e(f"vpbroadcastd zmm9, dword ptr [rsp + {stack_off + 8}]")
    e(f"vpbroadcastd zmm13, dword ptr [rsp + {stack_off + 12}]")
    e(f"vpbroadcastd zmm2, dword ptr [rsp + {stack_off + 16}]")
    e(f"vpbroadcastd zmm3, dword ptr [rsp + {stack_off + 20}]")
    e("vpbroadcastd zmm6, dword ptr [r8 + 24]")
    e("vpbroadcastd zmm7, dword ptr [r8 + 28]")
    e("vpbroadcastd zmm10, dword ptr [rip + .L_fors_iv + 8]")
    e("vpbroadcastd zmm11, dword ptr [rip + .L_fors_iv + 12]")
    e(f"vmovdqa32 zmm14, {in_len_reg}")
    e("vmovdqa32 zmm15, zmm31")

    # Half-1 for Col 2 (m4 = zmm16) and Col 3 (m6 = zmm18) ONLY!
    e("vpaddd zmm2, zmm2, zmm16")
    e("vpaddd zmm3, zmm3, zmm18")
    e("vpxord zmm14, zmm14, zmm2")
    e("vpxord zmm15, zmm15, zmm3")
    e("vprord zmm14, zmm14, 16")
    e("vprord zmm15, zmm15, 16")
    e("vpaddd zmm10, zmm10, zmm14")
    e("vpaddd zmm11, zmm11, zmm15")
    e("vpxord zmm6, zmm6, zmm10")
    e("vpxord zmm7, zmm7, zmm11")
    e("vprord zmm6, zmm6, 12")
    e("vprord zmm7, zmm7, 12")

    # Half-2 for Col 1 (m3 = zmm24), Col 2 (m5 = zmm17), Col 3 (m7 = zmm19)!
    e("vpaddd zmm1, zmm1, zmm5")
    e("vpaddd zmm2, zmm2, zmm6")
    e("vpaddd zmm3, zmm3, zmm7")
    e("vpaddd zmm1, zmm1, zmm24")
    e("vpaddd zmm2, zmm2, zmm17")
    e("vpaddd zmm3, zmm3, zmm19")
    e("vpxord zmm13, zmm13, zmm1")
    e("vpxord zmm14, zmm14, zmm2")
    e("vpxord zmm15, zmm15, zmm3")
    e("vprord zmm13, zmm13, 8")
    e("vprord zmm14, zmm14, 8")
    e("vprord zmm15, zmm15, 8")
    e("vpaddd zmm9, zmm9, zmm13")
    e("vpaddd zmm10, zmm10, zmm14")
    e("vpaddd zmm11, zmm11, zmm15")
    e("vpxord zmm5, zmm5, zmm9")
    e("vpxord zmm6, zmm6, zmm10")
    e("vpxord zmm7, zmm7, zmm11")
    e("vprord zmm5, zmm5, 7")
    e("vprord zmm6, zmm6, 7")
    e("vprord zmm7, zmm7, 7")


def emit_half_round(L, quads, sched, base, nwords):
    e = lambda s: L.append(f"    {s}")
    for (ai, bi, ci, di), k in zip(quads, range(0, 8, 2)):
        mx = sched[base + k]
        a, b = f"zmm{ai}", f"zmm{bi}"
        e(f"vpaddd {a}, {a}, {b}")
        if mx < nwords:
            e(f"vpaddd {a}, {a}, {MSG_REG[mx]}")
    for (ai, _, _, di) in quads:
        e(f"vpxord zmm{di}, zmm{di}, zmm{ai}")
        e(f"vprord zmm{di}, zmm{di}, 16")
    for (_, _, ci, di) in quads:
        e(f"vpaddd zmm{ci}, zmm{ci}, zmm{di}")
    for (_, bi, ci, _) in quads:
        e(f"vpxord zmm{bi}, zmm{bi}, zmm{ci}")
        e(f"vprord zmm{bi}, zmm{bi}, 12")

    for (ai, bi, ci, di), k in zip(quads, range(0, 8, 2)):
        my = sched[base + k + 1]
        a, b = f"zmm{ai}", f"zmm{bi}"
        e(f"vpaddd {a}, {a}, {b}")
        if my < nwords:
            e(f"vpaddd {a}, {a}, {MSG_REG[my]}")
    for (ai, _, _, di) in quads:
        e(f"vpxord zmm{di}, zmm{di}, zmm{ai}")
        e(f"vprord zmm{di}, zmm{di}, 8")
    for (_, _, ci, di) in quads:
        e(f"vpaddd zmm{ci}, zmm{ci}, zmm{di}")
    for (_, bi, ci, _) in quads:
        e(f"vpxord zmm{bi}, zmm{bi}, zmm{ci}")
        e(f"vprord zmm{bi}, zmm{bi}, 7")


def emit_remaining_rounds(L, nwords):
    emit_half_round(L, DIAGS, SCHEDULE[0], 8, nwords)
    for r in range(1, 7):
        emit_half_round(L, COLS, SCHEDULE[r], 0, nwords)
        emit_half_round(L, DIAGS, SCHEDULE[r], 8, nwords)


def emit_file():
    L = [
        "/* Generated by tools/gen_fors_x86.py -- do not edit by hand. */",
        ".intel_syntax noprefix",
        "",
        ".section .rodata",
        ".p2align 6",
        ".L_fors_tree_base:",
        "    .long " + ", ".join(str(r << 10) for r in range(16)),
        ".L_fors_lane_perm:",
        "    .long " + ", ".join(str(x) for x in LANE_PERM),
        ".L_fors_iv:",
        "    .long " + ", ".join(f"0x{v:08x}" for v in IV),
        "",
        ".text",
        ".globl blake3_servil_avx512_fors_soa_16x10",
        ".type blake3_servil_avx512_fors_soa_16x10, @function",
        ".p2align 4",
        "blake3_servil_avx512_fors_soa_16x10:",
        ".cfi_startproc",
    ]
    e = lambda s: L.append(f"    {s}")

    # Tiny 48-byte stack frame for hoisted scalar Round-0 words + saved node_pfx0/1/2.
    # [rsp + 0..24): hoisted [s1, s5, s9, s13, k2+k6, k3+k7]
    # [rsp + 24..36): node_pfx[0..3]
    # [rsp + 40]: out pointer
    e("mov r10, qword ptr [rsp + 8]")
    e("sub rsp, 48")
    L.append(".cfi_def_cfa_offset 56")
    e("mov qword ptr [rsp + 40], r10")

    # Save node_pfx[0..2] onto stack before clobbering rdx/rsi!
    e("mov eax, dword ptr [rdx + 0]")
    e("mov dword ptr [rsp + 24], eax")
    e("mov eax, dword ptr [rdx + 4]")
    e("mov dword ptr [rsp + 28], eax")
    e("mov eax, dword ptr [rdx + 8]")
    e("mov dword ptr [rsp + 32], eax")

    # Build g_vec[r] = (r << 10) | x_r and permute into transpose4x4 lane order P.
    e("vpmovzxwd zmm24, ymmword ptr [rcx]")
    e("vpaddd zmm24, zmm24, zmmword ptr [rip + .L_fors_tree_base]")
    e("vmovdqa32 zmm0, zmmword ptr [rip + .L_fors_lane_perm]")
    e("vpermd zmm24, zmm0, zmm24")
    e("vpbroadcastd zmm31, r9d")

    # ---- Level 0: FORS_LEAF (32 B input) ----
    e("vmovdqu32 zmm16, zmmword ptr [rdi + 0]")
    e("vmovdqu32 zmm17, zmmword ptr [rdi + 64]")
    e("vmovdqu32 zmm18, zmmword ptr [rdi + 128]")
    e("vmovdqu32 zmm19, zmmword ptr [rdi + 192]")
    L.extend(transpose4x4("zmm16", "zmm17", "zmm18", "zmm19", "zmm0", "zmm1", "zmm2", "zmm3"))

    e("vpbroadcastd zmm25, dword ptr [rsi + 0]")
    e("vpbroadcastd zmm26, dword ptr [rsi + 4]")
    e("vpbroadcastd zmm27, dword ptr [rsi + 8]")
    e("mov r9d, dword ptr [rsi + 0]")
    e("mov r10d, dword ptr [rsi + 4]")
    e("mov r11d, dword ptr [rsi + 8]")
    e("mov dword ptr [rsp + 36], r10d")
    e("mov eax, 32")
    e("vpbroadcastd zmm30, eax")

    # Hoist Col 1 half-1 + k2+k6 + k3+k7 using leaf_pfx[2] at [rsi + 8], then Col 0!
    emit_hoist_col1_half1(L, "rsi + 8", "r8", 0)
    emit_hoist_col0(L, "r9d", "rsp + 36", "r8")
    emit_r0_cols_hoisted(L, 0, "zmm30")
    emit_remaining_rounds(L, nwords=8)

    for w in range(4):
        e(f"vpxord zmm{16 + w}, zmm{w}, zmm{8 + w}")

    # ---- Levels h = 0..9: FORS NODE (48 B input) ----
    e("add rdi, 256")
    e("vpbroadcastd zmm25, dword ptr [rsp + 24]")
    e("vpbroadcastd zmm26, dword ptr [rsp + 28]")
    e("vpbroadcastd zmm27, dword ptr [rsp + 32]")
    e("mov eax, 0x01000000")
    e("vpbroadcastd zmm28, eax")
    e("mov eax, 1")
    e("vpbroadcastd zmm29, eax")
    e("mov eax, 48")
    e("vpbroadcastd zmm30, eax")

    # Precompute node Col 1 half-1 + k2+k6 + k3+k7 ONCE for ALL 10 levels!
    emit_hoist_col1_half1(L, "rsp + 32", "r8", 0)
    e("mov r9d, dword ptr [rsp + 24]")   # running node_pfx[0] | (h << 24)
    e("mov r11d, 10")

    L.append(".L_fors_level_loop:")
    e("vmovdqu32 zmm20, zmmword ptr [rdi + 0]")
    e("vmovdqu32 zmm21, zmmword ptr [rdi + 64]")
    e("vmovdqu32 zmm22, zmmword ptr [rdi + 128]")
    e("vmovdqu32 zmm23, zmmword ptr [rdi + 192]")
    L.extend(transpose4x4("zmm20", "zmm21", "zmm22", "zmm23", "zmm0", "zmm1", "zmm2", "zmm3"))
    e("add rdi, 256")

    e("vptestmd k1, zmm24, zmm29")
    e("vpsrld zmm24, zmm24, 1")
    for w in range(4):
        e(f"vmovdqa32 zmm0, zmm{16 + w}")
        e(f"vmovdqa32 zmm{16 + w}{{k1}}, zmm{20 + w}")
        e(f"vmovdqa32 zmm{20 + w}{{k1}}, zmm0")

    # Scalar-hoisted Col 0 for this level h + precomputed Col 1 half-1 & k2+k6/k3+k7!
    emit_hoist_col0(L, "r9d", "rsp + 28", "r8")
    emit_r0_cols_hoisted(L, 0, "zmm30")
    emit_remaining_rounds(L, nwords=12)

    for w in range(4):
        e(f"vpxord zmm{16 + w}, zmm{w}, zmm{8 + w}")

    e("vpaddd zmm25, zmm25, zmm28")
    e("add r9d, 0x01000000")
    e("dec r11d")
    e("jnz .L_fors_level_loop")

    L.extend(transpose4x4("zmm16", "zmm17", "zmm18", "zmm19", "zmm0", "zmm1", "zmm2", "zmm3"))
    e("mov r10, qword ptr [rsp + 40]")
    e("vmovdqu32 zmmword ptr [r10 + 0], zmm16")
    e("vmovdqu32 zmmword ptr [r10 + 64], zmm17")
    e("vmovdqu32 zmmword ptr [r10 + 128], zmm18")
    e("vmovdqu32 zmmword ptr [r10 + 192], zmm19")
    e("vzeroupper")
    e("add rsp, 48")
    L.append(".cfi_def_cfa_offset 8")
    e("ret")
    L.append(".cfi_endproc")
    L.append(".size blake3_servil_avx512_fors_soa_16x10, .-blake3_servil_avx512_fors_soa_16x10")
    L.append("")
    L.append('.section .note.GNU-stack,"",@progbits')
    return "\n".join(L) + "\n"


if __name__ == "__main__":
    print(emit_file(), end="")
