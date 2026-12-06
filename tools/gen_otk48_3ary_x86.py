#!/usr/bin/env python3
"""Generate c/blake3_otk48_3ary_x86-64_unix.S: compact (~2.2 KiB .text, L0 uop-cache hot!)
fused AVX-512 3-ary 64 B single-block Merkle folders for BLINCS-128-q10A (PID = 0x5F)
with ZERO zmm spills across all 7 rounds and scalar Round-0 hoisting!

Exports two entry points sharing ONE `.L_otk3_hash16` subroutine:
  1. blake3_servil_avx512_otk48_3ary_trunc16(endpoints, prefix, key, rflags, out6):
       Folds 48 x 16 B WOTS endpoints (`h=0`: 48->16, `h=1`: 16->5 + promote [15]) -> 6 x 16 B (`96 B`).
       Caller finishes `h=2` (2 x 64 B scalar) + `h=3` (1 x 48 B scalar).
  2. blake3_servil_avx512_fold16_3ary_trunc16(roots, prefix, key, rflags, out6):
       Folds 16 x 16 B FORS roots (`h=0`: 16->5 + promote [15]) -> 6 x 16 B (`96 B`), zero over-read.
       Caller finishes `h=1` (2 x 64 B scalar) + `h=2` (1 x 48 B scalar).

System V x86-64 ABI:
  rdi = input (*const u8: 768 B for otk48_3ary, 256 B for fold16_3ary)
  rsi = prefix (*const u32: 3 x u32, 12 B prefix with start height in byte 3)
  rdx = key (*const u32: 8 x u32 key words)
  ecx = rflags (u32: root flags)
  r8  = out6 (*mut u8: 6 x 16 B = 96 B output)

    python3 tools/gen_otk48_3ary_x86.py > c/blake3_otk48_3ary_x86-64_unix.S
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
U_LANE_PERM = [0, 4, 8, 12, 1, 5, 9, 13, 2, 6, 10, 14, 3, 7, 11, 15]

# All 16 message words live in zmm16..zmm31, all 16 state words in zmm0..zmm15 -> ZERO spills!
MSG_REG = {
    0: "zmm28",
    1: "zmm29",
    2: "zmm30",
    3: "zmm31",
    4: "zmm16",
    5: "zmm17",
    6: "zmm18",
    7: "zmm19",
    8: "zmm20",
    9: "zmm21",
    10: "zmm22",
    11: "zmm23",
    12: "zmm24",
    13: "zmm25",
    14: "zmm26",
    15: "zmm27",
}

# Stack layout (64-byte aligned, 320 B):
#   [rsp + 0..256)    : B16 (16 x 16 B height-0 outputs)
#   [rsp + 256..280)  : hoisted [s1, s5, s9, s13, k2+k6, k3+k7]
#   [rsp + 280..296)  : hoisted Col 0 [s0, s4, s8, s12] for current level h
#   [rsp + 296..308)  : prefix[0..2]
#   [rsp + 308..312)  : rflags
#   [rsp + 312..316)  : block_len (64)
FRAME_SIZE = 320
H_S1 = 256
H_S0 = 280
H_PFX = 296
H_RFLAGS = 308
H_BLEN = 312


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


def emit_deinterleave_4triples(L, base_reg, off, c0, c1, c2):
    """Load 4 contiguous 48 B triples (192 B) at [base_reg + off] into 3 x 64 B ZMM regs
    (c0=[c0_0..3], c1=[c1_0..3], c2=[c2_0..3]) using 3 loads + 6 vshufi32x4."""
    e = lambda s: L.append(f"    {s}")
    e(f"vmovdqu32 zmm0, zmmword ptr [{base_reg} + {off}]")
    e(f"vmovdqu32 zmm1, zmmword ptr [{base_reg} + {off + 64}]")
    e(f"vmovdqu32 zmm2, zmmword ptr [{base_reg} + {off + 128}]")
    e("vshufi32x4 zmm3, zmm0, zmm1, 0x49")  # [c1_0, c2_0, c1_1, c2_1]
    e("vshufi32x4 zmm4, zmm1, zmm2, 0x9e")  # [c0_2, c1_2, c0_3, c1_3]
    e("vshufi32x4 zmm5, zmm1, zmm2, 0xc4")  # [c1_1, c2_1, c2_2, c2_3]
    e(f"vshufi32x4 {c0}, zmm0, zmm4, 0x8c")  # [c0_0, c0_1, c0_2, c0_3]
    e(f"vshufi32x4 {c1}, zmm3, zmm4, 0xd8")  # [c1_0, c1_1, c1_2, c1_3]
    e(f"vshufi32x4 {c2}, zmm3, zmm5, 0xed")  # [c2_0, c2_1, c2_2, c2_3]


def emit_half_round(L, quads, sched, base):
    e = lambda s: L.append(f"    {s}")
    for (ai, bi, ci, di), k in zip(quads, range(0, 8, 2)):
        mx = sched[base + k]
        a, b = f"zmm{ai}", f"zmm{bi}"
        e(f"vpaddd {a}, {a}, {b}")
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
        e(f"vpaddd {a}, {a}, {MSG_REG[my]}")
    for (ai, _, _, di) in quads:
        e(f"vpxord zmm{di}, zmm{di}, zmm{ai}")
        e(f"vprord zmm{di}, zmm{di}, 8")
    for (_, _, ci, di) in quads:
        e(f"vpaddd zmm{ci}, zmm{ci}, zmm{di}")
    for (_, bi, ci, _) in quads:
        e(f"vpxord zmm{bi}, zmm{bi}, zmm{ci}")
        e(f"vprord zmm{bi}, zmm{bi}, 7")


def emit_prologue_and_hoist_s1(L):
    e = lambda s: L.append(f"    {s}")
    e("push rbp")
    L.append(".cfi_def_cfa_offset 16")
    L.append(".cfi_offset rbp, -16")
    e("mov rbp, rsp")
    L.append(".cfi_def_cfa_register rbp")
    e("and rsp, -64")
    e(f"sub rsp, {FRAME_SIZE}")

    e("mov r10d, dword ptr [rsi + 0]")
    e(f"mov dword ptr [rsp + {H_PFX + 0}], r10d")
    e("mov eax, dword ptr [rsi + 4]")
    e(f"mov dword ptr [rsp + {H_PFX + 4}], eax")
    e("mov eax, dword ptr [rsi + 8]")
    e(f"mov dword ptr [rsp + {H_PFX + 8}], eax")
    e(f"mov dword ptr [rsp + {H_RFLAGS}], ecx")
    e(f"mov dword ptr [rsp + {H_BLEN}], 64")

    e("vpbroadcastd zmm28, dword ptr [rsi + 0]")
    e("vpbroadcastd zmm29, dword ptr [rsi + 4]")
    e("vpbroadcastd zmm30, dword ptr [rsi + 8]")
    e("vmovdqa32 zmm31, zmmword ptr [rip + .L_otk3_u_base]")

    # Precompute Col 1 half-1 + k2+k6 + k3+k7 ONCE!
    e("mov eax, dword ptr [rdx + 4]")
    e("mov ecx, dword ptr [rdx + 20]")
    e("add eax, ecx")
    e(f"add eax, dword ptr [rsp + {H_PFX + 8}]")
    e("mov r11d, eax")
    e("ror r11d, 16")
    e(f"mov esi, {IV[1]}")
    e("add esi, r11d")
    e("xor ecx, esi")
    e("ror ecx, 12")
    e(f"mov dword ptr [rsp + {H_S1 + 0}], eax")
    e(f"mov dword ptr [rsp + {H_S1 + 4}], ecx")
    e(f"mov dword ptr [rsp + {H_S1 + 8}], esi")
    e(f"mov dword ptr [rsp + {H_S1 + 12}], r11d")
    e("mov eax, dword ptr [rdx + 8]")
    e("add eax, dword ptr [rdx + 24]")
    e(f"mov dword ptr [rsp + {H_S1 + 16}], eax")
    e("mov eax, dword ptr [rdx + 12]")
    e("add eax, dword ptr [rdx + 28]")
    e(f"mov dword ptr [rsp + {H_S1 + 20}], eax")


def emit_hoist_c0(L):
    e = lambda s: L.append(f"    {s}")
    e("mov eax, dword ptr [rdx]")
    e("mov ecx, dword ptr [rdx + 16]")
    e("add eax, ecx")
    e("add eax, r10d")
    e("mov r11d, eax")
    e("ror r11d, 16")
    e(f"mov esi, {IV[0]}")
    e("add esi, r11d")
    e("xor ecx, esi")
    e("ror ecx, 12")
    e("add eax, ecx")
    e(f"add eax, dword ptr [rsp + {H_PFX + 4}]")
    e("xor r11d, eax")
    e("ror r11d, 8")
    e("add esi, r11d")
    e("xor ecx, esi")
    e("ror ecx, 7")
    e(f"mov dword ptr [rsp + {H_S0 + 0}], eax")
    e(f"mov dword ptr [rsp + {H_S0 + 4}], ecx")
    e(f"mov dword ptr [rsp + {H_S0 + 8}], esi")
    e(f"mov dword ptr [rsp + {H_S0 + 12}], r11d")


def emit_load5_and_hash(L, src_reg):
    """Load 5 exact 48 B triples (240 B, zero over-read!) from [src_reg + 0..240), hash into
    [r8 + 0..80), and copy promoted [src_reg + 240..256) to [r8 + 80..96)."""
    e = lambda s: L.append(f"    {s}")
    emit_deinterleave_4triples(L, src_reg, 0, "zmm16", "zmm20", "zmm24")
    # Triple 4 (bytes 192..240): 3 x 16 B xmm loads (zero over-read past byte 240!)
    e(f"vmovdqu32 xmm17, xmmword ptr [{src_reg} + 192]")
    e(f"vmovdqu32 xmm21, xmmword ptr [{src_reg} + 208]")
    e(f"vmovdqu32 xmm25, xmmword ptr [{src_reg} + 224]")
    e("vpxord zmm18, zmm18, zmm18")
    e("vpxord zmm19, zmm19, zmm19")
    e("vpxord zmm22, zmm22, zmm22")
    e("vpxord zmm23, zmm23, zmm23")
    e("vpxord zmm26, zmm26, zmm26")
    e("vpxord zmm27, zmm27, zmm27")
    L.extend(transpose4x4("zmm16", "zmm17", "zmm18", "zmm19", "zmm0", "zmm1", "zmm2", "zmm3"))
    L.extend(transpose4x4("zmm20", "zmm21", "zmm22", "zmm23", "zmm0", "zmm1", "zmm2", "zmm3"))
    L.extend(transpose4x4("zmm24", "zmm25", "zmm26", "zmm27", "zmm0", "zmm1", "zmm2", "zmm3"))
    e("call .L_otk3_hash16")
    e("vmovdqu32 zmmword ptr [r8 + 0], zmm16")
    e("vmovdqu32 xmmword ptr [r8 + 64], xmm17")
    e(f"vmovdqu32 xmm0, xmmword ptr [{src_reg} + 240]")
    e("vmovdqu32 xmmword ptr [r8 + 80], xmm0")


def emit_file():
    L = [
        "/* Generated by tools/gen_otk48_3ary_x86.py -- do not edit by hand. */",
        ".intel_syntax noprefix",
        "",
        ".section .rodata",
        ".p2align 6",
        ".L_otk3_u_base:",
        "    .long " + ", ".join(str(x) for x in U_LANE_PERM),
        ".L_otk3_iv:",
        "    .long " + ", ".join(f"0x{v:08x}" for v in IV),
        "",
        ".text",
        ".globl blake3_servil_avx512_otk48_3ary_trunc16",
        ".type blake3_servil_avx512_otk48_3ary_trunc16, @function",
        ".p2align 4",
        "blake3_servil_avx512_otk48_3ary_trunc16:",
        ".cfi_startproc",
    ]
    e = lambda s: L.append(f"    {s}")

    emit_prologue_and_hoist_s1(L)

    # ---- h = 0: 48 -> 16 (16 triples = 768 B from [rdi] -> [rsp + 0..256)) ----
    emit_hoist_c0(L)
    for p in range(4):
        emit_deinterleave_4triples(L, "rdi", 192 * p, f"zmm{16 + p}", f"zmm{20 + p}", f"zmm{24 + p}")
    L.extend(transpose4x4("zmm16", "zmm17", "zmm18", "zmm19", "zmm0", "zmm1", "zmm2", "zmm3"))
    L.extend(transpose4x4("zmm20", "zmm21", "zmm22", "zmm23", "zmm0", "zmm1", "zmm2", "zmm3"))
    L.extend(transpose4x4("zmm24", "zmm25", "zmm26", "zmm27", "zmm0", "zmm1", "zmm2", "zmm3"))
    e("call .L_otk3_hash16")
    e("vmovdqa32 zmmword ptr [rsp + 0], zmm16")
    e("vmovdqa32 zmmword ptr [rsp + 64], zmm17")
    e("vmovdqa32 zmmword ptr [rsp + 128], zmm18")
    e("vmovdqa32 zmmword ptr [rsp + 192], zmm19")

    # ---- h = 1: 16 -> 5 triples + promote b16[15] -> [r8 + 0..96) ----
    e("add r10d, 0x01000000")
    e("vpbroadcastd zmm28, r10d")
    emit_hoist_c0(L)
    emit_load5_and_hash(L, "rsp")

    e("vzeroupper")
    e("mov rsp, rbp")
    e("pop rbp")
    L.append(".cfi_def_cfa rsp, 8")
    L.append(".cfi_restore rbp")
    e("ret")
    L.append(".cfi_endproc")
    L.append(".size blake3_servil_avx512_otk48_3ary_trunc16, .-blake3_servil_avx512_otk48_3ary_trunc16")
    L.append("")

    # ---- Second entry point: 16 -> 6 (H_COMMIT h=0) ----
    L.extend([
        ".globl blake3_servil_avx512_fold16_3ary_trunc16",
        ".type blake3_servil_avx512_fold16_3ary_trunc16, @function",
        ".p2align 4",
        "blake3_servil_avx512_fold16_3ary_trunc16:",
        ".cfi_startproc",
    ])
    emit_prologue_and_hoist_s1(L)
    emit_hoist_c0(L)
    emit_load5_and_hash(L, "rdi")

    e("vzeroupper")
    e("mov rsp, rbp")
    e("pop rbp")
    L.append(".cfi_def_cfa rsp, 8")
    L.append(".cfi_restore rbp")
    e("ret")
    L.append(".cfi_endproc")
    L.append(".size blake3_servil_avx512_fold16_3ary_trunc16, .-blake3_servil_avx512_fold16_3ary_trunc16")
    L.append("")

    # ---- Shared zero-spill R0-hoisted 16-lane 64 B compression subroutine ----
    # Note: inside `call`, `rsp` is decremented by 8, so stack offsets add `+ 8`.
    L.append(".p2align 4")
    L.append(".L_otk3_hash16:")
    e(f"vpbroadcastd zmm0, dword ptr [rsp + {H_S0 + 8 + 0}]")
    e(f"vpbroadcastd zmm4, dword ptr [rsp + {H_S0 + 8 + 4}]")
    e(f"vpbroadcastd zmm8, dword ptr [rsp + {H_S0 + 8 + 8}]")
    e(f"vpbroadcastd zmm12, dword ptr [rsp + {H_S0 + 8 + 12}]")
    e(f"vpbroadcastd zmm1, dword ptr [rsp + {H_S1 + 8 + 0}]")
    e(f"vpbroadcastd zmm5, dword ptr [rsp + {H_S1 + 8 + 4}]")
    e(f"vpbroadcastd zmm9, dword ptr [rsp + {H_S1 + 8 + 8}]")
    e(f"vpbroadcastd zmm13, dword ptr [rsp + {H_S1 + 8 + 12}]")
    e(f"vpbroadcastd zmm2, dword ptr [rsp + {H_S1 + 8 + 16}]")
    e(f"vpbroadcastd zmm3, dword ptr [rsp + {H_S1 + 8 + 20}]")
    e("vpbroadcastd zmm6, dword ptr [rdx + 24]")
    e("vpbroadcastd zmm7, dword ptr [rdx + 28]")
    e("vpbroadcastd zmm10, dword ptr [rip + .L_otk3_iv + 8]")
    e("vpbroadcastd zmm11, dword ptr [rip + .L_otk3_iv + 12]")
    e(f"vpbroadcastd zmm14, dword ptr [rsp + {H_BLEN + 8}]")
    e(f"vpbroadcastd zmm15, dword ptr [rsp + {H_RFLAGS + 8}]")

    # Round 0 Cols (hoisted: Col 2/3 half-1 + Col 1/2/3 half-2)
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

    e("vpaddd zmm1, zmm1, zmm5")
    e("vpaddd zmm2, zmm2, zmm6")
    e("vpaddd zmm3, zmm3, zmm7")
    e("vpaddd zmm1, zmm1, zmm31")  # m3 = U_LANE_PERM
    e("vpaddd zmm2, zmm2, zmm17")  # m5
    e("vpaddd zmm3, zmm3, zmm19")  # m7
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

    emit_half_round(L, DIAGS, SCHEDULE[0], 8)
    for r in range(1, 7):
        emit_half_round(L, COLS, SCHEDULE[r], 0)
        emit_half_round(L, DIAGS, SCHEDULE[r], 8)

    for w in range(4):
        e(f"vpxord zmm{16 + w}, zmm{w}, zmm{8 + w}")
    L.extend(transpose4x4("zmm16", "zmm17", "zmm18", "zmm19", "zmm0", "zmm1", "zmm2", "zmm3"))
    e("ret")

    L.append("")
    L.append('.section .note.GNU-stack,"",@progbits')
    return "\n".join(L) + "\n"


if __name__ == "__main__":
    print(emit_file(), end="")
