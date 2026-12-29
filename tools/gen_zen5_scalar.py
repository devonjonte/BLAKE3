#!/usr/bin/env python3
"""Generate c/blake3_zen5_scalar_x86-64_unix.S: compact rolled 7-round scalar +
AVX-512 `vpermd` multi-block compression loop for AMD Zen 5 (`wide_avx512()`).

    python3 tools/gen_zen5_scalar.py > c/blake3_zen5_scalar_x86-64_unix.S

Contract (System V AMD64; Linux, macOS, and Windows via `extern "sysv64"`):

    blake3_servil_zen5_scalar_run(cv, prefix, prefix_blocks, last, counter, packed)
    - cv (rdi): 8 little-endian u32 words, read and updated in place.
    - prefix (rsi): `prefix_blocks` contiguous 64-byte blocks (0..=16).
    - prefix_blocks (rdx): number of whole 64-byte prefix blocks.
    - last (rcx): NULL (no trailing block) or 64 readable bytes.
    - counter (r8): 64-bit chunk counter.
    - packed (r9): flags | (flags_start << 8) | (last_len << 16) | (last_flags << 24).

Keeps 12 of the 16 BLAKE3 state words (`s[0..8]` and `s[12..16]`) permanently
in GPRs (`r8d..r15d`, `ebx`, `ecx`, `edx`, `esi`) across all 7 rounds and
keeps `cv[0..8]` live in `r8d..r15d` across all blocks. Uses one AVX-512
`vpermd` per round on the vector unit to double-buffer the next round's 16
permuted message words into 64-byte-aligned `[rsp]` / `[rsp + 64]`, avoiding
indirect schedule indexing and store-to-load forwarding stalls.

Zero `.rodata` relocations (permute vector is built from immediates once at
entry); Win64 COFF SEH unwind metadata is emitted automatically by `build/asm.rs`.
Proved bit-exact against C2SP `Blake3.BLAKE3_COMPRESS` across every prefix
count (0..=16 without last, 0..=15 with last) and every entry-stack alignment
by `tools/verify/prove_x86.py` (Z3).
"""
import sys


def qword_pair(reg, pair, tmp='rax'):
    lo, hi = pair
    return [f'mov {tmp}, {lo:#018x}', f'vmovq {reg}, {tmp}', f'mov {tmp}, {hi:#018x}', f'vpinsrq {reg}, {reg}, {tmp}, 1']


def half_round(quads, msg_base):
    """Four 4-way interleaved BLAKE3 quarter-rounds.
    Each entry is `(a, b, c_off, d, mx_idx, my_idx)`.
    """
    ins = []
    # Wave 1: all 4 columns/diagonals start `a += b + mx; d = ror16(d ^ a)` in parallel.
    for a, b, _c, _d, mx, _my in quads:
        ins.append(f'add {a}, {b}')
        ins.append(f'add {a}, dword ptr [rdi + {4 * (msg_base + mx)}]')
    for a, _b, _c, d, _mx, _my in quads:
        ins.append(f'xor {d}, {a}')
        ins.append(f'ror {d}, 16')
    # Wave 2: finish each quarter-round keeping `c` in `eax` (1 load + 1 store per G).
    for a, b, c_off, d, _mx, my in quads:
        ins += [
            f'mov eax, dword ptr [rsp + {c_off}]',
            f'add eax, {d}',
            f'xor {b}, eax',
            f'ror {b}, 12',
            f'add {a}, {b}',
            f'add {a}, dword ptr [rdi + {4 * (msg_base + my)}]',
            f'xor {d}, {a}',
            f'ror {d}, 8',
            f'add eax, {d}',
            f'xor {b}, eax',
            f'ror {b}, 7',
            f'mov dword ptr [rsp + {c_off}], eax',
        ]
    return ins


def kernel_zen5_scalar_run():
    name = 'blake3_servil_zen5_scalar_run'
    # State mapping: s0..s7 = r8d..r15d, s8..s11 = [rsp+128..140], s12..s15 = ebx,ecx,edx,esi.
    cols = [
        ('r8d',  'r12d', 128, 'ebx', 0, 1),
        ('r9d',  'r13d', 132, 'ecx', 2, 3),
        ('r10d', 'r14d', 136, 'edx', 4, 5),
        ('r11d', 'r15d', 140, 'esi', 6, 7),
    ]
    diags = [
        ('r8d',  'r13d', 136, 'esi', 0, 1),
        ('r9d',  'r14d', 140, 'ebx', 2, 3),
        ('r10d', 'r15d', 128, 'ecx', 4, 5),
        ('r11d', 'r12d', 132, 'edx', 6, 7),
    ]

    return [
        '.p2align 6',
        f'{name}:',
        f'_{name}:',
        '_CET_ENDBR',
        'push rbp',
        'push rbx',
        'push r12',
        'push r13',
        'push r14',
        'push r15',
        'mov rbp, rsp',
        'and rsp, -64',
        'sub rsp, 256',
        'test rdx, rdx',
        'jnz 1f',
        'test rcx, rcx',
        'jz 7f',
        '1:',
        'mov qword ptr [rsp + 152], rdi',
        'mov qword ptr [rsp + 160], rsi',
        'mov qword ptr [rsp + 168], rdx',
        'mov qword ptr [rsp + 176], rcx',
        'mov qword ptr [rsp + 184], r8',
        'mov eax, r9d',
        'and eax, 0xff',
        'mov dword ptr [rsp + 192], eax',
        'mov ebx, r9d',
        'shr ebx, 8',
        'and ebx, 0xff',
        'or eax, ebx',
        'mov dword ptr [rsp + 196], eax',
        'mov eax, r9d',
        'shr eax, 16',
        'and eax, 0xff',
        'mov dword ptr [rsp + 200], eax',
        'mov eax, r9d',
        'shr eax, 24',
        'and eax, 0xff',
        'mov dword ptr [rsp + 204], eax',
        # Build zmm0 = [2,6,3,10, 7,0,4,13, 1,11,12,5, 9,14,15,8] from immediates.
        *qword_pair('xmm0', (0x0000000600000002, 0x0000000a00000003), 'rax'),
        *qword_pair('xmm2', (0x0000000000000007, 0x0000000d00000004), 'rax'),
        'vinserti32x4 zmm0, zmm0, xmm2, 1',
        *qword_pair('xmm2', (0x0000000b00000001, 0x000000050000000c), 'rax'),
        'vinserti32x4 zmm0, zmm0, xmm2, 2',
        *qword_pair('xmm2', (0x0000000e00000009, 0x000000080000000f), 'rax'),
        'vinserti32x4 zmm0, zmm0, xmm2, 3',
        # Load cv[0..8] into r8d..r15d once for the entire run.
        'mov r8d, dword ptr [rdi]',
        'mov r9d, dword ptr [rdi + 4]',
        'mov r10d, dword ptr [rdi + 8]',
        'mov r11d, dword ptr [rdi + 12]',
        'mov r12d, dword ptr [rdi + 16]',
        'mov r13d, dword ptr [rdi + 20]',
        'mov r14d, dword ptr [rdi + 24]',
        'mov r15d, dword ptr [rdi + 28]',
        '2:',
        'mov rax, qword ptr [rsp + 168]',
        'test rax, rax',
        'jz 3f',
        'dec rax',
        'mov qword ptr [rsp + 168], rax',
        'mov rdi, qword ptr [rsp + 160]',
        'lea rax, [rdi + 64]',
        'mov qword ptr [rsp + 160], rax',
        'mov edx, 64',
        'mov esi, dword ptr [rsp + 196]',
        'mov eax, dword ptr [rsp + 192]',
        'mov dword ptr [rsp + 196], eax',
        'jmp 4f',
        '3:',
        'mov rdi, qword ptr [rsp + 176]',
        'test rdi, rdi',
        'jz 6f',
        'xor eax, eax',
        'mov qword ptr [rsp + 176], rax',
        'mov edx, dword ptr [rsp + 200]',
        'mov esi, dword ptr [rsp + 196]',
        'or esi, dword ptr [rsp + 204]',
        '4:',
        'mov dword ptr [rsp + 128], 0x6a09e667',
        'mov dword ptr [rsp + 132], 0xbb67ae85',
        'mov dword ptr [rsp + 136], 0x3c6ef372',
        'mov dword ptr [rsp + 140], 0xa54ff53a',
        'mov ebx, dword ptr [rsp + 184]',
        'mov ecx, dword ptr [rsp + 188]',
        'vmovdqu32 zmm1, zmmword ptr [rdi]',
        'mov dword ptr [rsp + 144], 7',
        'mov dword ptr [rsp + 148], 0',
        '.p2align 4',
        '5:',
        'vpermd zmm1, zmm0, zmm1',
        'mov eax, dword ptr [rsp + 148]',
        'vmovdqu32 zmmword ptr [rsp + rax], zmm1',
        *half_round(cols, 0),
        *half_round(diags, 8),
        'mov eax, dword ptr [rsp + 148]',
        'lea rdi, [rsp + rax]',
        'xor eax, 64',
        'mov dword ptr [rsp + 148], eax',
        'mov eax, dword ptr [rsp + 144]',
        'dec eax',
        'mov dword ptr [rsp + 144], eax',
        'jnz 5b',
        'xor r8d, dword ptr [rsp + 128]',
        'xor r9d, dword ptr [rsp + 132]',
        'xor r10d, dword ptr [rsp + 136]',
        'xor r11d, dword ptr [rsp + 140]',
        'xor r12d, ebx',
        'xor r13d, ecx',
        'xor r14d, edx',
        'xor r15d, esi',
        'jmp 2b',
        '6:',
        'mov rdi, qword ptr [rsp + 152]',
        'mov dword ptr [rdi], r8d',
        'mov dword ptr [rdi + 4], r9d',
        'mov dword ptr [rdi + 8], r10d',
        'mov dword ptr [rdi + 12], r11d',
        'mov dword ptr [rdi + 16], r12d',
        'mov dword ptr [rdi + 20], r13d',
        'mov dword ptr [rdi + 24], r14d',
        'mov dword ptr [rdi + 28], r15d',
        'vzeroupper',
        '7:',
        'mov rsp, rbp',
        'pop r15',
        'pop r14',
        'pop r13',
        'pop r12',
        'pop rbx',
        'pop rbp',
        'ret',
    ]


def main():
    print('// Generated by tools/gen_zen5_scalar.py: edit that, not this.')
    print('#if defined(__ELF__) && defined(__linux__)\n.section .note.GNU-stack,"",%progbits\n#endif')
    print('#if defined(__ELF__) && defined(__CET__) && defined(__has_include)\n#if __has_include(<cet.h>)\n#include <cet.h>\n#endif\n#endif')
    print('#if !defined(_CET_ENDBR)\n#define _CET_ENDBR\n#endif')
    print('.intel_syntax noprefix')
    print('.global blake3_servil_zen5_scalar_run\n.global _blake3_servil_zen5_scalar_run')
    print('#ifdef __APPLE__\n.text\n#else\n.section .text\n#endif')
    for line in kernel_zen5_scalar_run():
        print(line if line.endswith(':') or line.startswith('.') or line == '_CET_ENDBR' else f'        {line}')
    return 0


if __name__ == '__main__':
    sys.exit(main())
