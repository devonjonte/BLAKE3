//! Direct-load SIMD kernels for [`crate::throughput::hash_pairs_16_trunc16`],
//! [`crate::throughput::hash_pairs_20_trunc20`],
//! [`crate::throughput::hash_pairs_24_trunc24`], and their
//! [`crate::throughput::TreeHasher`] counterparts.
//!
//! Each output `out[i]` (`N` bytes, `N in {16, 20, 24}`) is the truncated BLAKE3
//! digest of the `(16 + 2 * N)`-byte message:
//! `[prefix(12) || start_u.wrapping_add(i as u32).to_le_bytes()(4) || children[2*i](N) || children[2*i+1](N)]`,
//! read directly from `children` with zero intermediate packing buffer.

use crate::{CHUNK_END, CHUNK_START, CVWords, ROOT, platform::Platform};

/// Minimum pairs remainder routed through the 11-lane NEON pairs kernel
/// (overlapping in-place when `done > 0`, padded stack tail when `done == 0`;
/// 6 lets WOTS_OTK L=48 `h=2` (6 pairs) and 0x5B `h_commit` (6 pairs) run in
/// 1 p11 call while keeping 4-pair batches on 4-lane NEON).
#[cfg(target_arch = "aarch64")]
const NEON_PAIRS_PAD_MIN: usize = 6;
/// Minimum pairs remainder padded into 8-lane AVX2 on x86-64 (`N = 1..=2`
/// stay serial for lone batches on AVX2 and `!wide` AVX-512; measured on EPYC
/// 9255 / Ice Lake / Zen 3 at `-22%..-56%` faster for `3..=7` pairs).
#[cfg(target_arch = "x86_64")]
const X86_PAIRS_PAD_MIN: usize = 3;
/// Minimum pairs remainder padded into 16-lane AVX-512 on wide AVX-512 (Zen 5:
/// measured `-41.7%` faster at `N = 2`, `102.6 ns` vs `176.0 ns`).
#[cfg(target_arch = "x86_64")]
const X86_PAIRS_PAD_MIN_WIDE: usize = 2;
/// Minimum pairs remainder for zero-copy overlapping 8-lane AVX2 tail when `done > 0`.
#[cfg(target_arch = "x86_64")]
const X86_PAIRS_OVERLAP_MIN: usize = 2;

#[cfg(target_arch = "x86_64")]
type X86PairsKernel = unsafe extern "C" fn(*const u8, u64, *const u32, u64, *const u32, *mut u8);

#[cfg(target_arch = "x86_64")]
#[inline]
fn x86_pairs_kernels<const N: usize>() -> (X86PairsKernel, X86PairsKernel, X86PairsKernel) {
    match N {
        16 => (ffi_x86::blake3_servil_avx512_pairs16_x32_trunc16, ffi_x86::blake3_servil_avx512_pairs16_trunc16, ffi_x86::blake3_servil_avx2_pairs16_trunc16),
        20 => (ffi_x86::blake3_servil_avx512_pairs20_x32_trunc20, ffi_x86::blake3_servil_avx512_pairs20_trunc20, ffi_x86::blake3_servil_avx2_pairs20_trunc20),
        24 => (ffi_x86::blake3_servil_avx512_pairs24_x32_trunc24, ffi_x86::blake3_servil_avx512_pairs24_trunc24, ffi_x86::blake3_servil_avx2_pairs24_trunc24),
        _ => unreachable!("pairs width N must be 16, 20, or 24"),
    }
}

#[cfg(target_arch = "aarch64")]
#[inline]
fn sme2_pairs_kernel<const N: usize>() -> unsafe extern "C" fn(*const u8, *const u32, *const u32, u64, *mut u8, u64) -> u64 {
    match N {
        16 => ffi_sme2::blake3_servil_sme2_pairs16_trunc16,
        20 => ffi_sme2::blake3_servil_sme2_pairs20_trunc20,
        24 => ffi_sme2::blake3_servil_sme2_pairs24_trunc24,
        _ => unreachable!("pairs width N must be 16, 20, or 24"),
    }
}

#[cfg(target_arch = "aarch64")]
#[inline]
fn neon_pairs_kernel<const N: usize>() -> unsafe extern "C" fn(*const u8, u64, *const u32, u64, *const u32, *mut u8) {
    match N {
        16 => ffi_neon::blake3_servil_neon_p11_pairs16_trunc16,
        20 => ffi_neon::blake3_servil_neon_p11_pairs20_trunc20,
        24 => ffi_neon::blake3_servil_neon_p11_pairs24_trunc24,
        _ => unreachable!("pairs width N must be 16, 20, or 24"),
    }
}

#[cfg(target_arch = "x86_64")]
#[inline(never)]
fn x86_pairs_tail<const N: usize, const W: usize>(
    kernel: X86PairsKernel,
    prefix_w: &[u32; 3],
    start_u: u32,
    children: &[[u8; N]],
    key: &CVWords,
    root_flags: u32,
    out: &mut [[u8; N]],
) {
    const { assert!(N == 16 || N == 20 || N == 24, "pairs width must be 16, 20, or 24") };
    const { assert!(W == 8 || W == 16, "x86 pairs tail width is 8 or 16") };
    assert!((X86_PAIRS_PAD_MIN_WIDE..W).contains(&out.len()), "x86 pairs tail count must be in {X86_PAIRS_PAD_MIN_WIDE}..{W}");
    assert_eq!(children.len(), out.len() * 2, "x86 pairs tail children count mismatch");
    let mut pad_in = [[0u8; N]; 32];
    pad_in[..children.len()].copy_from_slice(children);
    let mut pad_out = [[0u8; N]; W];
    crate::ran_kernel(kernel as *const ());
    // Sound: caller verified AVX-512 (W == 16) or AVX2 (W == 8); `pad_in`
    // holds at least `2 * W` initialized `N`-byte items and `pad_out` holds
    // `W` writable `N`-byte slots matching `kernel`.
    unsafe {
        kernel(pad_in.as_ptr().cast(), 1, prefix_w.as_ptr(), start_and_flags_u64(start_u, root_flags), key.as_ptr(), pad_out.as_mut_ptr().cast());
    }
    out.copy_from_slice(&pad_out[..out.len()]);
}

#[inline]
fn wrapping_add_usize(start: u32, delta: usize) -> u32 {
    let bytes = delta.to_le_bytes();
    start.wrapping_add(u32::from_le_bytes([bytes[0], bytes[1], bytes[2], bytes[3]]))
}

#[inline]
#[cfg_attr(not(any(target_arch = "x86_64", target_arch = "aarch64")), allow(dead_code))]
fn prefix_words(prefix: &[u8; 12]) -> [u32; 3] {
    [
        u32::from_le_bytes([prefix[0], prefix[1], prefix[2], prefix[3]]),
        u32::from_le_bytes([prefix[4], prefix[5], prefix[6], prefix[7]]),
        u32::from_le_bytes([prefix[8], prefix[9], prefix[10], prefix[11]]),
    ]
}

#[inline]
#[cfg_attr(not(any(target_arch = "x86_64", target_arch = "aarch64")), allow(dead_code))]
fn start_and_flags_u64(start_u: u32, root_flags: u32) -> u64 {
    u64::from(start_u) | (u64::from(root_flags) << 32)
}

#[cfg(target_arch = "aarch64")]
#[inline(never)]
fn neon_pairs_tail<const N: usize>(prefix_w: &[u32; 3], start_u: u32, children: &[[u8; N]], key: &CVWords, root_flags: u32, out: &mut [[u8; N]]) {
    const { assert!(N == 16 || N == 20 || N == 24, "pairs width must be 16, 20, or 24") };
    assert!((NEON_PAIRS_PAD_MIN..11).contains(&out.len()), "NEON pairs tail count must be in {NEON_PAIRS_PAD_MIN}..11");
    assert_eq!(children.len(), out.len() * 2, "NEON pairs tail children count mismatch");
    let kernel = neon_pairs_kernel::<N>();
    let mut pad_in = [[0u8; N]; 22];
    pad_in[..children.len()].copy_from_slice(children);
    let mut pad_out = [[0u8; N]; 11];
    // Sound: AArch64 NEON is mandatory on `Platform::NEON`/`SME2`; `pad_in`
    // holds 22 initialized `N`-byte items and `pad_out` holds 11 writable
    // `N`-byte slots matching `kernel`.
    unsafe {
        kernel(pad_in.as_ptr().cast(), 1, prefix_w.as_ptr(), start_and_flags_u64(start_u, root_flags), key.as_ptr(), pad_out.as_mut_ptr().cast());
    }
    crate::ran_kernel(kernel as *const ());
    out.copy_from_slice(&pad_out[..out.len()]);
}

/// Hash `out.len()` adjacent 16-byte child pairs on `platform` with prefix
/// `prefix` and wrapping u32 index `start_u + i`, writing 16-byte digests to
/// `out`. Requires `children.len() == 2 * out.len()`.
pub(crate) fn hash_pairs_16_trunc16_on(
    prefix: &[u8; 12],
    start_u: u32,
    children: &[[u8; 16]],
    key: &CVWords,
    flags: u8,
    out: &mut [[u8; 16]],
    platform: Platform,
) {
    hash_pairs_on::<16, 48>(prefix, start_u, children, key, flags, out, platform);
}

/// Hash `out.len()` adjacent 20-byte child pairs on `platform` with prefix
/// `prefix` and wrapping u32 index `start_u + i`, writing 20-byte digests to
/// `out`. Requires `children.len() == 2 * out.len()`.
pub(crate) fn hash_pairs_20_trunc20_on(
    prefix: &[u8; 12],
    start_u: u32,
    children: &[[u8; 20]],
    key: &CVWords,
    flags: u8,
    out: &mut [[u8; 20]],
    platform: Platform,
) {
    hash_pairs_on::<20, 56>(prefix, start_u, children, key, flags, out, platform);
}

/// Hash `out.len()` adjacent 24-byte child pairs on `platform` with prefix
/// `prefix` and wrapping u32 index `start_u + i`, writing 24-byte digests to
/// `out`. Requires `children.len() == 2 * out.len()`.
pub(crate) fn hash_pairs_24_trunc24_on(
    prefix: &[u8; 12],
    start_u: u32,
    children: &[[u8; 24]],
    key: &CVWords,
    flags: u8,
    out: &mut [[u8; 24]],
    platform: Platform,
) {
    hash_pairs_on::<24, 64>(prefix, start_u, children, key, flags, out, platform);
}

fn hash_pairs_on<const N: usize, const MSG_LEN: usize>(
    prefix: &[u8; 12],
    start_u: u32,
    children: &[[u8; N]],
    key: &CVWords,
    flags: u8,
    out: &mut [[u8; N]],
    platform: Platform,
) {
    const {
        assert!((N == 16 && MSG_LEN == 48) || (N == 20 && MSG_LEN == 56) || (N == 24 && MSG_LEN == 64), "pairs width must be (16, 48), (20, 56), or (24, 64)");
    }
    assert_eq!(children.len(), out.len().checked_mul(2).expect("pairs children count overflow"), "children.len() must equal 2 * out.len()",);
    if out.is_empty() {
        return;
    }
    #[cfg_attr(not(any(target_arch = "x86_64", target_arch = "aarch64")), allow(unused_variables))]
    let root_flags = u32::from(flags | CHUNK_START | CHUNK_END | ROOT);
    #[cfg_attr(not(any(target_arch = "x86_64", target_arch = "aarch64")), allow(unused_variables))]
    let prefix_w = prefix_words(prefix);
    #[cfg_attr(not(any(target_arch = "x86_64", target_arch = "aarch64")), allow(unused_mut))]
    let mut done = 0usize;

    #[cfg(target_arch = "aarch64")]
    let _turn = crate::platform::Sme2Turn::take(platform, out.len() >= 16);
    #[cfg(target_arch = "aarch64")]
    let platform = _turn.platform();

    #[cfg(target_arch = "aarch64")]
    if matches!(platform, Platform::SME2 { .. }) {
        let groups = out.len() / 16;
        if groups > 0 {
            let kernel = sme2_pairs_kernel::<N>();
            // Sound: `Platform::SME2` verified SME2 support and `_turn` holds
            // the SME2 turn; `children` holds at least `32 * groups`
            // `N`-byte items and `out` holds at least `16 * groups` `N`-byte
            // slots. The kernel verifies SVL == 16 via `rdsvl` before touching
            // ZA/streaming state and writes `out` only when returning 16.
            let svl = unsafe {
                kernel(
                    children.as_ptr().cast(),
                    prefix_w.as_ptr(),
                    key.as_ptr(),
                    start_and_flags_u64(start_u, root_flags),
                    out.as_mut_ptr().cast(),
                    groups as u64,
                )
            };
            if svl == 16 {
                crate::ran_kernel(kernel as *const ());
                done += groups * 16;
            }
        }
    }

    #[cfg(target_arch = "aarch64")]
    if matches!(platform, Platform::NEON { .. } | Platform::SME2 { .. }) {
        let kernel = neon_pairs_kernel::<N>();
        let rem = out.len() - done;
        let groups = rem / 11;
        if groups > 0 {
            let u = wrapping_add_usize(start_u, done);
            // Sound: AArch64 NEON is mandatory on `Platform::NEON`/`SME2`;
            // `children[2 * done..]` holds at least `22 * groups` `N`-byte
            // items and `out[done..]` holds at least `11 * groups` `N`-byte slots.
            unsafe {
                kernel(
                    children[2 * done..].as_ptr().cast(),
                    groups as u64,
                    prefix_w.as_ptr(),
                    start_and_flags_u64(u, root_flags),
                    key.as_ptr(),
                    out[done..].as_mut_ptr().cast(),
                );
            }
            crate::ran_kernel(kernel as *const ());
            done += groups * 11;
        }
        let rem = out.len() - done;
        if rem >= NEON_PAIRS_PAD_MIN {
            if done > 0 {
                let tail_start = out.len() - 11;
                let u = wrapping_add_usize(start_u, tail_start);
                // Sound: `done > 0` guarantees `out.len() >= 11`, so
                // `children[2 * tail_start..]` holds 22 `N`-byte items and
                // `out[tail_start..]` holds 11 writable `N`-byte slots.
                unsafe {
                    kernel(
                        children[2 * tail_start..].as_ptr().cast(),
                        1,
                        prefix_w.as_ptr(),
                        start_and_flags_u64(u, root_flags),
                        key.as_ptr(),
                        out[tail_start..].as_mut_ptr().cast(),
                    );
                }
                crate::ran_kernel(kernel as *const ());
            } else {
                neon_pairs_tail::<N>(&prefix_w, start_u, children, key, root_flags, out);
            }
            done += rem;
        }
    }

    #[cfg(target_arch = "x86_64")]
    {
        done += hash_pairs_x86::<N>(&prefix_w, start_u, children, key, root_flags, out, platform, crate::platform::wide_avx512());
    }

    #[cfg(all(target_arch = "arm", blake3_cortex_m_mve))]
    {
        done += crate::cortex_m::hash_pairs_mve::<N, MSG_LEN>(&prefix_w, start_u, children, key, flags | CHUNK_START | CHUNK_END | ROOT, out);
    }

    let rem = out.len() - done;
    if rem == 0 {
        return;
    }
    #[cfg(target_arch = "aarch64")]
    let tail_platform = Platform::own_core();
    #[cfg(not(target_arch = "aarch64"))]
    let tail_platform = platform;
    #[cfg(target_arch = "x86_64")]
    let serial_limit = if matches!(platform, Platform::AVX512 { .. } | Platform::AVX2 { .. }) { 2 } else { 1 };
    #[cfg(target_arch = "arm")]
    let serial_limit = usize::MAX;
    #[cfg(not(any(target_arch = "x86_64", target_arch = "arm")))]
    let serial_limit = 1usize;
    if rem <= serial_limit {
        for idx in done..out.len() {
            let mut msg = [0u8; MSG_LEN];
            msg[..12].copy_from_slice(prefix);
            msg[12..16].copy_from_slice(&wrapping_add_usize(start_u, idx).to_le_bytes());
            msg[16..16 + N].copy_from_slice(&children[2 * idx]);
            msg[16 + N..MSG_LEN].copy_from_slice(&children[2 * idx + 1]);
            let h = crate::hash_serial_on(&msg, key, flags, tail_platform);
            out[idx].copy_from_slice(&h.as_bytes()[..N]);
        }
        return;
    }
    let mut tail_buf = [[0u8; MSG_LEN]; 16];
    let mut off = done;
    while off < out.len() {
        let chunk = (out.len() - off).min(16);
        for j in 0..chunk {
            let idx = off + j;
            let dst = &mut tail_buf[j];
            dst[..12].copy_from_slice(prefix);
            dst[12..16].copy_from_slice(&wrapping_add_usize(start_u, idx).to_le_bytes());
            dst[16..16 + N].copy_from_slice(&children[2 * idx]);
            dst[16 + N..MSG_LEN].copy_from_slice(&children[2 * idx + 1]);
        }
        crate::many::hash_many_trunc_on::<N>(tail_buf[..chunk].as_flattened(), MSG_LEN, MSG_LEN, key, flags, &mut out[off..off + chunk], tail_platform);
        off += chunk;
    }
}

#[cfg(target_arch = "x86_64")]
#[inline]
#[allow(clippy::too_many_arguments)]
fn hash_pairs_x86<const N: usize>(
    prefix_w: &[u32; 3],
    start_u: u32,
    children: &[[u8; N]],
    key: &CVWords,
    root_flags: u32,
    out: &mut [[u8; N]],
    platform: Platform,
    wide: bool,
) -> usize {
    let (k512_x32, k512, k2) = x86_pairs_kernels::<N>();
    let mut done = 0usize;

    if matches!(platform, Platform::AVX512 { .. }) {
        let groups32 = out.len() / 32;
        if groups32 > 0 {
            crate::ran_kernel(k512_x32 as *const ());
            // Sound: `Platform::AVX512` verified AVX-512F+VL; `children` holds
            // at least `64 * groups32` `N`-byte items and `out` holds at least
            // `32 * groups32` `N`-byte slots matching `k512_x32`.
            unsafe {
                k512_x32(
                    children.as_ptr().cast(),
                    groups32 as u64,
                    prefix_w.as_ptr(),
                    start_and_flags_u64(start_u, root_flags),
                    key.as_ptr(),
                    out.as_mut_ptr().cast(),
                );
            }
            done += groups32 * 32;
        }
        let rem = out.len() - done;
        // When `done > 0` (`out.len() >= 32`), the 32-lane pairs kernel is
        // already hot in L1I, so an overlapping `x32` tail finishes `rem >= 17`
        // with zero extra code footprint. For `17..=31` (`done == 0`), stay on
        // the already-hot 16-lane kernel + fast tail so small verify workloads
        // never evict L1I with a cold 11.5 KiB `x32` kernel.
        if wide && done > 0 && rem >= 17 {
            let tail_start = out.len() - 32;
            let u = wrapping_add_usize(start_u, tail_start);
            crate::ran_kernel(k512_x32 as *const ());
            // Sound: `Platform::AVX512` verified AVX-512F+VL; top-of-function
            // asserted `children.len() == out.len() * 2` and `done > 0`
            // guarantees `out.len() >= 32`, so `children[2 * tail_start..]`
            // holds `64` readable `N`-byte items and `out[tail_start..]` holds
            // `32` writable `N`-byte slots. Recomputing overlapping trailing
            // pairs writes identical deterministic digests in place.
            unsafe {
                k512_x32(
                    children[2 * tail_start..].as_ptr().cast(),
                    1,
                    prefix_w.as_ptr(),
                    start_and_flags_u64(u, root_flags),
                    key.as_ptr(),
                    out[tail_start..].as_mut_ptr().cast(),
                );
            }
            done += rem;
        }
        let rem = out.len() - done;
        let groups16 = rem / 16;
        if groups16 > 0 {
            let u = wrapping_add_usize(start_u, done);
            crate::ran_kernel(k512 as *const ());
            // Sound: `Platform::AVX512` verified AVX-512F+VL; `children[2 * done..]`
            // holds at least `32 * groups16` `N`-byte items and `out[done..]` holds
            // at least `16 * groups16` `N`-byte slots matching `k512`.
            unsafe {
                k512(
                    children[2 * done..].as_ptr().cast(),
                    groups16 as u64,
                    prefix_w.as_ptr(),
                    start_and_flags_u64(u, root_flags),
                    key.as_ptr(),
                    out[done..].as_mut_ptr().cast(),
                );
            }
            done += groups16 * 16;
        }
        let rem = out.len() - done;
        if (wide && rem >= X86_PAIRS_PAD_MIN_WIDE) || rem >= 9 {
            if done > 0 {
                let tail_start = out.len() - 16;
                let u = wrapping_add_usize(start_u, tail_start);
                crate::ran_kernel(k512 as *const ());
                // Sound: `done > 0` guarantees `out.len() >= 16`; recomputing
                // overlapping trailing pairs writes identical bytes in place.
                unsafe {
                    k512(
                        children[2 * tail_start..].as_ptr().cast(),
                        1,
                        prefix_w.as_ptr(),
                        start_and_flags_u64(u, root_flags),
                        key.as_ptr(),
                        out[tail_start..].as_mut_ptr().cast(),
                    );
                }
            } else {
                x86_pairs_tail::<N, 16>(k512, prefix_w, start_u, children, key, root_flags, out);
            }
            done += rem;
        }
    }

    if matches!(platform, Platform::AVX2 { .. } | Platform::AVX512 { .. }) {
        let rem = out.len() - done;
        let groups8 = rem / 8;
        if groups8 > 0 {
            let u = wrapping_add_usize(start_u, done);
            crate::ran_kernel(k2 as *const ());
            // Sound: `Platform::AVX2`/`AVX512` guarantees AVX2; `children[2 * done..]`
            // holds at least `16 * groups8` `N`-byte items and `out[done..]` holds
            // at least `8 * groups8` `N`-byte slots matching `k2`.
            unsafe {
                k2(
                    children[2 * done..].as_ptr().cast(),
                    groups8 as u64,
                    prefix_w.as_ptr(),
                    start_and_flags_u64(u, root_flags),
                    key.as_ptr(),
                    out[done..].as_mut_ptr().cast(),
                );
            }
            done += groups8 * 8;
        }
        let rem = out.len() - done;
        let min_pad = if done > 0 { X86_PAIRS_OVERLAP_MIN } else { X86_PAIRS_PAD_MIN };
        if rem >= min_pad {
            if done > 0 {
                let tail_start = out.len() - 8;
                let u = wrapping_add_usize(start_u, tail_start);
                crate::ran_kernel(k2 as *const ());
                // Sound: `done > 0` guarantees `out.len() >= 8`; recomputing
                // overlapping trailing pairs writes identical bytes in place.
                unsafe {
                    k2(
                        children[2 * tail_start..].as_ptr().cast(),
                        1,
                        prefix_w.as_ptr(),
                        start_and_flags_u64(u, root_flags),
                        key.as_ptr(),
                        out[tail_start..].as_mut_ptr().cast(),
                    );
                }
            } else {
                x86_pairs_tail::<N, 8>(k2, prefix_w, start_u, children, key, root_flags, out);
            }
            done += rem;
        }
    }

    done
}

#[cfg(target_arch = "x86_64")]
mod ffi_x86 {
    unsafe extern "C" {
        pub(super) fn blake3_servil_avx512_pairs16_x32_trunc16(
            children: *const u8,
            groups: u64,
            prefix: *const u32,
            start_and_flags: u64,
            key: *const u32,
            out: *mut u8,
        );
        pub(super) fn blake3_servil_avx512_pairs16_trunc16(
            children: *const u8,
            groups: u64,
            prefix: *const u32,
            start_and_flags: u64,
            key: *const u32,
            out: *mut u8,
        );
        pub(super) fn blake3_servil_avx2_pairs16_trunc16(
            children: *const u8,
            groups: u64,
            prefix: *const u32,
            start_and_flags: u64,
            key: *const u32,
            out: *mut u8,
        );
        pub(super) fn blake3_servil_avx512_pairs20_x32_trunc20(
            children: *const u8,
            groups: u64,
            prefix: *const u32,
            start_and_flags: u64,
            key: *const u32,
            out: *mut u8,
        );
        pub(super) fn blake3_servil_avx512_pairs20_trunc20(
            children: *const u8,
            groups: u64,
            prefix: *const u32,
            start_and_flags: u64,
            key: *const u32,
            out: *mut u8,
        );
        pub(super) fn blake3_servil_avx2_pairs20_trunc20(
            children: *const u8,
            groups: u64,
            prefix: *const u32,
            start_and_flags: u64,
            key: *const u32,
            out: *mut u8,
        );
        pub(super) fn blake3_servil_avx512_pairs24_x32_trunc24(
            children: *const u8,
            groups: u64,
            prefix: *const u32,
            start_and_flags: u64,
            key: *const u32,
            out: *mut u8,
        );
        pub(super) fn blake3_servil_avx512_pairs24_trunc24(
            children: *const u8,
            groups: u64,
            prefix: *const u32,
            start_and_flags: u64,
            key: *const u32,
            out: *mut u8,
        );
        pub(super) fn blake3_servil_avx2_pairs24_trunc24(
            children: *const u8,
            groups: u64,
            prefix: *const u32,
            start_and_flags: u64,
            key: *const u32,
            out: *mut u8,
        );
        pub(super) fn blake3_servil_avx512_fors_soa_16x10(
            fors_soa: *const u8,
            leaf_pfx: *const u32,
            node_pfx: *const u32,
            indices: *const u16,
            key: *const u32,
            rflags: u32,
            out: *mut u8,
        );
        pub(super) fn blake3_servil_avx512_otk48_trunc16(
            endpoints: *const u8,
            prefix: *const u32,
            key: *const u32,
            rflags: u32,
            out: *mut u8,
        );
        pub(super) fn blake3_servil_avx512_otk48_3ary_trunc16(
            endpoints: *const u8,
            prefix: *const u32,
            key: *const u32,
            rflags: u32,
            out6: *mut u8,
        );
        pub(super) fn blake3_servil_avx512_fold16_3ary_trunc16(
            roots: *const u8,
            prefix: *const u32,
            key: *const u32,
            rflags: u32,
            out6: *mut u8,
        );
    }
}

#[cfg(all(test, target_arch = "aarch64"))]
pub(crate) unsafe fn call_sme2_pairs(children: *const u8, prefix: *const u32, key: *const u32, start_and_flags: u64, out: *mut u8, groups: u64) -> u64 {
    // Sound: caller verified SME2 support and provided valid buffers covering
    // `16 * groups` 32-byte child pairs, 4 `u32` prefix words, 8 `u32` key words,
    // and `16 * groups` 16-byte outputs.
    unsafe { ffi_sme2::blake3_servil_sme2_pairs16_trunc16(children, prefix, key, start_and_flags, out, groups) }
}

#[cfg(all(test, target_arch = "aarch64"))]
pub(crate) unsafe fn call_sme2_pairs20(children: *const u8, prefix: *const u32, key: *const u32, start_and_flags: u64, out: *mut u8, groups: u64) -> u64 {
    // Sound: caller verified SME2 support and provided valid buffers covering
    // `16 * groups` 40-byte child pairs, 4 `u32` prefix words, 8 `u32` key words,
    // and `16 * groups` 20-byte outputs.
    unsafe { ffi_sme2::blake3_servil_sme2_pairs20_trunc20(children, prefix, key, start_and_flags, out, groups) }
}

#[cfg(all(test, target_arch = "aarch64"))]
pub(crate) unsafe fn call_sme2_pairs24(children: *const u8, prefix: *const u32, key: *const u32, start_and_flags: u64, out: *mut u8, groups: u64) -> u64 {
    // Sound: caller verified SME2 support and provided valid buffers covering
    // `16 * groups` 48-byte child pairs, 4 `u32` prefix words, 8 `u32` key words,
    // and `16 * groups` 24-byte outputs.
    unsafe { ffi_sme2::blake3_servil_sme2_pairs24_trunc24(children, prefix, key, start_and_flags, out, groups) }
}

#[inline]
fn compress_triple_16_scalar(
    prefix: &[u8; 12],
    h: u8,
    u: u32,
    c0: &[u8; 16],
    c1: &[u8; 16],
    c2: &[u8; 16],
    key: &CVWords,
    flags: u8,
    platform: Platform,
) -> [u8; 16] {
    let mut blk = [0u8; 64];
    blk[..12].copy_from_slice(prefix);
    blk[3] = h;
    blk[12..16].copy_from_slice(&u.to_le_bytes());
    blk[16..32].copy_from_slice(c0);
    blk[32..48].copy_from_slice(c1);
    blk[48..64].copy_from_slice(c2);
    let mut cv = *key;
    platform.compress_in_place(&mut cv, &blk, 64, 0, flags | CHUNK_START | CHUNK_END | ROOT);
    let mut out = [0u8; 16];
    for i in 0..4 {
        out[4 * i..4 * i + 4].copy_from_slice(&cv[i].to_le_bytes());
    }
    out
}

/// Fold `48` 16-byte Winternitz chain endpoints into a single 16-byte WOTS public key via
/// 3-ary 64-byte single-block nodes (`48 -> 16 -> 6 -> 2 -> 1`, 24 compressions exact, zero XOF)
/// using fused zero-spill AVX-512 on x86-64 and causal p11 NEON on AArch64.
pub(crate) fn hash_wots_otk48_3ary_trunc16_on(
    endpoints: &[[u8; 16]; 48],
    prefix: &[u8; 12],
    key: &CVWords,
    flags: u8,
    platform: Platform,
) -> [u8; 16] {
    #[cfg(target_arch = "aarch64")]
    if matches!(platform, Platform::NEON { .. } | Platform::SME2 { .. }) {
        let pfx_w = prefix_words(prefix);
        let root_flags = u32::from(flags | CHUNK_START | CHUNK_END | ROOT);
        let mut out = [0u8; 16];
        // Sound: AArch64 NEON is mandatory on `Platform::NEON`/`SME2`; `endpoints` holds
        // 48 * 16 B, `pfx_w` holds 3 u32s, `key` holds 8 u32s, `out` holds 16 B.
        unsafe {
            ffi_neon::blake3_servil_neon_otk48_3ary_trunc16(endpoints.as_ptr().cast(), pfx_w.as_ptr(), key.as_ptr(), root_flags, out.as_mut_ptr());
        }
        crate::ran_kernel(ffi_neon::blake3_servil_neon_otk48_3ary_trunc16 as *const ());
        return out;
    }

    #[cfg(target_arch = "x86_64")]
    if matches!(platform, Platform::AVX512 { .. }) {
        let pfx_w = prefix_words(prefix);
        let root_flags = u32::from(flags | CHUNK_START | CHUNK_END | ROOT);
        let mut b6 = [[0u8; 16]; 6];
        // Sound: `Platform::AVX512` verified AVX-512F+VL; `endpoints` holds
        // 48 * 16 B, `pfx_w` holds 3 u32s, `key` holds 8 u32s, `b6` holds 96 B.
        unsafe {
            ffi_x86::blake3_servil_avx512_otk48_3ary_trunc16(endpoints.as_ptr().cast(), pfx_w.as_ptr(), key.as_ptr(), root_flags, b6.as_mut_ptr().cast());
        }
        crate::ran_kernel(ffi_x86::blake3_servil_avx512_otk48_3ary_trunc16 as *const ());
        let b2_0 = compress_triple_16_scalar(prefix, 2, 0, &b6[0], &b6[1], &b6[2], key, flags, platform);
        let b2_1 = compress_triple_16_scalar(prefix, 2, 1, &b6[3], &b6[4], &b6[5], key, flags, platform);
        return crate::merkle_path::hash_merkle_path_16_on(prefix, 3, 0, &b2_0, &[b2_1], key, flags, platform);
    }

    // Portable fallback via Packed<64>:
    let mut msgs64 = [[0u8; 64]; 16];
    let mut b16 = [[0u8; 16]; 16];
    for (u, dst) in (0u32..16).zip(msgs64.iter_mut()) {
        let base = usize::try_from(u).unwrap_or(0) * 3;
        dst[..12].copy_from_slice(prefix);
        dst[3] = 0;
        dst[12..16].copy_from_slice(&u.to_le_bytes());
        dst[16..32].copy_from_slice(&endpoints[base]);
        dst[32..48].copy_from_slice(&endpoints[base + 1]);
        dst[48..64].copy_from_slice(&endpoints[base + 2]);
    }
    crate::many::hash_many_trunc_on::<16>(msgs64.as_flattened(), 64, 64, key, flags, &mut b16, platform);
    let mut pfx1 = *prefix;
    pfx1[3] = 1;
    hash_hcommit16_3ary_trunc16_on(&b16, &pfx1, key, flags, platform)
}

/// Fold `16` 16-byte FORS roots (or `b16` nodes) into one 16-byte digest via 3-ary 64-byte
/// single-block nodes (`16 -> 6 -> 2 -> 1`, 8 compressions exact, zero XOF), starting at height
/// `prefix[3]` (`0` for `H_COMMIT`, `1` when called as tail of `WOTS_OTK`).
pub(crate) fn hash_hcommit16_3ary_trunc16_on(
    roots: &[[u8; 16]; 16],
    prefix: &[u8; 12],
    key: &CVWords,
    flags: u8,
    platform: Platform,
) -> [u8; 16] {
    let h0 = prefix[3];
    #[cfg(target_arch = "aarch64")]
    if matches!(platform, Platform::NEON { .. } | Platform::SME2 { .. }) {
        let _ = h0;
        let pfx_w = prefix_words(prefix);
        let root_flags = u32::from(flags | CHUNK_START | CHUNK_END | ROOT);
        let mut out = [0u8; 16];
        // Sound: AArch64 NEON is mandatory on `Platform::NEON`/`SME2`; `roots` holds
        // 16 * 16 B, `pfx_w` holds 3 u32s, `key` holds 8 u32s, `out` holds 16 B.
        unsafe {
            ffi_neon::blake3_servil_neon_fold16_3ary_trunc16(roots.as_ptr().cast(), pfx_w.as_ptr(), key.as_ptr(), root_flags, out.as_mut_ptr());
        }
        crate::ran_kernel(ffi_neon::blake3_servil_neon_fold16_3ary_trunc16 as *const ());
        return out;
    }

    #[cfg(target_arch = "x86_64")]
    if matches!(platform, Platform::AVX512 { .. }) {
        let pfx_w = prefix_words(prefix);
        let root_flags = u32::from(flags | CHUNK_START | CHUNK_END | ROOT);
        let mut b6 = [[0u8; 16]; 6];
        // Sound: `Platform::AVX512` verified AVX-512F+VL; `roots` holds
        // 16 * 16 B, `pfx_w` holds 3 u32s, `key` holds 8 u32s, `b6` holds 96 B.
        unsafe {
            ffi_x86::blake3_servil_avx512_fold16_3ary_trunc16(roots.as_ptr().cast(), pfx_w.as_ptr(), key.as_ptr(), root_flags, b6.as_mut_ptr().cast());
        }
        crate::ran_kernel(ffi_x86::blake3_servil_avx512_fold16_3ary_trunc16 as *const ());
        let b2_0 = compress_triple_16_scalar(prefix, h0.wrapping_add(1), 0, &b6[0], &b6[1], &b6[2], key, flags, platform);
        let b2_1 = compress_triple_16_scalar(prefix, h0.wrapping_add(1), 1, &b6[3], &b6[4], &b6[5], key, flags, platform);
        return crate::merkle_path::hash_merkle_path_16_on(prefix, h0.wrapping_add(2), 0, &b2_0, &[b2_1], key, flags, platform);
    }

    let mut msgs64 = [[0u8; 64]; 5];
    let mut b6 = [[0u8; 16]; 6];
    for (u, dst) in (0u32..5).zip(msgs64.iter_mut()) {
        let base = usize::try_from(u).unwrap_or(0) * 3;
        dst[..12].copy_from_slice(prefix);
        dst[3] = h0;
        dst[12..16].copy_from_slice(&u.to_le_bytes());
        dst[16..32].copy_from_slice(&roots[base]);
        dst[32..48].copy_from_slice(&roots[base + 1]);
        dst[48..64].copy_from_slice(&roots[base + 2]);
    }
    crate::many::hash_many_trunc_on::<16>(msgs64.as_flattened(), 64, 64, key, flags, &mut b6[..5], platform);
    b6[5] = roots[15];
    let b2_0 = compress_triple_16_scalar(prefix, h0.wrapping_add(1), 0, &b6[0], &b6[1], &b6[2], key, flags, platform);
    let b2_1 = compress_triple_16_scalar(prefix, h0.wrapping_add(1), 1, &b6[3], &b6[4], &b6[5], key, flags, platform);
    crate::merkle_path::hash_merkle_path_16_on(prefix, h0.wrapping_add(2), 0, &b2_0, &[b2_1], key, flags, platform)
}

/// Fold `48` 16-byte Winternitz chain endpoints into a single 16-byte WOTS public key
/// (`48 -> 24 -> 12 -> 6 -> 3 -> 2 -> 1`, odd promotion at `h = 4`) via a single fused
/// AVX-512 kernel on x86-64 (or fast p11 `hash_pairs_16` on AArch64 / portable elsewhere).
pub(crate) fn hash_wots_otk48_trunc16_on(
    endpoints: &[[u8; 16]; 48],
    prefix: &[u8; 12],
    key: &CVWords,
    flags: u8,
    platform: Platform,
) -> [u8; 16] {
    #[cfg(target_arch = "aarch64")]
    if matches!(platform, Platform::NEON { .. } | Platform::SME2 { .. }) {
        let pfx_w = prefix_words(prefix);
        let root_flags = u32::from(flags | CHUNK_START | CHUNK_END | ROOT);
        let mut out = [0u8; 16];
        // Sound: AArch64 NEON is mandatory on `Platform::NEON`/`SME2`; `endpoints` holds
        // 48 * 16 B, `pfx_w` holds 3 u32s, `key` holds 8 u32s, `out` holds 16 B.
        unsafe {
            ffi_neon::blake3_servil_neon_otk48_trunc16(endpoints.as_ptr().cast(), pfx_w.as_ptr(), key.as_ptr(), root_flags, out.as_mut_ptr());
        }
        crate::ran_kernel(ffi_neon::blake3_servil_neon_otk48_trunc16 as *const ());
        return out;
    }

    #[cfg(target_arch = "x86_64")]
    if matches!(platform, Platform::AVX512 { .. }) {
        let pfx_w = prefix_words(prefix);
        let root_flags = u32::from(flags | CHUNK_START | CHUNK_END | ROOT);
        let mut b3 = [[0u8; 16]; 3];
        // Sound: `Platform::AVX512` verified AVX-512F+VL; `endpoints` holds
        // 48 * 16 B, `pfx_w` holds 3 u32s, `key` holds 8 u32s, `b3` holds 48 B.
        unsafe {
            ffi_x86::blake3_servil_avx512_otk48_trunc16(endpoints.as_ptr().cast(), pfx_w.as_ptr(), key.as_ptr(), root_flags, b3.as_mut_ptr().cast());
        }
        crate::ran_kernel(ffi_x86::blake3_servil_avx512_otk48_trunc16 as *const ());
        return crate::merkle_path::hash_merkle_path_16_on(prefix, 4, 0, &b3[0], &b3[1..3], key, flags, platform);
    }

    let mut pfx = *prefix;
    let mut buf_a = [[0u8; 16]; 24];
    let mut buf_b = [[0u8; 16]; 12];
    hash_pairs_16_trunc16_on(&pfx, 0, endpoints, key, flags, &mut buf_a, platform);
    pfx[3] = 1;
    hash_pairs_16_trunc16_on(&pfx, 0, &buf_a, key, flags, &mut buf_b, platform);
    pfx[3] = 2;
    hash_pairs_16_trunc16_on(&pfx, 0, &buf_b, key, flags, &mut buf_a[..6], platform);
    pfx[3] = 3;
    hash_pairs_16_trunc16_on(&pfx, 0, &buf_a[..6], key, flags, &mut buf_b[..3], platform);
    crate::merkle_path::hash_merkle_path_16_on(&pfx, 4, 0, &buf_b[0], &buf_b[1..3], key, flags, platform)
}

/// Verify 16 level-major (`SoA`) FORS trees of height `a = 10` (`11 * 256 = 2,816 B`)
/// in a single fused SME2 session on Apple Silicon (or batched 16-lane SIMD on x86-64 /
/// NEON / scalar elsewhere), writing the 16 16-byte tree roots into `out_roots`.
pub(crate) fn hash_fors_soa_16x10_trunc16_on(
    fors_soa: &[u8; 2_816],
    leaf_pfx: &[u8; 12],
    node_pfx: &[u8; 12],
    indices: &[u16; 16],
    key: &CVWords,
    flags: u8,
    out_roots: &mut [[u8; 16]; 16],
    platform: Platform,
) {
    #[cfg(target_arch = "aarch64")]
    if matches!(platform, Platform::NEON { .. } | Platform::SME2 { .. }) {
        let mut g_idx = [0u32; 16];
        for (r, &x_r) in indices.iter().enumerate() {
            g_idx[r] = ((r as u32) << 10) | u32::from(x_r);
        }
        let leaf_w = prefix_words(leaf_pfx);
        let node_w = prefix_words(node_pfx);
        let root_flags = u32::from(flags | CHUNK_START | CHUNK_END | ROOT);
        if matches!(platform, Platform::SME2 { .. }) {
            let turn = crate::platform::Sme2Turn::take(platform, true);
            if matches!(turn.platform(), Platform::SME2 { .. }) {
                // Sound: `Platform::SME2` verified SME2 support; `fors_soa` is 2,816 B,
                // prefixes are 3 u32s, key is 8 u32s, `g_idx` is 16 u32s, `out_roots` is 256 B.
                let svl = unsafe {
                    ffi_sme2::blake3_servil_sme2_fors_soa_16x10(
                        fors_soa.as_ptr(),
                        leaf_w.as_ptr(),
                        node_w.as_ptr(),
                        key.as_ptr(),
                        g_idx.as_ptr(),
                        root_flags,
                        out_roots.as_mut_ptr().cast(),
                    )
                };
                if svl == 16 {
                    crate::ran_kernel(ffi_sme2::blake3_servil_sme2_fors_soa_16x10 as *const ());
                    return;
                }
            }
        }
        // Sound: AArch64 NEON is mandatory on `Platform::NEON`/`SME2`; `fors_soa` is 2,816 B,
        // prefixes are 3 u32s, key is 8 u32s, `g_idx` is 16 u32s, `out_roots` is 256 B.
        unsafe {
            ffi_neon::blake3_servil_neon_fors_soa_16x10(
                fors_soa.as_ptr(),
                leaf_w.as_ptr(),
                node_w.as_ptr(),
                key.as_ptr(),
                g_idx.as_ptr(),
                root_flags,
                out_roots.as_mut_ptr().cast(),
            );
        }
        crate::ran_kernel(ffi_neon::blake3_servil_neon_fors_soa_16x10 as *const ());
        return;
    }

    #[cfg(target_arch = "x86_64")]
    if matches!(platform, Platform::AVX512 { .. }) {
        let leaf_w = prefix_words(leaf_pfx);
        let node_w = prefix_words(node_pfx);
        let root_flags = u32::from(flags | CHUNK_START | CHUNK_END | ROOT);
        // Sound: `Platform::AVX512` verified AVX-512F+VL; `fors_soa` is 2,816 B,
        // prefixes are 3 u32s, `indices` is 16 u16s, `key` is 8 u32s, `out_roots` is 256 B.
        unsafe {
            ffi_x86::blake3_servil_avx512_fors_soa_16x10(
                fors_soa.as_ptr(),
                leaf_w.as_ptr(),
                node_w.as_ptr(),
                indices.as_ptr(),
                key.as_ptr(),
                root_flags,
                out_roots.as_mut_ptr().cast(),
            );
        }
        crate::ran_kernel(ffi_x86::blake3_servil_avx512_fors_soa_16x10 as *const ());
        return;
    }

    // Portable batched 16-lane fallback (NEON / AVX2 / MVE / scalar):
    let mut b32 = [[0u8; 32]; 16];
    for (r_u32, (r, &x_r)) in (0u32..16).zip(indices.iter().enumerate()) {
        let g = (r_u32 << 10) | u32::from(x_r);
        let dst = &mut b32[r];
        dst[..12].copy_from_slice(leaf_pfx);
        dst[12..16].copy_from_slice(&g.to_le_bytes());
        dst[16..32].copy_from_slice(&fors_soa[r * 16..(r + 1) * 16]);
    }
    crate::many::hash_many_trunc_on::<16>(b32.as_flattened(), 32, 32, key, flags, out_roots, platform);

    let mut b48 = [[0u8; 48]; 16];
    let mut cur = *out_roots;
    let mut pfx = *node_pfx;
    for h in 0..10u8 {
        pfx[3] = h;
        let strip_off = (usize::from(h) + 1) * 256;
        for (r_u32, (r, &x_r)) in (0u32..16).zip(indices.iter().enumerate()) {
            let x = u32::from(x_r);
            let u = ((r_u32 << 10) | x) >> (u32::from(h) + 1);
            let sib = &fors_soa[strip_off + r * 16..strip_off + (r + 1) * 16];
            let dst = &mut b48[r];
            dst[..12].copy_from_slice(&pfx);
            dst[12..16].copy_from_slice(&u.to_le_bytes());
            if ((x >> h) & 1) == 0 {
                dst[16..32].copy_from_slice(&cur[r]);
                dst[32..48].copy_from_slice(sib);
            } else {
                dst[16..32].copy_from_slice(sib);
                dst[32..48].copy_from_slice(&cur[r]);
            }
        }
        crate::many::hash_many_trunc_on::<16>(b48.as_flattened(), 48, 48, key, flags, &mut cur, platform);
    }
    *out_roots = cur;
}

#[cfg(target_arch = "aarch64")]
mod ffi_sme2 {
    unsafe extern "C" {
        pub(super) fn blake3_servil_sme2_fors_soa_16x10(
            fors_soa: *const u8,
            leaf_pfx: *const u32,
            node_pfx: *const u32,
            key: *const u32,
            indices: *const u32,
            flags: u32,
            out_roots: *mut u8,
        ) -> u64;
        pub(super) fn blake3_servil_sme2_pairs16_trunc16(
            children: *const u8,
            prefix: *const u32,
            key: *const u32,
            start_and_flags: u64,
            out: *mut u8,
            groups: u64,
        ) -> u64;
        pub(super) fn blake3_servil_sme2_pairs20_trunc20(
            children: *const u8,
            prefix: *const u32,
            key: *const u32,
            start_and_flags: u64,
            out: *mut u8,
            groups: u64,
        ) -> u64;
        pub(super) fn blake3_servil_sme2_pairs24_trunc24(
            children: *const u8,
            prefix: *const u32,
            key: *const u32,
            start_and_flags: u64,
            out: *mut u8,
            groups: u64,
        ) -> u64;
    }
}

#[cfg(target_arch = "aarch64")]
mod ffi_neon {
    unsafe extern "C" {
        pub(super) fn blake3_servil_neon_p11_pairs16_trunc16(
            children: *const u8,
            groups: u64,
            prefix: *const u32,
            start_and_flags: u64,
            key: *const u32,
            out: *mut u8,
        );
        pub(super) fn blake3_servil_neon_p11_pairs20_trunc20(
            children: *const u8,
            groups: u64,
            prefix: *const u32,
            start_and_flags: u64,
            key: *const u32,
            out: *mut u8,
        );
        pub(super) fn blake3_servil_neon_p11_pairs24_trunc24(
            children: *const u8,
            groups: u64,
            prefix: *const u32,
            start_and_flags: u64,
            key: *const u32,
            out: *mut u8,
        );
        pub(super) fn blake3_servil_neon_fors_soa_16x10(
            fors_soa: *const u8,
            leaf_pfx: *const u32,
            node_pfx: *const u32,
            key: *const u32,
            g_idx: *const u32,
            rflags: u32,
            out: *mut u8,
        );
        pub(super) fn blake3_servil_neon_otk48_trunc16(
            endpoints: *const u8,
            prefix: *const u32,
            key: *const u32,
            rflags: u32,
            out: *mut u8,
        );
        pub(super) fn blake3_servil_neon_otk48_3ary_trunc16(
            endpoints: *const u8,
            prefix: *const u32,
            key: *const u32,
            rflags: u32,
            out10: *mut u8,
        );
        pub(super) fn blake3_servil_neon_fold16_3ary_trunc16(
            roots: *const u8,
            prefix: *const u32,
            key: *const u32,
            rflags: u32,
            out6: *mut u8,
        );
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Mode;

    fn official_pair<const N: usize, const MSG_LEN: usize>(mode: Mode, prefix: &[u8; 12], u: u32, left: &[u8; N], right: &[u8; N]) -> [u8; N] {
        let mut msg = [0u8; MSG_LEN];
        msg[..12].copy_from_slice(prefix);
        msg[12..16].copy_from_slice(&u.to_le_bytes());
        msg[16..16 + N].copy_from_slice(left);
        msg[16 + N..MSG_LEN].copy_from_slice(right);
        let full = crate::test::official::hash(mode, &msg);
        let mut out = [0u8; N];
        out.copy_from_slice(&full[..N]);
        out
    }

    fn check_guard_pages<const N: usize, const MSG_LEN: usize>() {
        use crate::test::guard::Guarded;
        crate::initialize();
        let prefix = *b"BLINCS-tree!";
        let detected = Platform::detect();
        let mut platforms = std::vec![detected];
        let own = Platform::own_core();
        if own != detected {
            platforms.push(own);
        }
        #[cfg(target_arch = "x86_64")]
        {
            if let Some(p) = Platform::avx2()
                && p != detected
            {
                platforms.push(p);
            }
            if let Some(p) = Platform::sse41()
                && p != detected
            {
                platforms.push(p);
            }
        }

        for &platform in &platforms {
            for start_u in [0u32, u32::MAX - 5] {
                for pairs in [1usize, 2, 7, 8, 9, 10, 11, 15, 16, 17, 18, 22, 24, 29, 31, 32, 33, 43, 64] {
                    for at_end in [false, true] {
                        let mut children = Guarded::new(pairs * 2 * N, at_end);
                        for (idx, item) in children.bytes().chunks_exact_mut(N).enumerate() {
                            for (j, b) in item.iter_mut().enumerate() {
                                *b = ((idx.wrapping_mul(31) ^ j.wrapping_mul(19) ^ 0x6d) & 0xff) as u8;
                            }
                        }
                        let mut out = Guarded::new(pairs * N, at_end);
                        let child_slice = children.bytes().as_chunks::<N>().0;
                        let out_slice = out.bytes().as_chunks_mut::<N>().0;
                        hash_pairs_on::<N, MSG_LEN>(&prefix, start_u, child_slice, &crate::IV, 0, out_slice, platform);
                        for i in 0..pairs {
                            let want =
                                official_pair::<N, MSG_LEN>(Mode::Plain, &prefix, start_u.wrapping_add(i as u32), &child_slice[2 * i], &child_slice[2 * i + 1]);
                            assert_eq!(out_slice[i], want, "N={N} pairs={pairs} start_u={start_u} at_end={at_end} i={i}");
                        }
                    }
                }
            }
        }
    }

    #[test]
    fn pairs_direct_load_kernels_respect_guard_pages_across_tiers() {
        check_guard_pages::<16, 48>();
        check_guard_pages::<20, 56>();
        check_guard_pages::<24, 64>();
    }

    #[test]
    fn pairs_whole_groups_take_direct_load_kernels() {
        crate::initialize();
        let prefix = *b"dispatch-chk";
        let platform = Platform::detect();
        let (group_len, entry16, entry20, entry24): (usize, usize, usize, usize) = match platform {
            #[cfg(target_arch = "aarch64")]
            Platform::SME2 { .. } => (
                16,
                ffi_sme2::blake3_servil_sme2_pairs16_trunc16 as *const () as usize,
                ffi_sme2::blake3_servil_sme2_pairs20_trunc20 as *const () as usize,
                ffi_sme2::blake3_servil_sme2_pairs24_trunc24 as *const () as usize,
            ),
            #[cfg(target_arch = "aarch64")]
            Platform::NEON { .. } => (
                11,
                ffi_neon::blake3_servil_neon_p11_pairs16_trunc16 as *const () as usize,
                ffi_neon::blake3_servil_neon_p11_pairs20_trunc20 as *const () as usize,
                ffi_neon::blake3_servil_neon_p11_pairs24_trunc24 as *const () as usize,
            ),
            #[cfg(target_arch = "x86_64")]
            Platform::AVX512 { .. } => (
                32,
                ffi_x86::blake3_servil_avx512_pairs16_x32_trunc16 as *const () as usize,
                ffi_x86::blake3_servil_avx512_pairs20_x32_trunc20 as *const () as usize,
                ffi_x86::blake3_servil_avx512_pairs24_x32_trunc24 as *const () as usize,
            ),
            #[cfg(target_arch = "x86_64")]
            Platform::AVX2 { .. } => (
                8,
                ffi_x86::blake3_servil_avx2_pairs16_trunc16 as *const () as usize,
                ffi_x86::blake3_servil_avx2_pairs20_trunc20 as *const () as usize,
                ffi_x86::blake3_servil_avx2_pairs24_trunc24 as *const () as usize,
            ),
            #[cfg(target_arch = "x86_64")]
            Platform::SSE41 { .. } => return,
            #[cfg(target_arch = "riscv64")]
            Platform::RISCV { .. } => return,
            #[cfg(target_arch = "arm")]
            Platform::CortexM { .. } => return,
        };
        let children16 = std::vec![[0x3cu8; 16]; 2 * group_len];
        let mut out16 = std::vec![[0u8; 16]; group_len];
        crate::RAN_ENTRIES.with(|r| r.borrow_mut().clear());
        hash_pairs_16_trunc16_on(&prefix, 17, &children16, &crate::IV, 0, &mut out16, platform);
        let ran16 = crate::RAN_ENTRIES.with(|r| r.borrow().clone());

        let children20 = std::vec![[0x5au8; 20]; 2 * group_len];
        let mut out20 = std::vec![[0u8; 20]; group_len];
        crate::RAN_ENTRIES.with(|r| r.borrow_mut().clear());
        hash_pairs_20_trunc20_on(&prefix, 17, &children20, &crate::IV, 0, &mut out20, platform);
        let ran20 = crate::RAN_ENTRIES.with(|r| r.borrow().clone());

        let children24 = std::vec![[0x7eu8; 24]; 2 * group_len];
        let mut out24 = std::vec![[0u8; 24]; group_len];
        crate::RAN_ENTRIES.with(|r| r.borrow_mut().clear());
        hash_pairs_24_trunc24_on(&prefix, 17, &children24, &crate::IV, 0, &mut out24, platform);
        let ran24 = crate::RAN_ENTRIES.with(|r| r.borrow().clone());

        #[cfg(target_arch = "aarch64")]
        if matches!(platform, Platform::SME2 { .. }) {
            let neon16 = ffi_neon::blake3_servil_neon_p11_pairs16_trunc16 as *const () as usize;
            let neon20 = ffi_neon::blake3_servil_neon_p11_pairs20_trunc20 as *const () as usize;
            let neon24 = ffi_neon::blake3_servil_neon_p11_pairs24_trunc24 as *const () as usize;
            assert!(ran16.contains(&entry16) || ran16.contains(&neon16));
            assert!(ran20.contains(&entry20) || ran20.contains(&neon20));
            assert!(ran24.contains(&entry24) || ran24.contains(&neon24));
            let tree = crate::throughput::TreeHasher::new(Mode::Plain).on_this_core();
            crate::RAN_ENTRIES.with(|r| r.borrow_mut().clear());
            tree.hash_pairs_16_trunc16(&prefix, 17, &children16, &mut out16);
            let on_core16 = crate::RAN_ENTRIES.with(|r| r.borrow().clone());
            assert!(on_core16.contains(&neon16) && !on_core16.contains(&entry16));
            crate::RAN_ENTRIES.with(|r| r.borrow_mut().clear());
            tree.hash_pairs_20_trunc20(&prefix, 17, &children20, &mut out20);
            let on_core20 = crate::RAN_ENTRIES.with(|r| r.borrow().clone());
            assert!(on_core20.contains(&neon20) && !on_core20.contains(&entry20));
            crate::RAN_ENTRIES.with(|r| r.borrow_mut().clear());
            tree.hash_pairs_24_trunc24(&prefix, 17, &children24, &mut out24);
            let on_core24 = crate::RAN_ENTRIES.with(|r| r.borrow().clone());
            assert!(on_core24.contains(&neon24) && !on_core24.contains(&entry24));
            return;
        }
        assert!(ran16.contains(&entry16), "pairs16 group={group_len} did not dispatch to expected kernel");
        assert!(ran20.contains(&entry20), "pairs20 group={group_len} did not dispatch to expected kernel");
        assert!(ran24.contains(&entry24), "pairs24 group={group_len} did not dispatch to expected kernel");
    }

    #[cfg(target_arch = "x86_64")]
    fn check_x86_small_batch<const N: usize, const MSG_LEN: usize>() {
        crate::initialize();
        let prefix = *b"x86-pairsNN!";
        let prefix_w = prefix_words(&prefix);
        let (k512_x32, k512, k2) = x86_pairs_kernels::<N>();
        let p2 = k2 as *const () as usize;
        let p512 = k512 as *const () as usize;
        let p512_x32 = k512_x32 as *const () as usize;
        let key_bytes = [0x6bu8; 32];
        let counts: std::vec::Vec<usize> = (1usize..=64).collect();

        let mut cases: std::vec::Vec<(Platform, bool)> = std::vec::Vec::new();
        if let Some(p) = Platform::avx512() {
            cases.push((p, false));
            cases.push((p, true));
        }
        if let Some(p) = Platform::avx2() {
            cases.push((p, false));
        }
        if let Some(p) = Platform::sse41() {
            cases.push((p, false));
        }

        for &(platform, wide) in &cases {
            for mode in [Mode::Plain, Mode::Keyed(&key_bytes), Mode::DeriveKey("pairs-tail-ctx")] {
                let (key, flags) = mode.key_and_flags();
                let rflags = u32::from(flags) | u32::from(crate::CHUNK_START | crate::CHUNK_END | crate::ROOT);
                for start_u in [0u32, u32::MAX - 5] {
                    for &pairs in &counts {
                        let children: std::vec::Vec<[u8; N]> =
                            (0..2 * pairs).map(|idx| core::array::from_fn(|j| ((idx.wrapping_mul(43) ^ j.wrapping_mul(23) ^ 0x51) & 0xff) as u8)).collect();
                        let mut out = std::vec![[0u8; N]; pairs];
                        crate::RAN_ENTRIES.with(|r| r.borrow_mut().clear());
                        let done = hash_pairs_x86::<N>(&prefix_w, start_u, &children, &key, rflags, &mut out, platform, wide);
                        let ran = crate::RAN_ENTRIES.with(|r| r.borrow().clone());
                        match platform {
                            Platform::AVX512 { .. } => {
                                let rem32 = pairs % 32;
                                let wide_x32_tail = wide && pairs >= 32 && rem32 >= 17;
                                let rem16 = if wide_x32_tail { 0 } else { pairs % 16 };
                                let want_done = if wide_x32_tail {
                                    pairs
                                } else if rem16 >= X86_PAIRS_PAD_MIN
                                    || (wide && rem16 >= X86_PAIRS_PAD_MIN_WIDE)
                                    || (!wide && pairs >= 16 && rem16 >= X86_PAIRS_OVERLAP_MIN)
                                {
                                    pairs
                                } else {
                                    pairs - rem16
                                };
                                assert_eq!(done, want_done, "N={N} AVX512 wide={wide} pairs={pairs}");
                                let want_x32 = pairs >= 32;
                                let want_p512 = !wide_x32_tail && ((rem32 >= 16) || (wide && rem16 >= X86_PAIRS_PAD_MIN_WIDE) || (!wide && rem16 >= 9));
                                let want_p2 =
                                    !wide && !wide_x32_tail && ((X86_PAIRS_PAD_MIN..=8).contains(&rem16) || (pairs >= 16 && rem16 == X86_PAIRS_OVERLAP_MIN));
                                assert_eq!(ran.contains(&p512_x32), want_x32, "N={N} AVX512 wide={wide} pairs={pairs} x32");
                                assert_eq!(ran.contains(&p512), want_p512, "N={N} AVX512 wide={wide} pairs={pairs} p512");
                                assert_eq!(ran.contains(&p2), want_p2, "N={N} AVX512 wide={wide} pairs={pairs} p2");
                            }
                            Platform::AVX2 { .. } => {
                                let rem = pairs % 8;
                                let min_pad = if pairs >= 8 { X86_PAIRS_OVERLAP_MIN } else { X86_PAIRS_PAD_MIN };
                                let want_done = if rem < min_pad { pairs - rem } else { pairs };
                                assert_eq!(done, want_done, "N={N} AVX2 pairs={pairs}");
                                assert_eq!(ran.contains(&p2), pairs >= X86_PAIRS_PAD_MIN, "N={N} AVX2 pairs={pairs} p2");
                                assert!(!ran.contains(&p512));
                            }
                            Platform::SSE41 { .. } => {
                                assert_eq!(done, 0);
                                assert!(ran.is_empty());
                            }
                        }
                        for i in 0..done {
                            let want = official_pair::<N, MSG_LEN>(mode, &prefix, start_u.wrapping_add(i as u32), &children[2 * i], &children[2 * i + 1]);
                            assert_eq!(out[i], want, "N={N} wide={wide} pairs={pairs} start_u={start_u} lane={i}");
                        }
                        out.fill([0u8; N]);
                        hash_pairs_on::<N, MSG_LEN>(&prefix, start_u, &children, &key, flags, &mut out, platform);
                        for i in 0..pairs {
                            let want = official_pair::<N, MSG_LEN>(mode, &prefix, start_u.wrapping_add(i as u32), &children[2 * i], &children[2 * i + 1]);
                            assert_eq!(out[i], want, "N={N} e2e pairs={pairs} start_u={start_u} lane={i}");
                        }
                    }
                }
            }
        }
    }

    #[cfg(target_arch = "x86_64")]
    #[test]
    fn pairs_x86_small_batch_and_overlapping_tails_dispatch_and_wrap() {
        check_x86_small_batch::<16, 48>();
        check_x86_small_batch::<20, 56>();
        check_x86_small_batch::<24, 64>();
    }

    #[test]
    fn fors_soa_16x10_matches_scalar_reference() {
        crate::initialize();
        let key_bytes: [u8; 32] = core::array::from_fn(|i| (i * 19 + 7) as u8);
        let leaf_pfx: [u8; 12] = [0x5E, 0x06, 0x00, 0x00, 0x78, 0x56, 0x34, 0x12, 0x9A, 0xBC, 0x00, 0x00];
        let node_pfx: [u8; 12] = [0x5E, 0x09, 0xFF, 0x00, 0x78, 0x56, 0x34, 0x12, 0x9A, 0xBC, 0x00, 0x00];
        let fors_soa: [u8; 2_816] = core::array::from_fn(|i| ((i.wrapping_mul(131) ^ (i >> 3).wrapping_mul(17) ^ 0xA5) & 0xFF) as u8);

        let index_sets: [[u16; 16]; 4] = [
            [0; 16],
            [1023; 16],
            [0, 1, 2, 3, 511, 512, 513, 1022, 1023, 0x155, 0x2AA, 0x3F0, 0x00F, 0x201, 0x1FF, 0x080],
            core::array::from_fn(|r| ((r * 317 + 41) & 0x3FF) as u16),
        ];

        for mode in [Mode::Plain, Mode::Keyed(&key_bytes), Mode::DeriveKey("fors-soa-test-ctx")] {
            for tree in [crate::throughput::TreeHasher::new(mode), crate::throughput::TreeHasher::new(mode).on_this_core()] {
                for indices in &index_sets {
                    let mut got = [[0u8; 16]; 16];
                    crate::RAN_ENTRIES.with(|r| r.borrow_mut().clear());
                    tree.hash_fors_soa_16x10_trunc16(&fors_soa, &leaf_pfx, &node_pfx, indices, &mut got);
                    #[cfg(target_arch = "x86_64")]
                    if matches!(Platform::detect(), Platform::AVX512 { .. }) {
                        let ran = crate::RAN_ENTRIES.with(|r| r.borrow().clone());
                        assert!(
                            ran.contains(&(ffi_x86::blake3_servil_avx512_fors_soa_16x10 as *const () as usize)),
                            "AVX-512 host did not dispatch to blake3_servil_avx512_fors_soa_16x10"
                        );
                    }

                    // Independent scalar reference via official `blake3` crate.
                    for (r, &x_r) in indices.iter().enumerate() {
                        let g = ((r as u32) << 10) | u32::from(x_r);
                        let mut m32 = [0u8; 32];
                        m32[..12].copy_from_slice(&leaf_pfx);
                        m32[12..16].copy_from_slice(&g.to_le_bytes());
                        m32[16..32].copy_from_slice(&fors_soa[r * 16..(r + 1) * 16]);
                        let mut cur: [u8; 16] = match mode {
                            Mode::Plain => blake3::hash(&m32).as_bytes()[..16].try_into().unwrap(),
                            Mode::Keyed(k) => blake3::keyed_hash(k, &m32).as_bytes()[..16].try_into().unwrap(),
                            Mode::DeriveKey(ctx) => blake3::derive_key(ctx, &m32)[..16].try_into().unwrap(),
                            Mode::DeriveKeyWith(_) => unreachable!(),
                        };
                        for h in 0..10u8 {
                            let strip_off = (usize::from(h) + 1) * 256;
                            let sib = &fors_soa[strip_off + r * 16..strip_off + (r + 1) * 16];
                            let mut m48 = [0u8; 48];
                            m48[..12].copy_from_slice(&node_pfx);
                            m48[3] = h;
                            let u = g >> (usize::from(h) + 1);
                            m48[12..16].copy_from_slice(&u.to_le_bytes());
                            if ((x_r >> h) & 1) == 0 {
                                m48[16..32].copy_from_slice(&cur);
                                m48[32..48].copy_from_slice(sib);
                            } else {
                                m48[16..32].copy_from_slice(sib);
                                m48[32..48].copy_from_slice(&cur);
                            }
                            cur = match mode {
                                Mode::Plain => blake3::hash(&m48).as_bytes()[..16].try_into().unwrap(),
                                Mode::Keyed(k) => blake3::keyed_hash(k, &m48).as_bytes()[..16].try_into().unwrap(),
                                Mode::DeriveKey(ctx) => blake3::derive_key(ctx, &m48)[..16].try_into().unwrap(),
                                Mode::DeriveKeyWith(_) => unreachable!(),
                            };
                        }
                        assert_eq!(got[r], cur, "fors_soa_16x10 mismatch lane r={r} x_r={x_r}");
                    }
                }
            }
        }
    }

    #[test]
    fn otk48_matches_scalar_reference() {
        crate::initialize();
        let key_bytes: [u8; 32] = core::array::from_fn(|i| (i * 23 + 11) as u8);
        let prefix: [u8; 12] = [0x5E, 0x08, 0x02, 0x00, 0x44, 0x33, 0x22, 0x11, 0x05, 0x00, 0x00, 0x00];
        let endpoints: [[u8; 16]; 48] = core::array::from_fn(|i| core::array::from_fn(|j| ((i * 53 + j * 13 + 7) & 0xFF) as u8));

        for mode in [Mode::Plain, Mode::Keyed(&key_bytes), Mode::DeriveKey("otk48-test-ctx")] {
            // Independent scalar reference via official `blake3` crate.
            let mut cur: std::vec::Vec<[u8; 16]> = endpoints.to_vec();
            let mut h = 0u8;
            while cur.len() > 1 {
                let mut nxt = std::vec::Vec::new();
                for u in 0..(cur.len() / 2) {
                    let mut m48 = [0u8; 48];
                    m48[..12].copy_from_slice(&prefix);
                    m48[3] = h;
                    m48[12..16].copy_from_slice(&(u as u32).to_le_bytes());
                    m48[16..32].copy_from_slice(&cur[2 * u]);
                    m48[32..48].copy_from_slice(&cur[2 * u + 1]);
                    let d: [u8; 16] = match mode {
                        Mode::Plain => blake3::hash(&m48).as_bytes()[..16].try_into().unwrap(),
                        Mode::Keyed(k) => blake3::keyed_hash(k, &m48).as_bytes()[..16].try_into().unwrap(),
                        Mode::DeriveKey(ctx) => blake3::derive_key(ctx, &m48)[..16].try_into().unwrap(),
                        Mode::DeriveKeyWith(_) => unreachable!(),
                    };
                    nxt.push(d);
                }
                if cur.len() & 1 == 1 {
                    nxt.push(*cur.last().unwrap());
                }
                cur = nxt;
                h += 1;
            }
            let want = cur[0];

            for tree in [crate::throughput::TreeHasher::new(mode), crate::throughput::TreeHasher::new(mode).on_this_core()] {
                crate::RAN_ENTRIES.with(|r| r.borrow_mut().clear());
                let got = tree.hash_wots_otk48_trunc16(&endpoints, &prefix);
                assert_eq!(got, want, "otk48 mismatch");
                #[cfg(target_arch = "x86_64")]
                if matches!(Platform::detect(), Platform::AVX512 { .. }) {
                    let ran = crate::RAN_ENTRIES.with(|r| r.borrow().clone());
                    assert!(ran.contains(&(ffi_x86::blake3_servil_avx512_otk48_trunc16 as *const () as usize)));
                }
                #[cfg(target_arch = "aarch64")]
                {
                    let ran = crate::RAN_ENTRIES.with(|r| r.borrow().clone());
                    assert!(ran.contains(&(ffi_neon::blake3_servil_neon_otk48_trunc16 as *const () as usize)));
                }
            }
        }
    }

    #[test]
    fn otk48_3ary_and_hcommit16_3ary_match_scalar_reference() {
        crate::initialize();
        let fold_ref = |mode: Mode<'_>, pfx: &[u8; 12], init: &[[u8; 16]]| -> [u8; 16] {
            let mut cur = init.to_vec();
            let mut h = pfx[3];
            while cur.len() > 2 {
                let mut nxt = std::vec::Vec::new();
                let triples = cur.len() / 3;
                for u in 0..triples {
                    let mut m64 = [0u8; 64];
                    m64[..12].copy_from_slice(pfx);
                    m64[3] = h;
                    m64[12..16].copy_from_slice(&(u as u32).to_le_bytes());
                    m64[16..32].copy_from_slice(&cur[3 * u]);
                    m64[32..48].copy_from_slice(&cur[3 * u + 1]);
                    m64[48..64].copy_from_slice(&cur[3 * u + 2]);
                    let d: [u8; 16] = match mode {
                        Mode::Plain => blake3::hash(&m64).as_bytes()[..16].try_into().unwrap(),
                        Mode::Keyed(k) => blake3::keyed_hash(k, &m64).as_bytes()[..16].try_into().unwrap(),
                        Mode::DeriveKey(ctx) => blake3::derive_key(ctx, &m64)[..16].try_into().unwrap(),
                        Mode::DeriveKeyWith(_) => unreachable!(),
                    };
                    nxt.push(d);
                }
                nxt.extend_from_slice(&cur[3 * triples..]);
                cur = nxt;
                h = h.wrapping_add(1);
            }
            assert_eq!(cur.len(), 2);
            let mut m48 = [0u8; 48];
            m48[..12].copy_from_slice(pfx);
            m48[3] = h;
            m48[16..32].copy_from_slice(&cur[0]);
            m48[32..48].copy_from_slice(&cur[1]);
            match mode {
                Mode::Plain => blake3::hash(&m48).as_bytes()[..16].try_into().unwrap(),
                Mode::Keyed(k) => blake3::keyed_hash(k, &m48).as_bytes()[..16].try_into().unwrap(),
                Mode::DeriveKey(ctx) => blake3::derive_key(ctx, &m48)[..16].try_into().unwrap(),
                Mode::DeriveKeyWith(_) => unreachable!(),
            }
        };

        // 1. Edge cases (all-0x00, all-0xFF) + 64 pseudorandom trials across all 3 modes & arbitrary start heights.
        let mut rng = 0x5f_3a_71_9c_2b_4d_8e_11u64;
        let mut next_byte = || -> u8 {
            rng ^= rng << 13;
            rng ^= rng >> 7;
            rng ^= rng << 17;
            (rng >> 24) as u8
        };
        for trial in 0..66usize {
            let mut key_bytes = [0u8; 32];
            let mut otk_pfx = [0u8; 12];
            let mut hc_pfx = [0u8; 12];
            let mut endpoints = [[0u8; 16]; 48];
            let mut roots = [[0u8; 16]; 16];
            if trial == 0 {
                otk_pfx[0] = 0x5F;
                hc_pfx[0] = 0x5F;
            } else if trial == 1 {
                key_bytes.fill(0xFF);
                otk_pfx.fill(0xFF);
                otk_pfx[3] = 0x00;
                hc_pfx.fill(0xFF);
                hc_pfx[3] = 0x00;
                for e in &mut endpoints { e.fill(0xFF); }
                for r in &mut roots { r.fill(0xFF); }
            } else {
                for b in &mut key_bytes { *b = next_byte(); }
                for b in &mut otk_pfx { *b = next_byte(); }
                otk_pfx[3] = 0; // WOTS_OTK starts at h = 0
                for b in &mut hc_pfx { *b = next_byte(); }
                hc_pfx[3] = match trial {
                    2 => 0xFE,
                    3 => 0xFF,
                    _ => (trial % 4) as u8,
                }; // test arbitrary & wrapping start heights!
                for e in &mut endpoints { for b in e { *b = next_byte(); } }
                for r in &mut roots { for b in r { *b = next_byte(); } }
            }
            let all_modes = [Mode::Plain, Mode::Keyed(&key_bytes), Mode::DeriveKey("otk48-3ary-ctx")];
            let modes = if trial < 4 { &all_modes[..] } else { &all_modes[1..2] };
            for &mode in modes {
                let want_otk = fold_ref(mode, &otk_pfx, &endpoints);
                let want_hc = fold_ref(mode, &hc_pfx, &roots);
                for tree in [crate::throughput::TreeHasher::new(mode), crate::throughput::TreeHasher::new(mode).on_this_core()] {
                    crate::RAN_ENTRIES.with(|r| r.borrow_mut().clear());
                    let got_otk = tree.hash_wots_otk48_3ary_trunc16(&endpoints, &otk_pfx);
                    assert_eq!(got_otk, want_otk, "otk48_3ary mismatch trial={trial}");
                    let got_hc = tree.hash_hcommit16_3ary_trunc16(&roots, &hc_pfx);
                    assert_eq!(got_hc, want_hc, "hcommit16_3ary mismatch trial={trial}");
                    if trial == 0 {
                        #[cfg(target_arch = "x86_64")]
                        if matches!(Platform::detect(), Platform::AVX512 { .. }) {
                            let ran = crate::RAN_ENTRIES.with(|r| r.borrow().clone());
                            assert!(ran.contains(&(ffi_x86::blake3_servil_avx512_otk48_3ary_trunc16 as *const () as usize)));
                            assert!(ran.contains(&(ffi_x86::blake3_servil_avx512_fold16_3ary_trunc16 as *const () as usize)));
                        }
                        #[cfg(target_arch = "aarch64")]
                        {
                            let ran = crate::RAN_ENTRIES.with(|r| r.borrow().clone());
                            assert!(ran.contains(&(ffi_neon::blake3_servil_neon_otk48_3ary_trunc16 as *const () as usize)));
                            assert!(ran.contains(&(ffi_neon::blake3_servil_neon_fold16_3ary_trunc16 as *const () as usize)));
                        }
                    }
                }
            }
        }

        // 2. Single-bit sensitivity across EVERY one of the 48 WOTS endpoints and 16 FORS roots (incl. promoted [15]!).
        let key_bytes: [u8; 32] = core::array::from_fn(|i| (i * 19 + 5) as u8);
        let otk_pfx: [u8; 12] = [0x5F, 0x08, 0x03, 0x00, 1, 2, 3, 4, 5, 6, 7, 8];
        let hc_pfx: [u8; 12] = [0x5F, 0x0A, 0x00, 0x00, 9, 8, 7, 6, 5, 4, 3, 2];
        let base_ep: [[u8; 16]; 48] = core::array::from_fn(|i| core::array::from_fn(|j| ((i * 37 + j * 11) & 0xFF) as u8));
        let base_rt: [[u8; 16]; 16] = core::array::from_fn(|i| core::array::from_fn(|j| ((i * 29 + j * 13) & 0xFF) as u8));
        let tree = crate::throughput::TreeHasher::new(Mode::Keyed(&key_bytes)).on_this_core();
        let base_otk = tree.hash_wots_otk48_3ary_trunc16(&base_ep, &otk_pfx);
        for idx in 0..48 {
            let mut ep = base_ep;
            ep[idx][idx % 16] ^= 1 << (idx % 8);
            let got = tree.hash_wots_otk48_3ary_trunc16(&ep, &otk_pfx);
            assert_ne!(got, base_otk, "endpoint {idx} did not affect otk48_3ary output");
            assert_eq!(got, fold_ref(Mode::Keyed(&key_bytes), &otk_pfx, &ep));
        }
        let base_hc = tree.hash_hcommit16_3ary_trunc16(&base_rt, &hc_pfx);
        for idx in 0..16 {
            let mut rt = base_rt;
            rt[idx][idx] ^= 0x80;
            let got = tree.hash_hcommit16_3ary_trunc16(&rt, &hc_pfx);
            assert_ne!(got, base_hc, "root {idx} did not affect hcommit16_3ary output");
            assert_eq!(got, fold_ref(Mode::Keyed(&key_bytes), &hc_pfx, &rt));
        }

        // 3. Direct `Prepared` `[[u8; 64]]` parity across counts 0..=67 (covering serial, AVX2, AVX-512 x16/x32, NEON p11, SME2 x16).
        let msgs64: std::vec::Vec<[u8; 64]> = (0..67usize)
            .map(|i| core::array::from_fn(|j| ((i * 43 + j * 7 + 3) & 0xFF) as u8))
            .collect();
        for &count in &[0usize, 1, 2, 3, 4, 5, 7, 8, 11, 15, 16, 17, 24, 31, 32, 33, 48, 64, 67] {
            let mut got = std::vec![[0u8; 16]; count];
            for t in [crate::throughput::TreeHasher::new(Mode::Keyed(&key_bytes)), crate::throughput::TreeHasher::new(Mode::Keyed(&key_bytes)).on_this_core()] {
                t.hash_many_trunc16(&msgs64[..count], &mut got);
                for i in 0..count {
                    let want: [u8; 16] = blake3::keyed_hash(&key_bytes, &msgs64[i]).as_bytes()[..16].try_into().unwrap();
                    assert_eq!(got[i], want, "Prepared [[u8; 64]] mismatch count={count} i={i}");
                }
            }
        }
    }
}
