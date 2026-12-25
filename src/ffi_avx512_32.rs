//! FFI for wide AVX-512 kernels (`k32`, `p32`, `p16`). Arithmetic, transposition,
//! counter setup and output stores are all in generated assembly.
//! The ABI matches the AArch64 kernel family; see the generator's contract.
use crate::{BLOCK_LEN, CVWords, IncrementCounter, OUT_LEN};

unsafe extern "sysv64" {
    fn blake3_servil_avx512_k32(inputs: *const *const u8, blocks: u64, key: *const u32, counter: u64, packed_flags: u64, out: *mut u8);
    fn blake3_servil_avx512_p32(inputs: *const *const u8, blocks: u64, key: *const u32, counter: u64, packed_flags: u64, out: *mut u8);
    fn blake3_servil_avx512_p16(inputs: *const *const u8, blocks: u64, key: *const u32, counter: u64, packed_flags: u64, out: *mut u8);
    fn blake3_servil_avx512_k32_flat(input: *const u8, pf_next: *const u8, key: *const u32, counter: u64, flags: u64, out: *mut u8);
}

/// Contiguous 32 KiB tile (`32 * CHUNK_LEN`) hashed via `k32_flat` with
/// cross-tile `b+4` prefetch into `pf_next` (pass `input.as_ptr()` when no
/// following 32 KiB tile is readable).
///
/// # Safety
/// Caller verified AVX-512F; `input` holds 32,768 readable bytes, `pf_next`
/// holds 32,768 readable bytes (or equals `input`), and `out` holds 32 CVs.
#[cfg(test)]
#[inline(always)]
pub(crate) unsafe fn hash32_flat(input: &[u8], pf_next: *const u8, key: &CVWords, counter: u64, flags: u8, out: &mut [u8]) {
    assert_eq!(input.len(), 32 * crate::CHUNK_LEN);
    assert!(out.len() >= 32 * OUT_LEN);
    crate::ran_kernel_width(blake3_servil_avx512_k32_flat as *const (), 32);
    // Sound: bounds verified above and AVX-512F verified by caller.
    unsafe { blake3_servil_avx512_k32_flat(input.as_ptr(), pf_next, key.as_ptr(), counter, u64::from(flags), out.as_mut_ptr()) };
}

/// Minimum whole power-of-two subtree handled by the flat walker (`1 MiB`,
/// exceeding Zen 5's 1 MiB L2; sub-MiB L2-resident inputs stay on `k32`).
pub(crate) const FLAT_MIN_BYTES: usize = 1024 * crate::CHUNK_LEN;

/// Maximum whole power-of-two subtree handled iteratively in one flat pass
/// (`2^13 * 32 KiB = 256 MiB`; stack uses `14 * 1 KiB = 14 KiB` uninitialized).
pub(crate) const FLAT_MAX_BYTES: usize = 256 * 1024 * 1024;

/// Out-of-line entry for `PlatformKernels::subtree` on x86-64: keeps `tree::wide`
/// compact on `<= 512 KiB` inputs while dispatching whole power-of-two subtrees
/// (`1 MiB..=256 MiB`) on AMD Zen 5 (`wide_avx512()`) to `compress_subtree_flat`.
#[cold]
#[inline(never)]
pub(crate) fn try_compress_subtree_flat(
    k: &crate::tree::PlatformKernels<'_>,
    input: &[u8],
    ahead: usize,
    counter: u64,
    out: &mut [crate::CVBytes],
) -> Option<usize> {
    if matches!(k.platform, crate::platform::Platform::AVX512)
        && crate::platform::wide_avx512()
        && input.len() >= FLAT_MIN_BYTES
        && input.len() <= FLAT_MAX_BYTES
        && input.len().is_power_of_two()
    {
        // Sound: `Platform::AVX512` verified AVX-512F; `input.len()` is a power of two in
        // `1 MiB..=256 MiB`; `ahead` readable bytes follow `input`; `out` holds `degree() == 32` CVs.
        return Some(unsafe { compress_subtree_flat(input, ahead, k.key, counter, k.flags, out.as_flattened_mut()) });
    }
    None
}

/// Iterative zero-copy flat subtree walker for whole power-of-two subtrees
/// (`64 KiB..=256 MiB`) on wide AVX-512 (`wide_avx512()`). Runs `k32_flat`
/// sequentially with cross-tile `b+4` DRAM prefetch (extending into `ahead`
/// bytes following `input`) and folds sibling 32-CV groups in place via `p32`.
///
/// # Safety
/// Caller verified AVX-512F; `input.len()` is a power of two in
/// `64 KiB..=FLAT_MAX_BYTES`; at least `ahead` readable bytes follow `input`;
/// `out` holds `32 * OUT_LEN` writable bytes.
#[inline(never)]
pub(crate) unsafe fn compress_subtree_flat(input: &[u8], ahead: usize, key: &CVWords, counter: u64, flags: u8, out: &mut [u8]) -> usize {
    use core::mem::MaybeUninit;
    const TILE: usize = 32 * crate::CHUNK_LEN;
    const MAX_LEVELS: usize = 14;
    assert!(input.len() >= 2 * TILE && input.len() <= FLAT_MAX_BYTES && input.len().is_power_of_two());
    assert!(out.len() >= 32 * OUT_LEN);
    let tiles = input.len() / TILE;
    let total_readable = input.len().saturating_add(ahead);
    let mut stack = MaybeUninit::<[[[u8; OUT_LEN]; 32]; MAX_LEVELS]>::uninit();
    let mut cur = MaybeUninit::<[[u8; OUT_LEN]; 32]>::uninit();
    let stack_base: *mut [u8; OUT_LEN] = stack.as_mut_ptr().cast();
    let cur_ptr: *mut [u8; OUT_LEN] = cur.as_mut_ptr().cast();
    let parent_packed = u64::from(flags | crate::PARENT) | (u64::from(BLOCK_LEN as u8) << 24);
    let mut depth = 0usize;

    // Sound: `tiles <= 2^13` so `depth < MAX_LEVELS`; every `stack_base` slot
    // read by `p32` was initialized by a prior `k32_flat`/`p32`; `p32` reads all
    // 32 inputs before writing any output byte, permitting in-place dst aliasing.
    unsafe {
        for t in 0..tiles {
            let tile_off = t * TILE;
            let tile_ptr = input.as_ptr().add(tile_off);
            let pf_next = if tile_off + 2 * TILE <= total_readable { input.as_ptr().add(tile_off + TILE) } else { tile_ptr };
            let merges = (t + 1).trailing_zeros() as usize;
            crate::ran_kernel_width(blake3_servil_avx512_k32_flat as *const (), 32);
            if merges == 0 {
                let dst = stack_base.add(depth * 32);
                blake3_servil_avx512_k32_flat(tile_ptr, pf_next, key.as_ptr(), counter.wrapping_add((t as u64) * 32), u64::from(flags), dst.cast());
                depth += 1;
            } else {
                blake3_servil_avx512_k32_flat(tile_ptr, pf_next, key.as_ptr(), counter.wrapping_add((t as u64) * 32), u64::from(flags), cur_ptr.cast());
                for m in 0..merges {
                    depth -= 1;
                    let left_ptr = stack_base.add(depth * 32);
                    let mut refs = [core::ptr::null::<u8>(); 32];
                    for i in 0..16 {
                        refs[i] = left_ptr.add(2 * i).cast();
                        refs[16 + i] = cur_ptr.add(2 * i).cast();
                    }
                    let is_last_merge = m + 1 == merges;
                    let dst: *mut u8 = if is_last_merge { if t + 1 == tiles { out.as_mut_ptr() } else { left_ptr.cast() } } else { cur_ptr.cast() };
                    crate::ran_kernel_width(blake3_servil_avx512_p32 as *const (), 32);
                    blake3_servil_avx512_p32(refs.as_ptr(), 1, key.as_ptr(), 0, parent_packed, dst);
                }
                if t + 1 < tiles {
                    depth += 1;
                }
            }
        }
    }
    32
}

/// Exactly 32 inputs, each 1..=16 whole blocks, and space for their CVs.
/// Caller has detected AVX-512F. Initial counter increments wrap as u64.
pub(crate) unsafe fn hash32<const N: usize>(
    inputs: &[&[u8; N]],
    key: &CVWords,
    counter: u64,
    increment: IncrementCounter,
    flags: u8,
    start: u8,
    end: u8,
    out: &mut [u8],
) {
    const {
        assert!(N > 0 && N <= 1024 && N % BLOCK_LEN == 0);
    }
    assert_eq!(inputs.len(), 32);
    assert!(out.len() >= 32 * OUT_LEN);
    type Kernel = unsafe extern "sysv64" fn(*const *const u8, u64, *const u32, u64, u64, *mut u8);
    let kernel: Kernel = if increment.yes() { blake3_servil_avx512_k32 } else { blake3_servil_avx512_p32 };
    let packed = flags as u64 | (start as u64) << 8 | (end as u64) << 16 | (BLOCK_LEN as u64) << 24;
    crate::ran_kernel_width(kernel as *const (), 32);
    // Sound: every input points at N readable bytes, the key has 8 words,
    // and the bounds above provide 32 outputs. The caller detected AVX-512.
    unsafe { kernel(inputs.as_ptr().cast(), (N / BLOCK_LEN) as u64, key.as_ptr(), counter, packed, out.as_mut_ptr()) };
}

/// Fixed-counter 16-input parent-node entry with the same bounds and raw ABI as
/// `hash32`. Caller detected AVX-512F. Startup uses the same chained control as
/// the other wide entries, with a sixteen-output final case.
pub(crate) unsafe fn hash16<const N: usize>(inputs: &[&[u8; N]], key: &CVWords, counter: u64, flags: u8, start: u8, end: u8, out: &mut [u8]) {
    const {
        assert!(N > 0 && N <= 1024 && N % BLOCK_LEN == 0);
    }
    assert_eq!(inputs.len(), 16);
    assert!(out.len() >= 16 * OUT_LEN);
    let packed = flags as u64 | (start as u64) << 8 | (end as u64) << 16 | (BLOCK_LEN as u64) << 24;
    crate::ran_kernel_width(blake3_servil_avx512_p16 as *const (), 16);
    // Sound: exactly sixteen readable inputs and room for sixteen CVs;
    // the caller supplies the ISA and the key's eight words.
    unsafe { blake3_servil_avx512_p16(inputs.as_ptr().cast(), (N / BLOCK_LEN) as u64, key.as_ptr(), counter, packed, out.as_mut_ptr()) };
}

#[cfg(test)]
pub(crate) fn parent_entry() -> *const () {
    blake3_servil_avx512_p16 as *const ()
}

#[cfg(test)]
pub(crate) fn entries() -> [(&'static str, *const ()); 3] {
    [
        ("AVX-512 k32", blake3_servil_avx512_k32 as *const ()),
        ("AVX-512 p32", blake3_servil_avx512_p32 as *const ()),
        ("AVX-512 p16", blake3_servil_avx512_p16 as *const ()),
    ]
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::vec::Vec;

    fn check<const N: usize>() {
        let mut data = vec![[0u8; N]; 32];
        let mut seed = 0xfedcba9876543210u64;
        for row in &mut data {
            for b in row {
                seed ^= seed << 13;
                seed ^= seed >> 7;
                seed ^= seed << 17;
                *b = seed as u8;
            }
        }
        let refs: Vec<_> = data.iter().collect();
        for counter in [0, u32::MAX as u64 - 15, 1u64 << 32, u64::MAX - 15] {
            for inc in [IncrementCounter::No, IncrementCounter::Yes] {
                for (flags, start, end) in [(0, 1, 2), (16, 1, 10), (4, 0, 8), (32, 1, 2), (64, 1, 10), (0xa5, 0x5a, 0xff)] {
                    let key = [0x12345678, 0x87654321, 2, 3, 4, 5, 6, 0xfedcba98];
                    let mut got = [0xa5u8; 32 * OUT_LEN + 1];
                    unsafe {
                        hash32(&refs, &key, counter, inc, flags, start, end, &mut got);
                    }
                    if !inc.yes() {
                        let mut got16 = [0xa5u8; 16 * OUT_LEN + 1];
                        unsafe { hash16(&refs[..16], &key, counter, flags, start, end, &mut got16) };
                        assert_eq!(&got16[..16 * OUT_LEN], &got[..16 * OUT_LEN], "p16 N={N} counter={counter} flags={flags}");
                        assert_eq!(got16[16 * OUT_LEN], 0xa5, "p16 output canary");
                    }
                    for (i, input) in refs.iter().enumerate() {
                        let mut cv = key;
                        let c = counter.wrapping_add(if inc.yes() { i as u64 } else { 0 });
                        for (b, block) in input.chunks_exact(BLOCK_LEN).enumerate() {
                            crate::platform::Platform::SSE41.compress_in_place(
                                &mut cv,
                                block.try_into().unwrap(),
                                BLOCK_LEN as u8,
                                c,
                                flags | if b == 0 { start } else { 0 } | if b + 1 == N / BLOCK_LEN { end } else { 0 },
                            );
                        }
                        for w in 0..8 {
                            assert_eq!(&got[i * OUT_LEN + 4 * w..][..4], &cv[w].to_le_bytes(), "N={N} counter={c} flags={flags}");
                        }
                    }
                    assert_eq!(got[32 * OUT_LEN], 0xa5, "output canary");
                }
            }
        }
    }

    #[test]
    fn randomized_counters_flags_and_block_counts() {
        if !crate::platform::avx512_detected() {
            return;
        }
        check::<64>();
        check::<128>();
        check::<192>();
        check::<256>();
        check::<320>();
        check::<384>();
        check::<448>();
        check::<512>();
        check::<576>();
        check::<640>();
        check::<704>();
        check::<768>();
        check::<832>();
        check::<896>();
        check::<960>();
        check::<1024>();
    }

    #[test]
    fn parent16_unaligned_overlapping_output() {
        if !crate::platform::avx512_detected() {
            return;
        }
        for blocks in [1, 16] {
            let n = blocks * BLOCK_LEN;
            let mut input = vec![0u8; 1 + 16 * n];
            crate::test::paint_test_input(&mut input[1..]);
            let original = input.clone();
            let key = *crate::IV;
            let counter = u64::MAX;
            let mut want = [0u8; 16 * OUT_LEN];
            for i in 0..16 {
                let mut cv = key;
                for b in 0..blocks {
                    let at = 1 + i * n + b * BLOCK_LEN;
                    crate::platform::Platform::SSE41.compress_in_place(
                        &mut cv,
                        input[at..at + BLOCK_LEN].try_into().unwrap(),
                        BLOCK_LEN as u8,
                        counter,
                        16 | if b == 0 { 1 } else { 0 } | if b + 1 == blocks { 2 } else { 0 },
                    );
                }
                for w in 0..8 {
                    want[i * OUT_LEN + 4 * w..][..4].copy_from_slice(&cv[w].to_le_bytes());
                }
            }
            let pointers: [*const u8; 16] = core::array::from_fn(|i| input[1 + i * n..].as_ptr());
            unsafe {
                blake3_servil_avx512_p16(
                    pointers.as_ptr(),
                    blocks as u64,
                    key.as_ptr(),
                    counter,
                    16 | (1 << 8) | (2 << 16) | (64 << 24),
                    input.as_mut_ptr().add(1),
                )
            };
            assert_eq!(&input[1..1 + 16 * OUT_LEN], &want);
            assert_eq!(input[0], original[0]);
            assert_eq!(&input[1 + 16 * OUT_LEN..], &original[1 + 16 * OUT_LEN..]);
        }
    }

    #[test]
    fn short_last_blocks_unaligned_and_overlapping_output() {
        if !crate::platform::avx512_detected() {
            return;
        }
        for blocks in [1, 2, 16] {
            let n = blocks * BLOCK_LEN;
            for last_len in [0, 1, 31, 63, 64] {
                // Every input starts one byte past alignment. Compute the
                // reference first, then overwrite the input with the digests.
                let mut data = vec![0u8; 1 + 32 * n];
                for (i, b) in data[1..].iter_mut().enumerate() {
                    *b = ((i * 13 + i / 251) % 251) as u8;
                }
                for i in 0..32 {
                    data[1 + i * n + (blocks - 1) * BLOCK_LEN + last_len..1 + (i + 1) * n].fill(0);
                }
                for inc in [false, true] {
                    let mut input = data.clone();
                    let key = [11, 22, 33, 44, 55, 66, 77, 88];
                    let counter = u32::MAX as u64 - 15;
                    let mut want = [0u8; 32 * OUT_LEN];
                    for i in 0..32 {
                        let mut cv = key;
                        for b in 0..blocks {
                            let at = 1 + i * n + b * BLOCK_LEN;
                            crate::platform::Platform::SSE41.compress_in_place(
                                &mut cv,
                                input[at..at + BLOCK_LEN].try_into().unwrap(),
                                if b + 1 == blocks { last_len as u8 } else { BLOCK_LEN as u8 },
                                counter + if inc { i as u64 } else { 0 },
                                16 | if b == 0 { 1 } else { 0 } | if b + 1 == blocks { 10 } else { 0 },
                            );
                        }
                        for w in 0..8 {
                            want[i * OUT_LEN + 4 * w..][..4].copy_from_slice(&cv[w].to_le_bytes());
                        }
                    }
                    let pointers: [*const u8; 32] = core::array::from_fn(|i| input[1 + i * n..].as_ptr());
                    let packed = 16 | (1 << 8) | (10 << 16) | ((last_len as u64) << 24);
                    unsafe {
                        let kernel = if inc { blake3_servil_avx512_k32 } else { blake3_servil_avx512_p32 };
                        kernel(pointers.as_ptr(), blocks as u64, key.as_ptr(), counter, packed, input.as_mut_ptr().add(1));
                    }
                    assert_eq!(&input[1..1 + 32 * OUT_LEN], &want, "blocks={blocks} last_len={last_len} increment={inc}");
                    assert_eq!(input[0], data[0], "leading canary");
                    assert_eq!(&input[1 + 32 * OUT_LEN..], &data[1 + 32 * OUT_LEN..], "trailing input untouched");
                }
            }
        }
    }

    #[test]
    fn k32_flat_and_subtree_match_reference() {
        if !crate::platform::avx512_detected() {
            return;
        }
        let key = [0x12345678, 0x87654321, 2, 3, 4, 5, 6, 0xfedcba98];
        // Test 32 KiB k32_flat with counter wraparound, plus 64 KiB, 128 KiB, 256 KiB flat subtrees.
        let mut buf = vec![0u8; 256 * 1024 + 32 * 1024];
        crate::test::paint_test_input(&mut buf);
        for counter in [0u64, u32::MAX as u64 - 15, u64::MAX - 15] {
            let mut got = [0u8; 32 * OUT_LEN];
            let mut want = [0u8; 32 * OUT_LEN];
            unsafe {
                hash32_flat(&buf[..32 * 1024], buf[32 * 1024..].as_ptr(), &key, counter, 16, &mut got);
            }
            let refs: Vec<&[u8; 1024]> = buf[..32 * 1024].chunks_exact(1024).map(|c| c.try_into().unwrap()).collect();
            unsafe { hash32(&refs, &key, counter, IncrementCounter::Yes, 16, 1, 2, &mut want) };
            assert_eq!(got, want, "k32_flat counter={counter}");
        }
        for len in [64 * 1024usize, 128 * 1024, 256 * 1024] {
            let mut got = [[0u8; OUT_LEN]; 32];
            let n = unsafe { compress_subtree_flat(&buf[..len], 32 * 1024, &key, 7, 16, got.as_flattened_mut()) };
            assert_eq!(n, 32);
            // Reference via recursive wide on SSE41.
            let k = crate::tree::PlatformKernels { key: &key, flags: 16, platform: crate::platform::Platform::SSE41 };
            // Condense both to 2 root children and compare!
            let mut c_got = got;
            let mut nxt = [[0u8; OUT_LEN]; 16];
            let mut m = 32usize;
            while m > 2 {
                m = crate::compress_parents_parallel(c_got[..m].as_flattened(), &key, 16, crate::platform::Platform::SSE41, nxt.as_flattened_mut());
                c_got[..m].copy_from_slice(&nxt[..m]);
            }
            let r_want = crate::tree::root_children(&k, &buf[..len], 0, 7);
            assert_eq!([c_got[0], c_got[1]], r_want, "compress_subtree_flat len={len}");
        }
    }

    include!("ffi_avx512_32_guard_tests.rs");
}
