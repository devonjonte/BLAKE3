//! RISC-V Tier 2 backend (#598 scalar RV64I, #631 RVV 1.0 Zve32x + optional
//! Zvkb multi-lane vector kernels). All assembly kernels live in
//! `c/blake3_scalar_riscv64.S` and `c/blake3_rvv_riscv64.S` and are formally
//! proved against BLAKE3's Lean spec by `tools/verify/prove_riscv.py` and
//! cross-checked under QEMU 11.1.2 by `tools/verify/cross_check_riscv.py`.

use core::num::NonZeroU32;
use core::sync::atomic::{AtomicUsize, Ordering};

#[cfg(test)]
use crate::IV;
use crate::{BLOCK_LEN, CVWords, IncrementCounter, OUT_LEN};

/// Maximum parallel lanes dispatched into one RVV 1.0 (`LMUL=1, SEW=32`) call
/// (`VLEN = 128` -> 4 lanes, `VLEN = 256` -> 8 lanes, `VLEN >= 512` -> 16 lanes).
/// Fixed SoA row stride in `c/blake3_rvv_riscv64.S` is `MAX_RVV_LANES * 4 = 64` bytes.
pub(crate) const MAX_RVV_LANES: usize = 16;

static RVV_LANES: AtomicUsize = AtomicUsize::new(4);

#[inline]
pub(crate) fn set_rvv_lanes(lanes: usize) {
    assert!((4..=MAX_RVV_LANES).contains(&lanes) && lanes.is_power_of_two(), "invalid RVV lane count");
    RVV_LANES.store(lanes, Ordering::Release);
}

#[inline]
pub(crate) fn rvv_lanes() -> usize {
    RVV_LANES.load(Ordering::Acquire)
}

#[cfg(test)]
const MSG_PERMUTATION: [usize; 16] = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8];

#[cfg(test)]
#[inline(always)]
fn g(state: &mut [u32; 16], a: usize, b: usize, c: usize, d: usize, mx: u32, my: u32) {
    state[a] = state[a].wrapping_add(state[b]).wrapping_add(mx);
    state[d] = (state[d] ^ state[a]).rotate_right(16);
    state[c] = state[c].wrapping_add(state[d]);
    state[b] = (state[b] ^ state[c]).rotate_right(12);
    state[a] = state[a].wrapping_add(state[b]).wrapping_add(my);
    state[d] = (state[d] ^ state[a]).rotate_right(8);
    state[c] = state[c].wrapping_add(state[d]);
    state[b] = (state[b] ^ state[c]).rotate_right(7);
}

#[cfg(test)]
#[inline(always)]
fn round_fn(state: &mut [u32; 16], m: &[u32; 16]) {
    g(state, 0, 4, 8, 12, m[0], m[1]);
    g(state, 1, 5, 9, 13, m[2], m[3]);
    g(state, 2, 6, 10, 14, m[4], m[5]);
    g(state, 3, 7, 11, 15, m[6], m[7]);
    g(state, 0, 5, 10, 15, m[8], m[9]);
    g(state, 1, 6, 11, 12, m[10], m[11]);
    g(state, 2, 7, 8, 13, m[12], m[13]);
    g(state, 3, 4, 9, 14, m[14], m[15]);
}

#[cfg(test)]
#[inline(always)]
fn permute(m: &mut [u32; 16]) {
    let old = *m;
    for i in 0..16 {
        m[i] = old[MSG_PERMUTATION[i]];
    }
}

/// The BLAKE3 compression function: returns all 16 output words (the
/// chaining value is words 0..8; the XOF block is all 16 words).
#[cfg(test)]
#[inline(always)]
fn compress_rust(cv: &CVWords, block: &[u8; BLOCK_LEN], block_len: u8, counter: u64, flags: u8) -> [u32; 16] {
    let mut m = [0u32; 16];
    for (i, chunk) in block.chunks_exact(4).enumerate() {
        m[i] = u32::from_le_bytes(chunk.try_into().expect("4-byte chunk"));
    }
    let mut state = [
        cv[0],
        cv[1],
        cv[2],
        cv[3],
        cv[4],
        cv[5],
        cv[6],
        cv[7],
        IV[0],
        IV[1],
        IV[2],
        IV[3],
        counter as u32,
        (counter >> 32) as u32,
        block_len as u32,
        flags as u32,
    ];
    for _ in 0..6 {
        round_fn(&mut state, &m);
        permute(&mut m);
    }
    round_fn(&mut state, &m);
    for i in 0..8 {
        state[i] ^= state[i + 8];
        state[i + 8] ^= cv[i];
    }
    state
}

mod asm {
    unsafe extern "C" {
        pub fn blake3_servil_compress16_riscv64(cv: *const u32, block: *const u8, block_len: u8, counter: u64, flags: u8, out: *mut u32);
        pub fn blake3_servil_rvv_vlenb() -> usize;
        pub fn blake3_servil_compress_rvv_zve32x(cv_soa: *mut u32, msg_soa: *const u32, meta_soa: *const u32, vl: usize) -> usize;
        pub fn blake3_servil_compress_rvv_zvkb(cv_soa: *mut u32, msg_soa: *const u32, meta_soa: *const u32, vl: usize) -> usize;
        pub fn blake3_servil_chain32_rvv_zve32x(key: *const u32, msg_soa: *mut u32, root_flags: u32, vl: usize, steps: u32) -> usize;
        pub fn blake3_servil_chain32_rvv_zvkb(key: *const u32, msg_soa: *mut u32, root_flags: u32, vl: usize, steps: u32) -> usize;
    }
}

/// Read hardware `vlenb` (`VLEN / 8` bytes).
///
/// # Safety
/// Caller must have verified `Zve32x` (or `V`) vector extension support first.
#[inline]
pub(crate) unsafe fn rvv_vlenb() -> usize {
    // Sound: caller verified `Zve32x` (or `V`) support before reading `vlenb`.
    unsafe { asm::blake3_servil_rvv_vlenb() }
}

#[inline(always)]
fn lo_hi_u32(v: u64) -> (u32, u32) {
    let lo = u32::try_from(v & 0xffff_ffff).expect("low 32 bits fit in u32");
    let hi = u32::try_from(v >> 32).expect("high 32 bits fit in u32");
    (lo, hi)
}

/// Multi-lane RVV 1.0 (`Zve32x` or `Zve32x+Zvkb`) `hash_many` (#631): processes
/// up to `rvv_lanes()` (`4` at VLEN=128, `8` at VLEN=256, `16` at VLEN>=512)
/// inputs in parallel per vector pass, plus any `2..lanes` partial tail via
/// hardware vector-length predication (`vl`), leaving at most 1 input for scalar.
///
/// # Safety
/// Caller must hold `Platform::RiscvZve32x` (for `zvkb == false`) or
/// `Platform::RiscvZvkb` (for `zvkb == true`), verifying hardware `Zve32x`(+`Zvkb`)
/// and `VLEN >= 128`.
pub(crate) unsafe fn hash_many_rvv<const N: usize>(
    inputs: &[&[u8; N]],
    key: &CVWords,
    counter: u64,
    increment_counter: IncrementCounter,
    flags: u8,
    flags_start: u8,
    flags_end: u8,
    out: &mut [u8],
    zvkb: bool,
) {
    const { assert!(N > 0 && N % BLOCK_LEN == 0, "hash_many inputs are whole blocks") };
    assert!(inputs.len() <= out.len() / OUT_LEN);

    let lanes = rvv_lanes();
    let blocks = N / BLOCK_LEN;
    let blen = u32::try_from(BLOCK_LEN).expect("BLOCK_LEN fits in u32");
    let kernel: unsafe extern "C" fn(*mut u32, *const u32, *const u32, usize) -> usize =
        if zvkb { asm::blake3_servil_compress_rvv_zvkb } else { asm::blake3_servil_compress_rvv_zve32x };

    let mut cv_soa = [[0u32; MAX_RVV_LANES]; 8];
    let mut msg_soa = [[0u32; MAX_RVV_LANES]; 16];
    let mut meta_soa = [[0u32; MAX_RVV_LANES]; 4];

    let mut start = 0usize;
    while inputs.len() - start >= 2 {
        let vl = (inputs.len() - start).min(lanes);
        for l in 0..vl {
            let input_counter = if increment_counter.yes() { counter.checked_add((start + l) as u64).expect("chunk counter overflow") } else { counter };
            let (lo, hi) = lo_hi_u32(input_counter);
            meta_soa[0][l] = lo;
            meta_soa[1][l] = hi;
            meta_soa[2][l] = blen;
            for w in 0..8 {
                cv_soa[w][l] = key[w];
            }
        }
        crate::ran_kernel(kernel as *const ());
        for j in 0..blocks {
            let mut block_flags = flags;
            if j == 0 {
                block_flags |= flags_start;
            }
            if j + 1 == blocks {
                block_flags |= flags_end;
            }
            let bf_u32 = u32::from(block_flags);
            let off = j * BLOCK_LEN;
            for l in 0..vl {
                meta_soa[3][l] = bf_u32;
                let blk = &inputs[start + l][off..off + BLOCK_LEN];
                for w in 0..16 {
                    let b = w * 4;
                    msg_soa[w][l] = u32::from_le_bytes([blk[b], blk[b + 1], blk[b + 2], blk[b + 3]]);
                }
            }
            // Sound: caller verified `Zve32x`(+`Zvkb`) and `vl <= rvv_lanes() <= VLEN/32`;
            // `cv_soa`, `msg_soa`, and `meta_soa` hold 8, 16, and 4 64-byte rows.
            let ran = unsafe { kernel(cv_soa.as_mut_ptr().cast(), msg_soa.as_ptr().cast(), meta_soa.as_ptr().cast(), vl) };
            assert_eq!(ran, vl, "RVV compress kernel rejected valid vl");
        }
        for l in 0..vl {
            let dest = &mut out[(start + l) * OUT_LEN..(start + l + 1) * OUT_LEN];
            for w in 0..8 {
                dest[w * 4..w * 4 + 4].copy_from_slice(&cv_soa[w][l].to_le_bytes());
            }
        }
        start += vl;
    }

    if start < inputs.len() {
        let input_counter = if increment_counter.yes() { counter.checked_add(start as u64).expect("chunk counter overflow") } else { counter };
        hash_many(&inputs[start..], key, input_counter, increment_counter, flags, flags_start, flags_end, &mut out[start * OUT_LEN..]);
    }
}

/// Advance `vl` (`2 <= vl <= rvv_lanes() <= 16`) independent 32-byte BLINCS
/// hash chains completely in RVV vector registers for `steps` iterations.
///
/// # Safety
/// Caller verified `Zve32x`(+`Zvkb`) and `2 <= inits.len() <= rvv_lanes() <= VLEN/32`.
unsafe fn run_chain32_batch_rvv(
    inits: &[[u8; 32]],
    indices: Option<&[usize]>,
    steps: NonZeroU32,
    key: &CVWords,
    root_flags: u8,
    out: &mut [[u8; 16]],
    zvkb: bool,
) {
    let vl = indices.map_or(inits.len(), |ix| ix.len());
    let mut msg_soa = [[0u32; MAX_RVV_LANES]; 8];
    for l in 0..vl {
        let src = match indices {
            Some(ix) => &inits[ix[l]],
            None => &inits[l],
        };
        for w in 0..8 {
            let b = w * 4;
            msg_soa[w][l] = u32::from_le_bytes([src[b], src[b + 1], src[b + 2], src[b + 3]]);
        }
    }
    let kernel: unsafe extern "C" fn(*const u32, *mut u32, u32, usize, u32) -> usize =
        if zvkb { asm::blake3_servil_chain32_rvv_zvkb } else { asm::blake3_servil_chain32_rvv_zve32x };
    crate::ran_kernel(kernel as *const ());
    // Sound: caller verified `Zve32x`(+`Zvkb`) and `vl <= rvv_lanes() <= VLEN/32`;
    // `key` holds 8 `u32` words and `msg_soa` holds 8 64-byte rows.
    let ran = unsafe { kernel(key.as_ptr(), msg_soa.as_mut_ptr().cast(), u32::from(root_flags), vl, steps.get()) };
    assert_eq!(ran, vl, "RVV chain32 kernel rejected valid vl");
    for l in 0..vl {
        let dst = match indices {
            Some(ix) => &mut out[ix[l]],
            None => &mut out[l],
        };
        for w in 0..4 {
            dst[w * 4..w * 4 + 4].copy_from_slice(&msg_soa[4 + w][l].to_le_bytes());
        }
    }
}

/// Evaluate `init.len()` fixed-step 32-byte hash chains on RVV (`lanes`-wide
/// batches + `2..lanes` partial tail), returning count completed (leaving at
/// most 1 trailing chain for scalar).
///
/// # Safety
/// Caller verified `Zve32x`(+`Zvkb`) and `VLEN >= 128`.
pub(crate) unsafe fn hash_chains_fixed_rvv(init: &[[u8; 32]], steps: NonZeroU32, key: &CVWords, root_flags: u8, out: &mut [[u8; 16]], zvkb: bool) -> usize {
    let lanes = rvv_lanes();
    let mut done = 0usize;
    while init.len() - done >= 2 {
        let vl = (init.len() - done).min(lanes);
        // Sound: caller verified RVV capability; `2 <= vl <= lanes <= VLEN/32`.
        unsafe { run_chain32_batch_rvv(&init[done..done + vl], None, steps, key, root_flags, &mut out[done..done + vl], zvkb) };
        done += vl;
    }
    done
}

fn hash_chain_one_scalar(init: &[u8; 32], steps: NonZeroU32, key: &CVWords, root_flags: u8) -> [u8; 16] {
    let mut block = [0u8; BLOCK_LEN];
    block[..32].copy_from_slice(init);
    let mut step = u32::from_le_bytes([init[12], init[13], init[14], init[15]]);
    for _ in 0..steps.get() {
        block[12..16].copy_from_slice(&step.to_le_bytes());
        let mut cv = *key;
        compress_in_place_asm(&mut cv, &block, 32, 0, root_flags);
        let bytes = crate::hasher::le_bytes(&cv);
        block[16..32].copy_from_slice(&bytes[..16]);
        step = step.wrapping_add(1);
    }
    let mut out = [0u8; 16];
    out.copy_from_slice(&block[16..32]);
    out
}

/// Evaluate variable-step 32-byte hash chains on RVV via zero-alloc LPT wave
/// scheduling (waves up to 64 nonzero chains): within each descending-sorted
/// wave, each `vl`-wide batch (`2 <= vl <= lanes`) advances its shared prefix
/// `min_s = steps[group[vl - 1]]` in registers on RVV and finishes only the
/// small residual `steps[idx] - min_s` on scalar.
///
/// # Safety
/// Caller verified `Zve32x`(+`Zvkb`) and `VLEN >= 128`.
pub(crate) unsafe fn hash_chains_varlen_rvv(init: &[[u8; 32]], steps: &[u32], key: &CVWords, root_flags: u8, out: &mut [[u8; 16]], zvkb: bool) {
    const WAVE_CAP: usize = 64;
    let lanes = rvv_lanes();
    let mut wave = [0usize; WAVE_CAP];
    let mut wlen = 0usize;

    let flush = |idxs: &mut [usize], out: &mut [[u8; 16]]| {
        for i in 1..idxs.len() {
            let cur = idxs[i];
            let cur_s = steps[cur];
            let mut j = i;
            while j > 0 && steps[idxs[j - 1]] < cur_s {
                idxs[j] = idxs[j - 1];
                j -= 1;
            }
            idxs[j] = cur;
        }
        let mut pos = 0usize;
        while idxs.len() - pos >= 2 {
            let vl = (idxs.len() - pos).min(lanes);
            let grp = &idxs[pos..pos + vl];
            let min_s = steps[grp[vl - 1]];
            let nz_min = NonZeroU32::new(min_s).expect("wave holds nonzero steps");
            // Sound: caller verified RVV capability; `2 <= vl <= lanes <= VLEN/32`.
            unsafe { run_chain32_batch_rvv(init, Some(grp), nz_min, key, root_flags, out, zvkb) };
            for &idx in grp {
                let rem = steps[idx] - min_s;
                if let Some(nz_rem) = NonZeroU32::new(rem) {
                    let mut next_in = init[idx];
                    let st0 = u32::from_le_bytes([next_in[12], next_in[13], next_in[14], next_in[15]]);
                    next_in[12..16].copy_from_slice(&st0.wrapping_add(min_s).to_le_bytes());
                    next_in[16..32].copy_from_slice(&out[idx]);
                    out[idx] = hash_chain_one_scalar(&next_in, nz_rem, key, root_flags);
                }
            }
            pos += vl;
        }
        for &idx in &idxs[pos..] {
            let nz = NonZeroU32::new(steps[idx]).expect("wave holds nonzero steps");
            out[idx] = hash_chain_one_scalar(&init[idx], nz, key, root_flags);
        }
    };

    for (i, &st) in steps.iter().enumerate() {
        if st == 0 {
            out[i].copy_from_slice(&init[i][16..32]);
        } else {
            wave[wlen] = i;
            wlen += 1;
            if wlen == WAVE_CAP {
                flush(&mut wave[..wlen], out);
                wlen = 0;
            }
        }
    }
    if wlen > 0 {
        flush(&mut wave[..wlen], out);
    }
}

/// Compression via the hand-written RISC-V assembly kernel
/// (`c/blake3_scalar_riscv64.S`, generated by `tools/gen_riscv_scalar.py`).
fn compress_asm(cv: &CVWords, block: &[u8; BLOCK_LEN], block_len: u8, counter: u64, flags: u8) -> [u32; 16] {
    let mut out = [0u32; 16];
    // Sound: `cv` is 8 readable u32 words, `block` is 64 readable bytes, and
    // `out` is 16 writable u32 words; the kernel reads/writes exactly those.
    unsafe {
        asm::blake3_servil_compress16_riscv64(cv.as_ptr(), block.as_ptr(), block_len, counter, flags, out.as_mut_ptr());
    }
    out
}

fn compress_in_place_asm(cv: &mut CVWords, block: &[u8; BLOCK_LEN], block_len: u8, counter: u64, flags: u8) {
    let out = compress_asm(cv, block, block_len, counter, flags);
    cv.copy_from_slice(&out[..8]);
}

include!("ffi_scalar_tier2.rs");

#[cfg(test)]
mod tests {
    use super::*;

    /// The assembly kernel must agree with the safe-Rust reference
    /// (`compress_rust`, this module's executable spec) on every input.
    #[test]
    fn asm_matches_rust_reference() {
        let mut state = 0x1234_5678_9abc_def0u64;
        let mut next = move || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state
        };
        for case in 0..200u32 {
            let cv: CVWords = core::array::from_fn(|_| next() as u32);
            let mut block = [0u8; BLOCK_LEN];
            for b in &mut block {
                *b = next() as u8;
            }
            let block_len = (next() % 65) as u8;
            let counter = next() ^ (case as u64) << 40;
            let flags = (next() % 256) as u8;
            assert_eq!(compress_asm(&cv, &block, block_len, counter, flags), compress_rust(&cv, &block, block_len, counter, flags), "case {case}");
        }
    }

    #[test]
    fn rvv_dispatch_and_fail_closed_match_scalar() {
        crate::initialize();
        let (has_zve32x, has_zvkb) = crate::platform::riscv_rvv_detected();
        let detected = crate::platform::Platform::detect();
        if !has_zve32x {
            assert_eq!(detected, crate::platform::Platform::RISCV);
            return;
        }
        assert_eq!(detected, if has_zvkb { crate::platform::Platform::RiscvZvkb } else { crate::platform::Platform::RiscvZve32x });
        let lanes = rvv_lanes();
        assert!((4..=MAX_RVV_LANES).contains(&lanes) && lanes.is_power_of_two());
        assert_eq!(detected.simd_degree(), lanes);

        // Fail-closed: vl == 0 and vl > VLEN/32 return 0 without modifying cv_soa or msg_soa.
        // Sound: `has_zve32x` verified Zve32x support above.
        let vlen_lanes = unsafe { rvv_vlenb() } / 4;
        for &bad_vl in &[0usize, vlen_lanes + 1] {
            let mut cv = [[0xA5A5_5A5Au32; MAX_RVV_LANES]; 8];
            let cv_orig = cv;
            let msg = [[0x1234_5678u32; MAX_RVV_LANES]; 16];
            let meta = [[0u32; MAX_RVV_LANES]; 4];
            // Sound: `has_zve32x` verified Zve32x support; buffers hold full 64-byte SoA rows.
            let r = unsafe { asm::blake3_servil_compress_rvv_zve32x(cv.as_mut_ptr().cast(), msg.as_ptr().cast(), meta.as_ptr().cast(), bad_vl) };
            assert_eq!(r, 0, "compress_rvv_zve32x must reject bad_vl={bad_vl}");
            assert_eq!(cv, cv_orig, "compress_rvv_zve32x must not touch cv_soa on bad_vl={bad_vl}");

            let mut cmsg = [[0x5A5A_A5A5u32; MAX_RVV_LANES]; 8];
            let cmsg_orig = cmsg;
            // Sound: `has_zve32x` verified Zve32x support; key and cmsg hold full contracted sizes.
            let rc = unsafe { asm::blake3_servil_chain32_rvv_zve32x(IV.as_ptr(), cmsg.as_mut_ptr().cast(), 11, bad_vl, 3) };
            assert_eq!(rc, 0, "chain32_rvv_zve32x must reject bad_vl={bad_vl}");
            assert_eq!(cmsg, cmsg_orig, "chain32_rvv_zve32x must not touch msg_soa on bad_vl={bad_vl}");
        }

        // Verify hash_many_rvv and chain32_rvv actually dispatch the RVV assembly kernels.
        let chunk_bufs: std::vec::Vec<[u8; crate::CHUNK_LEN]> = (0..19usize).map(|i| core::array::from_fn(|j| ((i * 37 + j * 13 + 5) & 0xff) as u8)).collect();
        let refs: std::vec::Vec<&[u8; crate::CHUNK_LEN]> = chunk_bufs.iter().collect();
        let mut out_scalar = std::vec![0u8; refs.len() * OUT_LEN];
        let mut out_rvv = std::vec![0u8; refs.len() * OUT_LEN];
        hash_many(&refs, &IV, 7, IncrementCounter::Yes, 0, crate::CHUNK_START, crate::CHUNK_END, &mut out_scalar);

        crate::RAN_ENTRIES.with(|r| r.borrow_mut().clear());
        detected.hash_many(&refs, &IV, 7, IncrementCounter::Yes, 0, crate::CHUNK_START, crate::CHUNK_END, &mut out_rvv);
        assert_eq!(out_rvv, out_scalar);
        let expect_compress =
            if has_zvkb { asm::blake3_servil_compress_rvv_zvkb as *const () as usize } else { asm::blake3_servil_compress_rvv_zve32x as *const () as usize };
        assert!(crate::RAN_ENTRIES.with(|r| r.borrow().contains(&expect_compress)), "RVV compress kernel did not run for {detected:?}");

        let inits: std::vec::Vec<[u8; 32]> = (0..19usize)
            .map(|i| {
                let mut s = [0u8; 32];
                for (j, b) in s.iter_mut().enumerate() {
                    *b = ((i * 29 + j * 17 + 3) & 0xff) as u8;
                }
                if i % 3 == 0 {
                    s[12..16].copy_from_slice(&(u32::MAX - 2).to_le_bytes());
                }
                s
            })
            .collect();
        let mut ch_scalar = std::vec![[0u8; 16]; inits.len()];
        let mut ch_rvv = std::vec![[0u8; 16]; inits.len()];
        crate::ffi_chain::hash_chains_32_trunc16_on(&inits, 9, &IV, 0, &mut ch_scalar, crate::platform::Platform::RISCV);
        crate::RAN_ENTRIES.with(|r| r.borrow_mut().clear());
        crate::ffi_chain::hash_chains_32_trunc16_on(&inits, 9, &IV, 0, &mut ch_rvv, detected);
        assert_eq!(ch_rvv, ch_scalar);
        let expect_chain =
            if has_zvkb { asm::blake3_servil_chain32_rvv_zvkb as *const () as usize } else { asm::blake3_servil_chain32_rvv_zve32x as *const () as usize };
        assert!(crate::RAN_ENTRIES.with(|r| r.borrow().contains(&expect_chain)), "RVV chain32 kernel did not run for {detected:?}");
    }
}
