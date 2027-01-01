**No confirmed defects in this delta partition.**

This verdict rests on the diff alone. I did not have the assembly, `build.rs`, `platform.rs`, the proof drivers or the scorecard, so several changes move obligations into files I could not read. Those are listed below as open items, not findings.

## Open items that must be closed outside this partition

Severity is what it would be if the check fails.

1. **Bare-metal x86-64 now reaches the new Zen 5 assembly kernel (High if it fails).**
   - `src/ffi_chunk_root.rs:176` drops `#[cfg(not(target_os = "none"))]` from `if (packed >> 16) > 1 && crate::platform::wide_avx512()`.
   - Line 153 then calls `ffi::blake3_servil_zen5_scalar_run`, which lives in `c/blake3_zen5_scalar_x86-64_unix.S`.
   - Trigger: any 129–1024 B single-chunk hash on Zen 5 under `target_os = "none"`.
   - Check that `build.rs` assembles and links that `.S` for every target that compiles this path, including `*-none` and Windows.
   - Check that `wide_avx512()` exists and is OS-state-aware on `none`.
   - Check that the kernel does not use the red zone; `*-none` targets build without one, so an interrupt would corrupt the hash silently.

2. **"No last block" and "zero-length last block" may be indistinguishable to the kernel (Medium if it fails).**
   - `src/ffi_chunk_root.rs:146`: `let packed = u64::from(flags) | (u64::from(flags_start) << 8) | (u64::from(last_len) << 16) | (u64::from(last_flags) << 24);`
   - `last = None` and `Some((_, 0, 0))` produce the same `packed`; only the null `last` pointer differs.
   - The only caller in this diff passes `last_len` 1..=64, `counter = 0` and 2..=15 prefix blocks, so it is not triggerable here.
   - Check that the kernel and its Z3 precondition key off the pointer, and that the proved envelope covers the wrapper's full contract (0..=16 prefix blocks, null prefix, any counter).

3. **Cortex-M kernels now select their mode by a runtime pointer (Critical if the null branch is missing).**
   - `src/ffi_cortex_m.rs:102` passes `core::ptr::null_mut()` as `out` to `blake3_servil_compress16a_thumbv8m`, replacing the removed `w64a` kernel.
   - Line 72 passes `cv.as_ptr().cast_mut()`, a pointer derived from `&CVWords`. This is sound only if `prove_thumb.py` proves the `cv` region is unwritten when `out` is non-null.
   - Line 524 passes `base.add(32)` as `out_hi4` to `blake3_servil_compress4_mve`. The two halves are exactly adjacent in one allocation, so the proof's separation precondition must allow that.
   - Check that both modes are separate theorem statements, and that the scorecard no longer lists the removed `w64a` and `compress4_xof_mve` kernels.
   - Grep for any remaining three-argument declaration or caller of `compress4_mve` (tests, `cross_check_thumb.py` harness). A stale one would leave `r3` as a garbage non-null `out_hi4` and cause a 128 B wild write.

4. **Two helpers are called but not defined in this diff (build break on Helium targets if absent).**
   - `mve_quad_indices` is called at `src/ffi_cortex_m.rs:329` and `:396`; `store_mve_lanes` at `:371` and `:407`.
   - `store_mve_lanes` is called with two shapes: 4 words into `[u8; 16]` and 8 words into `[u8; OUT_LEN]`.
   - Both are behind `cfg(blake3_cortex_m_mve)`, so host CI would not notice a missing definition.
   - Check that they exist, that the word-count-to-output-width relation is enforced, and that stores remain unaligned-safe.

5. **Two tests swap an in-tree reference for an opaque 64-bit constant (Low, assurance only).**
   - `src/ffi_riscv.rs:290`: `golden.check(0x4b41_8ea9_238a_811d)` replaces the comparison against the deleted `compress_rust`.
   - `src/ffi_avx512.rs:209`: `golden.check(0x763b39950b1c2f72)` replaces the per-block comparison against `official::compress_xof`.
   - The RISC-V doc comment says the constant is "independently derived from the mathematical C2SP BLAKE3 specification". The inputs come from the test's own xorshift generator, so that provenance cannot be checked from the tree.
   - Suggested fix: record how each constant was produced, or keep the reference comparison alongside the fold.
   - Also confirm that deleting `compress_rust` leaves no unused `IV` import under `-D warnings` on RISC-V.

## Changes checked and found behaviour-preserving

- **`pack_wide_flags`** (`src/ffi_avx512_32.rs`): same bit layout as the three inlined expressions. The table bits (32–33) and the prefetch bit (34) do not overlap.
- **`hash16` → `hash16_raw(table = 0)`**: same packed value and kernel. It only adds a `1..=16` blocks assert.
- **`hash_many` → `hash_many_16`** (`src/ffi_avx512.rs`): same tail call with the bounds assert preserved. The `unsafe` contract is fully stated.
- **`call()` in `src/ffi_chunk_root.rs`**: the `match` has the same arms and is now exhaustive instead of falling through to SSE4.1.
- **`src/ffi_partial.rs`**: every `(platform, lanes)` pair maps to the same kernel and lane width as the removed wrappers.
- **Counter splitting** (Cortex-M and `lo_hi_u32`): the `as u32` casts match the old byte and `try_from` forms.
- **`hash_short_rvv`** (`src/ffi_riscv.rs`): equivalent for both callers. In the packed case the tail mask is all-ones, the one-block case uses a 64-byte stride, and both callers reject length 0 before the `words - 1` index.