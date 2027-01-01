### Finding 1: AArch64 `hash_one_block_x2_sha3_aarch64` fast paths ignore `platform`, bypassing `Platform::Portable`

- **Location:**
  - `src/many.rs:950-954` (`hash_run`)
  - `src/many.rs:1079-1083` (`hash_run_short`)

- **Primary-source quote:**
  ```rust
  // src/many.rs:950-954 (in hash_run)
      #[cfg(target_arch = "aarch64")]
      if outputs.len() == 2 && crate::neon_hybrid::sha3_detected() {
          crate::ffi_packed::hash_one_block_x2_sha3_aarch64(messages, BLOCK_LEN, key, flags, outputs);
          return false;
      }
  ```
  ```rust
  // src/many.rs:1079-1083 (in hash_run_short)
      #[cfg(target_arch = "aarch64")]
      if outputs.len() == 2 && crate::neon_hybrid::sha3_detected() {
          crate::ffi_packed::hash_one_block_x2_sha3_aarch64(messages, last_len, key, flags, outputs);
          return;
      }
  ```

- **Analysis & concrete trigger:**
  Every other SIMD fast path in `src/many.rs` gates on the caller-supplied `platform: Platform` argument (`matches!(platform, Platform::AVX512)` at line 77, `matches!(platform, Platform::NEON)` at line 87, `platform.is_sme2()` at lines 956 and 1085), matching the public contract of `hash_many_on` (`src/many.rs:154-160`: hash every message "on `platform`").

  By contrast, the two newly added `outputs.len() == 2` branches in `hash_run` and `hash_run_short` check only the global hardware capability flag `crate::neon_hybrid::sha3_detected()` without checking `platform`. On any AArch64 host with `FEAT_SHA3` (e.g., Apple Silicon, Neoverse N2/V1/V2, AWS Graviton 3/4, AmpereOne):
  - Calling `hash_many_on(part, key, flags, &mut outputs, Platform::Portable)` with `outputs.len() == 2` (or any batch size `128 * k + 2`, whose final `TABLE`-sized chunk has length 2) and `part.message_len() == 64` (via `hash_run`) or `part.message_len() in 1..=63` with unpacked `slot == 64` (via `hash_run_short`) skips `Platform::Portable` and executes the AArch64 NEON+SHA3 assembly kernel `crate::ffi_packed::hash_one_block_x2_sha3_aarch64`.
  - This violates explicit `Platform::Portable` dispatch and silently turns any `Platform::Portable` vs. `Platform::NEON`/`Platform::SME2` differential check (such as `every_platform()` comparisons) into a self-comparison of `hash_one_block_x2_sha3_aarch64` against itself for `count % 128 == 2`.

- **Severity:** `Low` (does not cause UB, `SIGILL`, or incorrect digests on its own assuming `sha3_detected()` and the assembly kernel are sound, but violates the public `Platform::Portable` contract and undermines Portable-vs-SIMD differential testing for `count % 128 == 2`).

- **Recommended minimal fix:**
  Gate both branches on a SIMD `platform` (i.e. `!matches!(platform, Platform::Portable)`, or positively `matches!(platform, Platform::NEON) || platform.is_sme2()`):
  ```rust
  #[cfg(target_arch = "aarch64")]
  if !matches!(platform, Platform::Portable) && outputs.len() == 2 && crate::neon_hybrid::sha3_detected() {
      crate::ffi_packed::hash_one_block_x2_sha3_aarch64(messages, BLOCK_LEN, key, flags, outputs);
      return false;
  }
  ```
  and identically in `hash_run_short`:
  ```rust
  #[cfg(target_arch = "aarch64")]
  if !matches!(platform, Platform::Portable) && outputs.len() == 2 && crate::neon_hybrid::sha3_detected() {
      crate::ffi_packed::hash_one_block_x2_sha3_aarch64(messages, last_len, key, flags, outputs);
      return;
  }
  ```

---

### Other reviewed changes in this partition (no defects found)
- **`hash_many_on` / `hash_many_block_run_checked` / `hash_many_multi_checked` (`src/many.rs:74-181`):** Refactoring to accept `crate::throughput::Part<'_>` preserves `assert_slots` checks on all paths (including `len == BLOCK_LEN`, `outputs.len() <= 1`, and multi-message paths) before any kernel dispatch.
- **`hash_pow2_chunks_zen5` -> `run_pow2<const CHUNKS: usize>` (`src/many.rs:625-695`):** Verified for all three instantiations (`CHUNKS` in `{2, 4, 8}`): `max_n`/`min_n` ranges (`{32,16,8}`, `{32,16,8,4}`, `{16,8,4,2}`), `cvs_a` (128 CVs) / `cvs_b` (64 CVs) ping-pong capacities, input/output pointer bounds, `parent_flags`/`root_flags` transitions, and return value `done` match the previous unrolled implementation.
- **SME2 `hash_run` simplification (`src/many.rs:956-965`) & test updates (`src/many.rs:1217-2145`):** Slice bounds (`messages.as_chunks::<BLOCK_LEN>().0[..outputs.len()]`) are checked safely before the `unsafe` call to `sme2::hash_block_run`.