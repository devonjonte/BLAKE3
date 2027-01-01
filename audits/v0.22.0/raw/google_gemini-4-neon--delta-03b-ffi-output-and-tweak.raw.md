**No confirmed defects in this delta partition.**

### Summary of reviewed changes (`delta-03b-ffi-output-and-tweak`)

- **`src/ffi_output.rs`**
  - Re-exported `for_each_output_group`, `PAD16_MIN`, and `PAD8_MIN` from `crate::output_common` and removed unused one-block batch helpers (`hash_independent_one_block`, `hash_many_keyed_one_block`).
  - Refactored `finalize_output_slots` and `finalize_each` -> `finalize_each_window` to operate on `&mut [&mut Hasher]` (statically enforcing distinct hashers per window via Rust's unique-reference rules) and pass `counted_output_turn` across `FINALIZE_BATCH` windows. Verified `h_chunk.first().map_or_else(Platform::detect, |h| h.platform())` is sound (any `Hasher`'s `Platform` is valid for the host CPU and `Hasher` representation does not depend on platform), slot partitioning across `full_chunks` / `short_plain` / `output_slots` / `rest` remains exhaustive and disjoint, and resets occur only after all digests in the window are finalized.
  - Updated unit tests to the new `Hasher::new` / `finalize_each` signatures and `Golden` checksums while retaining cross-platform parity and dispatch/counter checks.

- **`src/ffi_tweak.rs`**
  - Switched x86-64 zero-length counter-range FFI declarations/calls from `tweak_range0*` to the deduplicated `xof0*` kernels (`blake3_servil_avx512_xof0_x32`, `blake3_servil_avx512_xof0`, `blake3_servil_avx2_xof0`) with identical 5-argument C ABI signatures.
  - Consolidated all six SME2 `svl == 16` + `ran_kernel` checks into `crate::sme2::accept`, typed `hash_packed_tweak_groups::<IN, OUT>` with const-generic lane widths (`16`/`32`), and delegated padded tail handling in `x86_tweak_chain16_strided_tail` and `chain16_tail` to `crate::ffi_packed::padded_one_group` / `padded_one_group_with_counters` (preserving ABI arguments and `#[cfg_attr(target_arch = "aarch64", inline(never))]`).
  - Updated unit tests for renamed public `Compressor` / `MerklePaths` APIs and `Golden` checks while preserving cross-platform parity, `t = 2^58 - 1` XOF seek parity, `u32` wrap coverage, `out16 == out32[..16]` checks, and dispatch assertions.