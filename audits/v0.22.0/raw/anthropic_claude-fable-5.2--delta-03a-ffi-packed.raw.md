**No confirmed defects in this delta partition.**

That verdict covers only what is visible in `src/ffi_packed.rs`. The delta is sound only if four conditions that live in other partitions hold, and it measurably weakens the test oracle on this unverified surface. Both are detailed below; line numbers are approximate, derived from hunk headers.

## What I checked and found sound

- **Flat-byte to `&[[u8; N]]` conversion.** Every `input[k * len..]` became `inputs[k..]` with the same lane index `k` (SME2 h19 and tail, `rem_in`, NEON `start`/`done`, AVX2 p9 `tail`, x86 `pre_done`). Bounds behaviour is equivalent, and `[u8; N]` has no padding or alignment, so `.as_ptr().cast()` is layout-correct.
- **`padded_one_group` / `padded_one_group_with_counters` (≈177–225).** The old checks are all preserved (`0 < rem < W`, `inputs.len() == rem`, `counters.len() == rem`). The padding buffers outlive the call, and no reference is live across the FFI write.
- **`packed_tail` / `packed_tweak_tail` callers.** They still pass the whole remaining input, so the `inputs.len() == outputs.len()` assert matches the previous `chunks.len() == rem`.
- **`hash_one_block_non_mult4_aarch64`, SHA3 branch (≈851–882).** Reachable `n` is {3, 5, 6, 7, 9, 10, 11, 13, 14, 15}.
  - `n % 3 == 0`: full groups cover everything.
  - `n % 3 == 1` (7, 10, 13): scalar on lane `n-1`.
  - `n % 3 == 2` (5, 11, 14): overlap at `n-3 ≥ 2`, in bounds and already covered by `messages.len() >= n * 64`.
  - The "`n >= 5`" comment is correct because 8 never reaches this function.
- **Non-SHA3 branch.** Removing the `0 => {}` arm is safe; `n & 3 != 0` is guaranteed by the only caller.
- **`hash_one_block_x2_sha3_aarch64`.** Length and feature preconditions are hard `assert!`s in a safe function, and the call matches the declared 4-argument prototype.
- **FFI prototypes.** All null-counter calls use the 6-argument `PackedTweakFn` type consistently; nothing is transmuted.

## Conditions this delta depends on (not checkable from this partition)

1. **Null `counters` must be handled by eight kernels.** This is asserted only by comment, e.g. `// null \`counters\` selects counter 0 on every lane` (≈126, ≈278, ≈503, ≈510, ≈525).
   - Kernels now reached with null: AVX2 x8 `tweak16/32`; AVX-512 x16 and x32 `tweak16/32/64`; NEON p11 `tweak16/32/64`.
   - Each must branch on null before any load through `r9`/`x5`.
   - TCB check: confirm the Z3 drivers and ISA memory model for these entries include a `counters == 0` case. If the precondition is only "`counters` readable for `8*W*groups` bytes", the null branch is vacuously verified.
   - This is now the hottest path, since all plain `hash_many` packed traffic goes through it.

2. **Bit 9 (`0x200`) on x86 `xof0` only (≈1122, ≈1135).** The comment says `bit 9 = 0x200 selects 64 B XOF`.
   - `blake3_servil_sme2_xof0` (≈1152) and `blake3_servil_neon_p11_xof0` are still called with bare `flags32`.
   - Confirm `tools/gen_*.py` changed the flag convention for x86 only.
   - Confirm no other x86 `xof0` call site outside this file omits the bit.
   - Confirm `0x200` cannot alias `PACKED_TRUNC16_BIT`.

3. **`entries_neon()` is now heterogeneous and feature-gated (≈960–967).** It holds two 5-argument kernels plus a 4-argument kernel with a different argument order, and two of the three need FEAT_SHA3.
   - Similarly, `entries_avx2()` and `entries_avx512()` switched from 5-argument to 6-argument kernels under the same erased `*const ()` type.
   - Confirm no consumer calls these through a fixed signature.
   - Confirm no "every entry must have run" coverage gate would fail on hosts without SHA3.

4. **New SHA3 kernels.** Confirm `blake3_servil_neon_x3_sha3_one_block` and `..._x2_sha3_one_block` are included in the Z3 driver set, `self_test.rs`, and the `build.rs` arch flags. The scorecard's "13 assembly drivers" count should be reconciled against the two new entry points.

## Advisory observations (Low; not functional defects)

- **Independent oracle removed.** Comparisons against `crate::test::official::hash`, `official::compress_xof` (`ref_compress_at`, deleted ≈1617) and the upstream `blake3::Hasher` are replaced by 64-bit `Golden` fingerprints and self-comparison.
  - `check_tweak_width` now checks XOF-seek parity against `crate::Hasher`, which is circular.
  - Counters `>= 2^58` are covered by the golden only.
  - The SME2-only goldens (`ffi_packed_sme2_plus_neon_tail`, `ffi_packed_sme2_overlap_tweak`) can only be produced and checked on SME2 hardware.
  - The new x2 SHA3 kernel is checked only against `crate::convenience::hash_with`.
  - Test names still say `..._match_official_...` and `..._match_reference_and_standard_xof`.
  - Suggested fix: keep one oracle-based per-lane assertion per kernel family, or rename the tests and record how the goldens were derived.

- **`padded_one_group` reads `pad_out` via `assume_init_ref`.** It is a `pub(crate)` `#[inline(always)]` helper whose safety rests entirely on the closure writing all `W` slots. Zero-initialising `pad_out` (at most 1 KiB, cold path) would turn a short-writing kernel or a flag/`OUT` mismatch into wrong output instead of undefined behaviour.

- **Stale doc comment.** The AArch64 `packed_tail` doc still says "`W` in `{8, 16}` on x86-64", and the x86 copy has no doc.

- **Possible build-contract change.** `hash_packed_tweak_groups` now rejects `N ∉ {16, 32, 64}` at monomorphization, where it previously panicked at runtime. If the public `compress_many_at::<N, _>` was instantiable with other `N` (for example with empty slices), that now fails to compile. I could not confirm this from the visible context.