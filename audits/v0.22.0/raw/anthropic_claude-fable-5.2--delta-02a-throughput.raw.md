# Delta audit: `delta-02a-throughput` (`src/throughput.rs`), v0.21.0 → `72a0250`

**Result:** no wrong-digest or memory-safety defect is confirmed in this file as shown. Three defects are confirmed, all concerning contract or assurance rather than digests. Six further risks depend on callees outside this partition and could not be confirmed either way.

Line numbers are post-image, computed from the hunk headers. Nothing was compiled or run.

## Confirmed defects

### C1. Zeroed `Cv` changes from a documented valid value to undefined behaviour, with no compile-time signal — Medium (High if hit in-tree)

- **Where:** `src/throughput.rs:302`, `place: core::num::NonZeroU64,`.
- **Old contract (v0.21.0, lines 294–297):** "A slot not yet filled… Zeroed memory is the same value."
- **Old internal comment (v0.21.0, lines 196–199):** "a slot that no call filled is refused, whether a program wrote `Cv::unset()` or the allocator's zeros are there."
- **New comment (≈202–204):** "makes an unset `Cv` unrepresentable in safe Rust".
- **Trigger:** any code written to the v0.21 contract that materialises `Cv` from zeroed storage and still compiles. Examples are `alloc_zeroed` cast to `[Cv]`, `MaybeUninit::<[Cv; N]>::zeroed().assume_init()`, and `Box::<[Cv]>::new_zeroed_slice().assume_init()`.
  - In v0.21 this gave a refusable "unset" value and a clean panic in `set()`.
  - In v0.22 it is an invalid `NonZeroU64`, which is immediate UB. `Option<Cv>` and `PartialEq` can then be miscompiled through the niche, and `level()` computes `0 - 1`.
- **Why it matters:** removing `Cv::unset()` breaks callers of that function loudly, but zeroed-allocation callers are not flagged. The old comment suggests in-workspace pool or result-slot storage relied on allocator zeros. That code is outside this partition and I could not check it.
- **Fix:**
  1. Search the workspace (`threads/`, `blake3-servil-multithreaded`, FFI) for `zeroed`, `alloc_zeroed`, `new_zeroed` and `Zeroable` reaching `Cv`, and convert those sites to `MaybeUninit<Cv>` or `Option<Cv>`.
  2. State in the `Cv` docs and changelog that zero bytes are no longer a valid `Cv`.
  3. Add a Miri job over the pool paths.

### C2. The independent oracle was removed and replaced by self-pinned 64-bit goldens; test names still claim official parity — Medium (assurance)

- **Where:**
  - `mod official` deleted (v0.21.0 lines 1189–1208), including `blake3::hazmat` and `set_input_offset`.
  - `:1559`, `let mut golden = crate::test::Golden::new("throughput_subtree_cv_every_place");`
  - `:1604`, `golden.check(0x04570570c2b4899d);`
  - The same pattern appears in nine more tests.
- **What was lost:** comparisons against `blake3::hazmat::left_subtree_len`, `blake3::keyed_hash`, and the XOF-position parity check for `compress_many_at` (`r.set_position(ctrs[i] * 64)`).
- **Misleading names kept:** `a_subtrees_chaining_value_matches_official_blake3_at_every_place`, `parents_and_the_root_match_official_blake3`, `left_len_is_official_blake3s`.
- **Trigger:** the same commit changes dispatch (cached `Platform`, `hash_serial_blocks_on`, `NarrowAvx512Kernels`, kernel selection for `hash_blocks`). After it, the only evidence for subtree CVs, parents, counter-tweak outputs and `left_len` is that the output equals a constant derived from this implementation's own output. Nothing in the partition lets a reviewer tie those constants to official BLAKE3.
- **Scope caveat:** unless the Lean API suites cover `subtree_cv`, `last_cv`, `parent_cv(s)` and the `Compressor` counter-tweak API, these are unverified surfaces whose independent check is now gone. The scorecard needs checking on this point.
- **Fix:**
  1. Keep the official differential tests behind a dev-only feature or CI job, or commit a generator that derives each golden from the official crate.
  2. Rename the tests to say what they check.
  3. Confirm `Golden::check` has no bless or regenerate mode reachable in CI.

### C3. `subtree_cv_narrow` has no effective test off Zen 5 — Low

- **Where:** `:913`, `if matches!(self.platform, crate::platform::Platform::AVX512) && crate::platform::wide_avx512() && input.len() > CHUNK_LEN {`.
- **Trigger:** on any host where that condition is false (all AArch64 hosts and most x86 CI runners), the function is `self.subtree_cv(...)`. The test `subtree_cv_narrow_matches_subtree_cv_across_modes_and_levels` then asserts `x == x`.
- **Why it matters:** the new glue is `root_children(&NarrowAvx512Kernels{..}, input, 0, index << level)` followed by `parent_output(..).chaining_value()`. Its argument order and offset are exercised only where the gate holds, and no golden covers it.
- **Fix:** split out a `subtree_cv_narrow_forced` test seam that runs whenever AVX-512 is present regardless of `wide_avx512()`, and add its output to a golden or official comparison.

## Not confirmable from this partition — needs a look at the callee

| # | Risk | Where | What to check |
|---|---|---|---|
| U1 | SME2 turn bypass | `:1295`, `:1310`: `crate::each::hash_by_blocks(&slices, key, flags, …, platform)` with `platform = self.platform` | Every other SME2-capable batch path here goes through `turn_if(..).platform()`. If `hash_by_blocks` expects a post-turn platform, a non-pinned `TreeHasher` on M4 or SME2 Linux runs SME2 kernels from pool workers without the process-wide turn. Check that Pipeline trees are always `on_this_core`, or take a turn here. |
| U2 | Same question for `hash_blocks` | `:56`, `:1334`, and the `hash_each` fallback at `:1327` | The old fallback went `self.hash` → `hash_long` → `self.turn(len)`. If `hash_serial_blocks_on(platform, …)` does not take its own turn, a ≥16 KiB item in `hash_each` under a held turn now uses SME2 anyway. The held-turn test only covers 2 KiB items. |
| U3 | Over-read on byte slices | `:1263`, `:1279`, `:1295`, `:1310` | `hash_each_on` and `hash_by_blocks` were previously fed zero-padded, 64-byte-aligned `Blocks`. They now take arbitrary `&[u8]`. Confirm the `&[u8]` instantiation stages the partial final block and never reads whole 64-byte blocks in place. |
| U4 | Missing local bound | `:848–850`, `compress_merkle_paths_16` | `MerklePaths` validates against `indices.len()`, but the callee is driven by `out`. The documented panic on `out.len() != paths.len()` exists only if `compress_merkle_paths_on` still checks it. Add `assert_eq!(out.len(), paths.len())` before `turn_if`. |
| U5 | Compile-time claim | `compress_many_at` docs: "any other `OUT` fails at compile time" | Confirm `ffi_packed` and `ffi_tweak` carry a `const { assert!(OUT == 16 \|\| OUT == 32) }`, and that `N` outside {16, 32, 64} is rejected. `OUT` is now caller-inferred across three public methods. |
| U6 | Stale platform snapshot | `TreeHasher::new` and `Compressor::new` now cache `Platform::detect()` | If anything can change the selected platform after `initialize()` (self-test demotion, runtime override), long-lived or cloned hashers will not follow. Not a defect if the platform is immutable after initialisation. |

## Checked and found sound within this file

- **`parent_cvs` with `MaybeUninit`:** all asserts run before any write, the windows cover `0..out.len()` exactly because the child count is even, and `Cv` has no `Drop`. The `assume_init_cvs_mut` cast is valid.
- **`NonZeroU64` arithmetic:** `place`, `half_places` (with the new `level > 0` assert) and `parent_place` always have a top byte ≥ 1, so `level()` cannot underflow for any safely constructed `Cv`.
- **`MerklePaths::new_checked`:** `(n-1)*stride + height + 1` with checked arithmetic matches the maximum index read.
- **`hash_slices`:** the checked total precedes the copies, so `off + first.len()` cannot overflow or overrun. Overflow falls through to streaming. Recursion depth is bounded without relying on tail-call elimination.
- **`subtree_cv_under`:** the `is_sme2()` rewrite is equivalent to the old `on_this_core` branch.
- **Initialisation check:** dropping the per-call `Platform::detect()` on AArch64 is safe because every constructor now detects.
- **`Debug` impls:** they print flags and platform only.

## Documentation nits

- `:96–100`: the new SME2 paragraph is inserted between "…`Packed<N>` storage):" and the code example that the colon introduces.
- "Apple M4/M6" appears in three doc comments (the `hash_many` free function, `Compressor`, and `TreeHasher::hash_many`); it looks like a typo for the intended chip range.