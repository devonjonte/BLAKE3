**No confirmed defects in this delta partition** — nothing in the diff has a concrete trigger for wrong digests, memory unsafety, or a contract violation. I reviewed the diff text only; nothing was compiled or run. Below are three Low hardening/test-oracle findings that are visible in the diff, and five items that could not be closed because the code is outside the partition.

Line numbers are derived from hunk headers and are approximate.

## Low findings (no live trigger shown)

**L1 — `NarrowAvx512Kernels` runs AVX-512 code from safe methods with an unenforced invariant.** `src/tree.rs` ≈230–316.
- Quote: `pub(crate) struct NarrowAvx512Kernels<'a> { pub key: &'a CVWords, pub flags: u8 }`, and twice `// Sound: NarrowAvx512Kernels is constructed only when self.platform is Platform::AVX512.` before `unsafe { crate::avx512::hash_many_16(...) }`.
- The struct has no `platform` field, so the safety comment refers to something that does not exist on this type. Both fields are public, so any crate code can build it with a struct literal.
- Trigger: a future or cfg-divergent `NarrowAvx512Kernels { key, flags }.chunks(..)` on a non-AVX-512 x86-64 host executes AVX-512 instructions (#UD / UB). The construction site is not in this partition, so no live trigger is shown.
- Fix: make the fields private and add a single constructor that takes `Platform` and asserts `== Platform::AVX512` (or an `unsafe fn new`); correct the comment.

**L2 — the crash-only test checks only that the child died by SIGABRT, not why.** `src/incremental.rs` ≈1661–1725, `update_with_callback_panic_aborts_fail_stop`.
- Quote: `assert_eq!(output.status.signal(), Some(libc::SIGABRT), ...)`. Stderr is captured and never inspected.
- The removed tests `pool_rejects_a_wrong_left_half_alone` and `..._right_half_alone` asserted the message `"not the halves of level 4 index 0"`. The replacement cases `wrong_left_half`, `wrong_right_half` and `wrong_cv` no longer do.
- Trigger: any abort before the position check passes all five cases — for example a `fail_stop` from `crate::initialize()` in the child.
- Fix: assert `output.stderr` contains the expected message per case (`callback boom`, `direct boom`, `not the halves of level …`).
- The test also re-executes `current_exe()` with no gating, so it will fail for unrelated reasons under emulated cross-runners or Miri.

**L3 — a doc comment is now attached to the wrong test.** `src/incremental.rs` ≈1003–1019.
- The block `/// Groups shorter than the pool's threshold go to the core as the serial update sends them: …` belonged to `an_update_below_the_pools_threshold_is_the_serial_update`. The new `update_with_below_min_len_takes_serial_fast_paths` was inserted between the comment and its `#[test]`.
- Fix: move the new test above the comment block.

## Observation: test oracle independence dropped

Across `incremental.rs` and `tree.rs` tests, comparisons against an independent reference (`crate::test::official::hash/xof`, `blake3::hash`, `blake3::keyed_hash`) were replaced by `Golden::check(0x…)` 64-bit constants and one hex literal. These constants are presumably self-generated and cannot be re-derived by a reviewer.

This matters most for paths I would not expect the Lean API suites to reach: the crate-private `update_with`, the framed-prefix bridge, and the staged-tail fold in `root_output`. Keeping at least one reference comparison per test would restore independence.

## Open items (need code outside this partition)

1. **`consume_framed_prefix` guard exits.** `let guard = crate::self_test::Failed;` is now the first statement, and only two `mem::forget(guard)` sites are visible. Any early `return` in the unshown lines between the hunks would abort the process on a non-error path. Confirm every exit forgets the guard and that `check_room` always runs before entry.
2. **`hash_padded_group` / `hash_padded_group_into` padding lanes.** In the `all_full` branch of `hash_independent_one_block`, `make(j)` calls `input(start + j).try_into().unwrap()`. If the padding helper ever calls `make(j)` for `j >= n`, this indexes the caller's closure past `count`.
3. **`crate::subtree_output` equivalence.** It replaces `feed` + `final_node` in `root_output`. Confirm it handles a staged tail of one chunk or less at `counter > 0`. On SME2, confirm its `children` path is safe without an `Sme2Turn` when called from `&self` finalize on a shared `Hasher`.
4. **`avx512::hash_many_16` with fewer than 16 inputs.** `NarrowAvx512Kernels::chunks` can pass zero whole chunks (partial only) and `parents` can pass a short array. Confirm it accepts these and bounds-checks `out`.
5. **`hash_many_keyed_one_block` input contract.** `len: u8` is not asserted `<= BLOCK_LEN` and the tail of `block` is not checked to be zero. Up to 16 keys are copied into the stack array `cvs` and not wiped. Confirm callers and the crate's key-hygiene policy.

## Checked and found consistent

- **`update_with` shortcut** (`stage.len() + input.len() < min_len → update`): every slice that can reach the pool is either a completed stage (`STAGE_LEN <= stage + input`) or whole groups of `input` (`<= input.len()`). Both are below `min_len`, so `halves` could never have been called.
- **`for_each_output_group`**: `len <= lane_width` holds for widths 8 and 16; the 16-lane padded call is reachable only when `width == 16`; the return value matches the doc.
- **`root_output`**: with `count() == 0`, `counter % 16 == 0` and a stage of at most 16 chunks, the staged bytes are a complete right-edge subtree. The `counter == 0` early return is correct.
- **`reduce_held_parents`**: the closure's scalar tail is equivalent to the old `take(count).skip(done)` loop.
- **Abort guards**: `update_groups_guarded` and `flush_stage_guarded` forget the guard on their only normal exit; the field borrows are disjoint.