# Audit of `src/each.rs`, partition `delta-02c-each` (v0.21.0 → `72a0250`)

**No confirmed Critical, High or Medium defects in this delta partition.** I found three Low-severity issues (contract and documentation drift, plus one fail-stop asymmetry) and one assurance regression in the tests. Nothing was compiled or run; this is a read of the diff only, and line numbers are approximate, derived from the hunk headers.

## Low-severity findings

**L1 — `cohort_platform` returns a hard-coded `Platform::NEON`, not what its contract states** (`src/each.rs` ≈211–226)
- Doc: "if any hasher in `indices` was pinned via `on_this_core()`, the entire cohort stays on `Platform::own_core`".
- Code: `if matches!(base, Platform::SME2) && indices.iter().any(|&i| !matches!(hashers[i].platform(), Platform::SME2)) { return Platform::NEON; }`
- Trigger: AArch64 host with SME2, cohort `[unpinned, pinned]`. The result is the literal `NEON`, not the pinned hasher's platform.
- This is correct only if `own_core()` is `NEON` on every AArch64 build; that is defined outside this partition and I could not check it.
- Fix: return the first non-SME2 platform in the cohort, e.g. `indices.iter().map(|&i| hashers[i].platform()).find(|p| !matches!(p, Platform::SME2)).unwrap_or(base)`.

**L2 — `finalize_each` runs caller code between mutations with no fail-stop guard** (≈116–177)
- Code: `slot.write(item.borrow_mut());` runs once per 128-hasher window inside `finalize_each_windows`, and once per item on other architectures.
- `update_each` now arms `let guard = crate::self_test::Failed;`, but `finalize_each` has no equivalent, and the old `Marked` rollback is gone.
- Trigger: an `H` whose `BorrowMut::borrow_mut` panics at index ≥ 128 (index ≥ 1 off x86-64/AArch64). Earlier hashers are already finalized and reset and `out` is partly written when the unwind leaves the function.
- This stays within the documented contract ("callers must not rely on catching panics"), but it is inconsistent with `update_each`'s "any panic once mutation begins terminates the process".
- Fix: collect every `borrow_mut()` result before the first mutation, then arm `Failed` around the library-only finalize region.
- Related: the comment "so empty/singleton calls stay small" is no longer enforced. `finalize_each_windows` has no `#[inline(never)]`, and the 1 KiB `refs` array is `#[inline(always)]` into it.

**L3 — `hash_each_on` widens what `alone` must handle, but its doc is unchanged** (≈954–963, ≈1092–1094)
- Doc: "each message that fills the lanes alone (or is a chunk or less) through `alone`".
- New code: `if items.len() == 1 { out[0] = *alone(items[0]).as_bytes(); return; }` and `if messages.len() == 1 { … out[idx] = *alone(items[idx]).as_bytes(); }`
- Trigger: any single-item collection, or exactly one message of 2–15 chunks left at the final flush. `alone` now receives middle-sized items it never saw before.
- The two closures visible here (`hash_serial_blocks_on`, and `hash_serial` in the test) are general. Other `hash_each_on` callers, such as `TreeHasher::hash_each`, are outside this partition and must be checked.
- Fix: update the doc to say `alone` must accept any length, and confirm every caller's closure does.

**L4 — `update_each` docs describe an abort as a panic** (≈38–43, ≈327)
- Doc: "Panics on … a message exceeding `2^64 - 1` bytes", then "any panic once mutation begins terminates the process".
- The guard is armed before the first piece, so an overflow on the first piece aborts even though nothing has been mutated yet.
- Fix: say "aborts" for the length overflow, and "once index validation has passed" instead of "once mutation begins".

## Assurance regression (tests, not product code)

Roughly twenty assertions against the independent oracles (`crate::test::official::hash`/`xof`, `blake3::hash`, `blake3::keyed_hash`) were replaced by opaque fingerprints such as `golden.check(0xd4aa429e75234968)`. The `golden.add(bytes, || official…)` cross-check closure was also dropped.

These paths (held cohorts, independent lanes, middle waves, the `finalize_each` windows) are now checked only against values recorded from the implementation itself. A fingerprint recorded from a wrong build would pass, and a failure no longer identifies the case. Suggested fix: keep one independent reference check per test, or commit a script that regenerates the constants from the reference implementation.

## Checked and found sound

- **`unsafe` slice in `finalize_each_one_window`:** `refs[..n]` bounds-checks `n ≤ FINALIZE_BATCH` first, all `n` slots are written, and a safe `BorrowMut` impl cannot yield aliasing `&mut Hasher` from distinct elements.
- **`reduce_held_parents_with`:** buffer indexing and swap parity match the old loop. The skipped fourth level depends only on the public chunk counter, and `pairs`/`singles` map to the same data as before.
- **`hash_each_middle_wave` assert (`len ≥ 2`):** capacity flushes hold at least 25 messages (`WAVE_CVS = 384`, at most 15 chunks each), and the final flush routes a singleton away.
- **`check_piece_indices`:** every index is checked. The stack bound in its comment depends on LLVM tail-call elimination and is not machine-checked.
- **Key-dependent timing:** none of the new branches depends on key material.

## To confirm outside this partition

- `self_test::Failed` has a `Drop` that calls `fail_stop`, and `fail_stop` raises `SIGABRT`.
- `ffi_output::finalize_each_window` resets every hasher and honours pinned hashers.
- `Guarantee.lean` and the scorecard state how the now-generic `H: BorrowMut<Hasher>` is handled — fixed instantiations or an explicit hypothesis on `borrow_mut` — and list the new `from_raw_parts_mut` as an opaque boundary.
- The new crash-only test spawns `current_exe()` directly, with no `cfg` gate for Miri or emulated cross-target runners, where the spawn would fail.