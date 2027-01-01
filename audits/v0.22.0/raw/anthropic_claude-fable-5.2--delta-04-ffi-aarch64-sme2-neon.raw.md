# Audit result: `delta-04-ffi-aarch64-sme2-neon` (v0.22.0)

**No Critical or High defects confirmed in this partition.** I confirmed one Medium and two Low defects, all in the unverified surface, and none affects digest correctness. Five further items could not be confirmed from this diff because they depend on files outside the partition; they are listed at the end.

Line numbers are post-image positions derived from the hunk headers and are approximate (±2). Nothing was compiled or run; all findings come from reading the diff.

---

## D-1 (Medium): `WORKSPACE_BUSY` has no fork or abnormal-exit recovery, so the SME2 flat walk can be disabled permanently

**Location:** `src/ffi_sme2.rs` ≈772–778, 796, 822.

```rust
static WORKSPACE_BUSY: core::sync::atomic::AtomicBool = core::sync::atomic::AtomicBool::new(false);
...
if WORKSPACE_BUSY.compare_exchange(false, true, Acquire, Relaxed).is_err() {
    return walk_neon_contended(first, input, key, chunk_counter, flags, keep, out, n);
}
// Arm the crash-only guard ... rather than leaving the static workspace permanently wedged.
let lease_guard = crate::self_test::Failed;
...
WORKSPACE_BUSY.store(false, core::sync::atomic::Ordering::Release);
```

The static is module-private. The only writers in the whole delta are `flat_walk` and two tests, so no at-fork hook elsewhere can reset it. The per-thread `mmap` scratch it replaces did not have this failure mode.

**Trigger:**
1. Thread A is inside `flat_walk` on an SME2 CPU (any hash of 32 KiB or more) and holds `WORKSPACE_BUSY == true`.
2. Thread B calls `fork()`. This is common in prefork servers and Python `multiprocessing` with a background hashing thread.
3. The child inherits `true`, but thread A does not exist there, so nothing ever stores `false`.
4. Every later `flat_walk` in the child fails the compare-exchange and takes `walk_neon_contended`.

The same wedge occurs if the lease-holding thread ends without unwinding, for example by async `pthread_cancel` or by `pthread_exit`/`longjmp` from a signal handler. The guard only covers Rust unwinds.

**Impact:** Digests stay correct; I traced `walk_neon_contended` and found it right. The cost is a silent, permanent loss of SME2 for the life of the child, replaced by a `#[cold]` path that merges parents one compression at a time. This breaks the invariant stated in the comment ("rather than leaving … permanently wedged").

**Minimal fix:** Expose `pub(crate) fn reset_workspace_lease_after_fork()` that stores `false`, and call it from the crate's existing at-fork child handler. If no such handler exists, store an owner token (PID or fork generation) instead of a bool and treat a mismatched token as free. Document that abnormal thread exit while leased degrades to NEON.

**Related design note (not a defect):** a single process-wide lease serialises all SME2 flat walks. That suits Apple's shared SME unit, but on Linux SME2 parts with per-core units, N concurrent hashers now get one SME2 walk and N−1 cold fallbacks.

---

## D-2 (Low): Two tests race on the process-global lease

**Location:** `src/ffi_sme2.rs`, `mod scratch_layout_tests`, ≈936, ≈980, ≈1033.

```rust
// static_workspace_is_page_aligned_and_releases_lease
assert!(!WORKSPACE_BUSY.load(core::sync::atomic::Ordering::Acquire));      // unconditional, not SME2-gated
// test_contended_workspace_uses_bounded_stack_neon_fallback
assert!(!WORKSPACE_BUSY.swap(true, core::sync::atomic::Ordering::Acquire));
...                                                                          // hashes several MiB, spawns a thread
WORKSPACE_BUSY.store(false, core::sync::atomic::Ordering::Release);
```

**Trigger:** default `cargo test`, which runs tests on parallel threads in one process.
- On any AArch64 host, the contended test holds the flag for its whole (long) body. If the page-alignment test runs its `load` assertion in that window, it fails spuriously.
- On SME2 hosts, any other test inside a real `flat_walk` makes the `swap` assertion fail.
- On SME2 hosts, while the contended test holds the flag, every other test is forced onto NEON. Any test that asserts an SME2 flat-walk kernel appears in `RAN_ENTRIES` will fail.
- If any assertion in the contended test panics, the flag is never cleared and the rest of the test process runs degraded.

This does not occur under a process-per-test runner such as `cargo-nextest`; I cannot tell which runner CI uses.

**Minimal fix:** Serialise all tests that touch `WORKSPACE_BUSY` or the flat walk behind one test-only `Mutex`. Restore the flag with an RAII guard so a panic cannot leave it set. Drop the unconditional `load` assertion or move it under that mutex.

---

## D-3 (Low): Independent reference oracles removed from the unverified FFI glue, and the new fallback is unchecked on non-SME2 hosts

**Locations:**
- `src/ffi_output_aarch64.rs`, `mod tests`: `incremental_roots_batch_all_modes_and_selected_indices`, `a_turn_then_an_update_finishes_outside_the_group`, `staged_long_roots_keep_the_existing_path`, `small_stack_handles_three_and_four_keyed_stages`.
- `src/ffi_sme2.rs`: `neon_fallbacks_match_blake3_reference` and the dormant-ZA test.

```rust
-            assert_eq!(out, wanted);                       // wanted = official::hash per selected index
+            golden.add(out.as_flattened());
 ...
+        golden.check(0x3ba9f8965cf3ce85);
```

Per-digest comparisons against `crate::test::official::hash` and `blake3::hash` are replaced by one 64-bit `Golden` fold per test (or hard-coded hex). I cannot see how the constants were produced. If they were captured from this implementation, the tests now detect regressions only, not conformance. The per-index checks that the old tests made explicit are also gone: reverse-order selection, the `step_by(2)` subset, and "reset preserves every key and mode".

The new `walk_neon_contended` has a specific gap. On hosts without SME2, its only direct exercise is:

```rust
assert_eq!(unsafe { flat_walk(None, &data[..32 * CHUNK_LEN], 0, crate::IV, 0, 0, 2, &mut out) }, 2);
```

This checks the return count and never reads `out`. On SME2 hosts it is compared only against this crate's own NEON `TreeHasher`. The removed `walk_in_neon` test did compare each kept chaining value against `subtree_cv` for `(32,1) (32,2) (64,2) (256,DEGREE)`.

**Minimal fix:** Document, or assert in a slow test, that every `Golden` constant comes from the reference implementation. Add a non-SME2-gated test that holds the lease and compares `walk_neon_contended` output for `keep ∈ {1, 2, DEGREE}`, with and without `first`, against `TreeHasher::subtree_cv` or fixed reference vectors.

---

## Items needing cross-partition confirmation (not confirmed here)

1. **Feature cache before `initialize()`** (`src/ffi_neon_hybrid.rs` ≈714/724). `sha3_detected()` and `apple_cores()` now forward to `platform::{sha3_cached, apple_cores_cached}`, documented as "Populated eagerly during `initialize()`". Every test needed a new `crate::initialize()`, which suggests a pre-init call returns `false`. If so:
   - `hash_chunks_with_partial` panics at `assert!(sha3_detected(), …)` (≈1097) when called before init.
   - Any remaining `if !sha3_detected() { return; }` test passes vacuously.
   - If the cache is written after the start-up self-test, the SHA-3 kernels (`k2`, `q2..q9`, pair kernels) are never self-tested.

   Check `platform.rs` and `self_test.rs` for ordering and for a lazy fallback.

2. **`blake3_servil_sme2_packed64` ABI change** (`src/ffi_sme2.rs` ≈280–294). The caller now packs `tail_rem << 12` and claims `full_groups*16 + tail_rem` digests are written.
   - Confirm that the generator, the assembly and the `prove_packed_aarch64.py` theorem cover bits 12..16.
   - Confirm that the theorem states the read window `[(total−16)·64, total·64)` and the write bound.
   - Confirm that no other caller (for example `ffi_packed::call_sme2_packed`) can set those bits.

   If the kernel ignores the bits, the last 5–15 digests are left as whatever the caller's buffer held.

3. **`crate::self_test::Failed`** (≈778). The "crash-only guard" works only if this type's `Drop` aborts. If it is a plain marker or error type, the guard and the `mem::forget` do nothing.

4. **`pack_flags(…, last_len as u8)`** in `hash_many_in_raw` (`src/ffi_neon_hybrid.rs` ≈1256). This was `(last_len as u64) << 24` and now truncates silently. It is safe only if `last_len ≤ 64` at every call site; `u8::try_from(..).expect(..)` would be safer.

5. **Callers of the new `ffi_output_aarch64` helpers.**
   - `finalize_each_window` no longer windows or zips. It panics if `h_chunk.len() > FINALIZE_BATCH` or `o_chunk.len() < h_chunk.len()`.
   - `hash_padded_group` panics on `count == 0`; the removed helpers returned 0.

   Check the callers in `each.rs` and `output_common.rs`.

**Hygiene note:** the static workspace keeps intermediate chaining values from the last walk for the life of the process and across threads. The old per-thread scratch was unmapped at thread exit. No stale bytes reach any output; padded lanes are computed and discarded.