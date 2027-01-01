### Confirmed Defects

#### 1. Parallel test race and missing RAII guard on global `WORKSPACE_BUSY`
- **Location:** `src/ffi_sme2.rs:932-945`, `src/ffi_sme2.rs:973-1034`
- **Primary-source quotes:**
  ```rust
  // src/ffi_sme2.rs:936
  assert!(!WORKSPACE_BUSY.load(core::sync::atomic::Ordering::Acquire));
  ...
  // src/ffi_sme2.rs:943
  assert!(!WORKSPACE_BUSY.load(core::sync::atomic::Ordering::Acquire), "flat_walk must release WORKSPACE_BUSY");
  ```
  ```rust
  // src/ffi_sme2.rs:980
  assert!(!WORKSPACE_BUSY.swap(true, core::sync::atomic::Ordering::Acquire));
  ...
  // src/ffi_sme2.rs:1033
  WORKSPACE_BUSY.store(false, core::sync::atomic::Ordering::Release);
  ```
- **Concrete trigger / interleaving:**
  1. Under standard parallel `cargo test`, Thread 1 runs `test_contended_workspace_uses_bounded_stack_neon_fallback`, executes `WORKSPACE_BUSY.swap(true, Ordering::Acquire)` at line 980, and holds the process-global `WORKSPACE_BUSY` flag across multiple 1 MiB hashes and a thread spawn/join until line 1033.
  2. Concurrently, Thread 2 runs `static_workspace_is_page_aligned_and_releases_lease` and hits line 936 or line 943 (`assert!(!WORKSPACE_BUSY.load(Ordering::Acquire))`), causing a spurious panic (reproducible on any AArch64 host, even without SME2).
  3. On SME2 hosts, the reverse interleaving also fails: if any other unit test is inside `flat_walk` when `test_contended_workspace_uses_bounded_stack_neon_fallback` runs line 980, `assert!(!WORKSPACE_BUSY.swap(true, ...))` panics; conversely, while line 980–1033 holds `WORKSPACE_BUSY == true`, concurrent tests asserting SME2 flat-walk dispatch via `RAN_ENTRIES` are diverted into `walk_neon_contended` and fail.
  4. Because lines 980–1033 have no RAII `Drop` guard, any assertion failure inside `test_contended_workspace_uses_bounded_stack_neon_fallback` unwinds without executing line 1033, leaving `WORKSPACE_BUSY == true` for all remaining tests in the process.
- **Severity:** `Low` (test-only concurrency bug; does not affect production soundness).
- **Recommended minimal fix:**
  Inject contention in `flat_walk` via a `#[cfg(test)]` `thread_local!` flag (e.g., `FORCE_WORKSPACE_CONTENDED`) rather than mutating the process-global `WORKSPACE_BUSY` atomic during tests, and wrap any forced state in a small `Drop` guard so panics always restore it. In `static_workspace_is_page_aligned_and_releases_lease`, avoid asserting global idleness of `WORKSPACE_BUSY` across unsynchronized concurrent test threads (or verify via a non-contended `compare_exchange` only when serialized).

---

#### 2. Multithreaded `fork()` during `flat_walk` permanently wedges `WORKSPACE_BUSY` in the child process
- **Location:** `src/ffi_sme2.rs:772-774`, `src/ffi_sme2.rs:808-810`
- **Primary-source quotes:**
  ```rust
  // src/ffi_sme2.rs:772-774
  if WORKSPACE_BUSY.compare_exchange(false, true, core::sync::atomic::Ordering::Acquire, core::sync::atomic::Ordering::Relaxed).is_err() {
      return walk_neon_contended(first, input, key, chunk_counter, flags, keep, out, n);
  }
  ```
  ```rust
  // src/ffi_sme2.rs:809-810
  static SME2_WORKSPACE: StaticWorkspace = StaticWorkspace(core::cell::UnsafeCell::new([0u8; SCRATCH]));
  static WORKSPACE_BUSY: core::sync::atomic::AtomicBool = core::sync::atomic::AtomicBool::new(false);
  ```
- **Concrete trigger / interleaving:**
  1. In a multithreaded macOS or Linux process on SME2 hardware, Thread 1 enters `flat_walk` and transitions `WORKSPACE_BUSY` from `false` to `true` (line 772).
  2. While Thread 1 is inside `walk_in`, Thread 2 calls `fork()`.
  3. In the child process, Thread 1 no longer exists and will never execute `WORKSPACE_BUSY.store(false, Ordering::Release)` (line 796). Because `WORKSPACE_BUSY` is a private `static` with no `pthread_atfork` child reset hook, it remains `true` for the entire lifetime of the child process.
  4. Correctness and memory safety are preserved (no deadlock or UB), but every subsequent `flat_walk` in the child permanently falls back to `walk_neon_contended`, permanently losing SME2 flat-walk acceleration (a fork-safety regression compared to the prior per-thread `mmap` scratch).
- **Severity:** `Low` (fail-safe performance regression in forked children; no memory-safety or correctness impact).
- **Recommended minimal fix:**
  Add a `pub(crate) fn reset_workspace_after_fork()` helper performing a lock-free, async-signal-safe `WORKSPACE_BUSY.store(false, core::sync::atomic::Ordering::Relaxed)` (sound in the forked child because only the `fork()`-calling thread exists and it cannot be inside `flat_walk`) and invoke it from the crate's `pthread_atfork` child handler on POSIX targets.

---

### Summary of Other Audited Surfaces in This Partition
- `src/ffi_neon_hybrid.rs`: `CodeEntry<F>` `Sync` bound, `pack_flags`, `Prefetch` deduplication and clamping, `hash_whole_and_partial_k2` buffer/block-count bounds, and `hash_chunks_with_partial` family-plan alignment with `Prefetch::chunks` checked out with no confirmed defects.
- `src/ffi_output_aarch64.rs`: `hash_padded_group` / `hash_padded_group_into` bounds, `finalize_each_window` per-hasher platform gating, 32-lane NEON chunking loop termination/fallback, and disjoint `&mut [&mut Hasher]` reset handling checked out with no confirmed defects.
- `src/ffi_sme2.rs`: `hash_many` 1 KiB direct-gather overlapping tail, `hash_block_run` single-session `tail_rem` flag packing and bounds, `walk_neon_contended` power-of-two stack depth (max index 10 for `FLAT_MAX_CHUNKS == 1024`) and chunk-counter/parent-merge ordering, `SME2_WORKSPACE` acquire/release synchronization, and `self_test::Failed` crash-only guard placement after precondition checks all checked out with no additional defects beyond items 1 and 2 above.