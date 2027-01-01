**No confirmed defects in this delta partition.**

### Summary of Reviewed Delta (`threads/src/lanes.rs`)

- **Win64 FFI & binary topology parsing (`places::windows`, `places::windows_topology`):**
  - Verified all 10 `kernel32` `extern "system"` prototypes and `#[repr(C)] ProcessorNumber` layout against the Win64 ABI.
  - Verified byte offsets and minimum record sizes for `SYSTEM_LOGICAL_PROCESSOR_INFORMATION_EX` (`PROCESSOR_RELATIONSHIP` / `CACHE_RELATIONSHIP`, including `GroupCount == 0` legacy encoding) and `SYSTEM_CPU_SET_INFORMATION`.
  - Verified fail-closed bounds checks, overflow checks (`checked_add` / `checked_mul`), overlap detection, 8-byte aligned zero-initialized query buffers (`Vec<u64>`), and bounded retry loops.
- **Win64 worker placement & CCX confinement (`places::set`, `places::take`, `places::set_ccx_confined`, `Pool::serve`, `sources::run_one_win`):**
  - Verified `worker_cpu` / `of_worker` / `place_cpu_sets` indexing bounds, empty CPU-set fallback (`select_cpu_set_ids` rejects `count == 0`), and `ccx_confined` state transitions (confined only on worker threads for `confine_ccx: true` items whose room pool fits in L3, released on non-confining work and before parking once `!sources::open()`, never applied to calling threads in `run_waiting_action`).
  - Verified `rooms_exceed_l3()` wake paths (`wake_one_any()`) preserve Dekker progress guarantees across `Source::wake_for_waiting`, speculative publish wakes, and `serve` chaining.
- **Linux SMT-avoidance wakeups (`Pool::serve`, `Source::wake_for_waiting`):**
  - Clearing `worker_cores[me]` to `NO_CORE` on wake prevents stale core blacklisting after OS migration, and unconditional fallback to `wake_one()` in `wake_for_waiting` preserves progress.
- **Deterministic L3 placement & API cleanup (`places::Plan`, `places::stays_near`, `Kind`/`parts`/`whole`, `Batch`):**
  - Removal of online `Learned` bandit state in favor of deterministic `stays_near` thresholds (with saturating arithmetic and isolated `LAST_MESSAGES_ALL` hysteresis) and consolidation of `Mode::DeriveKey(&ContextKey)` / `Batch` are sound and consistent.