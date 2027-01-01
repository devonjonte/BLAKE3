### Confirmed Defect

#### 1. Stale `Pool::worker_cores` entries are never cleared or refreshed on normal parking, permanently blacklisting workers from Linux SMT-avoidance wakeups

- **Location:**
  - `threads/src/lanes.rs:989-992`
    ```rust
    /// Last physical core observed for each worker before parking on Linux SMT
    /// hosts (`places::NO_CORE` when unset; BLAKE3 #237).
    #[cfg(target_os = "linux")]
    worker_cores: Box<[Aligned128<core::sync::atomic::AtomicU16>]>,
    ```
  - `threads/src/lanes.rs:3496-3514`
    ```rust
    sources::Step::SkippedSibling(skipped_src, core) => {
        if self.worker_cores[me].load(Ordering::Relaxed) != core {
            self.worker_cores[me].store(core, Ordering::Relaxed);
        }
        if !placed {
            placed = places::take(me);
        }
        let woke = self.park.park_unless(me, || stays_avoiding(placed, me, skipped_src));
        skipped_src.release_sibling_slot(me);
        if woke {
            self.park.pay_owed();
        }
        continue;
    }
    sources::Step::Empty => {}
    ```
  - `threads/src/lanes.rs:3869-3877` (`wake_for_waiting`), `threads/src/lanes.rs:4166-4176` (`wake_on_publish`), and `threads/src/lanes.rs:4201-4207` (`wake_speculative_avoiding`):
    ```rust
    let pc = self.producer_core.load(Ordering::Relaxed);
    if pc != places::NO_CORE {
        let cores = &pool.worker_cores;
        let all_asleep = pool.park.parked_count() == pool.workers();
        if !pool.park.wake_one_filtered(false, all_asleep, |w| cores[w].load(Ordering::Relaxed) != pc) && all_asleep {
            pool.park.wake_one();
        }
        return;
    }
    ```
    ```rust
    park.wake_one_filtered(near, spill_past_skipped, |w| cores[w].load(Ordering::Relaxed) != avoid_core);
    ```

- **Concrete trigger / interleaving:**
  `Pool::worker_cores[me]` is only ever written inside the `Step::SkippedSibling` arm of `Pool::serve` (`threads/src/lanes.rs:3501-3503`). It is **never** cleared after waking from `Step::SkippedSibling`, nor updated on `Step::Ran` or normal parking (`Step::Empty`).

  On any Linux SMT host with `>= 2` physical cores (where `places::read_smt()` populates `SMT`):
  1. Initialize the pool with `>= 3` threads (e.g., `initialize_multithreaded(NonZeroUsize::new(3))`, giving 2 workers `W0`, `W1`, or any pool size where a `Pipeline` producer thread runs on physical core `C`).
  2. `W0` is scheduled once on core `C`'s SMT sibling during a copying `Pipeline`, enters `Step::SkippedSibling`, records `worker_cores[0] = C`, and parks.
  3. Later, `W0` wakes up (e.g., for another job or fallback wake), runs on a *different* physical core `D != C`, finishes, and parks normally via `Step::Empty`. Because `worker_cores[0]` is never cleared or refreshed, `worker_cores[0]` stays `C` indefinitely.
  4. `W1` subsequently lands on core `C` once, records `worker_cores[1] = C`, later migrates to core `E != C`, and parks normally. Now all workers in the pool (or, on a multi-CCX host, all workers in the producer's CCX/place for `near` jobs) permanently carry `worker_cores[w] == C` even though none of them are actually on core `C`.
  5. On every subsequent copying `Pipeline` running on core `C`:
     - `wake_on_publish` (`waiting == 1` and `waiting >= 2`) filters on `cores[w] != C` and wakes **0 workers**.
     - `serve()` (`waiting >= 2`) calls `wake_speculative_avoiding`, which filters on `cores[w] != C` and wakes **0 workers**.
     - Only when the producer stalls (all rooms full or draining) and all workers are asleep (`all_asleep == true`) does `wake_for_waiting` fall back to `pool.park.wake_one()`, waking a **single** worker. While that worker runs, `all_asleep` is `false`, so neither `serve()` nor `wake_for_waiting()` wakes any additional worker. Parallelism for `Pipeline`s on core `C` permanently collapses to 1 worker (with stall-induced wake latency) until some other producer on a different core happens to trigger `SkippedSibling` on those workers.

- **Severity:** `Medium` (no memory safety violation, data corruption, or deadlock, but permanent multi-worker throughput/parallelism collapse on Linux SMT hosts once workers have transiently touched the producer's core).

- **Recommended minimal fix:**
  Clear `self.worker_cores[me]` back to `places::NO_CORE` immediately after `park_unless` returns in `Step::SkippedSibling` (since `worker_cores` is only ever consulted for parked workers, keeping it set only while a worker is actually parked for SMT deferral prevents stale permanent blacklisting with zero `sched_getcpu()` overhead):
  ```rust
  let woke = self.park.park_unless(me, || stays_avoiding(placed, me, skipped_src));
  self.worker_cores[me].store(places::NO_CORE, Ordering::Relaxed);
  skipped_src.release_sibling_slot(me);
  ```
  (Alternatively, if tracking physical cores across normal parks is intended as the doc comment suggests, refresh `worker_cores[me]` via `places::current_smt_core()`—or reset it to `places::NO_CORE` when non-`NO_CORE`—before parking in the `Step::Empty` path.)

---

### Other Audited Surfaces (No Defects Found)

- **`MaybeUninit<ChainingValue>` in `Scratch` / `tree_cvs` / `merge_to_children`:** `cvs` is resized to `pieces.len()` before `pool.run_job`, every `0..whole` element is initialized before `run_job` synchronizes-before return, `ChainingValue` is `Copy` (no drop glue on write), and `slice::from_raw_parts_mut` creates a valid non-aliasing slice over `0..whole`.
- **Dekker / liveness handshakes in `try_skip_sibling`, `stays_avoiding`, and `visible_except`:** Bounding deferrals to one worker per `Source` (`sibling_parked`) and checking `!has_other_awake(me)` with an unfiltered fallback `wake_one_filtered(false, true, |w| w != me)` inside `visible_except` prevents deadlocks when all other workers race to park.
- **`AbortOnUnwind` / `stop()` in `worker_main` and `sme2_main`:** Unwinding on a worker or the SME2 thread runs the panic hook, drops `_abort`, and terminates via `fail_stop()` without stderr I/O.
- **`classify_macos_perflevels`, `macos_perflevels`, `sme2_prefix_for_levels`, `places::stays_near`, and `places::read_smt`:** Bounds, overflow checks, `sysctlbyname` FFI arguments, `const` thread-local teardown safety (`LAST_MESSAGES_ALL`), and `cfg` gating are sound.