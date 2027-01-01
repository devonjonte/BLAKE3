# Delta audit: `delta-05a-threads-lanes` (`threads/src/lanes.rs`), v0.21.0 → `72a0250`

**Verdict:** no Critical or High defects confirmed in this partition. I confirmed 2 Medium and 5 Low defects, all on the unverified threading surface. None affects digest correctness on what is visible here.

This is a read-only review of the diff; nothing was compiled or run. Line numbers are post-image and approximate (≈), derived from the hunk headers. `park.rs`, the pipeline code and the core `__private` functions are outside this partition; where a finding depends on them I say so.

## Confirmed defects

### F1 — Medium — `worker_cores` is written only on the deferral path and never cleared, so wake filters use stale or unset data

**Where:** `lanes.rs` ≈3501–3503 (the only store), field at ≈989–992.

```rust
/// Last physical core observed for each worker before parking on Linux SMT hosts
...
if self.worker_cores[me].load(Ordering::Relaxed) != core {
    self.worker_cores[me].store(core, Ordering::Relaxed);
}
```

`Pool` is private to `lanes.rs` and this is the file's full diff, so this store in the `SkippedSibling` arm is the only write. The normal park path never records a core, and nothing resets the entry on wake. Every filter of the form `|w| cores[w].load(Relaxed) != pc` (≈3873, ≈4173, ≈4203, ≈4089) therefore has two faults:

- **Never-deferred workers always pass.** Their entry is `NO_CORE`, so a worker parked on the producer's sibling CPU is still woken, which is the case #237 set out to avoid.
- **Once-deferred workers are excluded indefinitely.** A worker that deferred once on core X keeps the tag X until it defers on a different core, wherever it runs now.

**Trigger (Linux SMT host, long-lived `Pipeline` whose producer stays on core X):**
1. Worker W0 lands on X's sibling, defers, and is tagged X.
2. An unfiltered wake (for example a tree job) wakes W0, and the scheduler moves it to another core. The tag stays X.
3. The same happens to other workers over time, since the idle sibling is an attractive wake target.
4. Once the parked workers are all tagged X, `wake_on_publish` at `waiting == 1` and at 2..11 rejects every candidate.
5. `wake_for_waiting` then wakes only when every worker is asleep (see F2).

The pipeline progressively loses its speculative wakes. This reading assumes `wake_*_filtered` wakes only workers passing the predicate, which the `!wake_one_filtered(..) && all_asleep` fallback implies.

**Fix:** store `places::current_smt_core()` before every park (both arms) and reset to `NO_CORE` after `park_unless` returns. At minimum, reset in the `SkippedSibling` arm after wake.

### F2 — Medium — `wake_for_waiting` no longer guarantees a wake, and the documented invariant is now false

**Where:** ≈3869–3877.

```rust
if !pool.park.wake_one_filtered(false, all_asleep, |w| cores[w].load(Ordering::Relaxed) != pc) && all_asleep {
    pool.park.wake_one();
}
return;
```

The comment retained at ≈4188–4189 still says: "Progress waits (`wake_for_waiting`) never call this and always call `Park::wake_one()`."

**Trigger:** `producer_core != NO_CORE`, at least one worker is awake but busy on another source's job, and every parked worker is filtered out (legitimately, or stale per F1). The progress wait wakes nobody, and the item waits until a busy worker finishes and rescans. Before this change an idle parked worker was woken immediately.

I found no permanent lost wakeup: the unfiltered fallback in `try_skip_sibling` and the wake in `visible_except` rescue the interleavings I traced. But the backstop is now conditional.

The scorecard says `crate::park` is Shuttle-checked. The deferral slot, `has_other_awake`, the wake issued from inside the park predicate, and this conditional backstop all live in `lanes.rs`, outside that model.

**Fix:** always fall back: `if !wake_one_filtered(false, true, f) { pool.park.wake_one(); }`. Extend the Shuttle model to cover `stays_avoiding` and `try_skip_sibling`.

### F3 — Low — `Plan::new` Messages branch: sticky hysteresis and bypass of the `FAR_LEN` rule

**Where:** ≈1360–1365, thread-local at ≈1301–1303.

```rust
if near_tree_cap != 0 && kind == Kind::Messages {
    let stay = stays_near(kind, len, near_tree_cap, LAST_MESSAGES_ALL.get());
    LAST_MESSAGES_ALL.set(!stay);
```

- **Sticky state.** `LAST_MESSAGES_ALL` has no time bound, unlike `LAST`, which carries an `Instant`. One batch above `3·L3/4` on a thread sends every later batch in `(L3/4, 3·L3/4]` across all cache domains until a batch at or below `L3/4` happens to run. Example on a 32 MiB L3: one 100 MiB batch at startup, then steady 16 MiB batches, all go all-CCX.
- **`FAR_LEN` bypass.** The branch returns before `if len >= FAR_LEN`, while the doc still says all threads are used "from FAR_LEN up". On parts with large L3 per domain (96 MiB gives a 72 MiB near limit) a batch at or above `FAR_LEN` may stay near. `FAR_LEN` is not visible in this diff, so that half is conditional.
- **Changed meaning of `len`.** `run_ranges` now receives `footprint` (input plus `32·count`) for `Kind::Messages` on every machine. On machines without a known L3 this shifts the `class(len)` learning buckets and the `FAR_LEN` comparison. Confirm `run_ranges` uses `len` only for planning.

**Fix:** keep the `FAR_LEN` check first, and expire the hysteresis using the existing `LAST` timestamp.

### F4 — Low — `narrow` is not gated on what its rationale requires, and has no test

**Where:** ≈409, constant at ≈376–380.

```rust
narrow: !plan.near() && input.len() >= NARROW_AVX512_MIN_LEN,
```

The rationale is two SMT siblings of a Zen 5 core both running 32-way. `!plan.near()` is also true when `near_info()` is `None`, when SMT is off, and when `initialize_multithreaded(Some(n))` with n at or below the physical core count leaves no sibling contention. In those cases inputs of 32 MiB or more lose the 32-way kernel for no benefit, unless `tree_subtree_cv_narrow` re-checks internally (not visible here).

No test in this file hashes 32 MiB or more through the pool, and the one hand-built `Work::Tree` sets `narrow: false`. The new dispatch `__private::tree_subtree_cv_narrow(&tree, level, place, bytes)` is therefore unexercised here.

**Fix:** gate on the new `places::SMT` map and on the job using all threads. Add a 32 MiB-plus test compared against `convenience::hash`.

### F5 — Low — Test oracles weakened; Linux tests cover a dead copy of the scheduler walk

- **`test_simd_merge` (≈4956–4975).** The independent reference (`subtree_cv` plus `crate::test::official::parent`) is deleted and replaced by `golden.check(0xe8d7c722c6049d7b)`. That is a fingerprint of the implementation's own output on painted CVs, so it detects regressions but not initial error.
- **`test_hash_mt` (≈6013–6022).** `blake3::hash(bytes)` is replaced by `golden.check(0x9b037553fb4ee48f)`.
- **`golden.add` (≈5054).** The `official::hash` cross-check closure is dropped.
- **`run_one_from` (≈4139).** It is now `#[cfg_attr(all(target_os = "linux", not(test)), allow(dead_code))]`. Linux production runs the new `run_one_for`, a hand-copied variant of the turn logic with deferral added, while the fairness tests still drive `run_one_from`.

**Fix:** compare against `crate::convenience::hash_with` (the verified serial API) instead of opaque constants. Make `run_one_for` a thin wrapper over one shared walk, or point the tests at it.

### F6 — Low — Doc comments re-attached to the wrong items

- **≈1869–1873:** the tail of `settle`'s doc ("...until the places are set, wakes and jobs are as on a machine without them.") now documents `read_smt`. `settle` (≈1918) has none.
- **≈4040–4044:** `run_one`'s doc ("...the same message then took about 1 ms") now documents `enum Step`.
- **≈973–976:** the doc of the deleted `subtree_cv` ("The chaining value of the subtree covering `pieces`...") is now prepended to `struct Pool`'s doc.

**Fix:** move or delete the orphaned blocks.

### F7 — Low — Worker-spawn failure now aborts with no diagnostic

**Where:** ≈556.

```rust
spawned.unwrap_or_else(|_| stop())
```

**Trigger:** `initialize_multithreaded` under `RLIMIT_NPROC`, cgroup `pids.max`, or any `EAGAIN` from thread creation. The process dies with SIGABRT and the `io::Error` is discarded. Removing the old `alarm`/`poll`/`write` sequence is a safety improvement, but the public contract should state the silent abort.

**Fix:** document it, or return the error from `initialize` before any job can be published.

## Reviewed, no defect found

- **`MaybeUninit` scratch (≈397, ≈416).** Sound provided `run_job` writes every `cvs[0..whole]`, as the safety comment states. A missed piece would now read uninitialised memory instead of the old `unset()` sentinel, so that invariant now carries the soundness of the read.
- **`AbortOnUnwind` in `worker_main` / `sme2_main`.** Equivalent to the old `catch_unwind` plus `abort` under both panic strategies; the hook still runs first.
- **`sme2_prefix_for_levels`.** No underflow or overflow, since `p0*2 < threads` implies `threads ≥ 3`. The test arithmetic checks out (M6 187‰, base M4 218‰). The 3-tier "M6" weights 185/85/60 carry no measurement, unlike the 1.65 constant.
- **`read_smt`.** `NO_CORE` cannot be allocated as a core id, and CPUs outside the settle-time mask map to `NO_CORE`, which disables avoidance.
- **`sibling_parked` CAS protocol.** Single holder; the slot is released on every exit path I traced.

## Needs confirmation outside this partition

1. **Source lifetime.** `Step::SkippedSibling` holds `&'static Source` across an unbounded park and dereferences it on wake (`release_sibling_slot`). If a source can be freed or recycled after `unregister` (the teardown test mentions `MINE` TLS destruction), this is a use-after-free or stale slot.
2. **Re-entrancy.** `visible_except` calls `park.wake_one_filtered` from inside the `park_unless` predicate. `Park` must tolerate that.
3. **Proof boundary.** `tree_subtree_cv_narrow`, `tree_try_hash_group_each`, the zero-argument `fail_stop()` and the slice-returning `parent_cvs` are new `__private` entry points. Confirm each is either under a theorem in `Guarantee.lean` or listed as an open boundary in `docs/verification-scorecard.md`.
4. **`producer_core` reset.** Confirm the pipeline calls `set_producer_copying(false)` on every exit path, including drop.