# Audit: `add-03-threads-lanes-win64-no-learned` (`72a0250..ab30e08`)

**Result: three confirmed defects, all Low severity, all in the new 64-bit Windows placement code.** Nothing in this partition touches the verification TCB, and I found no memory-safety, UB or lost-wake defect in the code visible here.

Line numbers are post-image approximations derived from the hunk headers (marked ≈); the quotes are exact. Nothing was compiled or run; this is a read of the diff, with Win32 behaviour taken from the API documentation.

## Confirmed defects

### D1 — Physical-cores-first assignment assumes the starter is in place 0 (Low, placement)

**Where:** `threads/src/lanes.rs` ≈1933–1937, `places::windows::assign_physical_first_worker_cpus`.

```rust
// Place 0 skips index 0 (left for the starter thread); other places start at index 0.
let mut cursor = std::vec![0usize; places.cpus.len()];
if !per_place.is_empty() && per_place[0].len() > 1 {
    cursor[0] = 1;
}
```

**Why it is wrong:** `order_place_cpus_physical_first` puts `starter` at index 0 of whichever place contains it. The skip, however, is hard-wired to place index 0. The visible parts of `assign` (`caches.sort_unstable()`, `cpus: vec![..; caches.len()]`) number places by sorted cache id, not starter-first. The only test uses `starter = 0`, which is in place 0, so it cannot catch this.

**Caveat:** the body of `assign` is not in this delta. If it does guarantee the starter's place is index 0, this finding does not apply.

**Trigger:** a Ryzen 9 3900X (4 L3s) where the set-up thread is on CPU 13, i.e. place 2, when `windows::current_cpu()` is sampled.
- In place 2 the list is `[13, …]` and the cursor starts at 0, so the lowest-indexed worker of the starter's own place gets ideal CPU 13, the starter's own logical CPU.
- The starter's SMT sibling, meant to be used last, is never assigned.
- Place 0 has its assignment rotated by one for no reason.

This is the stacking the function's doc says it avoids. It affects only scheduler hints, so the cost is performance, not correctness.

**Fix:** skip in the starter's place, not place 0:

```rust
if let Some(&p) = places.of_cpu.get(starter)
    && let Some(list) = per_place.get(p as usize)
    && list.len() > 1 && list[0] == starter
{
    cursor[p as usize] = 1;
}
```

Add a test with the starter in a non-zero place.

### D2 — Process affinity mask is ignored on multi-group hosts (Low, contract)

**Where:** `threads/src/lanes.rs` ≈1993–2012 (`windows::read_with_l3`) and ≈1814–1818 (`parse_topology`).

```rust
if active_groups <= 1 { … allowed_group0 = Some(proc_mask as u64); } else { … GetProcessGroupAffinity … }
…
if group == 0 && let Some(amask) = allowed_group0 { mask &= amask; }
```

**Why it is wrong:** with more than one active processor group, only group membership is filtered. Every CPU of an allowed group is treated as usable, whatever the process's affinity mask within that group.

**Trigger:** a host with more than 64 logical CPUs, and a process restricted inside its group (for example `start /affinity 0xFF`, or a job-object affinity).
- `Places` then contains CPUs the process cannot run on.
- `count[place]`, `near_tree_cap`, `worker_cpu` and `place_cpu_sets` are all computed from those phantom CPUs.
- Workers get ideal CPUs and CPU sets outside the affinity, and near-plans are sized for L3 places the process cannot occupy.

This breaks the module's own doc: "The workers' CPUs are among those the process may run on." The effect is performance and contract, not safety.

**Fix:** pass a per-group mask into `parse_topology`. When `GetProcessGroupAffinity` returns exactly one group, apply the `GetProcessAffinityMask` result to that group (not only to group 0). When the process spans several groups and the mask is unavailable, return `None` (fail closed, as the parser does elsewhere).

### D3 — CCX confinement overrides process-default CPU sets, and retries a failing syscall per item (Low)

**Where:** `threads/src/lanes.rs` ≈2218–2223 (`set_ccx_confined`), ≈1953–1961 (`select_cpu_set_ids`), ≈2131–2137 (`place_cpu_sets` construction), ≈4339–4347 (`run_one_win`).

```rust
unsafe { SetThreadSelectedCpuSets(GetCurrentThread(), ids.as_ptr(), count) != 0 }
…
if want != *ccx_confined && places::set_ccx_confined(me, want) { *ccx_confined = want; }
```

**Why it is wrong:**
- **Policy override.** `place_cpu_sets` is built from every system CPU-set id whose CPU bit is in the place. Nothing consults `GetProcessDefaultCpuSets` or the `Allocated` / `AllocatedToTargetProcess` flags at byte 19 of each record. Per the Win32 documentation, a thread's selected CPU sets override the process default assignment.
- **Retry on failure.** If the call fails persistently, `ccx_confined` stays `false`, so every subsequent confining action repeats the failing syscall.

**Trigger:** the host application or an administrator has called `SetProcessDefaultCpuSets` to keep the process off certain cores. A `Pipeline` then publishes tickets with `confine_ccx = true` and a room pool that fits one L3. Each worker selects its whole CCX, which can lie entirely outside the process default, and runs there until the stream closes.

**Fix:**
- In `query_cpu_sets`, drop sets that are allocated to another process.
- Intersect `place_cpu_sets` with `GetProcessDefaultCpuSets` when that is non-empty, and skip confinement if the intersection is empty.
- On failure, latch a per-worker "confinement unavailable" flag instead of retrying per item.

## Not confirmable from this partition

These depend on code outside the diff and are flagged for the owners of those partitions, not counted as defects.

- **Linux `wake_for_waiting` (≈4089–4094).** `wake_one_filtered(false, all_asleep, …) … && all_asleep` became `wake_one_filtered(false, true, …)` with an unconditional `wake_one()` fallback. If the only parked worker is the producer's SMT sibling while others are merely busy, every publish now wakes that sibling; if it then skips, tags itself and re-parks, that is a wake/park ping-pong on the producer's physical core, which would be a regression of the #237 avoidance. Confirming this needs the semantics of the second argument in `park.rs` and the `Step::Skipped` path.
- **`worker_cores[me].store(NO_CORE)` after `park_unless` (≈3658–3661).** Correct only if the tag is written solely on the deferral path. If it is also the worker's steady-state core id, it is erased after the first park.
- **`run_one_win` closure.** It mutates `*ccx_confined`, so it needs `run_one_from` to accept `FnMut`. Confirm the Win64 target is built in CI with `-D warnings`. That build would also catch a now-unused `now()` / `TEST_CLOCK` and any other `Places { .. }` literal missing the three new Windows-only fields.
- **`Source::room_bytes`.** It is described as "set once at registration" and never reset here. If source slots are reused, a stale oversized value misroutes later wakes through `rooms_exceed_l3()`.
- **Static `kernel32` imports.** `GetSystemCpuSetInformation` and `SetThreadSelectedCpuSets` exist only on Windows 10 and later. Any `*-win7-*` or UWP build would fail at load or link; either gate them or state the platform floor.

## Observations (not defects)

- **Deterministic policy versus the removed measurements.** With `Learned` gone, any place with fewer than 7 workers gets `near_tree_cap == 0` and always runs across all places. That includes the Ryzen 9 3900X cited in the new rationale (its places have 5–6 workers). A freshly written 16 MiB `Kind::Each` job on 2× EPYC 7443 also now always goes all-places, which is the case the removed doc measured at 5.5 ms against 1.5 ms. Re-bench #389 before release.
- **Stale doc.** `Source.near` still says "a job under FAR_LEN", which no longer exists.

## Checked and found clean

- **Verification TCB.** No change to `docs/verification-scorecard.md`, `tools/verify/**`, `spec/lean/**` or `tools/gen_*.py`. The `Kind`/`parts`/`whole` refactor (dropping `DeriveKeyWith` and the context string) changes no hashing semantics in this file.
- **Win32 struct layouts.** The hard-coded offsets match the SDK layouts: `PROCESSOR_RELATIONSHIP` (GroupCount at 30, masks at 32), `CACHE_RELATIONSHIP` (Level 8, CacheSize 12, Type 16, GroupCount 38, mask 40, minimum size 56, and the legacy GroupCount of 0), `SYSTEM_CPU_SET_INFORMATION` (Id 8, Group 12, LP 14, Core 15, size 32) and `PROCESSOR_NUMBER`.
- **Parser bounds.** All reads are bounds-checked with `get` and `checked_add`. Group index is limited to below 16 before indexing `seen` and `socket_of_cpu`. Overlapping and truncated records fail closed.
- **FFI buffers.** `query_ex` and `query_cpu_sets` use 8-byte-aligned buffers, check the returned length against capacity before `from_raw_parts` / `copy_nonoverlapping`, and bound the retry loop.
- **Plan logic.** `stays_near` saturating arithmetic and the `Plan::new` hysteresis match the new tests when traced by hand.
- **Publish ordering.** The publish, `fence(SeqCst)`, wake sequence in `publish_actions_with_confine` is unchanged.