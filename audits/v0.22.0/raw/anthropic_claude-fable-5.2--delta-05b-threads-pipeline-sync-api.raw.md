# Delta audit: `delta-05b-threads-pipeline-sync-api` (v0.21.0 → `72a02504`)

**Verdict: no Critical or High defects are confirmed in this partition.** I found one Medium contract hazard, three Low defects and two informational gaps. Two of them (F1, F2) can only be fully graded with files outside this partition (`core` `initialize`, `threads/src/action_ring.rs`). Nothing was executed; this is a read of the diff only. Line numbers are new-file lines derived from the hunk headers (±2).

## Findings

### F1 — Medium — Concurrent first `initialize()` now aborts the process, and the std crate re-exports it unguarded

- **Where:** `threads/src/lib.rs:240-244` and the re-export at `:284`.
- **Quote:** "concurrent uninitialized calls to `initialize` fail-stop immediately. [`initialize_multithreaded`] coordinates concurrent startup via `std::sync::OnceLock`." The v0.21.0 text was "Other threads that call `initialize` meanwhile wait for it (parked via `std::sync::Once`)."
- **Trigger:** thread A calls `initialize()` while thread B calls `initialize()` or `initialize_multithreaded()` before A finishes. The `OnceLock` only serialises `initialize_multithreaded` callers against each other, so the process aborts silently.
- **Concrete instance in this delta:** the unit tests in `block.rs`, `io.rs` and the new `wrappers.rs` test each open with `crate::initialize()`. Under default parallel `cargo test` they race. Either the suite can abort intermittently or the documented behaviour is not what core does; core's `initialize` and the CI runner settings decide which.
- **Impact:** a benign startup race (two libraries initialising lazily) becomes an uncatchable, message-less process kill.
- **Fix:** stop re-exporting the raw core symbol here. Define `pub fn initialize()` in this crate that runs core's `initialize` under a `std::sync::Once`, and have `initialize_multithreaded` go through the same `Once`. Alternatively, make core spin until the state is done instead of fail-stopping.

### F2 — Low (Medium if the caller trusts `false`) — `wake_one_filtered` suppresses the wake without checking that any local worker is awake

- **Where:** `threads/src/park.rs:167-170` (doc) versus `:182-184` (code).
- **Quote (doc):** "has a parked worker rejected by `accept` … while other local workers are awake, returns false".
- **Quote (code):** `if !spill_past_skipped && self.parked.iter().zip(mine.iter()).any(|(w, &m)| (w.load() & m) != 0) { return false; }`
- **Trigger:** the caller's place contains only the rejected worker (for example mask `0b0001`), and it is parked. `wake_one_filtered(false, false, |w| w != 0)` returns `false` and wakes nobody, even when every worker in the pool is asleep.
- **Impact:** depends on the caller in `action_ring.rs`. If it only guards with the pool-global `has_other_awake`, the action waits for a remote busy worker (unbounded latency, and it spills off-CCX anyway). If it has no fallback, this is a lost wake.
- **Coverage:** the only test (`:548`) is sequential and `#[cfg(not(shuttle))]`, and it never exercises this shape. The new wake-suppression path is therefore not model-checked.
- **Fix:** return `false` only when the place has both a parked worker and an awake one; otherwise fall through, or wake the rejected worker as `wake_if_place_asleep_filtered` does. Add a Shuttle scenario covering publish plus filtered wake against a parking worker.

### F3 — Low — Independent test oracle replaced by a self-pinned 64-bit fold

- **Where:** `threads/src/block.rs:367-371`.
- **Quote:** the assertion `assert_eq!(*d, *blake3::hash(&vec![0x30 + i as u8; len]).as_bytes())` became `golden.add(d)` … `golden.check(0xfddfaa4205ed6480)`.
- **Trigger:** a layout or padding bug in `messages_mut` or `OwnedBatch::as_part` that exists when the constant is regenerated is pinned as "expected".
- **Impact:** the constant cannot be reviewed against the spec, and this code is outside the proof boundary, so the test is now only a regression pin.
- **Fix:** keep a reference comparison (dev-dependency or checked-in official vectors) for at least this padding-preservation test, or generate the golden values by a script from the reference and record provenance.

### F4 — Low — New "unset" guards only fire on first use of a slot

- **Where:** `threads/src/pipeline.rs:498`, `:509`, `:1018`, `:2412`, `:2423`.
- **Quote:** `whole: [None; MAX_SLOT_PIECES]`, `out: … RoomValue::Empty`, `.expect("every piece supplied its value")`, `RoomValue::Empty => unreachable!(…)`.
- **Trigger:** the diff shows these set only at construction, with no reset when a slot or piece node is recycled. If a piece write is skipped on any message after the first in that slot, the `expect` passes on the previous message's `Some(cv)`.
- **Impact:** a silently wrong digest; with per-slot mode overrides the stale value may come from a different key. This is defence-in-depth only, as no such skip is known.
- **Fix:** re-arm on slot open or release (write `None` to `whole[..pieces]` and `Empty` to `out`), or tag values with the slot epoch.

### F5 — Low/Informational — `sync.rs` widens the operations `finish.rs` can use

- **Where:** `threads/src/sync.rs:24-27` and the `finish_sync` re-export.
- **Quote:** `pub(crate) fn store(&self, v: usize)` (un-gated). The old `finish_sync::SeqAtomicUsize::store` was `#[cfg(test)]` and had no `compare_exchange`.
- **Impact:** the module doc says the compile-time boundary is preserved. That holds for orderings, but production `finish.rs` can now compile a plain `store`.
- **Fix:** keep two newtypes, or gate `store`/`compare_exchange` behind a waker-only wrapper.

### F6 — Informational — `producer_copying` is inconsistent off Linux

- **Where:** `threads/src/pipeline.rs:1933` versus `:2348-2352`.
- **Quote:** `self.dispatch_one(arg, true)` (all targets) versus `#[cfg(not(target_os = "linux"))] let producer_copying = false;`.
- **Impact:** harmless only if non-Linux `action_ring` ignores the flag. The flag is also sticky after the producer stops copying.
- **Fix:** route both sites through one `cfg`-gated helper.

## Reviewed with no defect found

- **`waker.rs`:** merging `WRITING` and `WAKING` into `LOCKED` preserves behaviour. The removed constants could not be referenced outside the changed lines, since that would not compile.
- **`pipeline_wire.rs`:** `clean as u32` is equivalent to the old low-four-bytes decode.
- **`io.rs`:** the hint arithmetic is bounded at 256 KiB / 1 MiB with no overflow, and matches the 16 KiB, 100 000, 140 000 and 1 MiB test expectations.
- **`finalize_each`:** the `MaybeUninit` window is sound. Safe `BorrowMut` implementations cannot alias, and the length check precedes any mutation.
- **`hash_many_multithreaded` and `Pipeline::batch`:** the first calls `as_part()` once, so there is no time-of-check/time-of-use gap with a safe `Prepared`. The second calls it twice, but only on sealed, deterministic types.

## To close in adjacent partitions

- **`lanes::hash_in`:** `hash_multithreaded` (`lib.rs:730`, `:752`) now passes arbitrary `&[u8]` where `Blocks` previously guaranteed 64-byte alignment and readable zero padding. Confirm there is no aligned load or tail over-read, using a guard-page test with `len % 64 != 0` at 512 KiB or more and a misaligned start.
- **Shuttle harnesses:** `tests/shuttle_*.rs` must mirror `sync.rs`, including `waker_sync::fail_stop` and the merged atomic API.
- **Proof-scope wording:** the crate doc now says this crate is "implementing the … C2SP BLAKE3 specification (formalized in Lean 4 in `c2sp/BLAKE3/`)". Check the scorecard does not imply the pool or pipeline tree-folding (`merge_pieces`, `finish_pieces`) is proved, and reconcile the path with `spec/lean/`.
- **Toolchain floor:** `if let … && …` in `io.rs` needs Rust 1.88 / edition 2024; check `rust-version`.