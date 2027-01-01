# Delta audit: `src/self_test.rs`, partition `delta-01b-self-test`, release `v0.22.0`

**Verdict: 2 confirmed defects (1 High, 1 Medium) and 2 Low findings.** None is memory-unsafe; the two main ones are availability and public-contract regressions in the unverified init path.

Limits of this review:
- Line numbers are new-file lines derived from the hunk headers.
- `platform::try_begin_init`, `Platform::record` and `platform::compiled_features_present` are not in this partition. I rely on their behaviour as stated in the doc comment at `src/self_test.rs:418-424` and as pinned by the in-partition test at `:611`.
- Nothing was executed; all findings are from reading the diff.

---

## F1 — Concurrent first-use `initialize()` now kills the process (High)

**Location:** `src/self_test.rs:435`, with the contract stated at `:420-424`.

```rust
crate::platform::InitClaim::ConcurrentInit => fail_stop(),
```
> "A concurrent `initialize()` call while another thread is still running the startup self-test violates the single-threaded startup-coordination contract and immediately `fail_stop()`s"

**What changed:** the old barrier made losing callers wait (`usleep(50)` / `Sleep(1)` / `spin_loop`) until the winner published. The new code aborts the whole process instead. The test at `:611` pins this: `assert_eq!(race_status.signal(), Some(6), …)`.

**Trigger:**
1. Thread A calls `blake3::initialize()`, takes `0 -> INITIALIZING`, and is inside `run()`.
2. Thread B calls `blake3::initialize()` during that window (the whole self-test, longer under emulation).
3. B sees `is_initialized() == false`, gets `ConcurrentInit`, and calls `abort()` (Unix) or `TerminateProcess(…, 0xC000_0409)` (Windows).

Realistic cases: two independent dependencies each calling `initialize()` defensively from their own threads, a thread pool whose workers each call it on first use, or a downstream `cargo test` with default parallel test threads.

**Why it is a defect, not just a design choice:**
- `initialize()` is a safe, idempotent-looking function. Independent crates in one process cannot coordinate to honour a "single-threaded startup" contract.
- The failure is a timing-dependent, uncatchable process kill, not a panic.
- It is silent. This delta also removed all diagnostics, so the abort looks identical to "this CPU computes wrong digests". On Windows it reports `STATUS_STACK_BUFFER_OVERRUN`, which reads as stack corruption.

**Severity:** High. Medium if `initialize()` is the only caller of `ensure()`; clearly High if hashing entry points also call `ensure()` lazily, since any two threads' first hashes would then race. That needs a one-line check in `lib.rs`, outside this partition.

**Minimal fix:** make `INITIALIZING` advisory rather than exclusive. On `ConcurrentInit`, the loser runs `run()` on its own stack under the `Failed` guard. `Platform::record` publishes with a first-writer-wins compare-and-swap on the low byte, so an SME2-to-NEON downgrade stays sticky. This needs no OS wait primitive, keeps the core crate `no_std`, and also fixes F2. A bounded `spin_loop` re-checking `is_initialized()` is a cheaper alternative, but it brings back the single-CPU priority-inversion problem the old code avoided.

---

## F2 — Fork during init permanently poisons the child; the doc claims otherwise (Medium)

**Location:** `src/self_test.rs:423-424`.

> "eliminating OS wait primitives and fork-mid-init state from `blake3-servil-core`"

**What changed:** the PID-tagged `INIT_STATE` let a forked child reclaim a stale running tag. That is gone, and so is its regression test (the removed `unix_fork_init::test_initialize_does_not_deadlock_in_child_forked_during_init`). The state is not eliminated: `DETECTED`'s low byte is ordinary process memory and is copied by `fork()`.

**Trigger** (the parent respects the stated contract, with exactly one `initialize()` caller):
1. Parent thread A is inside `run()`; `DETECTED` low byte is `INITIALIZING`.
2. Parent thread B calls `fork()` (pre-fork server, daemonisation, embedding-language `os.fork()`).
3. The child has no thread A, so the byte stays `INITIALIZING` forever.
4. The child's first `initialize()` returns `ConcurrentInit` and aborts (`:435`). The test at `:567` shows `Platform::detect()` panics in this state, so the child can never hash.

The old code recovered in this situation. The new code turns it into a guaranteed silent SIGABRT in the child.

**Severity:** Medium. The window is narrow (the self-test duration), but the outcome is deterministic and unrecoverable, a previously tested guarantee was dropped, and the doc statement is false.

**Minimal fix:** same as F1; a child that sees a stale `INITIALIZING` simply re-runs the self-test and publishes. Restore the fork regression test with the assertion "child initialises and hashes correctly". If the behaviour is kept, correct `:423-424` and document on the public `initialize()` that forking during initialisation is unsupported.

---

## F3 — The self-test oracle lost its independent anchor; replacement test is misnamed (Low)

**Location:** `src/self_test.rs:778` and `:790`, plus the removal of `self_test_matches_official_blake3` and its helpers `reference` and `into`.

```rust
fn test_self_test_xof_matches_official_on_full_chunk() {
    …
    g.check(0x6be0_787a_4025_eab6);
```

**Problem:**
- The removed test recomputed `EXPECTED` from official BLAKE3 1.8.7, an implementation "which shares no code with this crate's assembly".
- Nothing in this file now ties `EXPECTED` to anything except this crate's own output.
- The new test says "matches official" but compares against an opaque 64-bit fold constant that is not reviewable by eye and has no documented derivation. It also sits in the Unix-only `stops` module.

**Trigger:** a future change to `fill`, `fold`, `chain`, `CASES`, or the `many` slot packing, with constants regenerated from the crate's own output. CI stays green with no independent check.

**Severity:** Low, assuming the formal-verification suites cover the hashing APIs these cases call. In that case this is lost defence-in-depth for the unverified glue, not a live wrong-digest risk. If the differential test moved to another partition, this reduces to the naming issue.

**Minimal fix:** pin full-length known answers from the official `test_vectors.json` for at least one case per `Case` variant, or keep the differential test behind a dev-only feature. Rename the test to `…matches_golden…` and record how the constant was derived.

---

## F4 — Documentation inaccuracies introduced by the delta (Low)

- **`:307` "Uncatchable crash-only termination"** is not true on Unix. `abort()` raises `SIGABRT`, which a host handler can intercept and never return from. The crate's own test at `:735-739` does this and turns the stop into `_exit(100)`. The mechanism predates this delta; the wording is new. Suggested wording: "uncatchable by Rust unwinding; a host `SIGABRT` handler that does not return can still intercept it".
- **`:617`** has an orphaned doc line, "`outputs` as `chain` takes it: the bytes written into its buffer." It belonged to the deleted `into()` helper and is now attached to `test_declined_sme2_startup_publishes_neon_not_sme2`. Delete it.
- **`:589`** pipes the child's stderr but never drains it, while the child deliberately panics into it at `:567`. With `RUST_BACKTRACE=full`, the child could block on a small pipe buffer and hit the 10 s "timed out" panic. This affects the test only; use `Stdio::null()`.

---

## Checked and found sound

- **`xof` (`:182-189`)**: now uses `ChunkState` + `OutputReader` on all targets. `EXPECTED` is unchanged in this delta and was already matched by this exact code on `arm`, so the startup check itself proves byte-equivalence on every boot. Kernel coverage is unchanged, because the 100-byte input only ever reached scalar compress. The module docs were updated to match. The new `assert!` is inside the `Failed` guard.
- **Unix `fail_stop` (`:318-326`)**: the `link` attributes match the previous pattern, the `-> !` extern is correct, and no I/O, timer or handler state is touched.
- **Windows `fail_stop`**: `TerminateProcess` followed by `arch_fail_stop()` is correct.
- **Test plumbing**: the `--exact` names match the renamed tests, the `under_emulator!` scoping is still valid, and the empty-input digest constant `af1349b9…3262` is correct.
- **`Failed` guard**: the ordering `let failed; run(); forget(failed)` is preserved.
- **`many`**: the new `unsafe Part::from_checked_slots(batch, len, slot)` matches its safety comment as far as the visible lines show (`message[..len]` copy into a zeroed buffer). The buffer construction and `slot_len` are outside the hunk and not confirmed.

## Follow-ups for the partition owning `platform.rs` and `lib.rs`

1. Does `try_begin_init` compare-and-swap only the low byte while tolerating concurrent high-byte cache writes?
2. Can `run()` return on the `Claimed` path without publishing, leaving `INITIALIZING` stuck?
3. Does `Platform::record` behave correctly when `run()` is called directly from state `0`, as the `stops` tests do?
4. Do public hashing entry points call `ensure()`? This decides the F1 severity.
5. Does `platform::compiled_features_present` still run before any LZCNT/BMI1-dependent code?