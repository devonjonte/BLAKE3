# BLAKE3-Servil v0.22.0 — Delta-05b correctness review

| Field | Value |
|---|---|
| Partition | `delta-05b-threads-pipeline-sync-api` |
| Target commit | `72a025047c0db92479f854808f11ed97b78b000b` |
| Evidence | Supplied deterministic diff |
| Formal verification | Accepted as stipulated; not independently rechecked |
| Review scope | Functional correctness, API contracts, and documentation consistency |

I can review the supplied changes for ordinary functional correctness and interoperability. I can’t conduct the requested targeted security vulnerability hunt or identify exploitable weaknesses in the cryptographic implementation or its verification boundaries.

The following findings are limited to non-security correctness discrepancies in the supplied diff. I have not executed the repository or inspected files outside that diff.

## Findings summary

| ID | Severity | Location | Finding |
|---|---|---|---|
| COR-05B-01 | Low | `threads/src/wrappers.rs:233–237` | Length-hint documentation overpromises single-read EOF behavior |
| COR-05B-02 | Low | `threads/src/park.rs:165–190` | `near_only` locality description does not cover the missing-topology fallback |

### COR-05B-01 — Length-hint documentation overpromises single-read EOF behavior

**Severity:** Low  
**Classification:** Public API documentation correctness

**Primary-source evidence — `threads/src/wrappers.rs:233–237`:**

```rust
/// When `length_hint` is `Some(n)` with `n >= 8 KiB`, sizes the read
/// buffer directly for the hinted length (rounded up to the next 4 KiB
/// page — `(n / 4096 + 1) * 4096` — so a single read reaches EOF without a
/// second syscall, aligned to 16 KiB multiples above 64 KiB and capped at
/// 256 KiB on non-AArch64 and 1 MiB on AArch64 for SME2, growing up to the
```

**Concrete trigger:**

- Reader: a blocking Unix stream.
- Actual message length: 16,384 bytes.
- Length hint: `Some(16_384)`.
- First available segment: 4,096 bytes.
- The sender provides the remaining 12,288 bytes after the first read returns, then closes its writing endpoint.

The calculated initial buffer capacity is 20,480 bytes. Nevertheless, the first read can legally return only 4,096 bytes. Additional reads are necessary.

The standard library's [`Read::read` contract](https://doc.rust-lang.org/std/io/trait.Read.html#tymethod.read) permits successful short reads even when the reader has not reached EOF.

**Impact:** Callers cannot rely on the documented single-read or syscall behavior. The discrepancy does not establish an incorrect digest.

**Recommended minimal fix:**

Replace:

> so a single read reaches EOF without a second syscall

with:

> allowing an accurately hinted input below the allocation cap to fit in the initial buffer; short reads and EOF detection may still require additional reads

The existing capacity-selection behavior need not change.

### COR-05B-02 — `near_only` locality description omits missing-topology fallback

**Severity:** Low  
**Classification:** Internal scheduling semantics/documentation

**Primary-source evidence — `threads/src/park.rs:165–166`:**

```rust
/// Wake one parked worker matching `accept` (preferring the waker's own
/// place, then its socket, then any place unless `near_only` is set).
```

**Implementation — `threads/src/park.rs:173–181`:**

```rust
if let Some((places, beside, here)) = self.near.get() {
    let here = here();
    if let Some(mine) = places.get(here) {
        if self.wake_one_of_filtered(Some(mine), &mut accept) {
            return true;
        }
        if near_only {
            return false;
        }
```

**Fallback — `threads/src/park.rs:190`:**

```rust
self.wake_one_of_filtered(None, &mut accept)
```

**Concrete trigger:**

1. Construct a `Park` with parked workers and without installed placement information.
2. Invoke `wake_one_filtered(true, false, |_| true)`.
3. `self.near.get()` returns `None`.
4. The branch containing the `near_only` check is skipped.
5. Execution reaches the unrestricted worker-selection fallback.

Consequently, `near_only = true` does not categorically prohibit unrestricted selection when placement information is unavailable. The same distinction applies when the current place has no corresponding entry in `places`.

**Impact:** The internal method description is stronger than its implemented locality policy. This is not evidence of incorrect hashing or a progress failure. Worker scheduling heuristics are also explicitly excluded from the public contract in this delta.

**Recommended minimal fix:**

If the fallback is intentional, clarify the documentation:

```rust
/// With `near_only`, restrict selection to the waker's place when
/// valid placement information is available. Otherwise, fall back
/// to unrestricted selection.
```

This preserves existing scheduling behavior.

## Additional functional consistency observations

The following changes are internally consistent within the supplied excerpts:

| Surface | Observation |
|---|---|
| `pipeline_wire.rs` | Replacing the low-four-byte little-endian extraction with `clean as u32` preserves the low 32 bits. |
| `io.rs` | The revised hint calculation bounds the page count before conversion and multiplication, including for `Some(u64::MAX)`. |
| `wrappers.rs` | The new `From`, `AsRef`, and `AsMut` implementations consistently delegate to the wrapped core types. |
| `lib.rs` | The revised examples consistently use the new one-argument `Hasher::new` constructor. |
| `pipeline.rs` | The displayed piece-folding changes preserve the previous left/right operand order while replacing sentinel CVs with explicit optional values. |
| `block.rs` | The owning batch implementations consistently expose their prepared representation through `as_part()` in the displayed changes. |

These are static consistency observations, not independently executed test results or security assurances.

## Disposition

**Two Low-severity non-security correctness/documentation discrepancies identified.**

The supplied diff does not include the complete implementations, formal specifications, extraction machinery, or all relevant callers. Accordingly, this review does not constitute a security clearance, a verification-TCB assessment, or an unconditional release sign-off.