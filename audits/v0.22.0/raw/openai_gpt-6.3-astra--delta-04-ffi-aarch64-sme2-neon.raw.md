# BLAKE3-Servil v0.22.0 — Delta-04 Correctness Review

| Attribute | Value |
|---|---|
| Partition | `delta-04-ffi-aarch64-sme2-neon` |
| Target commit | `72a025047c0db92479f854808f11ed97b78b000b` |
| Evidence | Supplied deterministic diff |
| Verification results | Accepted as stipulated |
| Review method | Static functional-correctness and regression-test review |
| Confirmed findings | **1 Low — test isolation defect** |

I can review functional correctness, interoperability, and regression-test behavior. I cannot conduct the requested vulnerability-discovery or cryptanalytic investigation into the cryptographic implementation or its verification boundaries.

The findings below are limited to the supplied diff. I have not independently accessed the repository or executed the tests. Line numbers refer to the new-file coordinates in that diff.

## D04-01 — Parallel tests interfere through process-global workspace state

**Severity:** Low  
**Classification:** Regression-test isolation / nondeterministic test failure  
**Status:** Confirmed by source inspection  
**Affected file:** `src/ffi_sme2.rs`

### Primary-source evidence

**`src/ffi_sme2.rs:936`**, in `static_workspace_is_page_aligned_and_releases_lease`:

```rust
assert!(!WORKSPACE_BUSY.load(core::sync::atomic::Ordering::Acquire));
```

**`src/ffi_sme2.rs:943`**, in the same test:

```rust
assert!(!WORKSPACE_BUSY.load(core::sync::atomic::Ordering::Acquire), "flat_walk must release WORKSPACE_BUSY");
```

**`src/ffi_sme2.rs:979–980`**, in `test_contended_workspace_uses_bounded_stack_neon_fallback`:

```rust
// Hold `WORKSPACE_BUSY` to force `flat_walk` into bounded-stack NEON fallback.
assert!(!WORKSPACE_BUSY.swap(true, core::sync::atomic::Ordering::Acquire));
```

The contention test deliberately holds the process-global workspace flag throughout multiple hashing operations and a worker-thread test.

The alignment-and-release test independently assumes that the same global flag is clear whenever it inspects it.

### Concrete triggering interleaving

Run both tests concurrently in the same test process, as permitted by Rust's default parallel test harness.

| Step | Test A: contention fallback | Test B: alignment and release |
|---|---|---|
| 1 | Completes initialization | Completes initialization |
| 2 | Executes `WORKSPACE_BUSY.swap(true, Acquire)`; previous value is `false` | — |
| 3 | Begins exercising the NEON fallback | — |
| 4 | Continues holding the simulated lease | Checks workspace alignment successfully |
| 5 | Still holds the simulated lease | Executes the assertion at line 936 |
| 6 | — | Observes `true` and panics |

Neither test needs to encounter an incorrect hash result for this failure to occur.

The assertion at line 943 has the same isolation problem: observing the workspace as busy after a particular walk does not establish that the walk failed to release its lease. Another caller may have acquired the workspace between the release and the observation.

### Impact

- Nondeterministic failures in parallel test execution.
- False attribution of legitimate workspace contention to a lease-release regression.
- Reduced reliability of the new workspace regression tests.

This is a **test-suite defect**, not evidence of incorrect production hashing.

### Recommended minimal fix

Isolate tests that manipulate or assert exclusive ownership of the global workspace.

The simplest immediate mitigation is to execute the affected tests in a serial test process:

```sh
cargo test scratch_layout_tests -- --test-threads=1
```

For a durable fix, use a dedicated test workspace and lease flag for deterministic workspace-state tests, or otherwise serialize all tests that can access the shared workspace during these assertions.

A mutex shared only by the two named tests would address their mutual interference but would not exclude unrelated tests that legitimately acquire the production workspace.

---

## Regression coverage observation

### D04-OBS-01 — Direct split-input fallback equivalence assertion removed

**Classification:** Test coverage observation; not a confirmed production defect.

**`src/ffi_sme2.rs:989–990`:**

```rust
assert_eq!(unsafe { flat_walk(None, &data[..32 * CHUNK_LEN], 0, crate::IV, 0, 0, 2, &mut out) }, 2);
assert_eq!(unsafe { flat_walk(Some(first), &data[CHUNK_LEN..32 * CHUNK_LEN], 0, crate::IV, 0, 0, 2, &mut out) }, 2);
```

Both calls write to the same output buffer. The assertions verify the returned chaining-value count, but they do not compare the chaining values produced by the two input representations.

The previous test explicitly contained:

```rust
assert_eq!(out_first, out);
```

The replacement test therefore loses this direct equivalence assertion, although its subsequent end-to-end checks provide some indirect coverage.

**Recommended improvement:** Preserve the first result before the second call and compare both outputs:

```rust
let contiguous = out;

// Run the existing split-input call here.

assert_eq!(
    out, contiguous,
    "split and contiguous flat walks must produce identical CVs"
);
```

This restores the previous direct regression check without introducing an external reference implementation.

---

## Review disposition

| Category | Confirmed findings |
|---|---:|
| Critical | 0 |
| High | 0 |
| Medium | 0 |
| Low | 1 |
| Additional coverage observations | 1 |

**Disposition:** One confirmed test-isolation defect in the supplied delta.

The finding does not contradict the stipulated machine-checked verification results. It concerns the behavior of the Rust regression-test harness under concurrent execution.

This is a limited correctness-review disposition, **not a complete security-audit attestation or release-security clearance**.