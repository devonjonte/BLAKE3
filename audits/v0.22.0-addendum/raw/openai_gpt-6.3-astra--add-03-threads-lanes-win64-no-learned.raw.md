# Delta Audit — `add-03-threads-lanes-win64-no-learned`

| Attribute | Value |
|---|---|
| Release | `v0.22.0-addendum` |
| Base | `72a025047c0db92479f854808f11ed97b78b000b` |
| Target | `ab30e086f9e2ad7653d0481e21e63e8e8fcbf1ba` |
| Reviewed material | Supplied `threads/src/lanes.rs` diff |
| Formal verification results | Accepted as stipulated |
| Review method | Static inspection of supplied material |

I can review functional correctness, interoperability, test coverage, and defensive engineering. I cannot conduct the requested targeted vulnerability discovery against this repository or develop concrete security-triggering interleavings.

The following finding concerns functional test correctness, not a security vulnerability.

## Finding ADD03-01 — Live Windows topology test does not verify its stated publication guarantee

**Severity:** Low  
**Category:** Test correctness / coverage  
**Status:** Confirmed from supplied diff

### Primary-source evidence

**`threads/src/lanes.rs:2987–2988`**

The test explicitly describes its intended guarantee:

```rust
/// Live 64-bit Windows verification: `windows::read_with_l3` agrees with
/// `current_cpu` and populates `PLACES` on multi-CCX Windows hosts.
```

**`threads/src/lanes.rs:2991–3000`**

However, its implementation is:

```rust
fn windows_machine_topology_assigns_cleanly() {
    let cur = windows::current_cpu();
    assert!(cur < CPUS, "current CPU {cur} fits CPUS");
    if let Some((cpus, l3)) = windows::read_with_l3() {
        assert!(l3.len() >= 2);
        assert!(cpus.iter().any(|c| c.cpu == cur), "current CPU {cur} present in L3 topology");
        let places = assign(&cpus, cur, cpus.len().saturating_sub(1).max(1)).expect("multi-L3 assigns");
        assert_eq!(places.count.len(), l3.len());
    }
}
```

The production publication operation is separate.

**`threads/src/lanes.rs:2139–2144`**

```rust
if PLACES.set(places).is_ok() {
    let places = PLACES.get().expect("just set");
    let park = &pool().park;
    park.set_places(places.near.clone(), places.beside.clone(), here);
    SETTLED.store(true, Ordering::SeqCst);
    park.wake_all();
```

### Concrete test behavior

On a 64-bit Windows machine:

1. `windows::current_cpu()` returns a value below `CPUS`.
2. `windows::read_with_l3()` returns `None`.
3. The entire conditional assertion block is skipped.
4. The test passes.

Furthermore, even when topology discovery succeeds, the test constructs a local `Places` value. It neither exercises nor asserts the global `PLACES` publication described in its documentation.

Consequently, this test cannot establish the stated publication guarantee.

### Impact

The test provides weaker regression coverage than its documentation claims. This does not establish incorrect hash output or a production execution failure.

### Recommended minimal fix

Separate the two test responsibilities:

- **Portable live topology smoke test:** Retain the existing conditional behavior but rename and document it as a best-effort discovery and assignment test.
- **Required multi-L3 integration test:** On a Windows CI runner independently known to expose multiple accessible L3 caches, require successful discovery, initialize the production pool, wait for initialization to settle, and assert that `PLACES` is populated.

The second test should run in an isolated process if global initialization state is shared between tests.

## Functional coverage observations

These are observations, not additional confirmed defects.

| Changed surface | Observation |
|---|---|
| Mode decomposition | The displayed `parts` and `whole` mappings correspond for all three remaining modes. |
| Deterministic placement | The displayed `stays_near` implementation matches the documented threshold formulas. |
| Message hysteresis | The new controlled-topology test exercises both thresholds and interleaved non-message calls. |
| Windows topology | Synthetic fixtures cover single-group, multiple-group, affinity-restricted, and malformed-record cases. |
| Mixed collections | The new call recorder directly checks planning byte counts rather than indirectly observing learner counters. |
| Batch migration | End-to-end equivalence cannot be established from this partition alone because the underlying `Batch` implementation is not included. |

## Review limitations

The supplied partition contains only changes to `threads/src/lanes.rs`. It does not include the referenced theorem statements, verification scorecard, extraction machinery, assembly generators, or complete dependent threading modules. I have not independently inspected those files or executed the repository's tests.

## Disposition

| Severity | Confirmed functional/test findings |
|---|---:|
| Critical | 0 |
| High | 0 |
| Medium | 0 |
| Low | 1 |

**One confirmed test-coverage defect in the supplied delta.** This is a limited functional-review result, not a completed security audit or release-security certification.