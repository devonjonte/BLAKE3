# BLAKE3-Servil v0.22.0 — Delta Review

**Partition:** `delta-01a-platform-and-build`  
**Revision:** `72a025047c0db92479f854808f11ed97b78b000b`  
**Evidence:** Supplied unified diff; static inspection only.

I can review ordinary build correctness, test reliability, and compatibility. I can’t conduct the requested vulnerability hunt against the cryptographic implementation or provide security-defect triggers. The following finding is limited to test-harness correctness.

## Finding D01A-001 — Initialization tests require mutually incompatible process-global state

**Severity:** Low  
**Category:** Test isolation / reproducibility  
**Status:** Confirmed by static inspection for standard shared-process Rust `libtest` execution.

### Primary-source evidence

**`src/platform.rs:1499–1502`**, `test_x86_features_cached_in_detected_high_byte`:

```rust
assert!(!super::is_initialized());
assert_eq!(super::high_bits_for_test(), 0, "DETECTED high byte must stay 0 before initialize()");
// After `initialize()`, both the high feature byte and low platform byte are populated.
crate::initialize();
```

**`src/platform.rs:1521–1524`**, `test_post_initialize_hashing_never_reprobes`:

```rust
assert_eq!(super::probe_calls_for_test(), 0, "no probing before initialize()");
crate::initialize();
let after_init = super::probe_calls_for_test();
assert_eq!(after_init, 2, "initialize() enters compiled_features_present() + detect_and_cache() once each");
```

**`src/platform.rs:1510–1513`**, `test_detect_before_initialize_panics_even_in_tests`:

```rust
#[test]
#[should_panic(expected = "call blake3_servil_core::initialize() once")]
fn test_detect_before_initialize_panics_even_in_tests() {
    let _ = super::Platform::detect();
```

The delta also removes the previous explicit subprocess isolation mechanism:

```rust
let out = std::process::Command::new(std::env::current_exe().unwrap())
    .env(CHILD, "1")
    .args(["--exact", "platform::detected_test::test_x86_features_cached_in_detected_high_byte", "--nocapture"])
```

### Concrete trigger

On a supported x86-64 machine, execute the two initialization-state tests in the same standard Rust test process:

```sh
cargo test -p blake3-servil-core --lib -- \
  platform::detected_test::test_post_initialize_hashing_never_reprobes \
  platform::detected_test::test_x86_features_cached_in_detected_high_byte \
  --test-threads=1
```

Assuming the initialization behavior documented in the diff, neither execution order permits both tests to pass:

| First test | Second test | Failing expectation |
|---|---|---|
| `test_post_initialize_hashing_never_reprobes` | `test_x86_features_cached_in_detected_high_byte` | `!super::is_initialized()` |
| `test_x86_features_cached_in_detected_high_byte` | `test_post_initialize_hashing_never_reprobes` | Probe count equals zero |

Serializing the tests does not resolve the problem because initialization state persists between tests within the process.

The pre-initialization panic test has the same isolation requirement.

### Recommended minimal fix

Restore subprocess isolation for all tests requiring pristine initialization state, using the subprocess pattern removed by this delta.

Alternatively, place each such test in a separate test executable or explicitly require a process-isolating test runner.

Do not substitute `--test-threads=1` for process isolation.

### Impact

- Ordinary shared-process `cargo test` execution can fail despite correct library behavior.
- Test results become dependent on execution order and runner configuration.
- A process-isolating runner may conceal this incompatibility.

This is a test-suite reliability defect, not a demonstrated production hashing defect.

---

## Review summary

| Severity | Confirmed non-security findings |
|---|---:|
| Critical | 0 |
| High | 0 |
| Medium | 0 |
| Low | 1 |
| **Total** | **1** |

The finding is based on the supplied diff rather than an executed reproduction. Repository-wide test-runner configuration, release-generation scripts, and unchanged source files were not independently inspected. This report therefore does not constitute completion of the requested security audit or security release sign-off.