### Audit Findings — `delta-01a-platform-and-build`

No **Critical**, **High**, or **Medium** security or correctness defects were found in the production platform-detection, atomic initialization state machine (`DETECTED` / `try_begin_init` / `record` / `Platform::detect`), or build/Cargo changes in this partition.

Two **Low**-severity defects were confirmed:

---

#### 1. `#[cfg]` gate mismatch between `target_vendor = "apple"` and `target_os = "macos"` in `src/platform.rs`

- **Location:** `src/platform.rs:1141–1151`, `src/platform.rs:1187–1197`, `src/platform.rs:1264–1271`, `src/platform.rs:1289–1311`
- **Primary-source quotes:**
  ```rust
  // src/platform.rs (probe::sysctlbyname)
  #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
  #[link(name = "c")]
  unsafe extern "C" {
      fn sysctlbyname(
          ...
      ) -> core::ffi::c_int;
  }
  ```
  ```rust
  // src/platform.rs (probe::sha3_uncached)
  #[cfg(all(target_arch = "aarch64", target_vendor = "apple"))]
  fn sha3_uncached() -> bool {
      ...
      let rc = unsafe { sysctlbyname(c"hw.optional.arm.FEAT_SHA3".as_ptr(), (&raw mut value).cast::<c_void>(), &raw mut size, core::ptr::null_mut(), 0) };
      rc == 0 && value != 0
  }
  ```
  ```rust
  // src/platform.rs (probe::sme2_reported)
  #[cfg(all(target_arch = "aarch64", target_os = "macos"))]
  fn sme2_reported() -> bool { ... }

  #[cfg(all(target_arch = "aarch64", target_os = "linux"))]
  fn sme2_reported() -> bool { ... }

  #[cfg(all(target_arch = "aarch64", any(target_os = "none", target_os = "windows", target_os = "freebsd", target_os = "openbsd", target_os = "netbsd")))]
  fn sme2_reported() -> bool { false }
  ```
- **Concrete trigger:** Compiling `blake3-servil-core` for any non-macOS Apple AArch64 target (e.g., `aarch64-apple-ios`, `aarch64-apple-tvos`, `aarch64-apple-visionos`, where `target_vendor = "apple"` is true and `target_os = "macos"` is false) fails to compile: `probe::sha3_uncached` invokes `sysctlbyname`, which is only declared under `target_os = "macos"`, and `probe::sme2_uncached` calls `sme2_reported`, which has no definition for non-macOS Apple OSes.
- **Severity:** `Low`
- **Recommended minimal fix:** Make the Apple AArch64 `#[cfg]` predicates consistent throughout `src/platform.rs`: either narrow `high_bits`, `AARCH64_PROBED`, `AARCH64_SHA3_YES`, `apple_cores_cached`, `sha3_cached`, `detect_and_cache`, and `sha3_uncached` from `target_vendor = "apple"` to `target_os = "macos"` (if only macOS is supported), or widen `probe::sysctlbyname` and `probe::sme2_reported` from `target_os = "macos"` to `target_vendor = "apple"` (if other Apple Darwin targets are intended to compile).

---

#### 2. Unit tests assert pre-`initialize()` process-global state in-process, breaking standard `cargo test`

- **Location:** `src/platform.rs:1495–1548`
- **Primary-source quotes:**
  ```rust
  #[cfg(target_arch = "x86_64")]
  #[test]
  fn test_x86_features_cached_in_detected_high_byte() {
      let fresh = super::probe::read_x86_features();
      assert_ne!(fresh & super::x86_bits::READ, 0);
      // Before `initialize()`, DETECTED's high feature byte is 0 (no lazy CPUID yet).
      assert!(!super::is_initialized());
      assert_eq!(super::high_bits_for_test(), 0, "DETECTED high byte must stay 0 before initialize()");
      ...
      crate::initialize();
      ...
  }

  #[test]
  #[should_panic(expected = "call blake3_servil_core::initialize() once")]
  fn test_detect_before_initialize_panics_even_in_tests() {
      let _ = super::Platform::detect();
  }

  #[test]
  fn test_post_initialize_hashing_never_reprobes() {
      assert_eq!(super::probe_calls_for_test(), 0, "no probing before initialize()");
      crate::initialize();
      ...
  }
  ```
- **Concrete trigger:** Running standard `cargo test --lib` (even sequentially with `cargo test --lib -- --test-threads=1`) executes all unit tests inside one process sharing the process-global `DETECTED` and `probe::PROBE_CALLS` statics:
  1. In sequential mode (`--test-threads=1`), `platform::compress_bounds_test::compress_x86_zen5_scalar_run_matches_reference` (or any test sorted before `detected_test` that calls `crate::initialize()`) transitions `DETECTED` to initialized and increments `PROBE_CALLS` to `2`, causing all three tests above (`test_detect_before_initialize_panics_even_in_tests`, `test_post_initialize_hashing_never_reprobes`, and `test_x86_features_cached_in_detected_high_byte`) to fail deterministically because `test_x86_features_cached_in_detected_high_byte`'s subprocess isolation was removed and the two new tests also run in-process.
  2. In default multi-threaded `cargo test --lib`, parallel test threads also invoke `crate::initialize()` concurrently, racing on `try_begin_init()` and triggering `InitClaim::ConcurrentInit`.
- **Severity:** `Low`
- **Recommended minimal fix:** Restore subprocess isolation (`std::process::Command::new(std::env::current_exe()...)`) for the three tests that require a fresh uninitialized process (`test_x86_features_cached_in_detected_high_byte`, `test_detect_before_initialize_panics_even_in_tests`, and `test_post_initialize_hashing_never_reprobes`), or if per-test process isolation via `cargo nextest` is an explicit repository requirement, document/enforce it and guard or isolate these tests so standard `cargo test` does not spuriously fail.