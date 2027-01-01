### Confirmed Defects

#### 1. Silent cryptographic output corruption (and potential DoS) in `compress_chains_16_on` on x86-64 for `steps >= 2^23`

- **Location:** `src/ffi_tweak.rs:796-830` (in contrast with `src/ffi_tweak.rs:456-460`)
- **Primary-source quote:**
  ```rust
  // src/ffi_tweak.rs:458-460 (compress_chains_16_strided_on)
  let can_strided_kernel = steps < (1u32 << 23);
  let flags_steps_stride = u64::from(root_flags) | (u64::from(steps & 0x007F_FFFF) << 8) | (u64::from(lane_stride) << 32);
  ```
  ```rust
  // src/ffi_tweak.rs:797-814 (compress_chains_16_on)
  #[cfg(target_arch = "x86_64")]
  {
      // Bit 31 (0x8000_0000) selects arbitrary-counter chain16 mode in the unified x86-64 kernels.
      let x86_flags_and_steps = flags_and_steps | 0x8000_0000;
      let k512_x32: Chain16Fn = ffi_x86::blake3_servil_avx512_tweak_chain16_x32;
      let k512: Chain16Fn = ffi_x86::blake3_servil_avx512_tweak_chain16;
      let kavx2: Chain16Fn = ffi_x86::blake3_servil_avx2_tweak_chain16;
      ...
      kernel(
          init[start..].as_ptr().cast(),
          g as u64,
          key.as_ptr(),
          x86_flags_and_steps,
          out[start..].as_mut_ptr().cast(),
          base_counters[start..].as_ptr(),
      )
  ```
- **Mechanism & concrete trigger:**
  Unifying the x86-64 strided and arbitrary-counter `tweak_chain16` kernels repurposed bit 31 (`0x8000_0000`) of the `flags_and_steps` register argument as the mode selector (`0` = strided, `1` = arbitrary-counter), reducing the step field in bits `8..30` to 23 bits (`< 2^23`). While `compress_chains_16_strided_on` updated `can_strided_kernel` from `steps < (1u32 << 24)` to `steps < (1u32 << 23)`, `compress_chains_16_on` unconditionally executes the `#[cfg(target_arch = "x86_64")]` SIMD dispatch with `x86_flags_and_steps = flags_and_steps | 0x8000_0000` without any `steps < (1u32 << 23)` guard.

  Because `flags_and_steps` encodes `steps: u32` starting at bit 8 (`u64::from(root_flags) | (u64::from(steps) << 8)`), bit 31 of `flags_and_steps` **is** bit 23 of `steps`:
  - **Trigger A (silent hash corruption):** On any x86-64 host with AVX2 or AVX-512, calling `compress_chains_16` / `compress_chains_16_on` with `steps = (1u32 << 23) + 1` (`8_388_609`) produces the **exact same 64-bit `x86_flags_and_steps` value** (`0x8000_0100 | root_flags`) as `steps = 1`. It is information-theoretically impossible for the unified kernel to distinguish them; the kernel silently computes 1 step instead of 8,388,609 steps, returning wrong digests that disagree with portable/AArch64/specification outputs. Similarly, any `steps >= (1u32 << 24)` has its upper bits outside the 23-bit step field ignored.
  - **Trigger B (zero-step corruption or loop underflow hang):** Calling with `steps = 1u32 << 23` (`8_388_608`) passes `0` in the 23-bit step field (`bits 8..30`), causing the kernel to either execute 0 steps (silently wrong output) or underflow a `dec; jnz` step counter into a near-infinite loop (DoS).
- **Severity:** **High**
- **Recommended minimal fix:**
  Guard the `#[cfg(target_arch = "x86_64")]` SIMD dispatch in `compress_chains_16_on` on `if steps < (1u32 << 23)` (matching `compress_chains_16_strided_on`), so calls with `steps >= (1u32 << 23)` fall back to the portable path (or iterate in chunks of at most `(1u32 << 23) - 1` steps):
  ```rust
  #[cfg(target_arch = "x86_64")]
  if steps < (1u32 << 23) {
      let x86_flags_and_steps = flags_and_steps | 0x8000_0000;
      ...
  }
  ```

---

#### 2. Mismatched `#[cfg]` complements in `src/platform.rs` break compilation on non-macOS Apple AArch64 targets

- **Location:** `src/platform.rs:222-255` (`apple_cores_cached` and `sha3_cached`)
- **Primary-source quote:**
  ```rust
  // src/platform.rs:222-228
  #[cfg(target_arch = "aarch64")]
  #[inline]
  pub(crate) fn apple_cores_cached() -> bool {
      #[cfg(target_os = "macos")] // changed from #[cfg(target_vendor = "apple")]
      {
          true
      }
      // ... remaining #[cfg(target_os = "linux")] and
      // #[cfg(not(any(target_vendor = "apple", target_os = "linux")))] unchanged
  ```
  ```rust
  // src/platform.rs:248-254
  pub(crate) fn sha3_cached() -> bool {
      // #[cfg(not(any(target_vendor = "apple", target_os = "linux")))] unchanged
      {
          cfg!(target_feature = "sha3")
      }
      #[cfg(any(target_os = "macos", target_os = "linux"))] // changed from target_vendor = "apple"
      {
          let hi = high_bits();
  ```
- **Mechanism & concrete trigger:**
  The diff narrowed all positive `target_vendor = "apple"` gates in `src/platform.rs` (lines 207, 215, 217, 225, 252, 1188, 1262) to `target_os = "macos"`, but left the complementary `#[cfg(not(any(target_vendor = "apple", target_os = "linux")))]` fallback blocks in `apple_cores_cached()` and `sha3_cached()` unchanged.

  **Trigger:** Building for any non-macOS Apple AArch64 target (e.g., `cargo check --target aarch64-apple-ios`, `aarch64-apple-ios-sim`, `aarch64-apple-tvos`, `aarch64-apple-watchos`, `aarch64-apple-visionos`), where `target_arch = "aarch64"` and `target_vendor = "apple"` are true while `target_os = "macos"` and `target_os = "linux"` are false. In both `apple_cores_cached()` and `sha3_cached()`, **no** `#[cfg]` branch is enabled, leaving empty function bodies returning `()` and failing compilation with `E0308: mismatched types (expected bool, found ())`.
- **Severity:** **Medium**
- **Recommended minimal fix:**
  Update the complementary `#[cfg(not(any(target_vendor = "apple", target_os = "linux")))]` attributes in both `apple_cores_cached()` and `sha3_cached()` to `#[cfg(not(any(target_os = "macos", target_os = "linux")))]`.