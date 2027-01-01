# Audit of `delta-02d-many` (`src/many.rs`), v0.21.0 → `72a02504`

**Result: one confirmed defect (Medium) and one confirmed test-assurance regression (Low).** I found no memory-safety or digest-correctness defect in this partition. Line numbers are post-image, computed from the hunk headers. Nothing was compiled or run; this is a reading of the diff only.

## Confirmed findings

### F1 — Medium — the new SHA3 two-message shortcut ignores the caller's `platform`

**Where:** `src/many.rs:951-954` (`hash_run`) and `src/many.rs:1080-1083` (`hash_run_short`).

```rust
#[cfg(target_arch = "aarch64")]
if outputs.len() == 2 && crate::neon_hybrid::sha3_detected() {
    crate::ffi_packed::hash_one_block_x2_sha3_aarch64(messages, BLOCK_LEN, key, flags, outputs);
    return false;
}
#[cfg(target_arch = "aarch64")]
if platform.is_sme2() {
```

**Contract it breaks:** the new doc at `src/many.rs:154-159` says the function hashes "in the mode of `key` and `flags` … on `platform`". Every other kernel choice in the diff is keyed on `platform` (`matches!(platform, Platform::AVX512)`, `matches!(platform, Platform::NEON)`, `platform.is_sme2()`). This gate is keyed only on ambient CPU state and sits ahead of the visible SME2 dispatch.

**Trigger:** an AArch64 CPU with FEAT_SHA3 (all Apple Silicon, Neoverse V1/V2). Call `hash_many_on` with an explicit non-default platform (for example Portable or `Platform::NEON`) and either of:
- a tail of exactly two 64-byte messages, i.e. `outputs.len() % TABLE == 2` (2, 130, 258, …), via `hash_many_block_run_checked` → `hash_run`;
- two messages of one block or less, via `hash_run_short` (assuming the block above line 1080 leaves only one-block messages, as the adjacent `hash_run_padded` call implies).

The `eor3` assembly runs regardless of the platform requested.

**Consequences:**
- **Explicit platform selection is no longer honoured.** I can't see the code just above line 950, but neither inserted block tests `platform`. If a forced-portable knob or a `self_test.rs` demotion works by passing a lower `Platform`, this shape bypasses it. Please check that against `platform.rs` and `self_test.rs`.
- **Per-platform tests collapse onto one kernel.** `test_hash_many_modes_every_platform` and similar loops now run the same SHA3 kernel for every platform at count 2. On SHA3 hardware the NEON, portable and SME2 two-message one-block paths are no longer exercised. The "must call only its own ISA hash_many assembly" assertion exists only under `cfg(target_arch = "x86_64")`, so nothing catches this.
- **Kernel choice may depend on initialisation order.** This delta adds `crate::initialize()` to many tests, including one placed before `avx512_detected()`. If `sha3_detected()` likewise reads state set by `initialize()` (I can't see it), the same call picks different kernels before and after initialisation.

I cannot show a wrong digest from this; the severity is for the contract break and coverage loss, assuming the kernel itself is correct.

**Minimal fix:** make the predicate a function of `platform`, for example `outputs.len() == 2 && (matches!(platform, Platform::NEON) || platform.is_sme2()) && sha3_detected()`, or add a `Platform::has_sha3()` capability. Add an AArch64 kernel-attribution test mirroring the x86 `RAN_ENTRIES` assertion.

### F2 — Low — the independent oracle is replaced by self-recorded 64-bit fingerprints

**Where:** `src/many.rs:1220-1237`, plus the `g128`, `g192`, `g256`, `g1k`, `g2k7`, `g2k15` and `many_single_message_batch` hunks.

```rust
-                    assert_eq!(digest, blake3::hash(bytes(i)).as_bytes());
+                    golden.add(digest);
...
+        golden.check(0xaa61f57cd6d025d0);
```
```rust
-                let expected = crate::test::official::hash(mode, &buf[..len]);
-                assert_eq!(out[0], expected, "single batch len={len} flags={flags}");
+                golden.add(&out[0]);
```

**What changed:**
- About eight test sites that compared each digest with the reference implementation now compare a running fingerprint with a constant. Nothing in the diff shows how the constants were derived.
- In `test_whole_blocks_x86_full_width`, `wants` comes from the crate's own `convenience::hash_with`. The old `golden.add(want, || official::hash(..))` cross-check is now `golden.add(want.as_flattened())`, so that test compares the crate with itself plus a fingerprint.
- A failure no longer identifies the length, count or message index.

**Why it matters here:** these tests cover the hand-written raw-pointer glue outside the proof boundary.

**Minimal fix:** keep one reference comparison per test (or have `Golden` verify against `official` when recording), and record how each constant was produced.

## Checked and found correct

**`run_pow2::<CHUNKS>` refactor (`src/many.rs:625` onward).** I traced every `(CHUNKS, n)` pair against the removed hand-unrolled code. The kernel calls, source and destination buffers, flags and input offsets are identical:

| CHUNKS | n values | Leaf step | Reduction sequence |
|---|---|---|---|
| 2 | 32, 16, 8 | 2× / 1× `k32`, or `p16` | `p32`→out; `p16`→out; `small(8)`→out |
| 4 | 32, 16, 8, 4 | 4× / 2× / 1× `k32`, or `p16` | a→b→out at each size, matching the old arms |
| 8 | 16, 8, 4, 2 | 4× / 2× / 1× `k32`, or `p16` | a→b→a→out ping-pong, matching the old arms |

- Offsets agree: old `(done + g·(32/CHUNKS))·len` equals new `done·len + g·32·CHUNK_LEN`.
- The largest write to `ptr_b` is 64 CVs (capacity 64) and to `ptr_a` is 128 (capacity 128).
- Every read is preceded by a write in the same iteration.
- Reads stay within `n·len` bytes of `done·len`.
- `while` in place of `if` for the smaller sizes changes nothing, because the remainder is already below `2n`.
- The root `64 =>` arm and `unreachable!()` are dead for CHUNKS in {2, 4, 8}.
- The return value `done` is preserved.

**`hash_many_on` split.** The order of `assert_slots`, the `Ran` markers and the single-message early return are unchanged. Both new helpers are private and called only after `assert_slots`.

## Not confirmable from this partition — please check

1. **Target triple of the Lean extraction.** Both new branches are under `cfg(target_arch = "aarch64")`. If the 14 API suites are extracted for x86_64, the new dispatch edge is outside every theorem.
2. **Coverage of the new kernel.** Is `hash_one_block_x2_sha3_aarch64` one of the 13 Z3-checked drivers or a listed opaque assumption in `docs/verification-scorecard.md`? Does `Guarantee.lean` model `sha3_detected()` as an unconstrained boolean?
3. **`Part::from_test_slots`.** The `should_panic` tests show it builds a `Part` that violates the "checked" invariant (2 bytes for slot 64). It must be `#[cfg(test)]`. Otherwise the zero-padding precondition, which was dropped from the `hash_many_on` doc, can be broken from outside tests.
4. **SME2 block runs.** The `hash_run_padded` fallback for `len > 16 && len % 16 >= 5` is removed. Correctness for 21..=31, 37..=47 and so on now rests on the overlapping tail in `sme2::hash_block_run`, which is in another partition. It needs `len >= 16` before overlapping and must stay within `run`.
5. **Platform-dependent fingerprint.** In `many_separately_borrowed_whole_blocks`, digests are added only `if grouped`. If `grouped` varies by platform, the single constant `0xaa61f57cd6d025d0` cannot hold everywhere.
6. **Public entry points and `initialize()`.** `test_hash_many_needs_the_input_it_names` calls the public `throughput::hash_many` and now needs `crate::initialize()` first. Confirm every public entry initialises itself.