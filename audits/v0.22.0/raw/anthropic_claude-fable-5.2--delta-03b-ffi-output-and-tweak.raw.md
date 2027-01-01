# Audit of `delta-03b-ffi-output-and-tweak` (`src/ffi_output.rs`, `src/ffi_tweak.rs`)

**No confirmed defects in this delta partition** in production code. I have one Low test-assurance regression to report, and five places where the delta moves a safety or correctness obligation into code this diff does not show; those five are open, not cleared.

Line numbers are derived from the new-side hunk headers. Nothing was compiled or run.

## Finding 1 (Low): independent test oracles replaced by self-generated fingerprints

**Where**
- `src/ffi_output.rs:679,683`: `assert_eq!(out[i], *blake3::hash(&bytes[i * len..][..len]).as_bytes(), …)` became `g_packed.add(&out[i]);` … `g_packed.check(0x27a00befccc776fa);`. The same pattern replaces every `blake3::hash/keyed_hash/derive_key` and `crate::test::official::hash` comparison in this file.
- `src/ffi_tweak.rs:1420-1421`: `use crate::ffi_packed::tests::ref_compress_at;` is removed, and every `ref_compress_at` and `ref_path` comparison becomes `golden.add(...)` / `golden.check(0x…)`.
- `src/ffi_tweak.rs:1442`: `let mut xof = blake3::Hasher::new_keyed(&key);` became `let mut xof = crate::Hasher::new(Mode::Keyed(&key));`.

**Trigger**
- The changed tests in these two files no longer compare against an implementation outside this crate. The remaining checks are in-crate self-consistency (`second == first`, `got_scalar == got`, `out16 == out32[..16]`) plus 64-bit constants captured from the implementation's own output.
- Any wrong digest present when a constant was captured is pinned as correct. A legitimate change in case order or case set forces a re-capture with no independent check.
- The XOF parity check at `ffi_tweak.rs:1448` is now crate-vs-crate. For `len == 0` it may be a tautology if `compress_at(&[], t)` and the XOF reader share the newly named `xof0` kernels; I could not confirm that from the diff.
- Failure localisation is lost: the old messages named platform, count and lane; a fingerprint mismatch names none.

**Why it matters here**
These tests are the empirical check on the Rust dispatch glue: group partition, padded tails, serial remainders, u32 counter wrap and Merkle index/stride arithmetic.

**Minimal fix**
- Keep the goldens for speed, but retain one differential check per test against `blake3` / `ref_compress_at`, at least behind a CI-enabled feature.
- Alternatively, add a test that regenerates each golden from the reference implementation, so the constants are provably reference-derived.

## Open obligations that this diff cannot discharge

1. **Padded-tail length checks moved out of view** (`ffi_tweak.rs:422-428`, `746-753`).
   - The safe functions `x86_tweak_chain16_strided_tail` and `chain16_tail` dropped `assert!(rem > 0 && rem < W, …)` and the panicking `pad_in[..rem].write_copy_of_slice(init)` / `pad_ctrs[..rem].write_copy_of_slice(counters)`.
   - They now call `unsafe { crate::ffi_packed::padded_one_group::<16, 16, W>(init, out, …) }` and `padded_one_group_with_counters`. The new `// Sound:` comments no longer mention lengths.
   - Confirm the helpers check `init.len() == out.len()` (and `counters.len()`) and `<= W` with a hard `assert!`, not `debug_assert!`. If they do not, these safe wrappers allow an out-of-bounds stack read or write on mismatched slices.

2. **Window-size invariant now belongs to the caller** (`ffi_output.rs:443-456`).
   - `finalize_each_window` no longer does `which.chunks(FINALIZE_BATCH)` itself, but still uses `StackVec<u8, FINALIZE_BATCH>` and `u8::try_from(k).expect("window index < TABLE (128)")`.
   - Confirm `each::finalize_each` windows at `<= FINALIZE_BATCH` and that `StackVec::push` panics rather than writing unchecked for 129–256 entries.

3. **Platform now comes from the first hasher** (`ffi_output.rs:447`).
   - `h_chunk.first().map_or_else(Platform::detect, |h| h.platform())` replaces `Platform::detect()`. The first hasher's platform now drives `hash_many_rounded`, `finalize_staged_plain_by_blocks` and `output8/16` for every hasher in the window.
   - This is safe only if every `Hasher::platform()` value is always executable on the current CPU. Confirm no constructor, test hook or clone path can carry a platform above what `detect()` reports.

4. **Kernel renames `*_tweak_range0` → `*_xof0`** (`ffi_tweak.rs:230-233`, extern block around `1333-1336`).
   - The ABI `(start_ctr, groups, key, flags, out)` is unchanged, and the output width (`OUT` of 16 or 32) is not an explicit argument.
   - Confirm in the generator and Z3 driver partition that `xof0` writes exactly `OUT` bytes per lane as selected by `root_flags`, not 64-byte XOF blocks.
   - Confirm the verified-driver list was renamed too. Otherwise the equivalence proof covers a stale symbol.

5. **`crate::sme2::accept(kernel, svl)`** (six call sites).
   - It replaces `if svl == 16 { ran_kernel(..); true } else { false }`.
   - Confirm it is a pure refactor. A latch that permanently disables SME2 after a transient `TPIDR2_EL0` refusal would be a behaviour change.

## Reviewed and clean

- **`finalize_output_slots` and `finalize_each_window`:** removing the `w_chunk` indirection keeps slot-to-output indexing consistent. Classification depends on length and mode only, with no key-dependent branch. Taking `&mut [&mut Hasher]` rules out the duplicate-index aliasing the old `which: &[usize]` allowed.
- **`hash_packed_tweak_groups::<N, OUT>` call sites:** slice bounds match the old flattened form.
- **Closures calling `kernel` inside `unsafe {}`:** these are lexically covered by the enclosing block.
- **`X86_PAD8_MIN`, `X86_PAD16_MIN` and `for_each_output_group`:** these now re-export from `output_common`. The moved body is not in this partition, so I could not compare it with the deleted one.