# Delta audit: `delta-01c-core-lib-hasher-block` (`v0.21.0` → `72a02504`)

**Verdict: no Critical or High defect is confirmable from this partition.** I found one confirmed Low timing regression, one Medium contract-level hazard, and one Low test-oracle weakening, plus four obligations that depend on files outside this diff.

I worked only from the diff text. Line numbers are reconstructed from hunk headers (new-file side) and may be off by a line or two. `self_test.rs`, `platform.rs`, `neon_hybrid`, `many.rs`, `tree.rs` and the multithreaded crate are not in this partition; anything that depends on them is listed as an open obligation, not a confirmed defect.

## Confirmed findings

### F1. `Debug for Hash` is no longer constant-time in the digest bytes — Low

- **Where:** `src/lib.rs` ≈511–518: `for &b in &self.0 { write!(f, "{b:02x}")?; }`
- **What changed:** the deleted `Hash::to_hex` promised "no table is indexed by the hash and no branch is taken on it … (a hash may be a secret: a keyed hash's tag, a derived key)". The old `Debug` went through that encoder and made a single sink write.
- **Why it matters:** the new code uses `core::fmt::LowerHex for u8`. Its digit loop stops when the value reaches zero, so any byte below `0x10` emits one digit and takes the separate zero-padding path. Digit selection is also a range match (`0..=9` versus `10..=15`). Control flow and the sequence of calls into the caller's `fmt::Write` sink now depend on secret bytes.
- **Trigger:** `format!("{:?}", hash_with(Mode::Keyed(&k), m))`, or `{:?}` on a `DeriveKey` output. Bytes `0x0a` and `0xa0` take different paths.
- **Fix:** restore the branchless nibble encoder (`b'0' + n + ((n + 6) >> 4) * 39`) into a `[u8; 64]` stack buffer and emit it with one `write_str`.

### F2. Racing `initialize()` calls abort the process — Medium (documented, by design)

- **Where:** `src/lib.rs` ≈219–222: "Calling `initialize()` concurrently from two threads *before* initialization completes breaks this contract and immediately fails-stop". The same text is on `pub fn initialize` (≈903–907). The implementation is in `self_test::ensure`, which I have not seen.
- **Why it matters:** every hashing entry point panics until `initialize` has returned, so every consumer must call it. Two independent libraries that each call it lazily cannot share a lock, so a benign race in safe code becomes `SIGABRT`. v0.21.0 made the loser wait instead.
- **Trigger:** `thread::scope(|s| { s.spawn(initialize); s.spawn(initialize); })` on a cold process.
- **Fix:** make the loser run the self-test itself and store the identical result atomically. This needs no waiting and no syscalls, and is fork-safe. The fail-stop on a mismatch stays.

### F3. Independent test oracle replaced by self-pinned constants — Low

- **Where:** `src/hasher.rs` ≈1036–1038: `golden.check(0x90331ff856e8b392)` replaces `blake3::Hasher…set_input_offset(…).finalize_non_root()`. At ≈1152–1156 and ≈1192–1197, pinned hex replaces `blake3::hash(...)`.
- **Why it matters:** the non-zero-counter subtree path is now checked only against a 64-bit fold whose provenance cannot be audited. The test doc comments still say "Against official BLAKE3's hashes".
- **Portability:** `w => panic!("no fixed golden vector for width {w}")` fails on any test-capable target where `ROW.min(MAX_SIMD_DEGREE)` is neither 16 nor 32. The old test worked for any width. Whether such a target exists depends on `MAX_SIMD_DEGREE`, which is not in this diff.
- **Fix:** record how the constants were generated (official `blake3` version and command), or keep `blake3` as a dev-only differential oracle. Skip unknown widths instead of panicking.

## Open obligations (not confirmable here)

**O1. `Prepared` is now safe to implement (`src/block.rs` ≈464–476) — potentially High.** The deleted `PreparedSealed` contract had three invariants. `Part` enforces only the layout one. Determinism and address stability across moves are no longer anyone's obligation. The following must hold in `throughput::hash_many`, `TreeHasher::hash_many` and the multithreaded `Pipeline::batch`:
- **Single call:** `as_part()` is called exactly once per operation, and count, slot and pointer all come from that one `Part`. A test implementor that alternates between two differently sized `&[[u8; 64]]` via a `Cell<bool>` will expose any double call.
- **No pointer across a move:** no raw pointer taken from `as_part().bytes()` survives a move of the implementor. A test implementor is `struct Inline([[u8; 32]; 4])` returning `self.0[..].as_part()`.
- **Length check:** `hash_many_serial` (`src/lib.rs` ≈1489–1499) takes its count from `out.len()` and its data from `part`, so `many::hash_many_on` must still assert `out.len() == part.len()`.

**O2. Parallel unit tests against F2.** This delta adds `crate::initialize();` as the first line of about 15 `#[test]`s in `src/hasher.rs` (for example ≈838). libtest runs them on parallel threads. Unless `ensure()` is serialised under `cfg(test)`, the test binary aborts intermittently.

**O3. AArch64 `hash_serial_blocks_on` (`src/lib.rs` ≈1301–1309) and `hash_one_chunk_root_blocks_on` (≈875–881).**
- **Feature gating:** `hash_two_chunks_unrolled`, `compress_in_place_unrolled` and `hash_chunk_blocks::<true>` are now called unconditionally. Confirm they need no SHA-3 instructions. `prefetch_kernels` still gates on `sha3_detected()`, so hosts without SHA-3 exist.
- **Partial second chunk:** confirm `hash_two_chunks_unrolled` accepts lengths 1025..=2047, since it is passed `input.as_bytes()`.
- **Initialisation check:** the `Platform::detect()` call was removed here. Confirm no caller obtains its `platform` from `detect_unchecked()`.

**O4. `hash_xof` (`src/convenience.rs` ≈89–91).** `out.platform = base` hands the `OutputReader` an SME2 platform after the `Sme2Turn` is dropped. Confirm the reader takes its own turn and never touches the leased static workspace without it.

Hardening note: `feed`, `push` and `subtree_output` now silently assume a stream that starts at chunk 0, or an aligned subtree. `new_chunk(counter)` still accepts any counter, and `ones(counter)` over-merges if that assumption is broken. A `debug_assert!` would catch misuse.

## Checked and clean

- **`rounded_lanes`:** the rewrite matches the old table lookup for SSE4.1, AVX2, AVX-512 and wide AVX-512 at every count.
- **`from_blocks_with` guard:** the preflight runs before the guard, and `drop(write_message)` runs before `forget(guard)`, so both a writer panic and a writer-destructor panic reach `fail_stop`.
- **`Batch::as_part` inside the trait impl:** it resolves to the inherent method, so there is no recursion.
- **`Part::part` bounds:** the range assert makes the slot multiplications overflow-free.
- **Raw-slice helpers in `block.rs`:** these are pure refactors with unchanged lifetimes and provenance.
- **Two-chunk parent/root compression:** key as CV, counter 0, block length 64, `PARENT | ROOT`, and the truncated output are correct for BLAKE3.

## Verification TCB

This partition contains no spec, theorem or extraction files, so I have no TCB findings from it. `Debug for Hash`, the prefetch walkers and the fail-stop guard are outside any proof boundary and rest on tests alone.