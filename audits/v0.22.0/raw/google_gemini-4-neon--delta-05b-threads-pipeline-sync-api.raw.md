**No confirmed defects in this delta partition.**

### Summary of Surfaces Audited

1. **`threads/src/block.rs` (`PipelineBatch` sealing & `Prepared::as_part`)**:
   - Verified that `sealed::PipelineBatch` is crate-sealed (`pub(crate) mod sealed`) and only implemented for `'static`, immutable, move-address-stable backing types (`Batch<'static>`, `Part<'static>`, `OwnedBatch`, `Packed<N>`).
   - Verified `OwnedBatch::as_part` and `Packed::<N>::as_part` uphold `part_from_checked_slots` preconditions and preserve layout invariants.

2. **`threads/src/lib.rs` (`finalize_each`, `hash_many_multithreaded`, `hash_multithreaded`)**:
   - Audited the `unsafe` slice construction in `throughput::finalize_each<H: BorrowMut<Hasher>>`: `MaybeUninit<&mut blake3_servil_core::convenience::Hasher>` slots `0..n` are initialized from non-overlapping `h_chunk.iter_mut()` elements before `from_raw_parts_mut(..., n)`, with no aliasing or drop/unwind unsoundness.
   - Verified `hash_many_multithreaded` calls `batch.as_part()` once up front, eliminating any TOCTOU inconsistency from user-implemented `Prepared` types between length validation and dispatch.
   - Verified `hash_multithreaded` slice dispatch across all length and architecture thresholds.

3. **`threads/src/park.rs` (`wake_if_place_asleep_filtered`, `wake_one_filtered`, `has_other_awake`)**:
   - Verified all atomic accesses remain `SeqCst` via `SeqAtomicU64`.
   - Checked multi-word (`> 64` workers) indexing and masking in `has_other_awake` and `wake_one_of_filtered`, and verified `wake_one_of_filtered` bit clearing and retry behavior under concurrent wake races.

4. **`threads/src/pipeline.rs` & `threads/src/pipeline_wire.rs`**:
   - Audited replacement of `Cv::unset()` with `Option<Cv>` and `RoomValue::Empty` across initialization, raw-pointer worker writes (`addr_of_mut!((*values).whole).cast::<Option<Cv>>().add(piece_idx).write(Some(value))`), stack folding (`merge_pieces`, `push_piece`, `finish_pieces`, `fold_multi_cvs`), and room completion.
   - Verified `Pipeline::batch` with the sealed `PipelineBatch` bound, `Lent::drop` / `Pipeline::drop` fail-stop transitions (`crate::lanes::stop()`), and `ActionArg::decode` low-32-bit extraction (`clean as u32`).

5. **`threads/src/waker.rs` & `threads/src/sync.rs`**:
   - Audited the state-machine merge of `WRITING` and `WAKING` into `LOCKED` across `install_waker`, `clear`, and `wake_slow`; confirmed identical transition semantics, exclusive `UnsafeCell` access, `SeqCst` Dekker wake ordering, and `EndOnUnwind` fail-stop handling.
   - Verified `threads/src/sync.rs` preserves the compile-time `SeqCst`-only boundary (no `Ordering` export) for `finish_sync`, `park_sync`, and `waker_sync`.

6. **`threads/src/io.rs` & `threads/src/wrappers.rs`**:
   - Audited `copy_wide` page/stage-aligned capacity arithmetic for overflow across `length_hint` edge values (`0`, `8192`, `65536`, `1 MiB`, `u64::MAX`) on both `aarch64` and non-`aarch64`.
   - Verified `#[repr(transparent)]` `From`/`AsRef`/`AsMut` interop conversions and `Hasher::on_this_core` / `Hasher::update_reader` wrappers.