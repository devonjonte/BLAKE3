### Audit Summary (`add-02-threads-pipeline-io-api`)

Reviewed all changes in `threads/src/{action_ring,block,io,lib,park,pipeline,sync,wrappers}.rs`. No `Critical`, `High`, or `Medium` security or soundness defects were found: `Pipeline::scope` / `ScopedPipeline::lent` enforces lifetime invariance on both `'scope` and `'env`, arms `AbortIfLent` prior to recording borrowed pointers, and drains all in-flight worker tasks with release/acquire synchronization before returning; `action_ring.rs` preserves acquire-before-CAS ordering for `confine_ccx`; `PipeSlot` tier release via `slot.cap` preserves tier invariants; and `io.rs` (`copy_with_buf`, `hash_reader_mt`) and `hash_blocks_multithreaded` handle boundary, lying-hint, and error paths cleanly.

Two `Low`-severity contract/API defects were confirmed:

---

### Confirmed Defects

#### 1. `ScopedPipeline::owned` over-constrains `B: Send`, breaking forwarding from `Pipeline::owned`
- **Location:** `threads/src/pipeline.rs:2599-2605` (compare with `threads/src/pipeline.rs:1333`)
- **Primary-source quote:**
  ```rust
  impl<T, B: AsRef<[u8]> + Send + 'static, P> ScopedPipeline<'_, '_, T, B, P> {
      /// Forward to [`Pipeline::owned`].
      #[inline(always)]
      pub fn owned(&mut self, message: Message, owner: B) {
          self.pipe.owned(message, owner);
      }
  }
  ```
  Whereas `Pipeline::owned` only requires `B: AsRef<[u8]> + 'static` (`threads/src/pipeline.rs:1333`):
  ```rust
  impl<T, B: AsRef<[u8]> + 'static, P> Pipeline<T, B, P> {
  ```
- **Concrete trigger:** Construct a `Pipeline<u64, std::rc::Rc<[u8]>>` (allowed by `Pipeline::new` and usable with `Pipeline::owned`, since `Pipeline` is `!Send` when `B: !Send` and workers only read `&[u8]` without moving or dropping `B`), then enter `pipe.scope(|sp| { sp.owned(m, rc); })`. Compilation fails with `Rc<[u8]>: Send is not satisfied`, contradicting the documented forwarding contract. Because `ScopedPipeline` holds `&'scope mut Pipeline<T, B, P>`, it already inherits `Send` only when `B: Send`; the extra `+ Send` bound on `owned` provides no soundness benefit.
- **Severity:** `Low`
- **Recommended minimal fix:** Remove `+ Send` from the `impl` block at `threads/src/pipeline.rs:2599`:
  ```rust
  impl<T, B: AsRef<[u8]> + 'static, P> ScopedPipeline<'_, '_, T, B, P> {
  ```

---

#### 2. Crate-level abort documentation omits new `FailStopOnUnwind` aborts in `Pipeline::owned` and `Pipeline::batch`
- **Location:** `threads/src/lib.rs:209-221` (compare with `threads/src/pipeline.rs:1140-1147`, `1351`, `1384-1396`)
- **Primary-source quote:**
  `threads/src/lib.rs:210-218`:
  ```rust
  //! - Two breaches, since worker threads may be reading memory that the
  //!   unwinding would free: a [`Pipeline`](throughput::Pipeline) dropped
  //!   while its messages are still being hashed, and unwinding out of
  //!   [`Pipeline::scope`](throughput::Pipeline::scope) after submitting a
  //!   lent slice via [`ScopedPipeline::lent`](throughput::ScopedPipeline::lent).
  ```
  `threads/src/pipeline.rs:1142-1147`:
  ```rust
  /// Each call says what it refuses. Consistent with the crate's crash-only
  /// contract (`catch_unwind` recovery is unsupported), any panic inside caller
  /// code (`AsRef::as_ref`, `Prepared::as_batch`) or post-move validation
  /// (`assert_slots`) after `owned` or `batch` has moved into a raw slot
  /// terminates the process immediately via `fail_stop()` rather than unwinding
  /// into a half-initialized `Pipeline`.
  ```
- **Concrete trigger:** Calling `Pipeline::batch(msg, batch, digests)` with a mismatched `digests.len()` (failing `assert_slots`), or calling `Pipeline::owned(msg, owner)` where `owner.as_ref()` panics, now terminates the process via `FailStopOnUnwind` (`fail_stop()`) rather than unwinding. This is documented in `pipeline.rs`, but omitted from the crate-level list of abort conditions in `threads/src/lib.rs:209-221` (which still states there are only two caller breaches).
- **Severity:** `Low`
- **Recommended minimal fix:** Update the crate-level abort list in `threads/src/lib.rs:209-221` to include post-move panics in `Pipeline::owned` (`AsRef::as_ref`) and `Pipeline::batch` (`Prepared::as_batch` / `assert_slots`), matching `threads/src/pipeline.rs:1140-1147`.