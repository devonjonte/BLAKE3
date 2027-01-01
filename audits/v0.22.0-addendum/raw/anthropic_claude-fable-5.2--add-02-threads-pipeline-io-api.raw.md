# Audit result: `add-02-threads-pipeline-io-api` (`72a0250…` → `ab30e08…`)

**One confirmed defect (Medium) and one confirmed API inconsistency (Low).** I found no memory-safety defect in this partition from the diff alone, but the safety of the new safe `lent` rests on a helper that is not in the diff (see "Could not confirm").

Line numbers are post-image positions derived from the hunk headers (±2).

## 1. Formal-verification TCB

No TCB file is touched in this partition (`docs/verification-scorecard.md`, `tools/verify/**`, `spec/lean/**`, `tools/gen_*.py`), so there are no TCB defects to report here.

One thing to check outside this partition: the delta adds four public entry points in `threads/`, all outside the proof boundary. They are `throughput::hash_reader_multithreaded`, `throughput::hash_blocks_multithreaded`, `Hasher::update_reader_with_buf`, and `Pipeline::scope` / `ScopedPipeline::lent`. The last one replaces an `unsafe fn` with a safe API, so its soundness argument now sits entirely in unverified Rust. The scorecard should list it as unverified rather than let it inherit a "verified API" label.

## 2. Confirmed defects

### D-1 (Medium): "bytes given two ways" panic now orphans the message slot

**Location:** `threads/src/pipeline.rs` ≈2115–2119 (`require_uncommitted`). Callers: `owned` ≈1345, `batch` ≈1378–1379, `submit_lent` (first two statements).

**Quote (post-image; the deleted line is the defect):**
```rust
SlotKind::OpenShort { .. } | SlotKind::OpenShortDispatched { .. } | SlotKind::OpenRooms { .. } => {
-    self.abort_slot(s);
     panic!("bytes given two ways: Message already has committed room bytes")
}
```
Each caller consumes the token first:
```rust
let s = message.take_for(self.id) as usize;
self.require_uncommitted(s);
```

**Why it is wrong:** `take_for` consumes the `Message` by value. After the panic no token names slot `s`, and the slot stays in `OpenShort*` / `OpenRooms` with `open_messages` still counting it and any Room credit still held. The base text (deleted in this delta) described exactly this state for another Pipeline's slot as "open with no `Message` left to name it… good only for dropping". The delta now produces that state in the Pipeline's own slot.

The new comment in `submit_lent` says validation panics "unwind cleanly without tripping `AbortIfLent`", and `ScopedPipeline::lent` documents this as an ordinary `# Panics` case. The result neither recovers (as the #465 behaviour did) nor fail-stops (as the new crash-only wording implies). It leaves a live Pipeline that silently stalls.

**Trigger** (`Limits { messages: 1, rooms: 1 }`):
```rust
let mut m = block_on(p.message(1, None));
let mut room = block_on(p.room());
p.commit(&mut m, &mut room, 10);
p.owned(m, vec![0u8; 8]);        // or p.batch(m, ..) / sp.lent(m, ..): panics
```
If the Pipeline outlives the unwind, the next `block_on(p.message(..))` never resolves and the room credit is never returned. The Pipeline survives in several realistic setups:
- it is borrowed into a `std::thread::scope` thread;
- it sits behind a non-poisoning mutex;
- it is owned by an executor that catches task panics (tokio does).

The crate's own advice is to keep one Pipeline alive across requests, which makes this a permanent stall of the hashing path.

**Fix (either):**
- Restore `self.abort_slot(s);` before the `panic!`. This is safe for all three callers because nothing has been written to `owners` / `batches` and `lent_active` is not yet armed.
- If crash-only is the intent, call `fail_stop()` there instead, and change the `submit_lent` comment and the `lent` `# Panics` section to say so.

Add a regression test: commit, then `owned` under `catch_unwind`, then assert that `message()` resolves and `Event::Aborted` is delivered.

### D-2 (Low): `ScopedPipeline::owned` has a stricter bound than `Pipeline::owned`

**Location:** `threads/src/pipeline.rs` ≈2599 versus ≈1333.

**Quote:**
```rust
impl<T, B: AsRef<[u8]> + Send + 'static, P> ScopedPipeline<'_, '_, T, B, P> { /// Forward to [`Pipeline::owned`].
impl<T, B: AsRef<[u8]> + 'static, P> Pipeline<T, B, P> {                      // owned()
```

**Trigger:** with `Pipeline<u64, Rc<[u8]>>`, `p.owned(m, rc)` compiles but `p.scope(|sp| sp.owned(m, rc))` does not. Because `scope` holds the only `&mut Pipeline`, a non-`Send` owner cannot be mixed with `lent` inside one scope at all.

**Fix:** drop `+ Send` so the forwarder matches its target.

## 3. Intentional behaviour changes that need sign-off

These are documented in the delta, so I am not counting them as defects.

- **`Pipeline::batch` shape mismatch now aborts the process** (≈1383–1394). `assert_slots(part.bytes(), msg_len, slot_len, count)` now runs under `FailStopOnUnwind`, after the batch is moved into the slot. A wrong `digests.len()` was a recoverable panic with slot cleanup on the base; it is now a `fail_stop()`. The TOCTOU justification is weak because `PipelineBatch` is sealed and `as_batch` is crate-controlled. A lower-impact option is to do the length check before the move and keep only the pointer capture after it.
- **`Pipeline::owned`: a panicking `AsRef::as_ref` now aborts** (≈1351–1358). Same pattern.
- **Crate docs may be stale.** The `lib.rs` list still says "Two breaches" stop the process. The two cases above add more; check that the list (outside the shown hunk) mentions them.
- **`Lent` is removed in favour of synchronous `scope`.** Zero-copy lending can no longer span an `.await`, and `drain_lent_work` runs `block_on` on the calling thread. This is a functional regression for async servers, not a soundness issue.

## 4. Could not confirm from the diff

These depend on code outside the partition. Each needs a source check or the test named.

- **`hash_blocks_multithreaded` may hash padding** (`lib.rs` ≈818). The large-input path calls `hash_in(.., input.as_bytes())`. If `Blocks::as_bytes()` returns the whole zero-padded block storage rather than `[..len]`, every input ≥ 512 KiB whose length is not a multiple of 64 gets the wrong digest. The doctest only covers `len = 32`, which takes the short path. Add a test at `MIN_SPLIT_LEN + 1` in all three modes against `hash_blocks`.
- **Soundness of safe `lent` depends on `drain_lent_work`** (`publish_open` plus `has_in_flight_work`). With `Lent` gone there is no second line of defence. These cases need explicit tests, ideally under shuttle and Miri:
  - a short lent member in a partly filled group on a one-thread pool;
  - a lent slice submitted when `register()` returned `None`;
  - a full event ring at drain time;
  - an open room-stream message coexisting with the scope (this must not deadlock the drain).
- **Adaptive plan for `PipelineBatch` may never learn** (≈1427). `Plan::new(PlaceKind::PipelineBatch, work_bytes, 1).near()` is now dropped without `done()`, and `in_flight` is fixed at 1. If `done()` was the only feedback path, this kind is stuck on its default. If `Plan::new` does global accounting, it leaks.
- **`PipeSlot::release` tiering** now uses `slot.cap`. Confirm that `alloc_slot` stores the tier-rounded capacity, so a slot goes back to the tier that `acquire`'s best-fit search expects.
- **Fork child returning normally from `scope`.** The docs cover only unwind and drop. Confirm that `poll_wait` panics (and therefore stops) in the child rather than parking forever.
- **Windows x64 paths** (`take_one_win`, `set_room_bytes`, `wake_one_any`). The ticket protocol matches `take_one`: fields are read before the CAS and `claimed` is monotonic, so a torn read cannot win. The consumers of `confine_ccx` and the places code are not in this partition.

## 5. Reviewed, no issue found

- **`Pipeline::scope` lifetime model.** `'env` is a generic parameter of the call and so outlives it. `'scope` is higher-ranked and invariant, so the handle cannot be stashed or swapped. The nested scope drains on `self` before returning. An inner unwind trips the outer `AbortIfLent`. `lent_active` is armed before any pointer is recorded. The `Relaxed` accesses are same-thread or ordered by a scoped-thread join. The return value `R` cannot name `'scope`.
- **`hash_reader_mt`.** A lying hint only selects the path. The error path aborts the message and waits for its event before dropping the Pipeline. A reader panic with work in flight stops the process, as documented. The unhinted promotion (64 KiB → 512 KiB → 2 MiB) hashes every byte exactly once.
- **`copy_with_buf`.** Bytes are hashed before the error is returned, and the empty-buffer assert is correct.
- **`batch` aliasing.** Pointers are taken from the post-move heap slot, and `hold.0` and `hold.1` are disjoint borrows.
- **`action_ring`.** The `Action` layout stays at 24 bytes, and the publish/claim orderings are unchanged.