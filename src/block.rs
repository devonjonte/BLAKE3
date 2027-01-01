//! The calls' input: [`Block`]s, 64 bytes each on a 64-byte boundary, and
//! [`Batch`], the batch calls' block-aligned input, which holds messages of one
//! length in them with every byte past each message zero (BLAKE3 #146,
//! BLAKE3 #205). Heap-allocated owning batches (`OwnedBatch::new`, `Packed<N>`) live
//! in `blake3-servil-multithreaded`; `blake3-servil-core` stays strictly `#![no_std]` with
//! zero `alloc`.

use crate::BLOCK_LEN;

/// 64 bytes on a 64-byte boundary: the unit the calls read, so every
/// message starts on a cache line. A [`Batch`] holds its messages in
/// blocks, each message starting a block and taking whole blocks (one for
/// an empty message).
///
/// # Trait implementations
///
/// - `Clone` duplicates all 64 bytes in another aligned block.
/// - `Copy` preserves every byte, including any padding of a message within
///   the block.
/// - `Debug` prints every byte in hexadecimal, including message padding.
/// - `Eq` treats blocks as equal exactly when their byte arrays agree.
/// - `PartialEq` compares all contents as ordinary byte arrays, without a
///   constant-time guarantee.
#[repr(C, align(64))]
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct Block(pub [u8; BLOCK_LEN]);

impl Block {
    /// A block of zeros.
    pub const ZERO: Block = Block([0; BLOCK_LEN]);

    /// Reinterpret `blocks` as its `blocks.len() * BLOCK_LEN` contiguous bytes.
    #[inline(always)]
    fn blocks_as_bytes_raw(blocks: &[Block]) -> &[u8] {
        // Sound: a Block is 64 bytes with no padding, and u8 needs no alignment.
        unsafe { core::slice::from_raw_parts(blocks.as_ptr().cast(), blocks.len() * BLOCK_LEN) }
    }

    /// Reinterpret `blocks` as its `blocks.len() * BLOCK_LEN` contiguous mutable bytes.
    #[inline(always)]
    fn blocks_as_bytes_mut_raw(blocks: &mut [Block]) -> &mut [u8] {
        // Sound: as in `blocks_as_bytes_raw`, and the borrow is exclusive.
        unsafe { core::slice::from_raw_parts_mut(blocks.as_mut_ptr().cast(), blocks.len() * BLOCK_LEN) }
    }

    /// Alignment offset of `bytes` to a `BLOCK_LEN` (64-byte) boundary.
    #[inline(always)]
    fn bytes_align_offset(bytes: &[u8]) -> usize {
        bytes.as_ptr().align_offset(BLOCK_LEN)
    }

    /// Reinterpret a 64-byte-aligned whole-block slice `bytes` as `&[Block]`.
    ///
    /// # Safety
    /// `bytes.as_ptr()` must be 64-byte aligned and `bytes.len()` must be a
    /// multiple of `BLOCK_LEN`.
    #[inline(always)]
    unsafe fn bytes_as_blocks_raw(bytes: &[u8]) -> &[Block] {
        // Sound: caller checked 64-byte alignment and whole-block length; Block has no padding.
        unsafe { core::slice::from_raw_parts(bytes.as_ptr().cast(), bytes.len() / BLOCK_LEN) }
    }

    /// The blocks' bytes, in order.
    pub fn bytes(blocks: &[Block]) -> &[u8] {
        Self::blocks_as_bytes_raw(blocks)
    }

    /// The blocks' bytes, in order, for writing.
    pub fn bytes_mut(blocks: &mut [Block]) -> &mut [u8] {
        Self::blocks_as_bytes_mut_raw(blocks)
    }

    /// `bytes` as blocks, without a copy, when they start on a 64-byte
    /// boundary and are whole blocks (bytes already in place, such as a
    /// mapped file's records), or are empty: `None` otherwise.
    pub fn from_bytes(bytes: &[u8]) -> Option<&[Block]> {
        // An empty slice's pointer says nothing of placement.
        if bytes.is_empty() {
            return Some(&[]);
        }
        if Self::bytes_align_offset(bytes) != 0 || bytes.len() % BLOCK_LEN != 0 {
            return None;
        }
        // Sound: aligned and whole blocks, just checked; Block has no padding.
        Some(unsafe { Self::bytes_as_blocks_raw(bytes) })
    }
}

impl core::fmt::Debug for Block {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "Block({:02x?})", &self.0[..])
    }
}

/// The blocks each message of `message_len` bytes takes: its bytes in
/// whole blocks, one for an empty message.
#[inline]
pub(crate) fn blocks_per(message_len: usize) -> usize {
    message_len.div_ceil(BLOCK_LEN).max(1)
}

/// One message borrowed in 64-byte-aligned [`Block`]s, with every byte past
/// `len` in its final block guaranteed zero (or empty when `len == 0`).
///
/// The single-message counterpart to [`Batch`]: enforces 64-byte alignment,
/// length bounds, and zero-padded final-block tails at construction time so
/// [`hash_blocks`](crate::throughput::hash_blocks),
/// [`hash_each`](crate::throughput::hash_each), and
/// `hash_each_multithreaded` read every block directly in place without
/// stack-allocating or copying partial tails.
///
/// Construct with:
/// - `Blocks::from(&blocks[..])` for whole-block messages (zero checks, zero copy),
/// - [`Blocks::from_mut`] for arbitrary lengths in caller-owned mutable `[Block]`
///   storage (zeros at most 63 trailing bytes in place),
/// - [`Blocks::from_zero_padded`] or [`Blocks::from_bytes_zero_padded`] for
///   read-only zero-padded memory (such as OS-zeroed `mmap` pages).
///
/// ```
/// # blake3_servil_core::initialize();
/// use blake3_servil_core::{Mode, convenience, throughput::{self, Block, Blocks}};
/// let mut storage = [Block([0xff; 64]); 2];
/// Block::bytes_mut(&mut storage)[..100].fill(7);
/// let input = Blocks::from_mut(&mut storage, 100);
/// assert_eq!(throughput::hash_blocks(Mode::Plain, input), convenience::hash(&[7u8; 100]));
/// ```
///
/// # Trait implementations
///
/// - `Clone` copies the read-only borrow and byte length without copying blocks.
/// - `Copy` preserves the read-only borrow and byte length.
/// - `Debug` prints the message length and active block count.
/// - `Eq` treats values as equal when their active blocks and byte lengths match.
/// - `From` borrows a whole-block slice `&'a [Block]` with length `blocks.len() * 64`.
/// - `PartialEq` compares active blocks and byte length without a constant-time guarantee.
/// - `Send` shares read-only borrows across threads (equivalent to `&'a [Block]`).
/// - `Sync` allows concurrent read-only access across threads (equivalent to `&'a [Block]`).
#[derive(Clone, Copy)]
pub struct Blocks<'a> {
    ptr: core::ptr::NonNull<Block>,
    len: usize,
    _borrow: core::marker::PhantomData<&'a [Block]>,
}

// Sound: `Blocks<'a>` holds only a shared read-only borrow of `'a [Block]`
// (`Block` is `Send + Sync`) and a byte length; it has no interior mutability.
unsafe impl Send for Blocks<'_> {}
// Sound: `Blocks<'a>` provides only shared read-only access to `'a [Block]`.
unsafe impl Sync for Blocks<'_> {}

impl PartialEq for Blocks<'_> {
    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.len == other.len && self.blocks() == other.blocks()
    }
}

impl Eq for Blocks<'_> {}

impl<'a> Blocks<'a> {
    /// An empty message (`0` bytes, `0` blocks).
    pub const EMPTY: Blocks<'static> = Blocks { ptr: core::ptr::NonNull::dangling(), len: 0, _borrow: core::marker::PhantomData };

    #[inline(always)]
    fn from_parts(blocks: &'a [Block], len: usize) -> Self {
        let used = len.div_ceil(BLOCK_LEN);
        assert!(used <= blocks.len(), "blocks slice shorter than required block count");
        let ptr = if used == 0 {
            core::ptr::NonNull::dangling()
        } else {
            // Sound: `&blocks[..used]` is non-empty (`used > 0`) so its slice pointer is
            // non-null, 64-byte aligned, and retains full provenance for all `used` `Block`s
            // across lifetime `'a` (unlike `&blocks[0]`, which would narrow provenance to 1 block).
            core::ptr::NonNull::from(&blocks[..used]).cast::<Block>()
        };
        Blocks { ptr, len, _borrow: core::marker::PhantomData }
    }

    /// Prepare a `len`-byte message in `blocks` in place: panics if `len`
    /// exceeds `blocks.len() * 64`, slices to `len.div_ceil(64)` blocks, and
    /// zeros the trailing bytes past `len` in the final block (at most 63 bytes).
    #[inline]
    pub fn from_mut(blocks: &'a mut [Block], len: usize) -> Self {
        let cap = blocks.len().saturating_mul(BLOCK_LEN);
        assert!(len <= cap, "message length {len} exceeds {} block bytes", cap);
        let used = len.div_ceil(BLOCK_LEN);
        let rem = len % BLOCK_LEN;
        if rem != 0 {
            blocks[used - 1].0[rem..].fill(0);
        }
        Self::from_parts(&blocks[..used], len)
    }

    /// Copy `src` into `blocks` in a single pass and zero-pad the final block:
    /// panics if `src.len()` exceeds `blocks.len() * 64`, copies any full
    /// 64-byte blocks, and writes any partial trailing block (`1..=63` bytes)
    /// zero-padded in aligned 16-byte stores on x86-64 (avoiding overlapping
    /// tail stores that trigger store-to-load forwarding stalls when the
    /// blocks are hashed immediately).
    #[inline(always)]
    pub fn copy_from_slice(blocks: &'a mut [Block], src: &[u8]) -> Self {
        let len = src.len();
        let cap = blocks.len().saturating_mul(BLOCK_LEN);
        assert!(len <= cap, "message length {len} exceeds {} block bytes", cap);
        let full = len / BLOCK_LEN;
        let rem = len % BLOCK_LEN;
        if rem == 0 {
            if full != 0 {
                Block::bytes_mut(&mut blocks[..full]).copy_from_slice(src);
            }
            return Self::from_parts(&blocks[..full], len);
        }
        let full_bytes = len.saturating_sub(rem);
        if full != 0 {
            Block::bytes_mut(&mut blocks[..full]).copy_from_slice(&src[..full_bytes]);
        }
        let tail = &src[full_bytes..];
        #[cfg(all(target_arch = "x86_64", not(blake3_api_verify)))]
        crate::chunk_root::pad_block_bytes(&mut blocks[full].0, tail);
        #[cfg(not(all(target_arch = "x86_64", not(blake3_api_verify))))]
        {
            blocks[full].0[..rem].copy_from_slice(tail);
            blocks[full].0[rem..].fill(0);
        }
        Self::from_parts(&blocks[..len.div_ceil(BLOCK_LEN)], len)
    }

    /// Borrow a `len`-byte message from read-only `blocks` without copying,
    /// returning `None` if `len` exceeds `blocks.len() * 64` or any trailing
    /// byte past `len` in the final block is non-zero.
    #[inline]
    pub fn from_zero_padded(blocks: &'a [Block], len: usize) -> Option<Self> {
        if len > blocks.len().saturating_mul(BLOCK_LEN) {
            return None;
        }
        let used = len.div_ceil(BLOCK_LEN);
        let rem = len % BLOCK_LEN;
        if rem != 0 && blocks[used - 1].0[rem..].iter().any(|&b| b != 0) {
            return None;
        }
        Some(Self::from_parts(&blocks[..used], len))
    }

    /// Borrow a `len`-byte message from read-only 64-byte-aligned `bytes`
    /// (such as an OS-zeroed `mmap` page) without copying, returning `None` if
    /// `bytes` is misaligned, too short to cover `len.next_multiple_of(64)`
    /// bytes, or has any non-zero trailing byte past `len` in the final block.
    ///
    /// For `len == 0`, returns `Some(Blocks::EMPTY)` regardless of `bytes`'s
    /// alignment or length (matching [`Block::from_bytes`]).
    #[inline]
    pub fn from_bytes_zero_padded(bytes: &'a [u8], len: usize) -> Option<Self> {
        if len == 0 {
            return Some(Self::from_parts(&[], 0));
        }
        let used_bytes = len.checked_next_multiple_of(BLOCK_LEN)?;
        let covered = bytes.get(..used_bytes)?;
        let blocks = Block::from_bytes(covered)?;
        Self::from_zero_padded(blocks, len)
    }

    /// Construct from already-validated zero-padded `blocks` and `len` (used
    /// internally by [`Batch`], which upholds the exact same zero-padding
    /// invariant).
    #[inline]
    pub(crate) fn from_trusted_slot(blocks: &'a [Block], len: usize) -> Self {
        let used = len.div_ceil(BLOCK_LEN);
        assert!(used <= blocks.len(), "trusted slot length exceeds block count");
        // Debug-only: O(64) tail-zero scan verifying the trusted slot's
        // construction-time padding invariant.
        debug_assert!(len % BLOCK_LEN == 0 || blocks[used - 1].0[len % BLOCK_LEN..].iter().all(|&b| b == 0));
        Self::from_parts(&blocks[..used], len)
    }

    /// Recover the borrowed `&'a [Block]` slice from `ptr` and `count`.
    ///
    /// # Safety
    /// `ptr` must point to at least `count` initialized, 64-byte-aligned
    /// `Block`s valid for `'a`.
    #[inline(always)]
    unsafe fn nonnull_as_blocks_raw(ptr: core::ptr::NonNull<Block>, count: usize) -> &'a [Block] {
        // Sound: caller upholds `ptr` validity and alignment for `count` blocks over `'a`.
        unsafe { core::slice::from_raw_parts(ptr.as_ptr().cast_const(), count) }
    }

    /// The active 64-byte-aligned blocks covering this message (`len.div_ceil(64)` blocks).
    #[inline(always)]
    pub fn blocks(&self) -> &'a [Block] {
        let count = self.len.div_ceil(BLOCK_LEN);
        if count == 0 {
            return &[];
        }
        // Sound: `from_parts` initialized `self.ptr` from a valid `&'a [Block]`
        // of at least `count` aligned `Block`s (`count == self.len.div_ceil(64)`).
        unsafe { Self::nonnull_as_blocks_raw(self.ptr, count) }
    }

    /// The message length in bytes.
    #[inline(always)]
    pub fn len(&self) -> usize {
        self.len
    }

    /// Whether the message is empty (`len() == 0`).
    #[inline(always)]
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// The message's exact `len()` bytes.
    #[inline(always)]
    pub fn as_bytes(&self) -> &'a [u8] {
        &Block::bytes(self.blocks())[..self.len]
    }

    /// The zero-padded final 64-byte block (or `&Block::ZERO.0` when empty).
    #[inline(always)]
    pub(crate) fn last_block_padded(&self) -> &'a [u8; BLOCK_LEN] {
        match self.blocks().last() {
            Some(block) => &block.0,
            None => &Block::ZERO.0,
        }
    }

    /// Split a single-chunk (`<= 1024 B`) message into its whole prefix blocks,
    /// its zero-padded final 64-byte block, and the final block's active byte
    /// count (`0..=64`).
    #[inline(always)]
    pub(crate) fn split_last_block(&self) -> (&'a [[u8; BLOCK_LEN]], &'a [u8; BLOCK_LEN], u8) {
        if self.len == 0 {
            return (&[], &Block::ZERO.0, 0);
        }
        let prefix_count = (self.len - 1) / BLOCK_LEN;
        let tail_len = (self.len - prefix_count * BLOCK_LEN) as u8;
        let base: *const [u8; BLOCK_LEN] = self.ptr.as_ptr().cast();
        // Sound: `self.len > 0` implies `prefix_count + 1 == self.len.div_ceil(64)`
        // valid, 64-byte-aligned `Block`s live at `self.ptr` for lifetime `'a`,
        // and `Block` is `#[repr(C, align(64))]` wrapping `[u8; 64]`.
        unsafe { (core::slice::from_raw_parts(base, prefix_count), &*base.add(prefix_count), tail_len) }
    }

    /// Slice from whole chunk `chunk_index` onward, preserving 64-byte
    /// alignment and trailing zero padding.
    #[inline(always)]
    pub(crate) fn chunk_tail(&self, chunk_index: usize) -> Self {
        let chunk_blocks = chunk_index * (crate::CHUNK_LEN / BLOCK_LEN);
        let chunk_bytes = chunk_index * crate::CHUNK_LEN;
        Self::from_parts(&self.blocks()[chunk_blocks..], self.len - chunk_bytes)
    }
}

impl<'a> From<&'a [Block]> for Blocks<'a> {
    #[inline]
    fn from(blocks: &'a [Block]) -> Self {
        let len = blocks.len().checked_mul(BLOCK_LEN).expect("block slice length overflow");
        Self::from_parts(blocks, len)
    }
}

impl core::fmt::Debug for Blocks<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Blocks").field("len", &self.len).field("blocks", &self.blocks().len()).finish()
    }
}

/// Messages of one length borrowed in place: the sole kernel-facing batch
/// representation in `blake3-servil-core`.
///
/// Holds either 64-byte-aligned whole-[`Block`] slots (each message starting a
/// block, with every byte past each nonempty message's end zero) or tightly
/// packed `16`- / `32`- / `64`-byte message slots (via `Prepared` on
/// `&[[u8; 16]]`, `&[[u8; 32]]`, `&[[u8; 64]]`, or `Packed<N>`).
///
/// Construct with [`Batch::from_blocks`] when messages already fill whole
/// 64-byte blocks (such as a Merkle layer's 64-byte parent pairs or fixed-size
/// records), [`Batch::from_blocks_with`] for arbitrary message lengths in
/// caller-owned mutable `[Block]` storage with zero heap allocation, or narrow
/// any batch to a subrange with [`Batch::part`].
///
/// ```
/// # blake3_servil_core::initialize();
/// use blake3_servil_core::{Mode, convenience, throughput::{self, Batch, Block}};
/// let mut storage = [Block::ZERO; 6]; // 3 messages of 100 B (2 blocks each)
/// let batch = Batch::from_blocks_with(&mut storage, 100, |i, msg| msg.fill(i as u8));
/// let mut out = [[0u8; 32]; 3];
/// throughput::hash_many(Mode::Plain, &batch, &mut out);
/// assert_eq!(out[2], *convenience::hash(&[2u8; 100]).as_bytes());
/// ```
///
/// # Trait implementations
///
/// - `Clone` copies the read-only borrow, message length, and slot stride
///   without copying bytes.
/// - `Copy` preserves the read-only borrow, message length, and slot stride.
/// - `Prepared` returns `self`.
#[derive(Clone, Copy)]
pub struct Batch<'a> {
    bytes: &'a [u8],
    message_len: usize,
    slot: usize,
}

#[inline]
fn batch_slot_bytes(blocks_len: usize, message_len: usize) -> usize {
    let slot = message_len.checked_next_multiple_of(BLOCK_LEN).expect("batch slot overflow").max(BLOCK_LEN);
    let per = slot / BLOCK_LEN;
    assert!(blocks_len % per == 0, "{blocks_len} blocks hold no whole number of {message_len}-byte messages");
    slot
}

impl<'a> Batch<'a> {
    /// The messages of `message_len` bytes that `blocks` holds, borrowed
    /// with no copy, where they fill their blocks: `message_len` a
    /// multiple of 64 (no byte past a message's end to keep zero; an empty
    /// message's block, which hashing ignores, counts as one), and `blocks`
    /// a whole number of messages (checked here in every build).
    #[inline]
    pub fn from_blocks(blocks: &'a [Block], message_len: usize) -> Self {
        assert!(
            message_len % BLOCK_LEN == 0,
            "Batch::from_blocks takes messages that fill their blocks, not {message_len} B (use Batch::from_blocks_with for arbitrary lengths)"
        );
        let slot = batch_slot_bytes(blocks.len(), message_len);
        Batch { bytes: Block::bytes(blocks), message_len, slot }
    }

    /// Initialize `blocks` in place as a batch of `message_len`-byte messages
    /// with zero allocation: zeroes every trailing padding byte past
    /// `message_len` in each nonempty message's slot (for zero-length messages,
    /// each logical slot retains its original bytes, which empty-message
    /// hashing ignores) and calls `write_message(i, msg)` with only message
    /// `i`'s `message_len` bytes so padding bytes can never be left nonzero.
    ///
    /// Panics if `message_len` overflows a whole-block slot length or `blocks`
    /// does not hold a whole number of slots (validated before mutating
    /// `blocks`). Any panic once `blocks` begins being mutated — including a
    /// panic inside `write_message` or its destructor — terminates the process
    /// immediately via `fail_stop` even under `panic = "unwind"`.
    #[inline]
    pub fn from_blocks_with(blocks: &'a mut [Block], message_len: usize, mut write_message: impl FnMut(usize, &mut [u8])) -> Self {
        let slot = batch_slot_bytes(blocks.len(), message_len);
        let guard = crate::self_test::Failed;
        for (i, slot_bytes) in Block::bytes_mut(blocks).chunks_exact_mut(slot).enumerate() {
            let (msg, pad) = slot_bytes.split_at_mut(message_len);
            if message_len > 0 {
                pad.fill(0);
            }
            write_message(i, msg);
        }
        drop(write_message);
        core::mem::forget(guard);
        Batch { bytes: Block::bytes(blocks), message_len, slot }
    }

    /// For the crate's own tests: `blocks` as a batch of `message_len`-byte
    /// messages in place, checking trailing zero padding.
    #[cfg(test)]
    pub(crate) fn in_place(blocks: &'a [Block], message_len: usize) -> Self {
        let slot = batch_slot_bytes(blocks.len(), message_len);
        let bytes = Block::bytes(blocks);
        assert!(
            bytes.chunks_exact(slot).all(|s| message_len == 0 || s[message_len..].iter().all(|&b| b == 0)),
            "a test's batch has a nonzero byte past a message"
        );
        Batch { bytes, message_len, slot }
    }

    /// The complete physical storage of this batch, including any trailing
    /// zero padding past `message_len()`. Consecutive messages begin
    /// `self.slot()` bytes apart; address alignment depends on the underlying
    /// storage (64-byte-aligned for [`Batch::from_blocks`] /
    /// [`Batch::from_blocks_with`], element-aligned for packed `&[[u8; N]]`
    /// slices).
    ///
    /// Note that a batch of zero-length messages (`message_len() == 0`) can
    /// still be non-empty (`len() > 0`): each empty message occupies one
    /// logical slot whose stored bytes are ignored by empty-message hashing.
    #[inline]
    pub fn bytes(&self) -> &'a [u8] {
        self.bytes
    }

    /// Each message's length in bytes.
    #[inline]
    pub fn message_len(&self) -> usize {
        self.message_len
    }

    /// The byte stride from one message slot to the next.
    #[inline]
    pub fn slot(&self) -> usize {
        self.slot
    }

    /// Number of messages in this batch.
    #[inline]
    pub fn len(&self) -> usize {
        self.bytes.len() / self.slot
    }

    /// Whether this batch holds zero messages.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.bytes.is_empty()
    }

    /// Narrow this view to the message range `messages`.
    ///
    /// Panics if `messages` is inverted or extends past `self.len()`.
    #[inline]
    pub fn part(&self, messages: core::ops::Range<usize>) -> Batch<'a> {
        let slot = self.slot;
        assert!(messages.start <= messages.end && messages.end <= self.bytes.len() / slot, "the part {messages:?} lies within the batch");
        Batch { bytes: &self.bytes[messages.start * slot..messages.end * slot], message_len: self.message_len, slot }
    }

    /// Reconstruct a checked `Batch` from raw bytes, message length, and slot
    /// width previously obtained from a validated batch (such as
    /// `blake3-servil-multithreaded`'s worker tasks; BLAKE3 #458). Exposed
    /// cross-crate only through `crate::__private::batch_from_checked_slots`.
    ///
    /// Slot geometry (`slot > 0`, `slot == blocks_per(message_len) * BLOCK_LEN`
    /// or tightly packed `slot == message_len ∈ {16, 32}`, and
    /// `bytes.len() % slot == 0`) is unconditionally checked in every build and
    /// panics on invalid geometry before constructing the `Batch`.
    ///
    /// # Safety
    ///
    /// Whenever `bytes` is non-empty, `message_len > 0`, and `slot != message_len`
    /// (block-padded slots), every trailing padding byte
    /// `slot_bytes[message_len..slot]` in every slot of `bytes` must be zero.
    /// (For empty `bytes`, `message_len == 0`, or tightly packed `16`/`32`-byte
    /// slots, this padding obligation holds vacuously.)
    #[inline]
    pub(crate) unsafe fn from_checked_slots(bytes: &'a [u8], message_len: usize, slot: usize) -> Self {
        let valid_layout = (blocks_per(message_len).checked_mul(BLOCK_LEN) == Some(slot)) || (slot == message_len && matches!(message_len, 16 | 32));
        assert!(slot > 0 && valid_layout && bytes.len() % slot == 0, "checked batch must hold whole valid slots");
        Batch { bytes, message_len, slot }
    }

    /// Safe test-only constructor that checks both slot geometry and trailing
    /// zero padding in every build so unit tests do not need `unsafe`.
    #[cfg(test)]
    pub(crate) fn from_test_slots(bytes: &'a [u8], message_len: usize, slot: usize) -> Self {
        let valid_layout = (blocks_per(message_len).checked_mul(BLOCK_LEN) == Some(slot)) || (slot == message_len && matches!(message_len, 16 | 32));
        assert!(slot > 0 && valid_layout && bytes.len() % slot == 0, "a slot is whole blocks or a packed message");
        assert!(
            message_len % BLOCK_LEN == 0 || slot == message_len || bytes.chunks_exact(slot).all(|s| s[message_len..].iter().all(|&b| b == 0)),
            "every slot's bytes past its message are zero"
        );
        Batch { bytes, message_len, slot }
    }
}

/// A batch of messages ready to borrow as a checked [`Batch`] view for
/// [`hash_many`](crate::throughput::hash_many) and
/// [`TreeHasher::hash_many`](crate::throughput::TreeHasher::hash_many).
///
/// [`Batch`] borrows aligned [`Block`] storage or a checked subrange for
/// messages of any single length; borrowed `&[[u8; N]]` slices (`N` = 16, 32,
/// or 64) hold fixed-width messages end to end; and
/// `blake3-servil-multithreaded` implements `Prepared` for its owning
/// `OwnedBatch` and `Packed<N>` types. Because every implementor can only
/// return a checked [`Batch`], this trait is completely safe to implement.
pub trait Prepared {
    /// Borrow this batch as a checked [`Batch`] view.
    fn as_batch(&self) -> Batch<'_>;

    /// The messages `messages` of this batch, as a [`Batch`] view: for a
    /// program that hashes a batch in parts (each part on a thread of its own).
    ///
    /// Requires a range within the batch.
    ///
    /// ```
    /// # blake3_servil_core::initialize();
    /// use blake3_servil_core::{Mode, throughput::{self, Batch, Block, Prepared}};
    /// let mut storage = [Block::ZERO; 16];
    /// let batch = Batch::from_blocks_with(&mut storage, 100, |i, msg| msg.fill(i as u8));
    /// let (mut whole, mut parts) = ([[0u8; 32]; 8], [[0u8; 32]; 8]);
    /// throughput::hash_many(Mode::Plain, &batch, &mut whole);
    /// throughput::hash_many(Mode::Plain, &Prepared::part(&batch, 0..3), &mut parts[..3]);
    /// throughput::hash_many(Mode::Plain, &Prepared::part(&batch, 3..8), &mut parts[3..]);
    /// assert_eq!(whole, parts);
    ///
    /// // Also works directly on packed fixed-width slices via `Prepared`:
    /// let packed: [[u8; 32]; 4] = core::array::from_fn(|i| [i as u8; 32]);
    /// let mut sub = [[0u8; 32]; 2];
    /// throughput::hash_many(Mode::Plain, &Prepared::part(packed.as_slice(), 1..3), &mut sub);
    /// assert_eq!(sub[0], *blake3_servil_core::convenience::hash(&packed[1]).as_bytes());
    /// ```
    #[inline]
    fn part(&self, messages: core::ops::Range<usize>) -> Batch<'_> {
        self.as_batch().part(messages)
    }
}

impl Prepared for Batch<'_> {
    #[inline]
    fn as_batch(&self) -> Batch<'_> {
        *self
    }
}

macro_rules! impl_prepared_slice {
    ($($n:literal),+) => {
        $(
            impl Prepared for [[u8; $n]] {
                #[inline]
                fn as_batch(&self) -> Batch<'_> {
                    Batch { bytes: self.as_flattened(), message_len: $n, slot: $n }
                }
            }
        )+
    };
}

impl_prepared_slice!(16, 32, 64);

#[cfg(test)]
mod test {
    use super::*;
    use crate::Mode;
    use crate::throughput::hash_many;

    #[test]
    fn test_from_bytes_takes_aligned_whole_blocks_only() {
        let blocks = [Block::ZERO; 3];
        let bytes = Block::bytes(&blocks);
        assert_eq!(Block::from_bytes(bytes).map(<[Block]>::len), Some(3));
        assert_eq!(Block::from_bytes(&bytes[..128]).map(<[Block]>::len), Some(2));
        assert!(Block::from_bytes(&bytes[16..80]).is_none(), "16 bytes into a line");
        assert!(Block::from_bytes(&bytes[..100]).is_none(), "a partial block");
        assert_eq!(Block::from_bytes(&[]).map(<[Block]>::len), Some(0));
    }

    #[test]
    fn test_from_blocks_borrows_messages_that_fill_their_blocks() {
        crate::initialize();
        let blocks: std::vec::Vec<Block> = (0..4).map(|i| Block([i as u8; 64])).collect();
        let batch = Batch::from_blocks(&blocks, 128);
        assert_eq!((batch.len(), batch.is_empty()), (2, false));
        assert_eq!(batch.bytes().as_ptr(), blocks.as_ptr().cast::<u8>(), "borrowed, not copied");
        assert_eq!(batch.bytes().len(), core::mem::size_of_val(blocks.as_slice()));
        let empty = Batch::from_blocks(&[], 128);
        assert_eq!((empty.len(), empty.is_empty()), (0, true));
        // Non-empty batch of zero-length messages: one logical slot per block,
        // preserving physical bytes that empty-message hashing ignores.
        let zeros = Batch::from_blocks(&blocks, 0);
        assert_eq!((zeros.len(), zeros.is_empty(), zeros.message_len(), zeros.slot()), (4, false, 0, BLOCK_LEN));
        let mut zout = [[0u8; 32]; 4];
        hash_many(Mode::Plain, &zeros, &mut zout);
        let empty_hash = *crate::convenience::hash(&[]).as_bytes();
        assert!(zout.iter().all(|d| *d == empty_hash));
        let mut out = [[0u8; 32]; 2];
        hash_many(Mode::Plain, &batch, &mut out);
        assert_eq!(out[1], *crate::convenience::hash(Block::bytes(&blocks[2..])).as_bytes());
        assert!(std::panic::catch_unwind(|| Batch::from_blocks(&blocks, 100)).is_err(), "100-byte messages");
        assert!(std::panic::catch_unwind(|| Batch::from_blocks(&blocks[..1], 128)).is_err(), "one block of 128-byte messages");
        assert!(std::panic::catch_unwind(|| Batch::from_blocks(&blocks[..3], 128)).is_err(), "three blocks of 128-byte messages");
    }

    #[test]
    fn prepared_part_trait_dispatch_matches_whole_for_blocks_and_packed() {
        crate::initialize();
        fn check_prepared<P: Prepared + ?Sized>(input: &P) {
            let whole = input.as_batch();
            let selected = Prepared::part(input, 1..3);
            assert_eq!(selected.len(), 2);
            assert_eq!(selected.slot(), whole.slot());
            assert_eq!(selected.message_len(), whole.message_len());
            assert_eq!(selected.bytes(), &whole.bytes()[whole.slot()..3 * whole.slot()]);
            let empty = Prepared::part(input, 2..2);
            assert_eq!((empty.len(), empty.is_empty(), empty.message_len(), empty.slot()), (0, true, whole.message_len(), whole.slot()));
            let mut full_out = std::vec![[0u8; 32]; whole.len()];
            let mut part_out = [[0u8; 32]; 2];
            hash_many(Mode::Plain, input, &mut full_out);
            hash_many(Mode::Plain, &selected, &mut part_out);
            assert_eq!(part_out, full_out[1..3]);
        }

        let mut storage = [Block::ZERO; 10];
        let batch = Batch::from_blocks_with(&mut storage, 100, |i, msg| msg.fill(0x10 + i as u8));
        check_prepared(&batch);

        let packed16: [[u8; 16]; 5] = core::array::from_fn(|i| [0x20 + i as u8; 16]);
        let packed32: [[u8; 32]; 5] = core::array::from_fn(|i| [0x30 + i as u8; 32]);
        let packed64: [[u8; 64]; 5] = core::array::from_fn(|i| [0x40 + i as u8; 64]);
        check_prepared(packed16.as_slice());
        check_prepared(packed32.as_slice());
        check_prepared(packed64.as_slice());
    }

    #[test]
    fn test_from_blocks_with_zeroes_padding_and_hashes_all_lengths() {
        crate::initialize();
        for len in [0usize, 1, 32, 63, 64, 65, 100, 1000, 1024, 1025] {
            let per = blocks_per(len);
            // Pre-dirty every byte to prove `from_blocks_with` zeroes padding.
            let mut storage = std::vec![Block([0xEE; 64]); per * 5];
            let batch = Batch::from_blocks_with(&mut storage, len, |i, msg| {
                assert_eq!(msg.len(), len);
                msg.fill(0x20 + i as u8);
            });
            assert_eq!((batch.message_len(), batch.len(), batch.is_empty()), (len, 5, false));
            let slot = per * BLOCK_LEN;
            for (i, s) in batch.bytes().chunks_exact(slot).enumerate() {
                if len > 0 {
                    assert!(s[len..].iter().all(|&b| b == 0), "{len} B msg {i}: padding not zeroed");
                }
            }
            let mut out = [[0u8; 32]; 5];
            hash_many(Mode::Plain, &batch, &mut out);
            for (i, d) in out.iter().enumerate() {
                assert_eq!(*d, *crate::convenience::hash(&std::vec![0x20 + i as u8; len]).as_bytes(), "{len} B msg {i}");
            }
        }
        assert!(
            std::panic::catch_unwind(|| {
                let mut b = [Block::ZERO; 1];
                let _ = Batch::from_blocks_with(&mut b, 100, |_, _| {});
            })
            .is_err()
        );
        assert!(
            std::panic::catch_unwind(|| {
                let mut b: [Block; 0] = [];
                let _ = Batch::from_blocks_with(&mut b, usize::MAX, |_, _| {});
            })
            .is_err()
        );
        assert!(std::format!("{:?}", Block::ZERO).starts_with("Block([00, 00"));
    }

    #[test]
    fn borrowed_array_slices_hash_as_packed() {
        crate::initialize();
        let key = [0x42u8; 32];
        for mode in [Mode::Plain, Mode::Keyed(&key), Mode::DeriveKey(&crate::ContextKey::new("slice packed"))] {
            for count in [0, 1, 2, 7, 16, 17, 129, 260] {
                let s16: Vec<[u8; 16]> = (0..count).map(|i| [(i as u8).wrapping_mul(3); 16]).collect();
                let mut out16 = vec![[0u8; 32]; count];
                hash_many(mode, s16.as_slice(), &mut out16);
                for (i, m) in s16.iter().enumerate() {
                    assert_eq!(out16[i], *crate::convenience::hash_with(mode, m).as_bytes());
                }

                let s32: Vec<[u8; 32]> = (0..count).map(|i| [(i as u8).wrapping_mul(5); 32]).collect();
                let mut out32 = vec![[0u8; 32]; count];
                hash_many(mode, s32.as_slice(), &mut out32);
                for (i, m) in s32.iter().enumerate() {
                    assert_eq!(out32[i], *crate::convenience::hash_with(mode, m).as_bytes());
                }

                let s64: Vec<[u8; 64]> = (0..count).map(|i| [(i as u8).wrapping_mul(11); 64]).collect();
                let mut out64 = vec![[0u8; 32]; count];
                hash_many(mode, s64.as_slice(), &mut out64);
                for (i, m) in s64.iter().enumerate() {
                    let want = *crate::convenience::hash_with(mode, m).as_bytes();
                    assert_eq!(out64[i], want);
                }
            }
        }
        // Verify odd-byte-aligned `[u8; 64]` slices (alignment 1) work cleanly,
        // using an explicitly 64-byte-aligned `Block` backing buffer so `+1` is
        // deterministically odd regardless of allocator behavior.
        let count = 17;
        let mut backing = vec![Block::ZERO; count + 1];
        let raw = Block::bytes_mut(&mut backing);
        for i in 0..count {
            raw[1 + i * 64..1 + (i + 1) * 64].fill((i as u8).wrapping_mul(29).wrapping_add(3));
        }
        let (chunks, rem) = raw[1..1 + count * 64].as_chunks::<64>();
        assert!(rem.is_empty());
        assert_eq!((chunks.as_ptr() as usize) & 1, 1);
        let mut out = vec![[0u8; 32]; count];
        hash_many(Mode::Plain, chunks, &mut out);
        for i in 0..count {
            let want = *crate::convenience::hash(&chunks[i]).as_bytes();
            assert_eq!(out[i], want);
        }
    }

    #[test]
    fn batch_from_checked_slots_refuses_overflow_near_usize_max() {
        for message_len in [usize::MAX, usize::MAX - 62, usize::MAX - 63] {
            for slot in [0usize, 16, 32, 64] {
                let Err(err) = std::panic::catch_unwind(|| {
                    // Sound: `Batch::from_checked_slots` unconditionally rejects invalid
                    // geometry via runtime `assert!`, and its sole `unsafe` precondition
                    // (trailing zero padding on nonempty block-padded slots) holds vacuously
                    // for `&[]`.
                    unsafe { Batch::from_checked_slots(&[], message_len, slot) }
                }) else {
                    panic!("Batch::from_checked_slots must refuse message_len={message_len}, slot={slot}");
                };
                let msg =
                    err.downcast_ref::<&str>().copied().or_else(|| err.downcast_ref::<std::string::String>().map(std::string::String::as_str)).unwrap_or("");
                assert!(
                    msg.contains("checked batch must hold whole valid slots"),
                    "expected layout assertion for message_len={message_len}, slot={slot}, got: {msg:?}"
                );
            }
        }
    }

    #[test]
    fn blocks_constructors_enforce_zero_padded_tails_and_bounds() {
        crate::initialize();
        // EMPTY & whole-block From<&[Block]>
        assert_eq!(Blocks::EMPTY.len(), 0);
        assert!(Blocks::EMPTY.is_empty());
        assert!(Blocks::EMPTY.blocks().is_empty());
        assert_eq!(Blocks::EMPTY.as_bytes(), &[]);
        assert_eq!(crate::throughput::hash_blocks(Mode::Plain, Blocks::EMPTY), crate::convenience::hash(&[]));

        let whole = [Block([0x5au8; 64]); 3];
        let wb = Blocks::from(&whole[..]);
        assert_eq!(wb.len(), 192);
        assert_eq!(wb.blocks().len(), 3);
        assert_eq!(crate::throughput::hash_blocks(Mode::Plain, wb), crate::convenience::hash(&[0x5au8; 192]));

        // from_mut zeros dirty trailing bytes in place across every remainder 0..=63
        // plus multi-block and chunk-boundary lengths
        for len in (0usize..=65).chain([100, 127, 128, 1023, 1024, 1025]) {
            let mut storage = std::vec![Block([0xffu8; 64]); len.div_ceil(64) + 1];
            for (i, b) in Block::bytes_mut(&mut storage)[..len].iter_mut().enumerate() {
                *b = (i.wrapping_mul(31) ^ 0xa5) as u8;
            }
            let expected = crate::convenience::hash(&Block::bytes(&storage)[..len]);
            let input = Blocks::from_mut(&mut storage, len);
            assert_eq!(input.len(), len);
            assert_eq!(input.blocks().len(), len.div_ceil(64));
            assert_eq!(crate::throughput::hash_blocks(Mode::Plain, input), expected, "hash_blocks len={len}");
            assert!(Blocks::from_zero_padded(&storage, len).is_some(), "from_zero_padded accepts after from_mut len={len}");

            // Dirtying any trailing byte in the final block causes from_zero_padded to reject.
            if len % 64 != 0 {
                let last_idx = len / 64;
                storage[last_idx].0[63] = 1;
                assert!(Blocks::from_zero_padded(&storage, len).is_none(), "dirty tail byte must be rejected len={len}");
                assert!(Blocks::from_bytes_zero_padded(Block::bytes(&storage), len).is_none(), "from_bytes_zero_padded rejects dirty tail len={len}");
                storage[last_idx].0[63] = 0;
                assert!(Blocks::from_bytes_zero_padded(Block::bytes(&storage), len).is_some(), "from_bytes_zero_padded accepts clean mmap-like page len={len}");
            }

            // copy_from_slice copies and zero-pads dirty storage in a single pass
            let src: std::vec::Vec<u8> = (0..len).map(|i| (i.wrapping_mul(31) ^ 0xa5) as u8).collect();
            let used = len.div_ceil(64);
            let mut copy_storage = std::vec![Block([0xffu8; 64]); used + 1];
            let copied = Blocks::copy_from_slice(&mut copy_storage, &src);
            assert_eq!(copied.len(), len);
            assert_eq!(copied.blocks().len(), used);
            assert_eq!(copied.as_bytes(), src.as_slice());
            assert_eq!(crate::throughput::hash_blocks(Mode::Plain, copied), expected, "copy_from_slice hash len={len}");
            assert!(Blocks::from_zero_padded(&copy_storage, len).is_some(), "from_zero_padded accepts after copy_from_slice len={len}");
            assert_eq!(copy_storage[used].0, [0xffu8; 64], "copy_from_slice must leave unused trailing blocks untouched len={len}");
        }

        // copy_from_slice handles zero-capacity empty slice and exact-capacity full blocks
        let empty_copied = Blocks::copy_from_slice(&mut [], &[]);
        assert_eq!((empty_copied.len(), empty_copied.is_empty(), empty_copied.blocks().len()), (0, true, 0));
        assert_eq!(crate::throughput::hash_blocks(Mode::Plain, empty_copied), crate::convenience::hash(&[]));
        let exact_src: std::vec::Vec<u8> = (0u8..128).map(|i| i.wrapping_mul(17) ^ 0x5c).collect();
        let mut exact_two = [Block([0xeeu8; 64]); 2];
        let exact_copied = Blocks::copy_from_slice(&mut exact_two, &exact_src);
        assert_eq!((exact_copied.len(), exact_copied.blocks().len()), (128, 2));
        assert_eq!(exact_copied.as_bytes(), exact_src.as_slice());
        assert_eq!(crate::throughput::hash_blocks(Mode::Plain, exact_copied), crate::convenience::hash(&exact_src));

        // copy_from_slice panics cleanly when src exceeds blocks.len() * 64
        let oversized = std::panic::catch_unwind(|| {
            let mut two = [Block::ZERO; 2];
            let _ = Blocks::copy_from_slice(&mut two, &[0u8; 129]);
        });
        assert!(oversized.is_err(), "copy_from_slice must panic on oversized input");

        // Out-of-bounds length rejected cleanly; size_of::<Blocks<'_>>() matches &[u8] (16 B on 64-bit).
        assert_eq!(core::mem::size_of::<Blocks<'_>>(), core::mem::size_of::<&[u8]>());
        let two = [Block::ZERO; 2];
        assert!(Blocks::from_zero_padded(&two, 129).is_none());
        assert!(Blocks::from_bytes_zero_padded(&Block::bytes(&two)[1..], 64).is_none(), "misaligned bytes rejected");
        assert!(Blocks::from_bytes_zero_padded(&Block::bytes(&two)[..64], 65).is_none(), "short bytes rejected");

        // Blocks::from_trusted_slot preserves zero-padded tails cleanly
        let mut batch_storage = [Block([0xee; 64]); 6];
        let _batch = Batch::from_blocks_with(&mut batch_storage, 100, |i, m| m.fill((i + 1) as u8));
        for i in 0..3 {
            let mb = Blocks::from_trusted_slot(&batch_storage[i * 2..][..2], 100);
            assert_eq!(mb.len(), 100);
            assert_eq!(crate::throughput::hash_blocks(Mode::Plain, mb), crate::convenience::hash(&[(i + 1) as u8; 100]));
        }
    }

    #[test]
    fn from_blocks_with_panic_aborts_fail_stop() {
        struct PanicOnDrop;
        impl Drop for PanicOnDrop {
            fn drop(&mut self) {
                panic!("writer destructor boom");
            }
        }

        const CHILD_ENV: &str = "BLAKE3_FROM_BLOCKS_WITH_ABORT_CASE";
        if let Ok(case) = std::env::var(CHILD_ENV) {
            crate::initialize();
            let mut storage = [Block([0xAAu8; 64]); 2];
            let _ = std::panic::catch_unwind(core::panic::AssertUnwindSafe(|| match case.as_str() {
                "mid_batch" => {
                    let _ = Batch::from_blocks_with(&mut storage, 4, |i, dst| {
                        if i == 0 {
                            dst.fill(1);
                        } else {
                            panic!("writer mid-batch boom");
                        }
                    });
                }
                "writer_drop" => {
                    let sentinel = PanicOnDrop;
                    let _ = Batch::from_blocks_with(&mut storage, 4, move |_, dst| {
                        let _keep = &sentinel;
                        dst.fill(1);
                    });
                }
                other => panic!("unexpected child case: {other}"),
            }));
            std::process::exit(0);
        }

        // Preflight length mismatch panics cleanly before mutating `blocks`.
        let mut storage = [Block([0xAAu8; 64]); 3];
        let bad = std::panic::catch_unwind(core::panic::AssertUnwindSafe(|| {
            let _ = Batch::from_blocks_with(&mut storage, 100, |_, dst| dst.fill(1));
        }));
        assert!(bad.is_err(), "misaligned slot count must fail preflight");
        assert!(storage.iter().all(|b| b.0 == [0xAAu8; 64]), "preflight failure must not mutate blocks");

        let exe = std::env::current_exe().expect("test executable path");
        for case in ["mid_batch", "writer_drop"] {
            let output = std::process::Command::new(&exe)
                .arg("--exact")
                .arg("block::test::from_blocks_with_panic_aborts_fail_stop")
                .arg("--nocapture")
                .env(CHILD_ENV, case)
                .output()
                .expect("spawn crash-only child");
            assert!(!output.status.success(), "{case}: child exited cleanly instead of aborting via fail_stop");
            #[cfg(unix)]
            {
                use std::os::unix::process::ExitStatusExt;
                assert_eq!(output.status.signal(), Some(libc::SIGABRT), "{case}: expected SIGABRT from fail_stop, got {:?}", output.status);
            }
            #[cfg(not(unix))]
            assert_ne!(output.status.code(), Some(0), "{case}: catch_unwind must not survive fail_stop");
        }
    }
}
