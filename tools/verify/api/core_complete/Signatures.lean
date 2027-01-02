-- Exact standalone theorem signatures pinned for all 76 claims in the `core_complete` suite.
-- Each `_sig_<name>` is elaborated independently as a closed `Prop` (`autoImplicit false`)
-- and audited in Lean 4's kernel environment (`SignaturesAudit.lean`) for statement
-- independence before `_sig_match_<name>` binds it to `@CoreVerify.<name>`.
import Claims
open Aeneas Aeneas.Std Result Error core_api CoreVerify
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.concreteInstances false

def _sig_hasher_new_exact : Prop :=
  ∀ [host : CoreHost] (mode : Mode)
      (dom : domain.Domain) (plat : platform.Platform)
      (hdom : host.domain_from_mode mode = ok dom)
      (hdet : host.detect = ok plat),
      incremental.Hasher.new mode = ok
        { core :=
            { chunk_state :=
                { buf := Array.repeat 64#usize 0#u8, cv := dom.key, chunk_counter := 0#u64,
                  buf_len := 0#u8, blocks_compressed := 0#u8, flags := dom.flags, platform := plat },
              cv_stack :=
                { cvs := Array.repeat 55#usize none,
                  len := 0#usize, wide := 0#u64,
                  widths := Array.repeat 8#usize 0#u8,
                  ready := 0#u64,
                  rows := Array.repeat 8#usize (Array.repeat 32#usize none) },
              domain := dom },
          stage :=
            { len := 0#usize,
              buf := Array.repeat 16384#usize none } }

theorem _sig_match_hasher_new_exact : _sig_hasher_new_exact :=
  @CoreVerify.hasher_new_exact

def _sig_output_reader_position_exact : Prop :=
  ∀ (r : OutputReader)
      (hbound : r.inner.counter.val * 64 + r.position_within_block.val ≤ 2 ^ 64 - 1),
      OutputReader.position r =
        ok (UScalar.ofNatCore (r.inner.counter.val * 64 + r.position_within_block.val)
          (by have : UScalarTy.U64.numBits = 64 := rfl; rw [this]; omega))

theorem _sig_match_output_reader_position_exact : _sig_output_reader_position_exact :=
  @CoreVerify.output_reader_position_exact

def _sig_output_reader_set_position_exact : Prop :=
  ∀ (r : OutputReader) (pos : U64),
      OutputReader.set_position r pos = ok { r with
        inner := { r.inner with counter := UScalar.ofNatCore (pos.val / 64) (by scalar_tac) },
        position_within_block := UScalar.ofNatCore (pos.val % 64) (by
          have : pos.val % 64 < 64 := Nat.mod_lt _ (by decide); scalar_tac),
        cache_valid := false }

theorem _sig_match_output_reader_set_position_exact : _sig_output_reader_set_position_exact :=
  @CoreVerify.output_reader_set_position_exact

def _sig_output_reader_set_then_position : Prop :=
  ∀ (r : OutputReader) (pos : U64),
      (do let r' ← OutputReader.set_position r pos; OutputReader.position r') = ok pos

theorem _sig_match_output_reader_set_then_position : _sig_output_reader_set_then_position :=
  @CoreVerify.output_reader_set_then_position

def _sig_output_reader_fill_empty : Prop :=
  ∀ [host : CoreHost] (r : OutputReader) (buf : Slice U8)
      (hemp : buf.val.length = 0),
      OutputReader.fill r buf = ok (r, buf)

theorem _sig_match_output_reader_fill_empty : _sig_output_reader_fill_empty :=
  @CoreVerify.output_reader_fill_empty

def _sig_output_reader_fill_refuses_past_end : Prop :=
  ∀ [host : CoreHost] (r : OutputReader) (buf : Slice U8)
      (hbound : r.inner.counter.val * 64 + r.position_within_block.val ≤ 2 ^ 64 - 1)
      (hne : 0 < buf.val.length)
      (hpast : 2 ^ 64 - 1 < r.inner.counter.val * 64 + r.position_within_block.val + buf.val.length),
      OutputReader.fill r buf = fail .assertionFailure

theorem _sig_match_output_reader_fill_refuses_past_end : _sig_output_reader_fill_refuses_past_end :=
  @CoreVerify.output_reader_fill_refuses_past_end

def _sig_output_reader_fill_exact : Prop :=
  ∀ [host : CoreHost]
      (xofBlock : Nat → Block64) (r : OutputReader) (buf : Slice U8)
      (hinv : ReaderInv xofBlock r)
      (hroom : r.inner.counter.val * 64 + r.position_within_block.val + buf.val.length ≤ 2 ^ 64 - 1)
      (hroot : ∀ ctr : U64,
        host.root_output_block { r.inner with counter := ctr } = ok (xofBlock ctr.val))
      (hxof : ∀ (ctr : U64) (s : Slice U8),
        s.val.length % 64 = 0 →
        ∃ s', host.xof_many r.inner.platform r.inner.input_chaining_value r.inner.block
                r.inner.block_len ctr (r.inner.flags ||| 8#u8) s = ok s' ∧
              s'.val.length = s.val.length ∧
              ∀ k (_hk : k < s.val.length) (hk' : k < s'.val.length),
                s'.val[k]'hk' = xofByte xofBlock (ctr.val * 64 + k)),
      ∃ (r' : OutputReader) (buf' : Slice U8),
        OutputReader.fill r buf = ok (r', buf') ∧
        buf'.val.length = buf.val.length ∧
        (∀ k (_hk : k < buf.val.length) (hk' : k < buf'.val.length),
          buf'.val[k]'hk' = xofByte xofBlock (r.inner.counter.val * 64 + r.position_within_block.val + k)) ∧
        r'.inner.counter.val * 64 + r'.position_within_block.val =
          r.inner.counter.val * 64 + r.position_within_block.val + buf.val.length ∧
        r'.inner = { r.inner with counter := r'.inner.counter } ∧
        (0 < buf.val.length → 0 < r'.position_within_block.val →
          r'.cache_valid = true ∧ r'.cached_block = xofBlock r'.inner.counter.val) ∧
        ReaderInv xofBlock r'

theorem _sig_match_output_reader_fill_exact : _sig_output_reader_fill_exact :=
  @CoreVerify.output_reader_fill_exact

def _sig_output_reader_fill_compose : Prop :=
  ∀ [host : CoreHost]
      (xofBlock : Nat → Block64) (r : OutputReader) (buf1 buf2 : Slice U8)
      (hinv : ReaderInv xofBlock r)
      (hroom : r.inner.counter.val * 64 + r.position_within_block.val + buf1.val.length + buf2.val.length ≤ 2 ^ 64 - 1)
      (hroot : ∀ ctr : U64,
        host.root_output_block { r.inner with counter := ctr } = ok (xofBlock ctr.val))
      (hxof : ∀ (ctr : U64) (s : Slice U8),
        s.val.length % 64 = 0 →
        ∃ s', host.xof_many r.inner.platform r.inner.input_chaining_value r.inner.block
                r.inner.block_len ctr (r.inner.flags ||| 8#u8) s = ok s' ∧
              s'.val.length = s.val.length ∧
              ∀ k (_hk : k < s.val.length) (hk' : k < s'.val.length),
                s'.val[k]'hk' = xofByte xofBlock (ctr.val * 64 + k)),
      ∃ (r1 r2 : OutputReader) (out1 out2 : Slice U8),
        OutputReader.fill r buf1 = ok (r1, out1) ∧
        OutputReader.fill r1 buf2 = ok (r2, out2) ∧
        (out1.val ++ out2.val).length = buf1.val.length + buf2.val.length ∧
        (∀ k (_hk : k < buf1.val.length + buf2.val.length) (hk' : k < (out1.val ++ out2.val).length),
          (out1.val ++ out2.val)[k]'hk' =
            xofByte xofBlock (r.inner.counter.val * 64 + r.position_within_block.val + k)) ∧
        r2.inner.counter.val * 64 + r2.position_within_block.val =
          r.inner.counter.val * 64 + r.position_within_block.val + buf1.val.length + buf2.val.length ∧
        r2.inner = { r.inner with counter := r2.inner.counter } ∧
        ReaderInv xofBlock r2

theorem _sig_match_output_reader_fill_compose : _sig_output_reader_fill_compose :=
  @CoreVerify.output_reader_fill_compose

def _sig_block_bytes_exact : Prop :=
  ∀ (blocks : Slice block.Block)
      (hfit : blocks.val.length * 64 ≤ UScalar.max .Usize),
      ∃ out : Slice U8,
        block.Block.bytes blocks = ok out ∧
        out.val = flattenBlocks blocks.val ∧
        out.val.length = blocks.val.length * 64

theorem _sig_match_block_bytes_exact : _sig_block_bytes_exact :=
  @CoreVerify.block_bytes_exact

def _sig_block_bytes_mut_exact : Prop :=
  ∀ (blocks : Slice block.Block)
      (hfit : blocks.val.length * 64 ≤ UScalar.max .Usize),
      ∃ (out : Slice U8) (back : Slice U8 → Slice block.Block),
        block.Block.bytes_mut blocks = ok (out, back) ∧
        out.val = flattenBlocks blocks.val ∧
        out.val.length = blocks.val.length * 64 ∧
        back out = blocks ∧
        ∀ (s' : Slice U8), s'.val.length = blocks.val.length * 64 →
          flattenBlocks (back s').val = s'.val ∧
          (back s').val.length = blocks.val.length

theorem _sig_match_block_bytes_mut_exact : _sig_block_bytes_mut_exact :=
  @CoreVerify.block_bytes_mut_exact

def _sig_block_from_bytes_empty : Prop :=
  ∀ [host : CoreHost] (bytes : Slice U8)
      (hemp : bytes.val.length = 0),
      block.Block.from_bytes bytes = ok (some (Array.to_slice (Std.Array.empty block.Block)))

theorem _sig_match_block_from_bytes_empty : _sig_block_from_bytes_empty :=
  @CoreVerify.block_from_bytes_empty

def _sig_block_from_bytes_misaligned : Prop :=
  ∀ [host : CoreHost]
      (bytes : Slice U8) (off : Usize)
      (hne : 0 < bytes.val.length)
      (hoff : host.bytes_align_offset bytes = ok off)
      (hbad : off.val ≠ 0),
      block.Block.from_bytes bytes = ok none

theorem _sig_match_block_from_bytes_misaligned : _sig_block_from_bytes_misaligned :=
  @CoreVerify.block_from_bytes_misaligned

def _sig_block_from_bytes_partial : Prop :=
  ∀ [host : CoreHost]
      (bytes : Slice U8)
      (hne : 0 < bytes.val.length)
      (hrem : bytes.val.length % 64 ≠ 0)
      (hoff : host.bytes_align_offset bytes = ok 0#usize),
      block.Block.from_bytes bytes = ok none

theorem _sig_match_block_from_bytes_partial : _sig_block_from_bytes_partial :=
  @CoreVerify.block_from_bytes_partial

def _sig_block_from_bytes_aligned_multiple : Prop :=
  ∀ [host : CoreHost]
      (bytes : Slice U8)
      (hne : 0 < bytes.val.length)
      (hmult : bytes.val.length % 64 = 0)
      (hoff : host.bytes_align_offset bytes = ok 0#usize),
      ∃ out : Slice block.Block,
        block.Block.from_bytes bytes = ok (some out) ∧
        flattenBlocks out.val = bytes.val ∧
        out.val.length = bytes.val.length / 64

theorem _sig_match_block_from_bytes_aligned_multiple : _sig_block_from_bytes_aligned_multiple :=
  @CoreVerify.block_from_bytes_aligned_multiple

def _sig_blocks_from_bytes_zero_padded_empty : Prop :=
  ∀ [host : CoreHost] (bytes : Slice U8),
      block.Blocks.from_bytes_zero_padded bytes 0#usize =
        ok (some { ptr := .mkDangling, len := 0#usize, _borrow := () })

theorem _sig_match_blocks_from_bytes_zero_padded_empty : _sig_blocks_from_bytes_zero_padded_empty :=
  @CoreVerify.blocks_from_bytes_zero_padded_empty

def _sig_blocks_from_bytes_zero_padded_overflow : Prop :=
  ∀ [host : CoreHost]
      (bytes : Slice U8) (len : Usize)
      (hpos : 0 < len.val)
      (hov : UScalar.max .Usize < (if len.val % 64 = 0 then len.val else len.val + (64 - len.val % 64))),
      block.Blocks.from_bytes_zero_padded bytes len = ok none

theorem _sig_match_blocks_from_bytes_zero_padded_overflow : _sig_blocks_from_bytes_zero_padded_overflow :=
  @CoreVerify.blocks_from_bytes_zero_padded_overflow

def _sig_blocks_from_bytes_zero_padded_short : Prop :=
  ∀ [host : CoreHost]
      (bytes : Slice U8) (len : Usize)
      (hpos : 0 < len.val)
      (hfit : (if len.val % 64 = 0 then len.val else len.val + (64 - len.val % 64)) ≤ UScalar.max .Usize)
      (hshort : bytes.val.length < (if len.val % 64 = 0 then len.val else len.val + (64 - len.val % 64))),
      block.Blocks.from_bytes_zero_padded bytes len = ok none

theorem _sig_match_blocks_from_bytes_zero_padded_short : _sig_blocks_from_bytes_zero_padded_short :=
  @CoreVerify.blocks_from_bytes_zero_padded_short

def _sig_blocks_from_bytes_zero_padded_misaligned : Prop :=
  ∀ [host : CoreHost]
      (bytes : Slice U8) (len off : Usize)
      (hpos : 0 < len.val)
      (hfit : (if len.val % 64 = 0 then len.val else len.val + (64 - len.val % 64)) ≤ UScalar.max .Usize)
      (hlen_ok : (if len.val % 64 = 0 then len.val else len.val + (64 - len.val % 64)) ≤ bytes.val.length)
      (hoff : host.bytes_align_offset (Slice.from (bytes.val.take
        (if len.val % 64 = 0 then len.val else len.val + (64 - len.val % 64)))
        (by rw [List.length_take]; exact le_trans (Nat.min_le_right _ _) bytes.property)) = ok off)
      (hbad : off.val ≠ 0),
      block.Blocks.from_bytes_zero_padded bytes len = ok none

theorem _sig_match_blocks_from_bytes_zero_padded_misaligned : _sig_blocks_from_bytes_zero_padded_misaligned :=
  @CoreVerify.blocks_from_bytes_zero_padded_misaligned

open Classical in
def _sig_blocks_from_bytes_zero_padded_aligned : Prop :=
  ∀ [host : CoreHost]
      (bytes : Slice U8) (len : Usize)
      (hpos : 0 < len.val)
      (hfit : (if len.val % 64 = 0 then len.val else len.val + (64 - len.val % 64)) ≤ UScalar.max .Usize)
      (hlen_ok : (if len.val % 64 = 0 then len.val else len.val + (64 - len.val % 64)) ≤ bytes.val.length)
      (hoff : host.bytes_align_offset (Slice.from (bytes.val.take
        (if len.val % 64 = 0 then len.val else len.val + (64 - len.val % 64)))
        (by rw [List.length_take]; exact le_trans (Nat.min_le_right _ _) bytes.property)) = ok 0#usize),
      ∃ (blocks : Slice block.Block) (hblen : blocks.val.length = (len.val + 63) / 64),
        flattenBlocks blocks.val = bytes.val.take (if len.val % 64 = 0 then len.val else len.val + (64 - len.val % 64)) ∧
        block.Blocks.from_bytes_zero_padded bytes len =
          if hrem : len.val % 64 = 0 then
            ok (some { ptr := .mkBlocks blocks, len, _borrow := () })
          else
            have hlt : (len.val + 63) / 64 - 1 < blocks.val.length := by rw [hblen]; omega
            if ∃ j, len.val % 64 ≤ j ∧ ∃ hj : j < 64, (blocks.val[(len.val + 63) / 64 - 1]'hlt).val[j]'(by simp; exact hj) ≠ 0#u8 then
              ok none
            else
              ok (some { ptr := .mkBlocks blocks, len, _borrow := () })

theorem _sig_match_blocks_from_bytes_zero_padded_aligned : _sig_blocks_from_bytes_zero_padded_aligned :=
  @CoreVerify.blocks_from_bytes_zero_padded_aligned

def _sig_blocks_copy_from_slice_refuses_oversized : Prop :=
  ∀ (blocks : Slice block.Block) (src : Slice U8)
      (hover : blocks.val.length * 64 < src.val.length),
      block.Blocks.copy_from_slice blocks src = fail panic

theorem _sig_match_blocks_copy_from_slice_refuses_oversized : _sig_blocks_copy_from_slice_refuses_oversized :=
  @CoreVerify.blocks_copy_from_slice_refuses_oversized

def _sig_blocks_copy_from_slice_exact : Prop :=
  ∀ (blocks : Slice block.Block) (src : Slice U8)
      (hfit : src.val.length ≤ blocks.val.length * 64),
      ∃ (b : block.Blocks) (blocks' : Slice block.Block),
        block.Blocks.copy_from_slice blocks src = ok (b, blocks') ∧
        b.len = src.len ∧
        blocks'.val.length = blocks.val.length ∧
        (src.val.length = 0 → b.ptr = .mkDangling) ∧
        (0 < src.val.length →
          b.ptr = .mkBlocks (Slice.from (blocks'.val.take ((src.val.length + 63) / 64))
            (by rw [List.length_take]; exact le_trans (Nat.min_le_right _ _) blocks'.property))) ∧
        flattenBlocks (blocks'.val.take ((src.val.length + 63) / 64)) =
          src.val ++ List.replicate (((src.val.length + 63) / 64) * 64 - src.val.length) 0#u8

theorem _sig_match_blocks_copy_from_slice_exact : _sig_blocks_copy_from_slice_exact :=
  @CoreVerify.blocks_copy_from_slice_exact

def _sig_blocks_blocks_empty : Prop :=
  ∀ (b : block.Blocks) (hemp : b.len = 0#usize),
      block.Blocks.blocks b = ok (Array.to_slice (Std.Array.empty block.Block))

theorem _sig_match_blocks_blocks_empty : _sig_blocks_blocks_empty :=
  @CoreVerify.blocks_blocks_empty

def _sig_blocks_blocks_nonempty : Prop :=
  ∀ (b : block.Blocks) (bs : Slice block.Block)
      (hpos : 0 < b.len.val)
      (hptr : b.ptr = .mkBlocks bs)
      (hfit : (b.len.val + 63) / 64 ≤ bs.val.length),
      ∃ out : Slice block.Block,
        block.Blocks.blocks b = ok out ∧
        out.val = bs.val.take ((b.len.val + 63) / 64) ∧
        out.val.length = (b.len.val + 63) / 64

theorem _sig_match_blocks_blocks_nonempty : _sig_blocks_blocks_nonempty :=
  @CoreVerify.blocks_blocks_nonempty

def _sig_blocks_len_exact : Prop :=
  ∀ (b : block.Blocks),
      block.Blocks.impl.len b = ok b.len

theorem _sig_match_blocks_len_exact : _sig_blocks_len_exact :=
  @CoreVerify.blocks_len_exact

def _sig_blocks_is_empty_exact : Prop :=
  ∀ (b : block.Blocks),
      block.Blocks.is_empty b = ok (decide (b.len = 0#usize))

theorem _sig_match_blocks_is_empty_exact : _sig_blocks_is_empty_exact :=
  @CoreVerify.blocks_is_empty_exact

def _sig_blocks_as_bytes_exact : Prop :=
  ∀ (b : block.Blocks) (bs : Slice block.Block)
      (hptr : b.len = 0#usize ∨ (b.ptr = .mkBlocks bs ∧ (b.len.val + 63) / 64 ≤ bs.val.length))
      (hfit : ((b.len.val + 63) / 64) * 64 ≤ UScalar.max .Usize),
      ∃ out : Slice U8,
        block.Blocks.as_bytes b = ok out ∧
        out.val.length = b.len.val ∧
        (b.len = 0#usize → out.val = []) ∧
        (0 < b.len.val → out.val = (flattenBlocks (bs.val.take ((b.len.val + 63) / 64))).take b.len.val)

theorem _sig_match_blocks_as_bytes_exact : _sig_blocks_as_bytes_exact :=
  @CoreVerify.blocks_as_bytes_exact

def _sig_part_bytes_exact : Prop :=
  ∀ [host : CoreHost] (p : block.Batch),
      block.Batch.impl.bytes p = ok p.bytes

theorem _sig_match_part_bytes_exact : _sig_part_bytes_exact :=
  @CoreVerify.part_bytes_exact

def _sig_part_message_len_exact : Prop :=
  ∀ [host : CoreHost] (p : block.Batch),
      block.Batch.impl.message_len p = ok p.message_len

theorem _sig_match_part_message_len_exact : _sig_part_message_len_exact :=
  @CoreVerify.part_message_len_exact

def _sig_part_slot_exact : Prop :=
  ∀ [host : CoreHost] (p : block.Batch),
      block.Batch.impl.slot p = ok p.slot

theorem _sig_match_part_slot_exact : _sig_part_slot_exact :=
  @CoreVerify.part_slot_exact

def _sig_part_len_exact : Prop :=
  ∀ [host : CoreHost] (p : block.Batch) (hslot : p.slot.val ≠ 0),
      block.Batch.len p = ok (UScalar.ofNatCore (p.bytes.val.length / p.slot.val) (by
        have hle := Nat.div_le_self p.bytes.val.length p.slot.val
        have := p.bytes.len.hBounds; simpa [Slice.len] using Nat.lt_of_le_of_lt hle this))

theorem _sig_match_part_len_exact : _sig_part_len_exact :=
  @CoreVerify.part_len_exact

def _sig_part_is_empty_exact : Prop :=
  ∀ [host : CoreHost] (p : block.Batch),
      block.Batch.is_empty p = ok (decide (p.bytes.val.length = 0))

theorem _sig_match_part_is_empty_exact : _sig_part_is_empty_exact :=
  @CoreVerify.part_is_empty_exact

def _sig_prepared_part_exact : Prop :=
  ∀ [host : CoreHost] {Self : Type}
      (inst : block.Prepared Self) (x : Self) (p : block.Batch)
      (r : core.ops.range.Range Usize)
      (has : inst.as_batch x = ok p)
      (hslot : p.slot.val ≠ 0)
      (hord : r.start.val ≤ r.«end».val)
      (hin : r.«end».val ≤ p.bytes.val.length / p.slot.val),
      block.Prepared.part.default inst x r =
        ok { p with bytes := Slice.from ((p.bytes.val.drop (r.start.val * p.slot.val)).take
          (r.«end».val * p.slot.val - r.start.val * p.slot.val)) (by
            rw [List.length_take, List.length_drop]
            exact le_trans (Nat.min_le_right _ _) (le_trans (Nat.sub_le _ _) p.bytes.property)) }

theorem _sig_match_prepared_part_exact : _sig_prepared_part_exact :=
  @CoreVerify.prepared_part_exact

def _sig_prepared_part_refuses_bad_range : Prop :=
  ∀ [host : CoreHost] {Self : Type}
      (inst : block.Prepared Self) (x : Self) (p : block.Batch)
      (r : core.ops.range.Range Usize)
      (has : inst.as_batch x = ok p)
      (hslot : p.slot.val ≠ 0)
      (hbad : r.«end».val < r.start.val ∨ p.bytes.val.length / p.slot.val < r.«end».val),
      block.Prepared.part.default inst x r = fail panic

theorem _sig_match_prepared_part_refuses_bad_range : _sig_prepared_part_refuses_bad_range :=
  @CoreVerify.prepared_part_refuses_bad_range

def _sig_batch_slot_bytes_exact : Prop :=
  ∀ (blocks_len message_len : Usize)
      (hfit : blocksPerNat message_len.val * 64 ≤ UScalar.max .Usize)
      (hdiv : blocks_len.val % blocksPerNat message_len.val = 0),
      block.batch_slot_bytes blocks_len message_len =
        ok (UScalar.ofNatCore (blocksPerNat message_len.val * 64) (lt_pow_of_le_max hfit))

theorem _sig_match_batch_slot_bytes_exact : _sig_batch_slot_bytes_exact :=
  @CoreVerify.batch_slot_bytes_exact

def _sig_batch_from_blocks_with_refuses_overflow : Prop :=
  ∀ [host : CoreHost] {F : Type} [dm : core_api.DropModel F]
      (fnm : core_api.core.ops.function.FnMut F (Usize × Slice U8) Unit)
      (blocks : Slice block.Block) (message_len : Usize) (f : F)
      (hov : UScalar.max .Usize <
        (if message_len.val % 64 = 0 then message_len.val else message_len.val + (64 - message_len.val % 64))),
      block.Batch.from_blocks_with fnm blocks message_len f = fail panic

theorem _sig_match_batch_from_blocks_with_refuses_overflow : _sig_batch_from_blocks_with_refuses_overflow :=
  @CoreVerify.batch_from_blocks_with_refuses_overflow

def _sig_batch_from_blocks_with_refuses_bad_block_count : Prop :=
  ∀ [host : CoreHost] {F : Type} [dm : core_api.DropModel F]
      (fnm : core_api.core.ops.function.FnMut F (Usize × Slice U8) Unit)
      (blocks : Slice block.Block) (message_len : Usize) (f : F)
      (hfit : blocksPerNat message_len.val * 64 ≤ UScalar.max .Usize)
      (hbad : blocks.val.length % blocksPerNat message_len.val ≠ 0),
      block.Batch.from_blocks_with fnm blocks message_len f = fail panic

theorem _sig_match_batch_from_blocks_with_refuses_bad_block_count : _sig_batch_from_blocks_with_refuses_bad_block_count :=
  @CoreVerify.batch_from_blocks_with_refuses_bad_block_count

def _sig_batch_from_blocks_with_exact : Prop :=
  ∀ {F : Type} [dm : core_api.DropModel F]
      (fnm : core_api.core.ops.function.FnMut F (Usize × Slice U8) Unit)
      (blocks : Slice block.Block) (message_len : Usize) (f : F)
      (stepF : Nat → F → List U8 → F × List U8)
      (hfit_slot : blocksPerNat message_len.val * 64 ≤ UScalar.max .Usize)
      (hdiv : blocks.val.length % blocksPerNat message_len.val = 0)
      (hfit_bytes : blocks.val.length * 64 ≤ UScalar.max .Usize)
      (hfnm : ∀ (k : Nat) (_hk : k < blocks.val.length / blocksPerNat message_len.val)
        (kU : Usize) (_hkU : kU.val = k) (msg : Slice U8),
        msg.val = (((flattenBlocks blocks.val).drop (k * (blocksPerNat message_len.val * 64))).take
          (blocksPerNat message_len.val * 64)).take message_len.val →
        let f_k := (batchFoldSlots stepF (blocksPerNat message_len.val * 64) message_len.val k 0 0 f (flattenBlocks blocks.val)).1
        ∃ (f' : F) (msg' : Slice U8),
          fnm.call_mut f_k (kU, msg) = ok ((), f', msg') ∧
          (f', msg'.val) = stepF k f_k msg.val ∧
          msg'.val.length = message_len.val)
      (hdrop : dm.drop_val
        (batchFoldSlots stepF (blocksPerNat message_len.val * 64) message_len.val
          (blocks.val.length / blocksPerNat message_len.val) 0 0 f (flattenBlocks blocks.val)).1 = ok ()),
      ∃ (batch : block.Batch) (blocks' : Slice block.Block),
        block.Batch.from_blocks_with fnm blocks message_len f = ok (batch, blocks') ∧
        batch.message_len = message_len ∧
        batch.bytes.val = flattenBlocks blocks'.val ∧
        batch.slot.val = blocksPerNat message_len.val * 64 ∧
        blocks'.val.length = blocks.val.length ∧
        flattenBlocks blocks'.val =
          (batchFoldSlots stepF (blocksPerNat message_len.val * 64) message_len.val
            (blocks.val.length / blocksPerNat message_len.val) 0 0 f (flattenBlocks blocks.val)).2 ∧
        (∀ j (_hj : j < blocks.val.length / blocksPerNat message_len.val),
          0 < message_len.val →
          ∀ q (_hq : message_len.val ≤ q) (_hq2 : q < blocksPerNat message_len.val * 64)
            (hp' : j * (blocksPerNat message_len.val * 64) + q < (flattenBlocks blocks'.val).length),
            (flattenBlocks blocks'.val)[j * (blocksPerNat message_len.val * 64) + q]'hp' = 0#u8)

theorem _sig_match_batch_from_blocks_with_exact : _sig_batch_from_blocks_with_exact :=
  @CoreVerify.batch_from_blocks_with_exact

def _sig_batch_from_blocks_with_invokes_all_indices : Prop :=
  ∀ {F : Type} [dm : core_api.DropModel F]
      (fnm : core_api.core.ops.function.FnMut F (Usize × Slice U8) Unit)
      (blocks : Slice block.Block) (message_len : Usize) (f : F)
      (stepF : Nat → F → List U8 → F × List U8)
      (j : Nat) (hj : j < blocks.val.length / blocksPerNat message_len.val)
      (hfit_slot : blocksPerNat message_len.val * 64 ≤ UScalar.max .Usize)
      (hdiv : blocks.val.length % blocksPerNat message_len.val = 0)
      (hfit_bytes : blocks.val.length * 64 ≤ UScalar.max .Usize)
      (hprefix : ∀ (k : Nat) (_hk : k < j) (kU : Usize) (_hkU : kU.val = k) (msg : Slice U8),
        msg.val = (((flattenBlocks blocks.val).drop (k * (blocksPerNat message_len.val * 64))).take
          (blocksPerNat message_len.val * 64)).take message_len.val →
        let f_k := (batchFoldSlots stepF (blocksPerNat message_len.val * 64) message_len.val k 0 0 f (flattenBlocks blocks.val)).1
        ∃ (f' : F) (msg' : Slice U8),
          fnm.call_mut f_k (kU, msg) = ok ((), f', msg') ∧
          (f', msg'.val) = stepF k f_k msg.val ∧
          msg'.val.length = message_len.val)
      (htrap : ∀ (jU : Usize) (_hjU : jU.val = j) (msg : Slice U8),
        msg.val = (((flattenBlocks blocks.val).drop (j * (blocksPerNat message_len.val * 64))).take
          (blocksPerNat message_len.val * 64)).take message_len.val →
        let f_j := (batchFoldSlots stepF (blocksPerNat message_len.val * 64) message_len.val j 0 0 f (flattenBlocks blocks.val)).1
        fnm.call_mut f_j (jU, msg) = fail panic),
      block.Batch.from_blocks_with fnm blocks message_len f = fail panic

theorem _sig_match_batch_from_blocks_with_invokes_all_indices : _sig_batch_from_blocks_with_invokes_all_indices :=
  @CoreVerify.batch_from_blocks_with_invokes_all_indices

def _sig_prepared_batch_as_batch_exact : Prop :=
  ∀ [host : CoreHost] (b : block.Batch),
      block.Batch.Insts.Blake3_servil_coreBlockPrepared.as_batch b = ok b

theorem _sig_match_prepared_batch_as_batch_exact : _sig_prepared_batch_as_batch_exact :=
  @CoreVerify.prepared_batch_as_batch_exact

def _sig_prepared_slice16_as_batch_exact : Prop :=
  ∀ [host : CoreHost]
      (s : Slice (Array U8 16#usize))
      (hfit : s.val.length * 16 ≤ Usize.max),
      ∃ p,
        SliceArrayU816.Insts.Blake3_servil_coreBlockPrepared.as_batch s = ok p ∧
        p.bytes.val = (s.val.map fun a => a.val).flatten ∧
        p.bytes.val.length = s.val.length * 16 ∧
        p.message_len = 16#usize ∧
        p.slot = 16#usize

theorem _sig_match_prepared_slice16_as_batch_exact : _sig_prepared_slice16_as_batch_exact :=
  @CoreVerify.prepared_slice16_as_batch_exact

def _sig_prepared_slice32_as_batch_exact : Prop :=
  ∀ [host : CoreHost]
      (s : Slice (Array U8 32#usize))
      (hfit : s.val.length * 32 ≤ Usize.max),
      ∃ p,
        SliceArrayU832.Insts.Blake3_servil_coreBlockPrepared.as_batch s = ok p ∧
        p.bytes.val = (s.val.map fun a => a.val).flatten ∧
        p.bytes.val.length = s.val.length * 32 ∧
        p.message_len = 32#usize ∧
        p.slot = 32#usize

theorem _sig_match_prepared_slice32_as_batch_exact : _sig_prepared_slice32_as_batch_exact :=
  @CoreVerify.prepared_slice32_as_batch_exact

def _sig_prepared_slice64_as_batch_exact : Prop :=
  ∀ [host : CoreHost]
      (s : Slice (Array U8 64#usize))
      (hfit : s.val.length * 64 ≤ Usize.max),
      ∃ p,
        SliceArrayU864.Insts.Blake3_servil_coreBlockPrepared.as_batch s = ok p ∧
        p.bytes.val = (s.val.map fun a => a.val).flatten ∧
        p.bytes.val.length = s.val.length * 64 ∧
        p.message_len = 64#usize ∧
        p.slot = 64#usize

theorem _sig_match_prepared_slice64_as_batch_exact : _sig_prepared_slice64_as_batch_exact :=
  @CoreVerify.prepared_slice64_as_batch_exact

def _sig_slices_total_len_exact : Prop :=
  ∀ (k : Nat) (slices : Slice (Slice U8)),
        slices.val.length ≤ k →
        throughput.TreeHasher.slices_total_len slices =
          ok (if h : (concatSlices slices.val).length ≤ UScalar.max .Usize then
                some (UScalar.ofNatCore (concatSlices slices.val).length (lt_pow_of_le_max h))
              else none)

theorem _sig_match_slices_total_len_exact : _sig_slices_total_len_exact :=
  @CoreVerify.slices_total_len_exact

def _sig_copy_slices_into_exact : Prop :=
  ∀ (k : Nat) (slices : Slice (Slice U8)) (buf : Slice U8) (off : Usize),
        slices.val.length ≤ k →
        off.val + (concatSlices slices.val).length ≤ buf.val.length →
        ∃ (endU : Usize) (buf' : Slice U8),
          throughput.TreeHasher.copy_slices_into slices buf off = ok (endU, buf') ∧
          endU.val = off.val + (concatSlices slices.val).length ∧
          buf'.val.length = buf.val.length ∧
          (∀ p (_hp : p < off.val) (hp' : p < buf'.val.length) (hp0 : p < buf.val.length),
            buf'.val[p]'hp' = buf.val[p]'hp0) ∧
          (∀ p (_hp : p < (concatSlices slices.val).length) (hp' : off.val + p < buf'.val.length),
            buf'.val[off.val + p]'hp' = (concatSlices slices.val)[p]'_hp) ∧
          (∀ p (_hp : off.val + (concatSlices slices.val).length ≤ p) (hp' : p < buf'.val.length) (hp0 : p < buf.val.length),
            buf'.val[p]'hp' = buf.val[p]'hp0)

theorem _sig_match_copy_slices_into_exact : _sig_copy_slices_into_exact :=
  @CoreVerify.copy_slices_into_exact

def _sig_feed_slices_into_exact : Prop :=
  ∀ [host : CoreHost]
      (HRel : List U8 → incremental.Hasher → Prop)
      (hupd : ∀ (acc : List U8) (h : incremental.Hasher) (s : Slice U8),
        HRel acc h → acc.length + s.val.length ≤ 2 ^ 64 - 1 →
        ∃ h1 back, host.hasher_update h s = ok (h1, back) ∧ HRel (acc ++ s.val) (back h1)),
      ∀ (k : Nat) (slices : Slice (Slice U8)) (acc : List U8) (h : incremental.Hasher),
        slices.val.length ≤ k →
        HRel acc h →
        acc.length + (concatSlices slices.val).length ≤ 2 ^ 64 - 1 →
        ∃ h', throughput.TreeHasher.feed_slices_into slices h = ok h' ∧
              HRel (acc ++ concatSlices slices.val) h'

theorem _sig_match_feed_slices_into_exact : _sig_feed_slices_into_exact :=
  @CoreVerify.feed_slices_into_exact

def _sig_tree_hasher_hash_slices_exact : Prop :=
  ∀ [host : CoreHost]
      (th : throughput.TreeHasher) (slices : Slice (Slice U8))
      (hashSpec : List U8 → Hash)
      (HRel : List U8 → incremental.Hasher → Prop)
      (hdom : (concatSlices slices.val).length ≤ 2 ^ 64 - 1)
      (htree_hash : ∀ (s : Slice U8), s.val.length ≤ 1024 → host.tree_hash th s = ok (hashSpec s.val))
      (htree_hasher : ∃ h0, host.tree_hasher th = ok h0 ∧ HRel [] h0)
      (hupd : ∀ (acc : List U8) (h : incremental.Hasher) (s : Slice U8),
        HRel acc h → acc.length + s.val.length ≤ 2 ^ 64 - 1 →
        ∃ h1 back, host.hasher_update h s = ok (h1, back) ∧ HRel (acc ++ s.val) (back h1))
      (hfin : ∀ (acc : List U8) (h : incremental.Hasher), HRel acc h → host.hasher_finalize h = ok (hashSpec acc)),
      throughput.TreeHasher.hash_slices th slices = ok (hashSpec (concatSlices slices.val))

theorem _sig_match_tree_hasher_hash_slices_exact : _sig_tree_hasher_hash_slices_exact :=
  @CoreVerify.tree_hasher_hash_slices_exact

def _sig_tree_hasher_hash_slices_refuses_overflow : Prop :=
  ∀ [host : CoreHost]
      (th : throughput.TreeHasher) (slices : Slice (Slice U8))
      (HRel : List U8 → incremental.Hasher → Prop)
      (hov : 2 ^ 64 - 1 < (concatSlices slices.val).length)
      (htree_hasher : ∃ h0, host.tree_hasher th = ok h0 ∧ HRel [] h0)
      (hupd_ok : ∀ (acc : List U8) (h : incremental.Hasher) (s : Slice U8),
        HRel acc h → acc.length + s.val.length ≤ 2 ^ 64 - 1 →
        ∃ h1 back, host.hasher_update h s = ok (h1, back) ∧ HRel (acc ++ s.val) (back h1))
      (hupd_ov : ∀ (acc : List U8) (h : incremental.Hasher) (s : Slice U8),
        HRel acc h → acc.length ≤ 2 ^ 64 - 1 → 2 ^ 64 - 1 < acc.length + s.val.length →
        host.hasher_update h s = fail panic),
      throughput.TreeHasher.hash_slices th slices = fail panic

theorem _sig_match_tree_hasher_hash_slices_refuses_overflow : _sig_tree_hasher_hash_slices_refuses_overflow :=
  @CoreVerify.tree_hasher_hash_slices_refuses_overflow

def _sig_tree_hasher_hash_many_refuses_mismatch : Prop :=
  ∀ [host : CoreHost] {P : Type}
      (inst : block.Prepared P) (th : throughput.TreeHasher) (batch : P)
      (out : Slice (Array U8 32#usize)) (p : block.Batch)
      (useSme2 : Bool) (turn : platform.Sme2Turn) (plat : platform.Platform)
      (has : inst.as_batch batch = ok p)
      (hg : PartGeometry p) (hne : out.val.length ≠ p.bytes.val.length / p.slot.val)
      (hsme : host.many_sme2_sized p.message_len p.slot out.len = ok useSme2)
      (hturn : host.tree_turn_if th useSme2 = ok turn)
      (hplat : host.sme2_platform turn = ok plat),
      throughput.TreeHasher.hash_many inst th batch out = fail panic

theorem _sig_match_tree_hasher_hash_many_refuses_mismatch : _sig_tree_hasher_hash_many_refuses_mismatch :=
  @CoreVerify.tree_hasher_hash_many_refuses_mismatch

def _sig_tree_hasher_hash_many_exact : Prop :=
  ∀ [host : CoreHost] {P : Type}
      (inst : block.Prepared P) (th : throughput.TreeHasher) (batch : P)
      (out : Slice (Array U8 32#usize)) (p : block.Batch)
      (useSme2 : Bool) (turn : platform.Sme2Turn) (plat : platform.Platform)
      (digestSpec : List U8 → Array U8 32#usize)
      (has : inst.as_batch batch = ok p)
      (hv : PartValid p) (heq : out.val.length = p.bytes.val.length / p.slot.val)
      (hsme : host.many_sme2_sized p.message_len p.slot out.len = ok useSme2)
      (hturn : host.tree_turn_if th useSme2 = ok turn)
      (hplat : host.sme2_platform turn = ok plat)
      (hserial : ∀ (s : Slice U8), host.hash_serial_on s th.domain.key th.domain.flags plat = ok (digestSpec s.val))
      (hblock : p.message_len = BLOCK_LEN → 2 ≤ out.val.length →
        ∃ out', host.many_hash_many_block_run_checked p.bytes th.domain.key th.domain.flags out plat = ok out' ∧
          out'.val.length = out.val.length ∧
          ∀ j (hj : j < out'.val.length), out'.val[j]'hj = digestSpec (partMessage p j))
      (hmulti : 2 ≤ out.val.length →
        ∃ out', host.many_hash_many_multi_checked p.bytes p.message_len p.slot th.domain.key th.domain.flags out plat = ok out' ∧
          out'.val.length = out.val.length ∧
          ∀ j (hj : j < out'.val.length), out'.val[j]'hj = digestSpec (partMessage p j)),
      ∃ out',
        throughput.TreeHasher.hash_many inst th batch out = ok out' ∧
        out'.val.length = out.val.length ∧
        ∀ j (hj : j < out'.val.length), out'.val[j]'hj = digestSpec (partMessage p j)

theorem _sig_match_tree_hasher_hash_many_exact : _sig_tree_hasher_hash_many_exact :=
  @CoreVerify.tree_hasher_hash_many_exact

def _sig_tree_hasher_hash_each_refuses_mismatch : Prop :=
  ∀ [host : CoreHost]
      (th : throughput.TreeHasher) (items : Slice block.Blocks)
      (out : Slice (Array U8 32#usize))
      (hne : items.val.length ≠ out.val.length),
      throughput.TreeHasher.hash_each th items out = fail panic

theorem _sig_match_tree_hasher_hash_each_refuses_mismatch : _sig_tree_hasher_hash_each_refuses_mismatch :=
  @CoreVerify.tree_hasher_hash_each_refuses_mismatch

def _sig_tree_hasher_hash_each_exact : Prop :=
  ∀ [host : CoreHost]
      (th : throughput.TreeHasher) (items : Slice block.Blocks)
      (out : Slice (Array U8 32#usize))
      (digestSpec : block.Blocks → Array U8 32#usize)
      (hlen : items.val.length = out.val.length)
      (hrun : ∃ out',
        host.each_hash_each_on block.Blocks.Insts.Blake3_servil_coreEachItem
          throughput.TreeHasher.hash_each.closure.Insts.CoreOpsFunctionFnTupleBlocksHash
          th.domain.key th.domain.flags items out th.platform th = ok out' ∧
        out'.val.length = out.val.length ∧
        ∀ j (hj : j < out'.val.length) (hi : j < items.val.length),
          out'.val[j]'hj = digestSpec (items.val[j]'hi)),
      (∃ out',
        throughput.TreeHasher.hash_each th items out = ok out' ∧
        out'.val.length = out.val.length ∧
        ∀ j (hj : j < out'.val.length) (hi : j < items.val.length),
          out'.val[j]'hj = digestSpec (items.val[j]'hi)) ∧
      (∀ blk, throughput.TreeHasher.hash_each.closure.Insts.CoreOpsFunctionFnTupleBlocksHash.call th blk =
        host.tree_hash_blocks th { blk with _borrow := () })

theorem _sig_match_tree_hasher_hash_each_exact : _sig_tree_hasher_hash_each_exact :=
  @CoreVerify.tree_hasher_hash_each_exact

def _sig_tree_hasher_hash_each_slices_refuses_mismatch : Prop :=
  ∀ [host : CoreHost]
      (th : throughput.TreeHasher) (items : Slice (Slice U8))
      (out : Slice (Array U8 32#usize))
      (hne : items.val.length ≠ out.val.length),
      throughput.TreeHasher.hash_each_slices th items out = fail panic

theorem _sig_match_tree_hasher_hash_each_slices_refuses_mismatch : _sig_tree_hasher_hash_each_slices_refuses_mismatch :=
  @CoreVerify.tree_hasher_hash_each_slices_refuses_mismatch

def _sig_tree_hasher_hash_each_slices_exact : Prop :=
  ∀ [host : CoreHost]
      (th : throughput.TreeHasher) (items : Slice (Slice U8))
      (out : Slice (Array U8 32#usize))
      (digestSpec : Slice U8 → Array U8 32#usize)
      (hlen : items.val.length = out.val.length)
      (hrun : ∃ out',
        host.each_hash_each_on Shared0SliceU8.Insts.Blake3_servil_coreEachItem
          throughput.TreeHasher.hash_each_slices.closure.Insts.CoreOpsFunctionFnTupleShared4SliceU8Hash
          th.domain.key th.domain.flags items out th.platform th = ok out' ∧
        out'.val.length = out.val.length ∧
        ∀ j (hj : j < out'.val.length) (hi : j < items.val.length),
          out'.val[j]'hj = digestSpec (items.val[j]'hi)),
      (∃ out',
        throughput.TreeHasher.hash_each_slices th items out = ok out' ∧
        out'.val.length = out.val.length ∧
        ∀ j (hj : j < out'.val.length) (hi : j < items.val.length),
          out'.val[j]'hj = digestSpec (items.val[j]'hi)) ∧
      (∀ s, throughput.TreeHasher.hash_each_slices.closure.Insts.CoreOpsFunctionFnTupleShared4SliceU8Hash.call th s =
        host.tree_hash th s)

theorem _sig_match_tree_hasher_hash_each_slices_exact : _sig_tree_hasher_hash_each_slices_exact :=
  @CoreVerify.tree_hasher_hash_each_slices_exact

def _sig_throughput_hash_many_refuses_mismatch : Prop :=
  ∀ [host : CoreHost] {P : Type}
      (inst : block.Prepared P) (mode : Mode) (batch : P)
      (out : Slice (Array U8 32#usize)) (p : block.Batch)
      (key : Array U32 8#usize) (flags : U8)
      (detPlat turnPlat : platform.Platform) (useSme2 : Bool) (turn : platform.Sme2Turn)
      (hmode : ModeKeySpec mode key flags)
      (has : inst.as_batch batch = ok p)
      (hg : PartGeometry p) (hne : out.val.length ≠ p.bytes.val.length / p.slot.val)
      (hdet : host.detect = ok detPlat)
      (hsme : host.many_sme2_sized p.message_len p.slot out.len = ok useSme2)
      (htake : host.sme2_take detPlat useSme2 = ok turn)
      (hplat : host.sme2_platform turn = ok turnPlat),
      throughput.hash_many inst mode batch out = fail panic

theorem _sig_match_throughput_hash_many_refuses_mismatch : _sig_throughput_hash_many_refuses_mismatch :=
  @CoreVerify.throughput_hash_many_refuses_mismatch

def _sig_throughput_hash_many_exact : Prop :=
  ∀ [host : CoreHost] {P : Type}
      (inst : block.Prepared P) (mode : Mode) (batch : P)
      (out : Slice (Array U8 32#usize)) (p : block.Batch)
      (key : Array U32 8#usize) (flags : U8)
      (detPlat turnPlat : platform.Platform) (useSme2 : Bool) (turn : platform.Sme2Turn)
      (digestSpec : List U8 → Array U8 32#usize)
      (hmode : ModeKeySpec mode key flags)
      (has : inst.as_batch batch = ok p)
      (hv : PartValid p) (heq : out.val.length = p.bytes.val.length / p.slot.val)
      (hdet : host.detect = ok detPlat)
      (hsme : host.many_sme2_sized p.message_len p.slot out.len = ok useSme2)
      (htake : host.sme2_take detPlat useSme2 = ok turn)
      (hplat : host.sme2_platform turn = ok turnPlat)
      (hserial : ∀ (s : Slice U8), host.hash_serial_on s key flags turnPlat = ok (digestSpec s.val))
      (hblock : p.message_len = BLOCK_LEN → 2 ≤ out.val.length →
        ∃ out', host.many_hash_many_block_run_checked p.bytes key flags out turnPlat = ok out' ∧
          out'.val.length = out.val.length ∧
          ∀ j (hj : j < out'.val.length), out'.val[j]'hj = digestSpec (partMessage p j))
      (hmulti : 2 ≤ out.val.length →
        ∃ out', host.many_hash_many_multi_checked p.bytes p.message_len p.slot key flags out turnPlat = ok out' ∧
          out'.val.length = out.val.length ∧
          ∀ j (hj : j < out'.val.length), out'.val[j]'hj = digestSpec (partMessage p j)),
      ∃ out',
        throughput.hash_many inst mode batch out = ok out' ∧
        out'.val.length = out.val.length ∧
        ∀ j (hj : j < out'.val.length), out'.val[j]'hj = digestSpec (partMessage p j)

theorem _sig_match_throughput_hash_many_exact : _sig_throughput_hash_many_exact :=
  @CoreVerify.throughput_hash_many_exact

def _sig_throughput_hash_each_refuses_mismatch : Prop :=
  ∀ [host : CoreHost]
      (mode : Mode) (items : Slice block.Blocks) (out : Slice (Array U8 32#usize))
      (hne : items.val.length ≠ out.val.length),
      each.hash_each mode items out = fail panic

theorem _sig_match_throughput_hash_each_refuses_mismatch : _sig_throughput_hash_each_refuses_mismatch :=
  @CoreVerify.throughput_hash_each_refuses_mismatch

def _sig_throughput_hash_each_exact : Prop :=
  ∀ [host : CoreHost]
      (mode : Mode) (items : Slice block.Blocks) (out : Slice (Array U8 32#usize))
      (key : Array U32 8#usize) (flags : U8) (plat : platform.Platform)
      (digestSpec : block.Blocks → Array U8 32#usize)
      (hlen : items.val.length = out.val.length)
      (hmode : ModeKeySpec mode key flags)
      (hdet : host.detect = ok plat)
      (hrun : ∃ out',
        host.each_hash_each_on block.Blocks.Insts.Blake3_servil_coreEachItem
          each.hash_each.closure.Insts.CoreOpsFunctionFnTupleBlocksHash
          key flags items out plat (plat, key, flags) = ok out' ∧
        out'.val.length = out.val.length ∧
        ∀ j (hj : j < out'.val.length) (hi : j < items.val.length),
          out'.val[j]'hj = digestSpec (items.val[j]'hi)),
      (∃ out',
        each.hash_each mode items out = ok out' ∧
        out'.val.length = out.val.length ∧
        ∀ j (hj : j < out'.val.length) (hi : j < items.val.length),
          out'.val[j]'hj = digestSpec (items.val[j]'hi)) ∧
      (∀ blk, each.hash_each.closure.Insts.CoreOpsFunctionFnTupleBlocksHash.call (plat, key, flags) blk =
        host.hash_serial_blocks_on plat { blk with _borrow := () } key flags)

theorem _sig_match_throughput_hash_each_exact : _sig_throughput_hash_each_exact :=
  @CoreVerify.throughput_hash_each_exact

def _sig_throughput_hash_each_slices_refuses_mismatch : Prop :=
  ∀ [host : CoreHost]
      (mode : Mode) (items : Slice (Slice U8)) (out : Slice (Array U8 32#usize))
      (hne : items.val.length ≠ out.val.length),
      each.hash_each_slices mode items out = fail panic

theorem _sig_match_throughput_hash_each_slices_refuses_mismatch : _sig_throughput_hash_each_slices_refuses_mismatch :=
  @CoreVerify.throughput_hash_each_slices_refuses_mismatch

def _sig_throughput_hash_each_slices_exact : Prop :=
  ∀ [host : CoreHost]
      (mode : Mode) (items : Slice (Slice U8)) (out : Slice (Array U8 32#usize))
      (key : Array U32 8#usize) (flags : U8) (plat : platform.Platform)
      (digestSpec : Slice U8 → Array U8 32#usize)
      (hlen : items.val.length = out.val.length)
      (hmode : ModeKeySpec mode key flags)
      (hdet : host.detect = ok plat)
      (hrun : ∃ out',
        host.each_hash_each_on Shared0SliceU8.Insts.Blake3_servil_coreEachItem
          each.hash_each_slices.closure.Insts.CoreOpsFunctionFnTupleShared4SliceU8Hash
          key flags items out plat (key, flags, plat) = ok out' ∧
        out'.val.length = out.val.length ∧
        ∀ j (hj : j < out'.val.length) (hi : j < items.val.length),
          out'.val[j]'hj = digestSpec (items.val[j]'hi)),
      (∃ out',
        each.hash_each_slices mode items out = ok out' ∧
        out'.val.length = out.val.length ∧
        ∀ j (hj : j < out'.val.length) (hi : j < items.val.length),
          out'.val[j]'hj = digestSpec (items.val[j]'hi)) ∧
      (∀ s, each.hash_each_slices.closure.Insts.CoreOpsFunctionFnTupleShared4SliceU8Hash.call (key, flags, plat) s =
        host.hash_serial_on s key flags plat)

theorem _sig_match_throughput_hash_each_slices_exact : _sig_throughput_hash_each_slices_exact :=
  @CoreVerify.throughput_hash_each_slices_exact

def _sig_throughput_update_each_refuses_oob : Prop :=
  ∀ [host : CoreHost]
      (hashers : Slice incremental.Hasher) (pieces : Slice (Usize × Slice U8))
      (hoob : ∃ p ∈ pieces.val, hashers.val.length ≤ p.1.val),
      each.update_each hashers pieces = fail panic

theorem _sig_match_throughput_update_each_refuses_oob : _sig_throughput_update_each_refuses_oob :=
  @CoreVerify.throughput_update_each_refuses_oob

def _sig_throughput_update_each_exact : Prop :=
  ∀ [host : CoreHost]
      (hashers : Slice incremental.Hasher) (pieces : Slice (Usize × Slice U8))
      (hin : ∀ p ∈ pieces.val, p.1.val < hashers.val.length),
      each.update_each hashers pieces = host.each_update_turn_checked hashers pieces

theorem _sig_match_throughput_update_each_exact : _sig_throughput_update_each_exact :=
  @CoreVerify.throughput_update_each_exact

def _sig_throughput_finalize_each_refuses_mismatch : Prop :=
  ∀ [host : CoreHost] {H : Type}
      (bm : core.borrow.BorrowMut H incremental.Hasher)
      (hashers : Slice H) (out : Slice (Array U8 32#usize))
      (hne : hashers.val.length ≠ out.val.length),
      each.finalize_each bm hashers out = fail panic

theorem _sig_match_throughput_finalize_each_refuses_mismatch : _sig_throughput_finalize_each_refuses_mismatch :=
  @CoreVerify.throughput_finalize_each_refuses_mismatch

def _sig_throughput_finalize_each_empty : Prop :=
  ∀ [host : CoreHost] {H : Type}
      (bm : core.borrow.BorrowMut H incremental.Hasher)
      (hashers : Slice H) (out : Slice (Array U8 32#usize))
      (hemp_h : hashers.val.length = 0) (hemp_o : out.val.length = 0),
      each.finalize_each bm hashers out = ok (hashers, out)

theorem _sig_match_throughput_finalize_each_empty : _sig_throughput_finalize_each_empty :=
  @CoreVerify.throughput_finalize_each_empty

def _sig_throughput_finalize_each_one : Prop :=
  ∀ [host : CoreHost] {H : Type}
      (bm : core.borrow.BorrowMut H incremental.Hasher)
      (hashers : Slice H) (out : Slice (Array U8 32#usize))
      (h0 : H) (hr hr2 hr3 : incremental.Hasher) (bback : incremental.Hasher → H) (dig : Hash)
      (hs_h : hashers.val = [h0]) (hlen_o : out.val.length = 1)
      (hbm : bm.borrow_mut h0 = ok (hr, bback))
      (htake : host.hasher_take_root_hash hr = ok (dig, hr2))
      (hreset : host.hasher_reset hr2 = ok hr3),
      ∃ hashers1 out1,
        each.finalize_each bm hashers out = ok (hashers1, out1) ∧
        hashers1.val = [bback hr3] ∧
        out1.val = [dig]

theorem _sig_match_throughput_finalize_each_one : _sig_throughput_finalize_each_one :=
  @CoreVerify.throughput_finalize_each_one

def _sig_throughput_finalize_each_many : Prop :=
  ∀ [host : CoreHost] {H : Type}
      (bm : core.borrow.BorrowMut H incremental.Hasher)
      (hashers : Slice H) (out : Slice (Array U8 32#usize))
      (resetFn : H → H) (digestFn : H → Array U8 32#usize)
      (hlen : hashers.val.length = out.val.length) (hge2 : 2 ≤ hashers.val.length)
      (hwin : ∀ (hc : Slice H) (oc : Slice (Array U8 32#usize)),
        1 ≤ hc.val.length → hc.val.length ≤ 128 → hc.val.length = oc.val.length →
        ∃ hc' oc',
          host.each_finalize_each_one_window bm hc oc = ok (hc', oc') ∧
          hc'.val.length = hc.val.length ∧ oc'.val.length = oc.val.length ∧
          (∀ k (hk : k < hc.val.length) (hk' : k < hc'.val.length), hc'.val[k]'hk' = resetFn (hc.val[k]'hk)) ∧
          (∀ k (hk : k < hc.val.length) (hk' : k < oc'.val.length), oc'.val[k]'hk' = digestFn (hc.val[k]'hk))),
      ∃ hashers' out',
        each.finalize_each bm hashers out = ok (hashers', out') ∧
        hashers'.val.length = hashers.val.length ∧
        out'.val.length = out.val.length ∧
        (∀ j (hj : j < hashers.val.length) (hj' : j < hashers'.val.length),
          hashers'.val[j]'hj' = resetFn (hashers.val[j]'hj)) ∧
        (∀ j (hj : j < hashers.val.length) (hj' : j < out'.val.length),
          out'.val[j]'hj' = digestFn (hashers.val[j]'hj))

theorem _sig_match_throughput_finalize_each_many : _sig_throughput_finalize_each_many :=
  @CoreVerify.throughput_finalize_each_many

def _sig_parent_place_exact : Prop :=
  ∀ [host : CoreHost] (p : U64)
      (hlvl : p.val / 2 ^ 56 < 255),
      throughput.parent_place p =
        ok (UScalar.ofNatCore (parentPlaceNat p.val) (parentPlaceNat_lt p.val hlvl))

theorem _sig_match_parent_place_exact : _sig_parent_place_exact :=
  @CoreVerify.parent_place_exact

def _sig_tree_hasher_parent_cvs_refuses_odd_children : Prop :=
  ∀ [host : CoreHost]
      (th : throughput.TreeHasher) (children : Slice throughput.Cv)
      (out : Slice (Option throughput.Cv))
      (hodd : children.val.length % 2 ≠ 0),
      throughput.TreeHasher.parent_cvs th children out = fail panic

theorem _sig_match_tree_hasher_parent_cvs_refuses_odd_children : _sig_tree_hasher_parent_cvs_refuses_odd_children :=
  @CoreVerify.tree_hasher_parent_cvs_refuses_odd_children

def _sig_tree_hasher_parent_cvs_refuses_out_len_mismatch : Prop :=
  ∀ [host : CoreHost]
      (th : throughput.TreeHasher) (children : Slice throughput.Cv)
      (out : Slice (Option throughput.Cv))
      (heven : children.val.length % 2 = 0) (hne : out.val.length ≠ children.val.length / 2),
      throughput.TreeHasher.parent_cvs th children out = fail panic

theorem _sig_match_tree_hasher_parent_cvs_refuses_out_len_mismatch : _sig_tree_hasher_parent_cvs_refuses_out_len_mismatch :=
  @CoreVerify.tree_hasher_parent_cvs_refuses_out_len_mismatch

def _sig_tree_hasher_parent_cvs_empty : Prop :=
  ∀ [host : CoreHost]
      (th : throughput.TreeHasher) (children : Slice throughput.Cv)
      (out : Slice (Option throughput.Cv))
      (hemp_c : children.val.length = 0) (hemp_o : out.val.length = 0),
      ∃ (res : Slice throughput.Cv) (back : Slice throughput.Cv → Slice (Option throughput.Cv)),
        throughput.TreeHasher.parent_cvs th children out = ok (res, back) ∧
        res.val = [] ∧
        res.val.length = 0 ∧
        ∀ (res' : Slice throughput.Cv), (back res').val = res'.val.map some

theorem _sig_match_tree_hasher_parent_cvs_empty : _sig_tree_hasher_parent_cvs_empty :=
  @CoreVerify.tree_hasher_parent_cvs_empty

def _sig_tree_hasher_parent_cvs_refuses_odd_first : Prop :=
  ∀ [host : CoreHost]
      (th : throughput.TreeHasher) (children : Slice throughput.Cv)
      (out : Slice (Option throughput.Cv)) (first : throughput.Cv) (tl : List throughput.Cv)
      (hcons : children.val = first :: tl)
      (heven : children.val.length % 2 = 0) (hout : out.val.length = children.val.length / 2)
      (hodd_base : (first.place &&& 1#u64) ≠ 0#u64),
      throughput.TreeHasher.parent_cvs th children out = fail panic

theorem _sig_match_tree_hasher_parent_cvs_refuses_odd_first : _sig_tree_hasher_parent_cvs_refuses_odd_first :=
  @CoreVerify.tree_hasher_parent_cvs_refuses_odd_first

def _sig_tree_hasher_parent_cvs_refuses_nonconsecutive : Prop :=
  ∀ [host : CoreHost]
      (th : throughput.TreeHasher) (children : Slice throughput.Cv)
      (out : Slice (Option throughput.Cv)) (first : throughput.Cv) (tl : List throughput.Cv)
      (hcons : children.val = first :: tl)
      (heven : children.val.length % 2 = 0) (hout : out.val.length = children.val.length / 2)
      (heven_base : (first.place &&& 1#u64) = 0#u64)
      (hbase : first.place.val + children.val.length ≤ UScalar.max .U64)
      (hbad : ∃ (j : Nat) (hj : j < children.val.length), (children.val[j]'hj).place.val ≠ first.place.val + j),
      throughput.TreeHasher.parent_cvs th children out = fail panic

theorem _sig_match_tree_hasher_parent_cvs_refuses_nonconsecutive : _sig_tree_hasher_parent_cvs_refuses_nonconsecutive :=
  @CoreVerify.tree_hasher_parent_cvs_refuses_nonconsecutive

def _sig_tree_hasher_parent_cvs_exact : Prop :=
  ∀ [host : CoreHost]
      (th : throughput.TreeHasher) (children : Slice throughput.Cv)
      (out : Slice (Option throughput.Cv))
      (first : throughput.Cv) (tl : List throughput.Cv)
      (turn : platform.Sme2Turn) (plat : platform.Platform)
      (parentFn : Array U8 32#usize → Array U8 32#usize → Array U8 32#usize)
      (hcons : children.val = first :: tl)
      (heven : children.val.length % 2 = 0)
      (hout : out.val.length = children.val.length / 2)
      (hroom : children.val.length + 32 ≤ UScalar.max .Usize)
      (heven_base : (first.place &&& 1#u64) = 0#u64)
      (hbase : first.place.val + children.val.length ≤ UScalar.max .U64)
      (hconsec : ∀ j (hj : j < children.val.length), (children.val[j]'hj).place.val = first.place.val + j)
      (hlvl : ∀ k (hk : k < children.val.length), (children.val[k]'hk).place.val / 2 ^ 56 < 255)
      (hturn : host.tree_turn_if th (decide (children.len ≥ 32#usize)) = ok turn)
      (hplat : host.sme2_platform turn = ok plat)
      (hbare : ∀ (vals pbuf : Slice (Array U8 32#usize)),
        vals.val.length % 2 = 0 → pbuf.val.length = vals.val.length / 2 →
        ∃ pbuf', host.tree_bare_parent_cvs_on th plat vals pbuf = ok pbuf' ∧
          pbuf'.val.length = pbuf.val.length ∧
          ∀ j (hj : j < pbuf'.val.length) (h0 : 2 * j < vals.val.length) (h1 : 2 * j + 1 < vals.val.length),
            pbuf'.val[j]'hj = parentFn (vals.val[2 * j]'h0) (vals.val[2 * j + 1]'h1)),
      ∃ (res : Slice throughput.Cv) (back : Slice throughput.Cv → Slice (Option throughput.Cv)),
        throughput.TreeHasher.parent_cvs th children out = ok (res, back) ∧
        res.val.length = children.val.length / 2 ∧
        (∀ idx (hi : idx < res.val.length)
          (hc0 : 2 * idx < children.val.length) (hc1 : 2 * idx + 1 < children.val.length),
          res.val[idx]'hi =
            { value := parentFn (children.val[2 * idx]'hc0).value (children.val[2 * idx + 1]'hc1).value,
              place := UScalar.ofNatCore (parentPlaceNat (children.val[2 * idx]'hc0).place.val)
                (parentPlaceNat_lt _ (hlvl (2 * idx) hc0)) }) ∧
        ∀ (res' : Slice throughput.Cv), (back res').val = res'.val.map some

theorem _sig_match_tree_hasher_parent_cvs_exact : _sig_tree_hasher_parent_cvs_exact :=
  @CoreVerify.tree_hasher_parent_cvs_exact

def _sig_compressor_new_exact : Prop :=
  ∀ [host : CoreHost]
      (mode : Mode) (plat : platform.Platform) (d : domain.Domain)
      (hdet : host.detect = ok plat)
      (hdom : host.domain_from_mode mode = ok d),
      throughput.Compressor.new mode = ok { domain := d, platform := plat }

theorem _sig_match_compressor_new_exact : _sig_compressor_new_exact :=
  @CoreVerify.compressor_new_exact

def _sig_compressor_on_this_core_exact : Prop :=
  ∀ [CoreHost]
      (c : throughput.Compressor),
      throughput.Compressor.on_this_core c =
        ok { c with platform := match c.platform with | .SME2 => .NEON | p => p }

theorem _sig_match_compressor_on_this_core_exact : _sig_compressor_on_this_core_exact :=
  @CoreVerify.compressor_on_this_core_exact

def _sig_hash_many_nonzero_empty_batch_exact : Prop :=
  ∀ [host : CoreHost]
      (th : throughput.TreeHasher) (mode : Mode)
      (rawBytes : Slice U8) (hraw : rawBytes.val = List.replicate 128 255#u8)
      (key : Array U32 8#usize) (flags : U8)
      (detPlat turnPlat thPlat : platform.Platform)
      (useSme2Th useSme2M : Bool) (turnTh turnM : platform.Sme2Turn)
      (out2 : Slice (Array U8 32#usize)) (out1 : Slice (Array U8 32#usize))
      (digestTh digestM : List U8 → Array U8 32#usize)
      (hout2 : out2.val.length = 2) (hout1 : out1.val.length = 1)
      (hmode : ModeKeySpec mode key flags)
      (hdet : host.detect = ok detPlat)
      (hsmeTh : host.many_sme2_sized 0#usize 64#usize out2.len = ok useSme2Th)
      (hturnTh : host.tree_turn_if th useSme2Th = ok turnTh)
      (hplatTh : host.sme2_platform turnTh = ok thPlat)
      (hsmeM : host.many_sme2_sized 0#usize 64#usize out2.len = ok useSme2M)
      (htakeM : host.sme2_take detPlat useSme2M = ok turnM)
      (hplatM : host.sme2_platform turnM = ok turnPlat)
      (hsmeTh1 : host.many_sme2_sized 0#usize 64#usize out1.len = ok useSme2Th)
      (hserialTh : ∀ (s : Slice U8), host.hash_serial_on s th.domain.key th.domain.flags thPlat = ok (digestTh s.val))
      (hmultiTh : ∃ out',
        host.many_hash_many_multi_checked rawBytes 0#usize 64#usize th.domain.key th.domain.flags out2 thPlat = ok out' ∧
        out'.val.length = 2 ∧
        ∀ j (hj : j < out'.val.length), out'.val[j]'hj = digestTh [])
      (hserialM : ∀ (s : Slice U8), host.hash_serial_on s key flags turnPlat = ok (digestM s.val))
      (hmultiM : ∃ out',
        host.many_hash_many_multi_checked rawBytes 0#usize 64#usize key flags out2 turnPlat = ok out' ∧
        out'.val.length = 2 ∧
        ∀ j (hj : j < out'.val.length), out'.val[j]'hj = digestM []),
      let batch : block.Batch := { bytes := rawBytes, message_len := 0#usize, slot := 64#usize }
      (∃ out',
        throughput.TreeHasher.hash_many block.Batch.Insts.Blake3_servil_coreBlockPrepared th batch out2 = ok out' ∧
        out'.val.length = 2 ∧ ∀ j (hj : j < out'.val.length), out'.val[j]'hj = digestTh []) ∧
      (∃ out',
        throughput.hash_many block.Batch.Insts.Blake3_servil_coreBlockPrepared mode batch out2 = ok out' ∧
        out'.val.length = 2 ∧ ∀ j (hj : j < out'.val.length), out'.val[j]'hj = digestM []) ∧
      throughput.TreeHasher.hash_many block.Batch.Insts.Blake3_servil_coreBlockPrepared th batch out1 = fail panic

theorem _sig_match_hash_many_nonzero_empty_batch_exact : _sig_hash_many_nonzero_empty_batch_exact :=
  @CoreVerify.hash_many_nonzero_empty_batch_exact

def _sig_nonzero_u64_new_spec : Prop :=
  core.num.nonzero.NonZero.new U64.Insts.CoreNumNonzeroZeroablePrimitiveNonZeroU64Inner 0#u64 = ok none ∧
      ∀ x : U64, x ≠ 0#u64 →
        core.num.nonzero.NonZero.new U64.Insts.CoreNumNonzeroZeroablePrimitiveNonZeroU64Inner x = ok (some x)

theorem _sig_match_nonzero_u64_new_spec : _sig_nonzero_u64_new_spec :=
  @CoreVerify.nonzero_u64_new_spec
