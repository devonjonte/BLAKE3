/-
  Zero-runtime-axiom proofs for `src/throughput.rs`:
  `TreeHasher::compressor`, `Compressor::{compress_at, compress_at_16}`,
  `hash_blocks`, and `hash_many_keyed_one` (length-mismatch refusal, empty fast path,
  short-input `<= 64` zero-padded block batch + scalar tail loop, and long-input `> 64`
  `Sme2Turn::take` threshold + zipped serial loop).

  Compiles against BOTH `dev` and `release` extractions with strictly
  `[propext, Classical.choice, Quot.sound]`.
-/
import OutputAndStack

open Aeneas Aeneas.Std Result ControlFlow Error output_api Checked

set_option linter.concreteInstances false

namespace OutputVerify

/-- **Theorem (`tree_hasher_compressor_exact`):** `TreeHasher::compressor` constructs a
    `Compressor` preserving both `domain` and `platform`. -/
theorem tree_hasher_compressor_exact (self : throughput.TreeHasher) :
    throughput.TreeHasher.compressor self =
      ok { domain := self.domain, platform := self.platform } := by
  unfold throughput.TreeHasher.compressor
  rfl

/-- **Theorem (`tree_hasher_hash_blocks_exact`):** `TreeHasher::hash_blocks` forwards
    `self.platform`, `input`, `self.domain.key`, and `self.domain.flags` verbatim to
    `hash_serial_blocks_on`. -/
theorem tree_hasher_hash_blocks_exact [host : OutputHost] (self : throughput.TreeHasher)
    (input : block.Blocks) (h : Hash)
    (hs : host.hash_serial_blocks_on self.platform { input with _borrow := () }
            self.domain.key self.domain.flags = ok h) :
    throughput.TreeHasher.hash_blocks self input = ok h := by
  simp only [throughput.TreeHasher.hash_blocks, domain.Domain.impl.key,
    domain.Domain.impl.flags, hash_serial_blocks_on, bind_ok]
  exact hs

/-- **Theorem (`compressor_compress_at_exact`):** `Compressor::compress_at` dispatches
    `compress_one_at 32` with `self.domain.key`, `self.domain.flags`, and `self.platform`. -/
theorem compressor_compress_at_exact [host : OutputHost] (self : throughput.Compressor)
    (input : Slice U8) (counter : U64) (out : Bytes32)
    (hcomp : host.compress_one_at 32#usize input counter self.domain.key self.domain.flags
               self.platform = ok out) :
    throughput.Compressor.compress_at self input counter = ok out := by
  unfold throughput.Compressor.compress_at throughput.Compressor.impl.platform
    domain.Domain.impl.key domain.Domain.impl.flags Hash.from_bytes ffi_packed.compress_one_at
  simp only [bind_ok]
  rw [hcomp, bind_ok]

/-- **Theorem (`compressor_compress_at_16_exact`):** `Compressor::compress_at_16`
    dispatches `compress_one_at 16` with `self.domain.key`, `self.domain.flags`, and
    `self.platform`. -/
theorem compressor_compress_at_16_exact [host : OutputHost] (self : throughput.Compressor)
    (input : Slice U8) (counter : U64) (out : Array U8 16#usize)
    (hcomp : host.compress_one_at 16#usize input counter self.domain.key self.domain.flags
               self.platform = ok out) :
    throughput.Compressor.compress_at_16 self input counter = ok out := by
  unfold throughput.Compressor.compress_at_16 throughput.Compressor.impl.platform
    domain.Domain.impl.key domain.Domain.impl.flags ffi_packed.compress_one_at
  simp only [bind_ok]
  exact hcomp

/-- Exact key/flags specification for all 4 `Mode` variants (`Plain`, `Keyed`, and
    `DeriveKeyWith` use zero host assumptions; only `DeriveKey` queries `context_key`). -/
def ModeKeySpec [host : OutputHost] (mode : Mode) (key : CV) (flags : U8) : Prop :=
  match mode with
  | .Plain => key = IV ∧ flags = 0#u8
  | .Keyed k => key = wordsFromLeSpec k ∧ flags = 16#u8
  | .DeriveKey ctx =>
      ∃ ck : ContextKey, host.context_key ctx = ok ck ∧ key = wordsFromLeSpec ck ∧ flags = 64#u8
  | .DeriveKeyWith ck => key = wordsFromLeSpec ck ∧ flags = 64#u8

private theorem keyed_flag_16 : KEYED_HASH = ok 16#u8 := by
  unfold KEYED_HASH
  obtain ⟨r, hr, hv, _⟩ := Checked.succeeds (U8.ShiftLeft_IScalar_spec 1#u8 4#i32 (by decide) (by decide))
  rw [hr]; congr 1; apply UScalar.eq_of_val_eq; simpa [U8.size, U8.numBits] using hv

private theorem derive_material_flag_64 : DERIVE_KEY_MATERIAL = ok 64#u8 := by
  unfold DERIVE_KEY_MATERIAL
  obtain ⟨r, hr, hv, _⟩ := Checked.succeeds (U8.ShiftLeft_IScalar_spec 1#u8 6#i32 (by decide) (by decide))
  rw [hr]; congr 1; apply UScalar.eq_of_val_eq; simpa [U8.size, U8.numBits] using hv

/-- **Theorem (`mode_key_exact`):** Extracted `Mode::key` / `Mode::key_and_flags` /
    `Domain::from_mode` derive exact `(key, flags)` across all four `Mode` variants
    via extracted `platform::words_from_le_bytes_32`. -/
theorem mode_key_exact [host : OutputHost] (mode : Mode) (room : Option CV)
    (key : CV) (flags : U8) (hm : ModeKeySpec mode key flags) :
    ∃ room' : Option CV, Mode.key mode room = ok ((key, flags), room') := by
  cases mode with
  | Plain =>
    obtain ⟨rfl, rfl⟩ := hm
    refine ⟨room, ?_⟩
    unfold Mode.key
    rfl
  | Keyed k =>
    obtain ⟨rfl, rfl⟩ := hm
    refine ⟨some (wordsFromLeSpec k), ?_⟩
    unfold Mode.key Mode.key_and_flags domain.Domain.from_mode domain.Domain.impl.key
      domain.Domain.impl.flags core.mem.maybe_uninit.MaybeUninit.write
    dsimp only
    rw [words_from_le_bytes_32_exact, bind_ok, keyed_flag_16, bind_ok]
    simp only [bind_ok]; rfl
  | DeriveKey ctx =>
    obtain ⟨ck, hck, rfl, rfl⟩ := hm
    refine ⟨some (wordsFromLeSpec ck), ?_⟩
    unfold Mode.key Mode.key_and_flags domain.Domain.from_mode domain.Domain.impl.key
      domain.Domain.impl.flags ContextKey.as_bytes throughput.context_key
      core.mem.maybe_uninit.MaybeUninit.write
    dsimp only
    rw [hck, bind_ok, bind_ok, words_from_le_bytes_32_exact, bind_ok, derive_material_flag_64, bind_ok]
    simp only [bind_ok]; rfl
  | DeriveKeyWith ck =>
    obtain ⟨rfl, rfl⟩ := hm
    refine ⟨some (wordsFromLeSpec ck), ?_⟩
    unfold Mode.key Mode.key_and_flags domain.Domain.from_mode domain.Domain.impl.key
      domain.Domain.impl.flags ContextKey.as_bytes core.mem.maybe_uninit.MaybeUninit.write
    dsimp only
    rw [bind_ok, words_from_le_bytes_32_exact, bind_ok, derive_material_flag_64, bind_ok]
    simp only [bind_ok]; rfl

/-- **Theorem (`hash_blocks_exact`):** `throughput::hash_blocks` derives `(key, flags)`
    through extracted `Mode::key` / `Domain::from_mode` / `words_from_le_bytes_32`,
    detects the platform, and passes them verbatim to `hash_serial_blocks_on`. -/
theorem hash_blocks_exact [host : OutputHost] (mode : Mode) (input : block.Blocks)
    (plat : platform.Platform) (key : CV) (flags : U8) (h : Hash)
    (hm : ModeKeySpec mode key flags)
    (hdet : host.detect = ok plat)
    (hs : host.hash_serial_blocks_on plat { input with _borrow := () } key flags = ok h) :
    throughput.hash_blocks mode input = ok h := by
  obtain ⟨_, hmk⟩ := mode_key_exact mode none key flags hm
  unfold throughput.hash_blocks core.mem.maybe_uninit.MaybeUninit.uninit
    platform.Platform.detect hash_serial_blocks_on
  rw [bind_ok, hmk, bind_ok]
  simp only [hdet, bind_ok]
  exact hs

/-! ### `throughput::hash_many_keyed_one` -/

/-- Zero-padded 64-byte block for a short input (`input.len ≤ 64`). -/
def zeroPad64 (input : Slice U8) (hle : input.val.length ≤ 64) : Block64 :=
  Array.from (input.val ++ List.replicate (64 - input.val.length) 0#u8) (by
    simp; omega)

/-- **Theorem (`hash_many_keyed_one_refuses_len_mismatch`):** `hash_many_keyed_one`
    panics whenever `keys.len ≠ out.len`. -/
theorem hash_many_keyed_one_refuses_len_mismatch [host : OutputHost]
    (keys : Slice Bytes32) (input : Slice U8) (out : Slice Bytes32)
    (hne : keys.val.length ≠ out.val.length) :
    throughput.hash_many_keyed_one keys input out = fail .panic := by
  have hne' : keys.len ≠ out.len := by
    intro heq; apply hne; exact congrArg UScalar.val heq
  unfold throughput.hash_many_keyed_one
  simp only [hne', ↓reduceIte, core.fmt.Arguments.from_str]
  exact Aeneas.Std.bind_ok _ _

/-- **Theorem (`hash_many_keyed_one_empty`):** For equal empty `keys` and `out`,
    `hash_many_keyed_one` returns `ok out` immediately after `Platform::detect`. -/
theorem hash_many_keyed_one_empty [host : OutputHost]
    (keys : Slice Bytes32) (input : Slice U8) (out : Slice Bytes32) (plat : platform.Platform)
    (hk0 : keys.val.length = 0) (ho0 : out.val.length = 0)
    (hdet : host.detect = ok plat) :
    throughput.hash_many_keyed_one keys input out = ok out := by
  have heq : keys.len = out.len := UScalar.eq_of_val_eq (by simp [Slice.len, hk0, ho0])
  have hemp : core.slice.Slice.is_empty out = ok true := by
    unfold core.slice.Slice.is_empty; simp [ho0]
  unfold throughput.hash_many_keyed_one platform.Platform.detect
  simp only [heq, ↓reduceIte, hdet, bind_ok, hemp]

private theorem keyed_hash_flag_eq : KEYED_HASH = ok 16#u8 := by
  unfold KEYED_HASH; rfl

private theorem sme2_sized_len_eq : SME2_SIZED_LEN = ok 16384#usize := by
  unfold SME2_SIZED_LEN CHUNK_LEN
  change UScalar.mul 16#usize 1024#usize = ok 16384#usize
  have hchk : UScalar.check_bounds UScalarTy.Usize ((16#usize).val * (1024#usize).val) = true := by
    simp [UScalar.check_bounds]; scalar_tac
  unfold UScalar.mul UScalar.tryMk UScalar.tryMkOpt ofOption
  simp only [hchk, ↓reduceDIte]
  rfl

private theorem slice_index_usize_ok {α : Type _} (s : Slice α) (i : Usize)
    (hi : i.val < s.val.length) :
    Slice.index_usize s i = ok (s.val[i.val]'hi) := by
  unfold Slice.index_usize
  have hget : s[i]? = some (s.val[i.val]'hi) := by
    change s.val[i.val]? = some (s.val[i.val]'hi)
    exact List.getElem?_eq_getElem hi
  rw [hget]

private theorem range_next_done (cur stop : Usize) (hge : stop.val ≤ cur.val) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize { start := cur, «end» := stop } =
      ok (none, { start := cur, «end» := stop }) := by
  have hlt_f : liftFun2 core.cmp.impls.PartialOrdUsize.lt cur stop = ok false := by
    simp [liftFun2, core.cmp.impls.PartialOrdUsize.lt]; exact hge
  unfold core.iter.range.IteratorRange.next core.iter.range.StepUsize core.iter.range.UScalarStep
  dsimp only
  rw [hlt_f, bind_ok]; rfl

private theorem range_next_step (cur stop : Usize) (hlt : cur.val < stop.val)
    (hnext : cur.val + 1 < 2 ^ UScalarTy.Usize.numBits) :
    core.iter.range.IteratorRange.next core.iter.range.StepUsize { start := cur, «end» := stop } =
      ok (some cur, { start := UScalar.ofNatCore (cur.val + 1) hnext, «end» := stop }) := by
  have hlt_t : liftFun2 core.cmp.impls.PartialOrdUsize.lt cur stop = ok true := by
    simp [liftFun2, core.cmp.impls.PartialOrdUsize.lt]; exact hlt
  have hle_max : cur.val + (1#usize).val ≤ UScalar.max UScalarTy.Usize := by
    have : stop.val ≤ UScalar.max UScalarTy.Usize := by scalar_tac
    scalar_tac
  have hfwd : core.iter.range.UScalarStep.forward_checked cur 1#usize =
      ok (some (UScalar.ofNatCore (cur.val + 1) hnext)) := by
    unfold core.iter.range.UScalarStep.forward_checked
    simp only [hle_max, ↓reduceDIte]
    rfl
  unfold core.iter.range.IteratorRange.next core.iter.range.StepUsize core.iter.range.UScalarStep
  dsimp only
  rw [hlt_t, bind_ok]
  simp only [↓reduceIte, liftFun1, core.clone.impls.CloneUsize.clone, bind_ok, hfwd]

private theorem keyed_loop0_from [host : OutputHost]
    (keys : Slice Bytes32) (input : Slice U8) (plat : platform.Platform)
    (spec : Bytes32 → Bytes32)
    (hspec : ∀ k (hk : k < keys.val.length),
      host.compress_one_at 32#usize input 0#u64
        (wordsFromLeSpec (keys.val[k]'hk)) 16#u8 plat =
      ok (spec (keys.val[k]'hk)))
    (rem : Nat) :
    ∀ (cur : Usize) (out : Slice Bytes32)
      (hkl : keys.val.length = out.val.length)
      (hrem : cur.val + rem = out.val.length)
      (_hpre : ∀ j (hj : j < cur.val),
        out.val[j]'(by omega) = spec (keys.val[j]'(by omega))),
      ∃ out',
        throughput.hash_many_keyed_one_loop0 { start := cur, «end» := out.len } keys input out plat = ok out' ∧
        out'.val.length = out.val.length ∧
        ∀ j (hj : j < out.val.length) (hj' : j < out'.val.length),
          out'.val[j]'hj' = spec (keys.val[j]'(by omega)) := by
  induction rem with
  | zero =>
    intro cur out hkl hrem hpre
    refine ⟨out, ?_, rfl, fun j hj _ => hpre j (by omega)⟩
    unfold throughput.hash_many_keyed_one_loop0
    rw [loop.eq_1]; dsimp only
    unfold throughput.hash_many_keyed_one_loop0.body
    rw [range_next_done cur out.len (by simp [Slice.len]; omega), bind_ok]
    exact Aeneas.Std.bind_ok _ _
  | succ rem ih =>
    intro cur out hkl hrem hpre
    have hk : cur.val < keys.val.length := by omega
    have hnext_lt : cur.val + 1 < 2 ^ UScalarTy.Usize.numBits := by
      have hbd := out.property; scalar_tac
    let cur1 : Usize := UScalar.ofNatCore (cur.val + 1) hnext_lt
    let d : Bytes32 := spec (keys.val[cur.val]'hk)
    let out1 : Slice Bytes32 := Slice.from (out.val.set cur.val d) (by simp [out.property])
    have hupd : Slice.update out cur d = ok out1 := by
      unfold Slice.update
      simp [show cur.val < out.val.length by omega, out1]
    have hbody : throughput.hash_many_keyed_one_loop0.body keys input plat
        { start := cur, «end» := out.len } out =
        ok (cont ({ start := cur1, «end» := out.len }, out1)) := by
      unfold throughput.hash_many_keyed_one_loop0.body ffi_packed.compress_one_at
      rw [range_next_step cur out.len (by simp [Slice.len]; omega) hnext_lt, bind_ok]
      simp only [uncurry_apply_pair]
      rw [slice_index_usize_ok keys cur hk, bind_ok, words_from_le_bytes_32_exact, bind_ok,
          keyed_hash_flag_eq, bind_ok, hspec cur.val hk, bind_ok, hupd, bind_ok]
    have hout1_len : out1.val.length = out.val.length := by simp [out1]
    have hlen_eq : out1.len = out.len := UScalar.eq_of_val_eq (by simp [Slice.len, hout1_len])
    obtain ⟨out', hrun, hlen', hpost⟩ := ih cur1 out1 (by omega) (by simp [cur1, hout1_len]; omega) (by
      intro j hj
      simp only [out1, Slice.from_val, List.getElem_set]
      by_cases hjeq : j = cur.val
      · subst hjeq; simp [d]
      · simp [cur1] at hj
        simp [Ne.symm hjeq, hpre j (by omega)])
    refine ⟨out', ?_, by omega, fun j hj hj' => hpost j (by omega) hj'⟩
    unfold throughput.hash_many_keyed_one_loop0
    rw [loop.eq_1]; dsimp only
    rw [hbody, bind_ok, ← hlen_eq]
    exact hrun

/-- **Theorem (`hash_many_keyed_one_short_exact`):** For equal non-empty `keys`/`out`
    and `input.len ≤ 64`, `hash_many_keyed_one` builds the exact zero-padded 64-byte
    block, invokes `hash_many_keyed_one_block` with `input.len as u8`, and finishes
    every remaining lane `done..out.len` via `compress_one_at 32` with `KEYED_HASH` (`16`)
    and counter `0`. -/
theorem hash_many_keyed_one_short_exact [host : OutputHost]
    (keys : Slice Bytes32) (input : Slice U8) (out : Slice Bytes32)
    (plat : platform.Platform) (doneCount : Usize) (out1 : Slice Bytes32)
    (spec : Bytes32 → Bytes32)
    (hkl : keys.val.length = out.val.length)
    (hne : 0 < out.val.length)
    (hshort : input.val.length ≤ 64)
    (hdet : host.detect = ok plat)
    (hbatch : host.hash_many_keyed_one_block keys (zeroPad64 input hshort)
                (UScalar.cast .U8 input.len) out plat = ok (doneCount, out1))
    (hout1_len : out1.val.length = out.val.length)
    (hdone_le : doneCount.val ≤ out.val.length)
    (hbatch_ok : ∀ j (hj : j < doneCount.val),
      out1.val[j]'(by omega) = spec (keys.val[j]'(by omega)))
    (htail : ∀ k (hk : k < keys.val.length),
      host.compress_one_at 32#usize input 0#u64
        (wordsFromLeSpec (keys.val[k]'hk)) 16#u8 plat =
      ok (spec (keys.val[k]'hk))) :
    ∃ out', throughput.hash_many_keyed_one keys input out = ok out' ∧
      out'.val.length = out.val.length ∧
      ∀ j (hj : j < out.val.length) (hj' : j < out'.val.length),
        out'.val[j]'hj' = spec (keys.val[j]'(by omega)) := by
  have hlen_eq : keys.len = out.len := UScalar.eq_of_val_eq (by simp [Slice.len, hkl])
  have hnemp : core.slice.Slice.is_empty out = ok false := by
    unfold core.slice.Slice.is_empty
    simp [show out.val.length ≠ 0 by omega]
  have hle_blk : input.len ≤ BLOCK_LEN := by
    unfold BLOCK_LEN; exact hshort
  let blk0 : Block64 := Array.repeat 64#usize 0#u8
  have hlt_blk : input.len.val ≤ blk0.to_slice.length := by simp [blk0, Slice.len, hshort]
  have h1_sl : core.slice.index.SliceIndexRangeToUsizeSlice.index_mut { «end» := input.len } blk0.to_slice =
      ok (Slice.from (blk0.val.slice 0 input.len.val) (by scalar_tac),
          fun s' => Slice.from (blk0.val.setSlice! 0 s'.val) (by scalar_tac)) := by
    unfold core.slice.index.SliceIndexRangeToUsizeSlice.index_mut
    simp only [hlt_blk, ↓reduceIte]; rfl
  have h1_idx : core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) blk0 { «end» := input.len } =
      ok (Slice.from (blk0.val.slice 0 input.len.val) (by scalar_tac),
          fun s' => blk0.from_slice (Slice.from (blk0.val.setSlice! 0 s'.val) (by scalar_tac))) := by
    unfold core.array.Array.index_mut core.ops.index.IndexMutSlice
      core.slice.index.Slice.index_mut core.slice.index.SliceIndexRangeToUsizeSlice
    dsimp only; rw [h1_sl]; exact Aeneas.Std.bind_ok _ _
  have hcp : core.slice.Slice.copy_from_slice core.marker.CopyU8
      (Slice.from (blk0.val.slice 0 input.len.val) (by scalar_tac)) input = ok input :=
    copy_slice_ok _ _ (by simp [blk0, List.slice, Slice.len, hshort])
  have hpad : blk0.from_slice (Slice.from (blk0.val.setSlice! 0 input.val) (by scalar_tac)) =
      zeroPad64 input hshort := by
    apply Std.Array.ext
    have hl64 : (Slice.from (blk0.val.setSlice! 0 input.val) (by scalar_tac)).val.length = (64#usize).val := by
      simp [blk0]
    have hmin : min input.val.length 64 = input.val.length := by omega
    rw [Array.from_slice_val _ _ hl64, Slice.from_val, List.setSlice!, zeroPad64, Array.from_val]
    simp only [blk0, Array.repeat_val, List.take_zero, List.nil_append, List.length_replicate,
               List.drop_replicate, show (64#usize).val = 64 from rfl, Nat.sub_zero, Nat.zero_add,
               hmin, List.take_of_length_le (Nat.le_refl _)]
  obtain ⟨out', hloop, hl', hpost⟩ :=
    keyed_loop0_from keys input plat spec htail (out.val.length - doneCount.val)
      doneCount out1 (by omega) (by omega) hbatch_ok
  refine ⟨out', ?_, by omega, fun j hj hj' => hpost j (by omega) hj'⟩
  unfold throughput.hash_many_keyed_one platform.Platform.detect output_common.hash_many_keyed_one_block
  simp only [hlen_eq, ↓reduceIte, hdet, bind_ok, hnemp, Bool.false_eq_true, hle_blk,
             show Array.repeat 64#usize 0#u8 = blk0 from rfl, h1_idx, uncurry_apply_pair,
             hcp, hpad, Std.lift, hbatch, hloop]

private abbrev KeyedPair :=
  core.iter.adapters.zip.Zip (core.slice.iter.Iter Bytes32) (core.slice.iter.IterMut Bytes32)

private def keyedIt (keys out : Slice Bytes32) (k : Nat) : KeyedPair :=
  ⟨⟨keys, k⟩, ⟨out, k⟩⟩

private def keyedStore (k : Nat) (x : Bytes32) (e : KeyedPair) : KeyedPair :=
  { e with snd := { e.snd with slice := e.snd.slice.setAtNat k x } }

private theorem keyed_loop1_body [host : OutputHost]
    (keys out : Slice Bytes32) (input : Slice U8) (runPlat : platform.Platform)
    (spec : Bytes32 → Bytes32)
    (hspec : ∀ k (hk : k < keys.val.length),
      host.hash_serial_on input (wordsFromLeSpec (keys.val[k]'hk)) 16#u8 runPlat =
      ok (spec (keys.val[k]'hk)))
    (hkl : keys.val.length = out.val.length) (k : Nat) (hk : k < keys.val.length)
    (back : KeyedPair → KeyedPair) :
    throughput.hash_many_keyed_one_loop1.body input runPlat (keyedIt keys out k) back =
      ok (cont (keyedIt keys out (k + 1),
        fun e => back (keyedStore k (spec (keys.val[k]'hk)) e))) := by
  have h0 : k < keys.len.val := by simp [Slice.len, hk]
  have h1 : k < out.len.val := by simp [Slice.len, ← hkl, hk]
  unfold throughput.hash_many_keyed_one_loop1.body hash_serial_on
  simp only [keyedIt,
    output_api.core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
    output_api.core.iter.ZipStep.step,
    core.slice.iter.IteratorSliceIter.next, core.slice.iter.IteratorIterMut.next,
    h0, h1, ↓reduceDIte, uncurry_apply_pair, bind_ok, Option.map_some,
    words_from_le_bytes_32_exact, keyed_hash_flag_eq]
  erw [Slice.getElem_Nat_eq keys k h0]
  rw [hspec k hk]
  simp only [bind_ok, Hash.as_bytes, keyedStore]

private theorem keyed_loop1_last [host : OutputHost]
    (keys out : Slice Bytes32) (input : Slice U8) (runPlat : platform.Platform)
    (back : KeyedPair → KeyedPair) :
    throughput.hash_many_keyed_one_loop1.body input runPlat (keyedIt keys out keys.val.length) back =
      ok (done (back (keyedIt keys out keys.val.length))) := by
  have h0 : ¬ (keys.val.length < keys.len.val) := by simp [Slice.len]
  unfold throughput.hash_many_keyed_one_loop1.body
  simp only [keyedIt,
    output_api.core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
    output_api.core.iter.ZipStep.step,
    core.slice.iter.IteratorSliceIter.next, h0, ↓reduceDIte, uncurry_apply_pair, bind_ok]

private theorem keyed_loop1_from [host : OutputHost]
    (keys out : Slice Bytes32) (input : Slice U8) (runPlat : platform.Platform)
    (spec : Bytes32 → Bytes32)
    (hspec : ∀ k (hk : k < keys.val.length),
      host.hash_serial_on input (wordsFromLeSpec (keys.val[k]'hk)) 16#u8 runPlat =
      ok (spec (keys.val[k]'hk)))
    (hkl : keys.val.length = out.val.length)
    (rem k : Nat) (hkr : k + rem = keys.val.length) (back : KeyedPair → KeyedPair) :
    ∃ e, throughput.hash_many_keyed_one_loop1 (keyedIt keys out k) back input runPlat = ok (back e) ∧
      e.snd.slice.val.length = out.val.length ∧
      ∀ i (hi : i < keys.val.length), k ≤ i →
        e.snd.slice.val[i]? = some (spec (keys.val[i]'hi)) := by
  induction rem generalizing k back with
  | zero =>
    have hk_end : k = keys.val.length := by omega
    subst hk_end
    refine ⟨keyedIt keys out keys.val.length, ?_, rfl, fun i hi hge => by omega⟩
    unfold throughput.hash_many_keyed_one_loop1
    rw [loop.eq_1]; dsimp only
    simp only [keyed_loop1_last keys out input runPlat, bind_ok]
  | succ rem ih =>
    have hk : k < keys.val.length := by omega
    let x : Bytes32 := spec (keys.val[k]'hk)
    obtain ⟨e, he, hel, hpost⟩ := ih (k + 1) (by omega) (fun z => back (keyedStore k x z))
    refine ⟨keyedStore k x e, ?_, ?_, ?_⟩
    · unfold throughput.hash_many_keyed_one_loop1
      rw [loop.eq_1]; dsimp only
      simp only [keyed_loop1_body keys out input runPlat spec hspec hkl k hk, bind_ok]
      exact he
    · simp [keyedStore, Slice.setAtNat, hel]
    · intro i hi hge
      by_cases hki : k = i
      · subst hki; simp [keyedStore, Slice.setAtNat, hel, ← hkl, hi, x]
      · simpa [keyedStore, Slice.setAtNat, List.getElem?_set, hki, Ne.symm hki] using hpost i hi (by omega)

/-- **Theorem (`hash_many_keyed_one_long_exact`):** For equal non-empty `keys`/`out`
    and `input.len > 64`, `hash_many_keyed_one` acquires `Sme2Turn::take plat (input.len >= 16384)`
    and hashes every lane `j` via `hash_serial_on input (wordsFromLeSpec keys[j]) 16 turn.platform`. -/
theorem hash_many_keyed_one_long_exact [host : OutputHost]
    (keys : Slice Bytes32) (input : Slice U8) (out : Slice Bytes32)
    (plat : platform.Platform) (turn : platform.Sme2Turn)
    (spec : Bytes32 → Bytes32)
    (hkl : keys.val.length = out.val.length)
    (hne : 0 < out.val.length)
    (hlong : 64 < input.val.length)
    (hdet : host.detect = ok plat)
    (htake : host.take plat (decide (16384 ≤ input.val.length)) = ok turn)
    (hserial : ∀ k (hk : k < keys.val.length),
      host.hash_serial_on input (wordsFromLeSpec (keys.val[k]'hk)) 16#u8 turn.platform =
      ok (spec (keys.val[k]'hk))) :
    ∃ out', throughput.hash_many_keyed_one keys input out = ok out' ∧
      out'.val.length = out.val.length ∧
      ∀ j (hj : j < out.val.length) (hj' : j < out'.val.length),
        out'.val[j]'hj' = spec (keys.val[j]'(by omega)) := by
  have hlen_eq : keys.len = out.len := UScalar.eq_of_val_eq (by simp [Slice.len, hkl])
  have hnemp : core.slice.Slice.is_empty out = ok false := by
    unfold core.slice.Slice.is_empty
    simp [show out.val.length ≠ 0 by omega]
  have hnot_le : ¬ (input.len ≤ BLOCK_LEN) := by
    unfold BLOCK_LEN; intro hle; have : input.val.length ≤ 64 := hle; omega
  have hge_eq : decide (input.len ≥ 16384#usize) = decide (16384 ≤ input.val.length) := by
    by_cases h : 16384 ≤ input.val.length
    · have h1 : input.len ≥ 16384#usize := by change (16384#usize).val ≤ input.len.val; simp [Slice.len, h]
      simp [h, h1]
    · have h1 : ¬ (input.len ≥ 16384#usize) := by
        intro hge; apply h; change (16384#usize).val ≤ input.len.val at hge; simpa [Slice.len] using hge
      simp [h, h1]
  obtain ⟨e, he, hel, hpost⟩ :=
    keyed_loop1_from keys out input turn.platform spec hserial hkl keys.val.length 0 (by omega) id
  refine ⟨e.snd.slice, ?_, hel, ?_⟩
  · unfold throughput.hash_many_keyed_one platform.Platform.detect platform.Sme2Turn.take
    simp only [hlen_eq, ↓reduceIte, hdet, bind_ok, hnemp, Bool.false_eq_true, hnot_le,
               sme2_sized_len_eq, hge_eq, htake, platform.Sme2Turn.impl.platform,
               core.slice.Slice.iter, core.slice.Slice.iter_mut,
               output_api.core.iter.traits.iterator.Iterator.zip.trait_default,
               output_api.core.iter.ZipConstruct.build,
               output_api.core.iter.traits.collect.IntoIterator.Blanket, uncurry_apply_pair]
    have hloop : throughput.hash_many_keyed_one_loop1 ⟨⟨keys, 0⟩, ⟨out, 0⟩⟩ (fun z => z) input turn.platform = ok e := he
    rw [hloop, bind_ok]
  · intro j hj hj'
    have hj_k : j < keys.val.length := by omega
    exact Option.some.inj ((List.getElem?_eq_getElem hj').symm.trans (hpost j hj_k (Nat.zero_le _)))

end OutputVerify
