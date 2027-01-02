"""Concrete Lean 4 refutation witnesses for every planted control in output_controls.py.

Each witness compiles against the *mutated* `Api.Funs` extraction (`output_api`)
and proves `OutputWitness.refutes : Prop` showing that the mutated Rust function
violates the exported specification on a concrete input (checked with strictly
standard Lean axioms `[propext, Classical.choice, Quot.sound]`).

A behavior-preserving neutral refactor or cross-swapped mutant cannot satisfy
the refutation witness, preventing false-positive control passes.
"""

COMMON_HEADER = """import Checked
import Api.Funs

open Aeneas Aeneas.Std Result ControlFlow Error output_api Checked

set_option linter.concreteInstances false
set_option warn.classDefReducibility false

namespace OutputWitness

def zeroCV : Array U32 8#usize := Array.repeat 8#usize 0#u32
def zeroBytes32 : Array U8 32#usize := Array.repeat 32#usize 0#u8
def oneBytes32 : Array U8 32#usize := Array.repeat 32#usize 1#u8
def zeroBlock64 : Array U8 64#usize := Array.repeat 64#usize 0#u8
def zeroRows8 : Array (Array U8 32#usize) 8#usize := Array.repeat 8#usize zeroBytes32

theorem res_ok_inj {α : Type _} {a b : α} (h : ok a = ok b) : a = b := by
  have hm := congrArg Result.match h
  simpa using hm

theorem res_fail_ne_ok {α : Type _} (e : Error) (a : α) : fail e ≠ ok a := by
  intro h
  have hm := congrArg Result.match h
  simp at hm

def baseHost : OutputHost := {
  detect := ok output_api.platform.Platform.NEON
  take := fun p _ => ok { platform := p, held := false }
  compress_in_place := fun _ _ _ _ _ _ => ok zeroCV
  compress_one_at := fun out _ _ _ _ _ => ok (Array.repeat out 0#u8)
  hash_many_keyed_one_block := fun _ _ _ o _ => ok (0#usize, o)
  hash_serial_blocks_on := fun _ _ _ _ => ok zeroBytes32
  hash_serial_on := fun _ _ _ _ => ok zeroBytes32
}

def sampleOutput (ctr : U64) (fl : U8) : hasher.Output := {
  block := zeroBlock64
  input_chaining_value := zeroCV
  block_len := 64#u8
  counter := ctr
  flags := fl
  platform := output_api.platform.Platform.NEON
}

def sampleStack (len : Usize) (wide : U64) : hasher.CvStack := {
  cvs := Array.repeat 55#usize none
  len := len
  wide := wide
  widths := Array.repeat 8#usize 0#u8
  ready := 0#u64
  rows := Array.repeat 8#usize (Array.repeat 32#usize none)
}

def sampleDomain (fl : U8) : domain.Domain := {
  key := zeroCV
  flags := fl
}

def sampleBlocks : block.Blocks := {
  ptr := core.ptr.non_null.NonNull.mkDangling
  len := 0#usize
  _borrow := ()
}

def bytesOfCV (words : Array U32 8#usize) : Array U8 32#usize :=
  Array.from (words.val.flatMap fun w => (core.num.U32.to_le_bytes w).val) (by
    have hw : words.val.length = 8 := by have := words.property; simp
    have h4 : ∀ w : U32, (core.num.U32.to_le_bytes w).val.length = 4 := fun w => by
      have := (core.num.U32.to_le_bytes w).property; simp
    rw [List.length_flatMap]
    have hmap : List.map (fun w => (core.num.U32.to_le_bytes w).val.length) words.val =
        List.replicate 8 4 := by
      apply List.ext_getElem (by simp [hw]); intro i hi _; simp [h4]
    rw [hmap]; simp)

theorem copy_slice_ok_w (dst src : Slice U8) (h : dst.val.length = src.val.length) :
    core.slice.Slice.copy_from_slice core.marker.CopyU8 dst src = ok src := by
  have h1 : dst.len = src.len := UScalar.eq_of_val_eq (by simp [Slice.len, h])
  unfold core.slice.Slice.copy_from_slice
  simp only [h1, ↓reduceIte]

theorem depth_eq_55_w : hasher.DEPTH = ok 55#usize := by
  unfold hasher.DEPTH MAX_DEPTH
  change UScalar.add 54#usize 1#usize = ok 55#usize
  have hchk : UScalar.check_bounds UScalarTy.Usize ((54#usize).val + (1#usize).val) = true := by
    simp [UScalar.check_bounds]; scalar_tac
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt ofOption
  simp only [hchk, ↓reduceDIte]; rfl

theorem sme2_sized_len_eq_w : SME2_SIZED_LEN = ok 16384#usize := by
  unfold SME2_SIZED_LEN CHUNK_LEN
  change UScalar.mul 16#usize 1024#usize = ok 16384#usize
  have hchk : UScalar.check_bounds UScalarTy.Usize ((16#usize).val * (1024#usize).val) = true := by
    simp [UScalar.check_bounds]; scalar_tac
  unfold UScalar.mul UScalar.tryMk UScalar.tryMkOpt ofOption
  simp only [hchk, ↓reduceDIte]; rfl
"""

WORDS_LE_HELPER = """
private abbrev WPair :=
  core.iter.adapters.zip.Zip (core.slice.iter.IterMut U32) (core.slice.iter.Iter (Array U8 4#usize))

private def wIt (s : Slice U32) (p : Array U8 32#usize) (k : Nat) : WPair :=
  ⟨⟨s, k⟩, ⟨Chunks.full 4#usize p.to_slice, k⟩⟩

private def wStore (k : Nat) (x : U32) (e : WPair) : WPair :=
  { e with fst := { e.fst with slice := e.fst.slice.setAtNat k x } }

private theorem words_le_loop_ok (s : Slice U32) (p : Array U8 32#usize) (hl : s.val.length = 8)
    (rem k : Nat) (hkr : k + rem = 8) (back : WPair → WPair) :
    ∃ e, platform.words_from_le_bytes_32_loop (wIt s p k) back = ok (back e) := by
  induction rem generalizing k back with
  | zero =>
    have hk8 : k = 8 := by omega
    subst hk8
    refine ⟨wIt s p 8, ?_⟩
    unfold platform.words_from_le_bytes_32_loop
    rw [loop.eq_1]; dsimp only
    unfold platform.words_from_le_bytes_32_loop.body
    have h0 : ¬ (8 < s.len.val) := by simp [Slice.len, hl]
    simp only [wIt,
      output_api.core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
      output_api.core.iter.ZipStep.step, core.slice.iter.IteratorIterMut.next,
      h0, ↓reduceDIte, uncurry_apply_pair, bind_ok]
  | succ rem ih =>
    have hk : k < 8 := by omega
    have h0 : k < s.len.val := by simp [Slice.len, hl, hk]
    have hchunks : (Chunks.full 4#usize p.to_slice).val.length = 8 := by
      have hp : p.val.length = 32 := by have := p.property; simp
      simp [Chunks.full, Array.to_slice, hp]
    have h1 : k < (Chunks.full 4#usize p.to_slice).len.val := by simp [Slice.len, hchunks, hk]
    let chunk := (Chunks.full 4#usize p.to_slice)[k]'h1
    let w := core.num.U32.from_le_bytes chunk
    obtain ⟨e, he⟩ := ih (k + 1) (by omega) (fun z => back (wStore k w z))
    refine ⟨wStore k w e, ?_⟩
    unfold platform.words_from_le_bytes_32_loop
    rw [loop.eq_1]; dsimp only
    have hbody : platform.words_from_le_bytes_32_loop.body (wIt s p k) back =
        ok (cont (wIt s p (k + 1), fun z => back (wStore k w z))) := by
      unfold platform.words_from_le_bytes_32_loop.body
      simp only [wIt,
        output_api.core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
        output_api.core.iter.ZipStep.step, core.slice.iter.IteratorIterMut.next,
        core.slice.iter.IteratorSliceIter.next, h0, h1, ↓reduceDIte, uncurry_apply_pair,
        bind_ok, Std.lift, Option.map_some, wStore, w, chunk]
      rfl
    rw [hbody, bind_ok]
    exact he

private theorem words_from_le_terminates (p : Array U8 32#usize) :
    ∃ w, platform.words_from_le_bytes_32 p = ok w := by
  let init : Array U32 8#usize := Array.repeat 8#usize 0#u32
  have hread : core.slice.Slice.as_chunks 4#usize p.to_slice =
      ok (Chunks.full 4#usize p.to_slice, Chunks.tail 4#usize p.to_slice) := by
    simp [core.slice.Slice.as_chunks]
  obtain ⟨e, he⟩ := words_le_loop_ok init.to_slice p (by simp [init, Array.to_slice]) 8 0 rfl id
  refine ⟨init.from_slice e.fst.slice, ?_⟩
  unfold platform.words_from_le_bytes_32
  simp only [Std.lift, Array.to_slice_mut, core.slice.Slice.iter_mut, hread,
             output_api.core.iter.traits.iterator.Iterator.zip.trait_default,
             output_api.core.iter.ZipConstruct.build,
             SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
             bind_ok, uncurry_apply_pair]
  change (do let back ← platform.words_from_le_bytes_32_loop (wIt init.to_slice p 0) id
             ok (init.from_slice back.fst.slice)) = _
  rw [he]; exact Aeneas.Std.bind_ok _ _
"""

COMMON_FOOTER = """
end OutputWitness

#print axioms OutputWitness.refutes
"""

WITNESS_BODIES: dict[str, str] = {}

WITNESS_BODIES.update({
    # 1. `le_bytes`: uses `to_be_bytes` instead of `to_le_bytes`.
    'le_bytes_be': """
private abbrev LePair :=
  core.iter.adapters.zip.Zip (core.slice.iter.ChunksExactMut U8) (core.slice.iter.Iter U32)

private def leIt (out : Slice U8) (cv : Array U32 8#usize) (k : Nat) : LePair :=
  ⟨⟨out, 4, 4 * k⟩, ⟨cv.to_slice, k⟩⟩

private def leBePut (k : Nat) (w : U32) (z : LePair) : LePair :=
  { z with fst := { z.fst with buf := z.fst.buf.setSlice! (4 * k) (core.num.U32.to_be_bytes w).val } }

private theorem le_be_write_drop (s : Slice U8) (i : Nat) (x : Array U8 4#usize) (h : i + 4 ≤ s.val.length) :
    (s.setSlice! i x.val).val.drop i = x.val ++ s.val.drop (i + 4) := by
  have hx : x.val.length = 4 := by have := x.property; simp
  have hmin : min x.val.length (s.val.length - i) = 4 := by omega
  have htk : x.val.take 4 = x.val := List.take_of_length_le (by omega)
  have hlen_tk : (s.val.take i).length = i := by rw [List.length_take]; omega
  rw [Slice.setSlice!_val, List.setSlice!, hmin, htk, List.append_assoc, List.drop_left' hlen_tk]

private theorem le_be_loop (out : Slice U8) (cv : Array U32 8#usize) (hlen : out.val.length = 32)
    (r k : Nat) (hkr : k + r = 8) (back : LePair → LePair) :
    ∃ z, hasher.le_bytes_loop (leIt out cv k) back = ok (back z) ∧
      z.fst.buf.val.length = 32 ∧
      z.fst.buf.val.drop (4 * k) =
        (cv.val.drop k).flatMap (fun w => (core.num.U32.to_be_bytes w).val) := by
  induction r generalizing k back with
  | zero =>
    have hk8 : k = 8 := by omega
    subst hk8
    refine ⟨leIt out cv 8, ?_, hlen, ?_⟩
    · unfold hasher.le_bytes_loop; rw [loop.eq_1]; dsimp only
      unfold hasher.le_bytes_loop.body
      have hno : ¬ (4 * 8 + 4 ≤ out.val.length) := by omega
      simp only [leIt,
        output_api.core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
        output_api.core.iter.ZipStep.step,
        core.slice.iter.ChunksExactMut.Insts.CoreIterTraitsIteratorIteratorMutASlice.next,
        hno, ↓reduceIte, bind_ok, uncurry_apply_pair]
    · simp [leIt, List.drop_eq_nil_of_le (by omega : out.val.length ≤ 32)]
  | succ r ih =>
    have hk : k < 8 := by omega
    have hcv : cv.val.length = 8 := by have := cv.property; simp
    have hi : k < cv.to_slice.len.val := by simp [Array.to_slice, Slice.len, hcv, hk]
    have hsp : 4 * k + 4 ≤ out.val.length := by omega
    let w : U32 := cv.val[k]'(by omega)
    have hcp := copy_slice_ok_w (Chunks.view out (4 * k) 4) (core.num.U32.to_be_bytes w).to_slice (by
      have h4 : (core.num.U32.to_be_bytes w).val.length = 4 := by have := (core.num.U32.to_be_bytes w).property; simp
      simp [Chunks.view, Array.to_slice, h4]; omega)
    obtain ⟨z, hrun, hzlen, hpost⟩ := ih (k + 1) (by omega) (fun e => back (leBePut k w e))
    refine ⟨leBePut k w z, ?_, by simp [leBePut, hzlen], ?_⟩
    · unfold hasher.le_bytes_loop; rw [loop.eq_1]; dsimp only
      have hstep : hasher.le_bytes_loop.body (leIt out cv k) back =
          ok (cont (leIt out cv (k + 1), fun z => back (leBePut k w z))) := by
        unfold hasher.le_bytes_loop.body
        simp only [leIt,
          output_api.core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
          output_api.core.iter.ZipStep.step,
          core.slice.iter.ChunksExactMut.Insts.CoreIterTraitsIteratorIteratorMutASlice.next,
          hsp, ↓reduceIte, core.slice.iter.IteratorSliceIter.next, hi, ↓reduceDIte,
          bind_ok, uncurry_apply_pair, Std.lift, Option.map_some]
        erw [Slice.getElem_Nat_eq cv.to_slice k hi]
        simp only [Array.val_to_slice]
        rw [show (cv.val[k]'(by omega)) = w from rfl, hcp, bind_ok]
        simp only [leBePut, Nat.mul_succ, Array.val_to_slice]
      rw [hstep, bind_ok]; exact hrun
    · rw [Nat.mul_succ] at hpost
      simp only [leBePut, le_be_write_drop z.fst.buf (4 * k) (core.num.U32.to_be_bytes w) (by omega),
                 hpost, List.drop_eq_getElem_cons (by omega : k < cv.val.length),
                 List.flatMap_cons, w]

def w1 : Array U32 8#usize := zeroCV.set 0#usize 1#u32

theorem refutes : hasher.le_bytes w1 ≠ ok (bytesOfCV w1) := by
  let init : Array U8 32#usize := Array.repeat 32#usize 0#u8
  obtain ⟨z, hrun, hzlen, hpost⟩ := le_be_loop init.to_slice w1 (by simp [init, Array.to_slice]) 8 0 rfl id
  have heval : hasher.le_bytes w1 = ok (init.from_slice z.fst.buf) := by
    unfold hasher.le_bytes
    simp only [Std.lift, Array.to_slice_mut, core.slice.Slice.chunks_exact_mut,
               show (4#usize).val ≠ 0 by decide, ↓reduceIte,
               output_api.core.iter.traits.iterator.Iterator.zip.trait_default,
               output_api.core.iter.ZipConstruct.build,
               SharedArray.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
               bind_ok, uncurry_apply_pair]
    change (do let back ← hasher.le_bytes_loop (leIt init.to_slice w1 0) id; ok (init.from_slice back.fst.buf)) = _
    rw [hrun]; exact Aeneas.Std.bind_ok _ _
  rw [heval]
  intro h
  have heq := res_ok_inj h
  have hval := congrArg (fun a : Array U8 32#usize => a.val[0]?) heq
  rw [Array.from_slice_val _ _ (by simpa [init] using hzlen)] at hval
  simp only [Nat.mul_zero, List.drop_zero] at hpost
  rw [hpost] at hval
  have hw1_head : ∃ t, w1.val = 1#u32 :: t := by
    refine ⟨List.replicate 7 0#u32, ?_⟩
    simp only [w1, zeroCV, Array.set_val_eq, Array.repeat_val, show (8#usize).val = 8 from rfl,
               show (0#usize).val = 0 from rfl]; rfl
  rcases hw1_head with ⟨t, ht⟩
  have hbe_len : (core.num.U32.to_be_bytes 1#u32).val.length = 4 := by
    have := (core.num.U32.to_be_bytes 1#u32).property; simp
  have hle_len : (core.num.U32.to_le_bytes 1#u32).val.length = 4 := by
    have := (core.num.U32.to_le_bytes 1#u32).property; simp
  have hlen4 : (1#u32).bv.toLEBytes.length = 4 := by rw [BitVec.toLEBytes_length]; rfl
  have hbe_eq : (w1.val.flatMap fun w => (core.num.U32.to_be_bytes w).val)[0]? =
      some (@UScalar.mk UScalarTy.U8 ((1#u32).bv.toLEBytes[3]'(by rw [hlen4]; decide))) := by
    rw [ht, List.flatMap_cons, List.getElem?_append_left (by omega)]
    have hv : (core.num.U32.to_be_bytes 1#u32).val = (1#u32).bv.toBEBytes.map (@UScalar.mk UScalarTy.U8) := by
      simp [core.num.U32.to_be_bytes]
    rw [hv, BitVec.toBEBytes, List.getElem?_map, List.getElem?_eq_getElem (by simp),
        List.getElem_reverse (by simp)]
    simp
  have hle_eq : (bytesOfCV w1).val[0]? =
      some (@UScalar.mk UScalarTy.U8 ((1#u32).bv.toLEBytes[0]'(by rw [hlen4]; decide))) := by
    simp only [bytesOfCV, Array.from_val]
    rw [ht, List.flatMap_cons, List.getElem?_append_left (by omega)]
    have hv : (core.num.U32.to_le_bytes 1#u32).val = (1#u32).bv.toLEBytes.map (@UScalar.mk UScalarTy.U8) := by
      simp [core.num.U32.to_le_bytes]
    rw [hv, List.getElem?_map, List.getElem?_eq_getElem (by simp)]; rfl
  rw [hbe_eq, hle_eq] at hval
  have hbyte : ((1#u32).bv.toLEBytes[3]'(by rw [hlen4]; decide)) =
      ((1#u32).bv.toLEBytes[0]'(by rw [hlen4]; decide)) :=
    congrArg UScalar.bv (Option.some.inj hval)
  have hbit3 := BitVec.toLEBytes_getElem_testBit (1#u32).bv 3 0 (by rw [hlen4]; decide) (by decide)
  have hbit0 := BitVec.toLEBytes_getElem_testBit (1#u32).bv 0 0 (by rw [hlen4]; decide) (by decide)
  have htb := congrArg (fun b : Byte => b.testBit 0) hbyte
  rw [hbit3, hbit0] at htb
  exact (by decide : (1#u32).bv[8 * 3 + 0] ≠ (1#u32).bv[8 * 0 + 0]) htb
""",
    # 2. `words_from_le_bytes_32`: uses `from_be_bytes` instead of `from_le_bytes`.
    'words_from_le_be': """
private abbrev WordPair :=
  core.iter.adapters.zip.Zip (core.slice.iter.IterMut U32) (core.slice.iter.Iter (Array U8 4#usize))

private def wordIt (s : Slice U32) (p : Array U8 32#usize) (k : Nat) : WordPair :=
  ⟨⟨s, k⟩, ⟨Chunks.full 4#usize p.to_slice, k⟩⟩

private def wordStore (k : Nat) (x : U32) (e : WordPair) : WordPair :=
  { e with fst := { e.fst with slice := e.fst.slice.setAtNat k x } }

private theorem words_be_loop (s : Slice U32) (p : Array U8 32#usize) (hl : s.val.length = 8)
    (rem k : Nat) (hkr : k + rem = 8) (back : WordPair → WordPair) :
    ∃ e, platform.words_from_le_bytes_32_loop (wordIt s p k) back = ok (back e) ∧
      e.fst.slice.val.length = 8 ∧
      ∀ i (hi : i < 8), k ≤ i →
        e.fst.slice.val[i]? = some (core.num.U32.from_be_bytes
          ((Chunks.full 4#usize p.to_slice).val[i]'(by have := p.property; simp [Chunks.full, Array.to_slice]; omega))) := by
  have hchunks : (Chunks.full 4#usize p.to_slice).val.length = 8 := by
    have := p.property; simp [Chunks.full, Array.to_slice]
  induction rem generalizing k back with
  | zero =>
    have hk8 : k = 8 := by omega
    subst hk8
    refine ⟨wordIt s p 8, ?_, hl, fun i hi hge => by omega⟩
    unfold platform.words_from_le_bytes_32_loop; rw [loop.eq_1]; dsimp only
    unfold platform.words_from_le_bytes_32_loop.body
    have h0 : ¬ (8 < s.len.val) := by simp [Slice.len, hl]
    simp only [wordIt,
      output_api.core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
      output_api.core.iter.ZipStep.step, core.slice.iter.IteratorIterMut.next,
      h0, ↓reduceDIte, uncurry_apply_pair, bind_ok]
  | succ rem ih =>
    have hk : k < 8 := by omega
    have h0 : k < s.len.val := by simp [Slice.len, hl, hk]
    have h1 : k < (Chunks.full 4#usize p.to_slice).len.val := by simp [Slice.len, hchunks, hk]
    let x := core.num.U32.from_be_bytes ((Chunks.full 4#usize p.to_slice).val[k]'(by omega))
    obtain ⟨e, he, hel, hpost⟩ := ih (k + 1) (by omega) (fun z => back (wordStore k x z))
    refine ⟨wordStore k x e, ?_, by simp [wordStore, Slice.setAtNat, hel], ?_⟩
    · unfold platform.words_from_le_bytes_32_loop; rw [loop.eq_1]; dsimp only
      have hbody : platform.words_from_le_bytes_32_loop.body (wordIt s p k) back =
          ok (cont (wordIt s p (k + 1), fun e => back (wordStore k x e))) := by
        unfold platform.words_from_le_bytes_32_loop.body
        simp only [wordIt,
          output_api.core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
          output_api.core.iter.ZipStep.step, core.slice.iter.IteratorIterMut.next,
          core.slice.iter.IteratorSliceIter.next, h0, h1, ↓reduceDIte,
          uncurry_apply_pair, bind_ok, Std.lift, Option.map_some, wordStore, x]
        rfl
      rw [hbody, bind_ok]; exact he
    · intro i hi hge
      by_cases hki : k = i
      · subst hki; simp [wordStore, Slice.setAtNat, hel, hi, x]
      · simpa [wordStore, Slice.setAtNat, List.getElem?_set, hki, Ne.symm hki] using hpost i hi (by omega)

def b1 : Array U8 32#usize := zeroBytes32.set 0#usize 1#u8

theorem refutes : platform.words_from_le_bytes_32 b1 ≠ ok (zeroCV.set 0#usize 1#u32) := by
  let init : Array U32 8#usize := Array.repeat 8#usize 0#u32
  have hread : core.slice.Slice.as_chunks 4#usize b1.to_slice =
      ok (Chunks.full 4#usize b1.to_slice, Chunks.tail 4#usize b1.to_slice) := by
    simp [core.slice.Slice.as_chunks]
  obtain ⟨e, he, hel, hpost⟩ := words_be_loop init.to_slice b1 (by simp [init, Array.to_slice]) 8 0 rfl id
  have heval : platform.words_from_le_bytes_32 b1 = ok (init.from_slice e.fst.slice) := by
    unfold platform.words_from_le_bytes_32
    simp only [Std.lift, Array.to_slice_mut, core.slice.Slice.iter_mut, hread,
               output_api.core.iter.traits.iterator.Iterator.zip.trait_default,
               output_api.core.iter.ZipConstruct.build,
               SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
               bind_ok, uncurry_apply_pair]
    change (do let back ← platform.words_from_le_bytes_32_loop (wordIt init.to_slice b1 0) id
               ok (init.from_slice back.fst.slice)) = _
    rw [he]; exact Aeneas.Std.bind_ok _ _
  rw [heval]
  intro h
  have hval := congrArg (fun a : Array U32 8#usize => a.val[0]?) (res_ok_inj h)
  rw [Array.from_slice_val _ _ (by simpa [init] using hel), hpost 0 (by decide) (Nat.zero_le _)] at hval
  have hbe0 : core.num.U32.from_be_bytes ((Chunks.full 4#usize b1.to_slice).val[0]'(by decide)) = 16777216#u32 := by decide
  have hle0 : (zeroCV.set 0#usize 1#u32).val[0]? = some 1#u32 := by decide
  rw [hbe0, hle0] at hval
  exact (by decide : (16777216#u32 : U32) ≠ 1#u32) (Option.some.inj hval)
""",
    # 3. `Output::chaining_value`: passes counter 0 instead of `self.counter`.
    'output_chaining_value_zero_counter': """
def ctrHost : OutputHost := { baseHost with
  compress_in_place := fun _ _ _ _ ctr _ =>
    if ctr = 1#u64 then ok zeroCV else fail .panic
}

theorem refutes :
    @hasher.Output.chaining_value ctrHost (sampleOutput 1#u64 0#u8) ≠ ok (bytesOfCV zeroCV) := by
  have hcomp : @platform.Platform.compress_in_place ctrHost output_api.platform.Platform.NEON
      zeroCV zeroBlock64 64#u8 0#u64 0#u8 = fail .panic := by
    change (if 0#u64 = 1#u64 then ok zeroCV else fail .panic) = fail .panic; simp
  unfold hasher.Output.chaining_value sampleOutput
  rw [hcomp, bind_fail]
  exact res_fail_ne_ok _ _
""",
    # 4. `Output::root_bytes`: zeroes out `ROOT` (`self.flags | (ROOT & 0)`).
    'output_root_bytes_drop_root_flag': """
def flagHost : OutputHost := { baseHost with
  compress_in_place := fun _ _ _ _ _ fl =>
    if fl = 8#u8 then ok zeroCV else fail .panic
}

theorem refutes :
    @hasher.Output.root_bytes flagHost (sampleOutput 0#u64 0#u8) ≠ ok (bytesOfCV zeroCV) := by
  have hcomp : @platform.Platform.compress_in_place flagHost output_api.platform.Platform.NEON
      zeroCV zeroBlock64 64#u8 0#u64 (0#u8 ||| (8#u8 &&& 0#u8)) = fail .panic := by
    change (if (0#u8 ||| (8#u8 &&& 0#u8)) = 8#u8 then ok zeroCV else fail .panic) = fail .panic; simp
  unfold hasher.Output.root_bytes sampleOutput ROOT
  simp only [show (1#u8 <<< 3#i32 : Result U8) = ok 8#u8 by rfl, bind_ok, Std.lift]
  rw [hcomp, bind_fail]
  exact res_fail_ne_ok _ _
""",
    # 5. `Output::root_bytes`: keeps `self.counter` instead of forcing 0.
    'output_root_bytes_keep_counter': """
def ctr0Host : OutputHost := { baseHost with
  compress_in_place := fun _ _ _ _ ctr _ =>
    if ctr = 0#u64 then ok zeroCV else fail .panic
}

theorem refutes :
    @hasher.Output.root_bytes ctr0Host (sampleOutput 1#u64 0#u8) ≠ ok (bytesOfCV zeroCV) := by
  have hcomp : @platform.Platform.compress_in_place ctr0Host output_api.platform.Platform.NEON
      zeroCV zeroBlock64 64#u8 1#u64 (0#u8 ||| 8#u8) = fail .panic := by
    change (if 1#u64 = 0#u64 then ok zeroCV else fail .panic) = fail .panic; simp
  unfold hasher.Output.root_bytes sampleOutput ROOT
  simp only [show (1#u8 <<< 3#i32 : Result U8) = ok 8#u8 by rfl, bind_ok, Std.lift]
  rw [hcomp, bind_fail]
  exact res_fail_ne_ok _ _
""",
    # 6. `Output::root_hash`: calls `chaining_value` instead of `root_bytes`.
    'output_root_hash_calls_cv': """
def rootFlagHost : OutputHost := { baseHost with
  compress_in_place := fun _ _ _ _ _ fl =>
    if fl = 8#u8 then ok zeroCV else fail .panic
}

theorem refutes :
    @hasher.Output.root_hash rootFlagHost (sampleOutput 0#u64 0#u8) ≠ ok (bytesOfCV zeroCV) := by
  have hcomp : @platform.Platform.compress_in_place rootFlagHost output_api.platform.Platform.NEON
      zeroCV zeroBlock64 64#u8 0#u64 0#u8 = fail .panic := by
    change (if 0#u8 = 8#u8 then ok zeroCV else fail .panic) = fail .panic; simp
  unfold hasher.Output.root_hash hasher.Output.chaining_value sampleOutput
  simp only [massert, ↓reduceIte, bind_ok]
  rw [hcomp, bind_fail, bind_fail]
  exact res_fail_ne_ok _ _
""",
})

WITNESS_BODIES.update({
    # 7. `parent_output`: swaps left and right children into `block`.
    'parent_output_swap_children': """
theorem refutes :
    ∀ o, hasher.parent_output oneBytes32 zeroBytes32 zeroCV 0#u8 output_api.platform.Platform.NEON = ok o →
      o.block.val[0]? ≠ some 1#u8 := by
  intro o h
  unfold hasher.parent_output BLOCK_LEN PARENT at h
  have htry : U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from 64#usize = ok (core.result.Result.Ok 64#u8) := by
    unfold U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from core.num.tryFromUScalar
    split
    · congr 2; apply UScalar.eq_of_val_eq; simp [UScalar.cast_val_eq]
    · rename_i hn; exfalso; apply hn; scalar_tac
  let blk0 : Array U8 64#usize := Array.repeat 64#usize 0#u8
  have h1_sl : core.slice.index.SliceIndexRangeToUsizeSlice.index_mut { «end» := 32#usize } blk0.to_slice =
      ok (Slice.from (blk0.val.slice 0 32) (by scalar_tac),
          fun s' => Slice.from (blk0.val.setSlice! 0 s'.val) (by scalar_tac)) := by
    unfold core.slice.index.SliceIndexRangeToUsizeSlice.index_mut
    simp only [show (32#usize).val ≤ blk0.to_slice.length by simp [blk0], ↓reduceIte]; rfl
  have h1_idx : core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) blk0 { «end» := 32#usize } =
      ok (Slice.from (blk0.val.slice 0 32) (by scalar_tac),
          fun s' => blk0.from_slice (Slice.from (blk0.val.setSlice! 0 s'.val) (by scalar_tac))) := by
    unfold core.array.Array.index_mut core.ops.index.IndexMutSlice
      core.slice.index.Slice.index_mut core.slice.index.SliceIndexRangeToUsizeSlice
    dsimp only; rw [h1_sl]; exact Aeneas.Std.bind_ok _ _
  have hcp1 : core.slice.Slice.copy_from_slice core.marker.CopyU8
      (Slice.from (blk0.val.slice 0 32) (by scalar_tac)) zeroBytes32.to_slice = ok zeroBytes32.to_slice :=
    copy_slice_ok_w _ _ (by simp [blk0, zeroBytes32, List.slice])
  let blk1 : Array U8 64#usize := blk0.from_slice (Slice.from (blk0.val.setSlice! 0 zeroBytes32.val) (by scalar_tac))
  have hblk1_val : blk1.val = List.replicate 64 0#u8 := by
    have hl1 : (Slice.from (blk0.val.setSlice! 0 zeroBytes32.val) (by scalar_tac)).val.length = (64#usize).val := by simp [blk0]
    rw [show blk1 = blk0.from_slice _ from rfl, Array.from_slice_val _ _ hl1, Slice.from_val, List.setSlice!]
    simp only [blk0, zeroBytes32, Array.repeat_val, List.length_replicate,
               show (64#usize).val = 64 from rfl, show (32#usize).val = 32 from rfl, Nat.sub_zero, Nat.zero_add,
               show min 32 64 = 32 by decide, List.take_replicate, List.drop_replicate,
               Nat.zero_min, Nat.min_self, List.replicate_zero, List.nil_append,
               show (64 : Nat) - 32 = 32 by decide]
    rw [← List.replicate_add]
  have h2_sl : core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut { start := 32#usize } blk1.to_slice =
      ok (blk1.to_slice.drop 32#usize, fun s' => Slice.from (blk1.val.setSlice! 32 s'.val) (by scalar_tac)) := by
    unfold core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut
    simp only [Array.val_to_slice, show (32#usize).val = 32 from rfl,
               show 32 ≤ blk1.to_slice.length by simp [blk1], ↓reduceIte]
  have h2_idx : core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) blk1 { start := 32#usize } =
      ok (blk1.to_slice.drop 32#usize,
          fun s' => blk1.from_slice (Slice.from (blk1.val.setSlice! 32 s'.val) (by scalar_tac))) := by
    unfold core.array.Array.index_mut core.ops.index.IndexMutSlice
      core.slice.index.Slice.index_mut core.slice.index.SliceIndexRangeFromUsizeSlice
    dsimp only; rw [h2_sl]; exact Aeneas.Std.bind_ok _ _
  have hcp2 : core.slice.Slice.copy_from_slice core.marker.CopyU8 (blk1.to_slice.drop 32#usize) oneBytes32.to_slice =
      ok oneBytes32.to_slice :=
    copy_slice_ok_w _ _ (by simp [Slice.drop, blk1, oneBytes32])
  simp only [show Array.repeat 64#usize 0#u8 = blk0 from rfl, h1_idx, bind_ok, Std.lift,
             uncurry_apply_pair, hcp1, Array.val_to_slice,
             show blk0.from_slice (Slice.from (blk0.val.setSlice! 0 zeroBytes32.val) (by scalar_tac)) = blk1 from rfl,
             h2_idx, hcp2, htry, core.result.Result.unwrap,
             show (1#u8 <<< 2#i32 : Result U8) = ok 4#u8 by rfl] at h
  have ho := congrArg hasher.Output.block (res_ok_inj h)
  rw [← ho, Array.from_slice_val _ _ (by simp [blk1]), Slice.from_val, List.setSlice!, hblk1_val]
  have htake : (List.replicate 64 0#u8).take 32 = List.replicate 32 0#u8 := by simp
  rw [htake, List.append_assoc, List.getElem?_append_left (by rw [List.length_replicate]; decide)]
  have h0 : (List.replicate 32 (0#u8 : U8))[0]? = some 0#u8 := by rw [List.getElem?_replicate]; simp
  rw [h0]
  intro h1
  exact (by decide : (0#u8 : U8) ≠ 1#u8) (Option.some.inj h1)
""",
    # 8. `parent_output`: zeroes out `PARENT` (`flags | (PARENT & 0)`).
    'parent_output_drop_parent_flag': """
theorem refutes :
    ∀ o, hasher.parent_output zeroBytes32 zeroBytes32 zeroCV 0#u8 output_api.platform.Platform.NEON = ok o →
      o.flags ≠ 4#u8 := by
  intro o h
  unfold hasher.parent_output BLOCK_LEN PARENT at h
  have htry : U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from 64#usize = ok (core.result.Result.Ok 64#u8) := by
    unfold U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from core.num.tryFromUScalar
    split
    · congr 2; apply UScalar.eq_of_val_eq; simp [UScalar.cast_val_eq]
    · rename_i hn; exfalso; apply hn; scalar_tac
  let blk0 : Array U8 64#usize := Array.repeat 64#usize 0#u8
  have h1_sl : core.slice.index.SliceIndexRangeToUsizeSlice.index_mut { «end» := 32#usize } blk0.to_slice =
      ok (Slice.from (blk0.val.slice 0 32) (by scalar_tac),
          fun s' => Slice.from (blk0.val.setSlice! 0 s'.val) (by scalar_tac)) := by
    unfold core.slice.index.SliceIndexRangeToUsizeSlice.index_mut
    simp only [show (32#usize).val ≤ blk0.to_slice.length by simp [blk0], ↓reduceIte]; rfl
  have h1_idx : core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) blk0 { «end» := 32#usize } =
      ok (Slice.from (blk0.val.slice 0 32) (by scalar_tac),
          fun s' => blk0.from_slice (Slice.from (blk0.val.setSlice! 0 s'.val) (by scalar_tac))) := by
    unfold core.array.Array.index_mut core.ops.index.IndexMutSlice
      core.slice.index.Slice.index_mut core.slice.index.SliceIndexRangeToUsizeSlice
    dsimp only; rw [h1_sl]; exact Aeneas.Std.bind_ok _ _
  have hcp1 : core.slice.Slice.copy_from_slice core.marker.CopyU8
      (Slice.from (blk0.val.slice 0 32) (by scalar_tac)) zeroBytes32.to_slice = ok zeroBytes32.to_slice :=
    copy_slice_ok_w _ _ (by simp [blk0, zeroBytes32, List.slice])
  let blk1 : Array U8 64#usize := blk0.from_slice (Slice.from (blk0.val.setSlice! 0 zeroBytes32.val) (by scalar_tac))
  have h2_sl : core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut { start := 32#usize } blk1.to_slice =
      ok (blk1.to_slice.drop 32#usize, fun s' => Slice.from (blk1.val.setSlice! 32 s'.val) (by scalar_tac)) := by
    unfold core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut
    simp only [Array.val_to_slice, show (32#usize).val = 32 from rfl,
               show 32 ≤ blk1.to_slice.length by simp [blk1], ↓reduceIte]
  have h2_idx : core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) blk1 { start := 32#usize } =
      ok (blk1.to_slice.drop 32#usize,
          fun s' => blk1.from_slice (Slice.from (blk1.val.setSlice! 32 s'.val) (by scalar_tac))) := by
    unfold core.array.Array.index_mut core.ops.index.IndexMutSlice
      core.slice.index.Slice.index_mut core.slice.index.SliceIndexRangeFromUsizeSlice
    dsimp only; rw [h2_sl]; exact Aeneas.Std.bind_ok _ _
  have hcp2 : core.slice.Slice.copy_from_slice core.marker.CopyU8 (blk1.to_slice.drop 32#usize) zeroBytes32.to_slice =
      ok zeroBytes32.to_slice :=
    copy_slice_ok_w _ _ (by simp [Slice.drop, blk1, zeroBytes32])
  simp only [show Array.repeat 64#usize 0#u8 = blk0 from rfl, h1_idx, bind_ok, Std.lift,
             uncurry_apply_pair, hcp1, Array.val_to_slice,
             show blk0.from_slice (Slice.from (blk0.val.setSlice! 0 zeroBytes32.val) (by scalar_tac)) = blk1 from rfl,
             h2_idx, hcp2, htry, core.result.Result.unwrap,
             show (1#u8 <<< 2#i32 : Result U8) = ok 4#u8 by rfl] at h
  have hfl : o.flags = (0#u8 ||| (4#u8 &&& 0#u8)) :=
    (congrArg hasher.Output.flags (res_ok_inj h)).symm
  rw [hfl]; decide
""",
    # 9. `ones`: returns `(x.count_ones() as usize) + 1`.
    'ones_add_one': """
theorem refutes : hasher.ones 0#u64 ≠ ok 0#usize := by
  unfold hasher.ones core.num.U64.count_ones
  have hpc : popcountAux (0#u64).val 64 = 0 := by decide
  simp only [bind_ok, Std.lift, hpc]
  intro h
  have heq := res_ok_inj h
  have hv := congrArg UScalar.val heq
  have h1 : (Std.Usize.wrapping_add (UScalar.cast .Usize (0#u32)) 1#usize).val = 1 := by
    rw [show Std.Usize.wrapping_add _ _ = UScalar.wrapping_add _ _ from rfl, UScalar.wrapping_add_val_eq]
    simp [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by scalar_tac)
  have hz : (UScalar.ofNatCore (ty := UScalarTy.U32) 0 (by scalar_tac)) = 0#u32 := rfl
  rw [hz, h1] at hv
  exact (by decide : (1 : Nat) ≠ (0#usize).val) hv
""",
    # 10. `CvStack::clear`: sets `len = 1` instead of `0`.
    'cv_stack_clear_one': """
theorem refutes : hasher.CvStack.clear (sampleStack 3#usize 0#u64) ≠ ok (sampleStack 0#usize 0#u64) := by
  unfold hasher.CvStack.clear sampleStack
  intro h
  have hl := congrArg (fun s : hasher.CvStack => s.len.val) (res_ok_inj h)
  exact (by decide : (1#usize).val ≠ (0#usize).val) hl
""",
    # 11. `CvStack::value`: weakens `i < self.len` to `i <= self.len`.
    'cv_stack_value_allow_oob': """
theorem refutes :
    hasher.CvStack.value (sampleStack 0#usize 1#u64) zeroRows8 0#usize ≠ fail .assertionFailure := by
  unfold hasher.CvStack.value hasher.CvStack.is_row hasher.ROWS sampleStack zeroRows8
  have hsh : (1#u64 >>> UScalar.cast .U32 0#usize) = ok 1#u64 := by
    have hcast : (UScalar.cast .U32 0#usize).val = 0 := by simp [UScalar.cast_val_eq]
    change UScalar.shiftRight_UScalar 1#u64 (UScalar.cast .U32 0#usize) = ok 1#u64
    unfold UScalar.shiftRight_UScalar UScalar.shiftRight
    simp only [UScalarTy.U64_numBits_eq, hcast, show (0 : Nat) < 64 by decide, ↓reduceIte]; rfl
  have hmod : (0#usize % 8#usize) = ok 0#usize := by
    change UScalar.rem 0#usize 8#usize = ok 0#usize
    unfold UScalar.rem
    split
    · congr 1
    · rename_i hn; exfalso; exact hn (by decide)
  have hidx : Array.index_usize (Array.repeat 8#usize zeroBytes32) 0#usize = ok zeroBytes32 := by
    unfold Array.index_usize; rfl
  simp only [massert, show (0#usize ≤ 0#usize) by decide, ↓reduceIte, bind_ok, hsh, Std.lift,
             show (1#u64 &&& 1#u64 = 1#u64) by decide, hmod, hidx]
  exact Ne.symm (res_fail_ne_ok _ _)
""",
    # 12. `CvStack::value`: inverts `if self.is_row(i)`.
    'cv_stack_value_invert_row': """
theorem refutes :
    hasher.CvStack.value (sampleStack 1#usize 1#u64) (Array.repeat 8#usize oneBytes32) 0#usize ≠ ok oneBytes32 := by
  unfold hasher.CvStack.value hasher.CvStack.is_row hasher.CvStack.cv_at sampleStack
  have hidx : Array.index_usize (Array.repeat 55#usize (none : Option (Array U8 32#usize))) 0#usize = ok none := by
    unfold Array.index_usize; rfl
  have hshr : Std.U64.wrapping_shr 1#u64 (UScalar.cast .U32 0#usize) = 1#u64 := by
    have hcast : (UScalar.cast .U32 0#usize).val = 0 := by simp [UScalar.cast_val_eq]
    apply UScalar.eq_of_val_eq
    have hbv := UScalar.wrapping_shr_bv_eq 1#u64 (UScalar.cast .U32 0#usize)
    have hnat : (Std.U64.wrapping_shr 1#u64 (UScalar.cast .U32 0#usize)).val =
        ((1#u64).bv.ushiftRight ((UScalar.cast .U32 0#usize).val % UScalarTy.U64.numBits)).toNat :=
      congrArg BitVec.toNat hbv
    rw [hnat, hcast]; simp
  simp only [massert, show (0#usize < 1#usize) by decide, ↓reduceIte, bind_ok, hshr, Std.lift,
             show (1#u64 &&& 1#u64 = 1#u64) by decide, hidx,
             core.mem.maybe_uninit.MaybeUninit.assume_init]
  exact res_fail_ne_ok _ _
""",
    # 13. `CvStack::push`: sets wide bit (`|=`) instead of clearing it (`&= !`).
    'cv_stack_push_set_wide': """
theorem refutes :
    ∀ s', hasher.CvStack.push (sampleStack 0#usize 0#u64) oneBytes32 = ok s' →
      s'.wide.bv.getLsbD 0 ≠ false := by
  intro s' h
  have hmut : Array.index_mut_usize (Array.repeat 55#usize (none : Option (Array U8 32#usize))) 0#usize =
      ok (none, (Array.repeat 55#usize (none : Option (Array U8 32#usize))).set 0#usize) := by
    unfold Array.index_mut_usize
    have hi : Array.index_usize (Array.repeat 55#usize (none : Option (Array U8 32#usize))) 0#usize = ok none := by
      unfold Array.index_usize; rfl
    rw [hi]; exact Aeneas.Std.bind_ok _ _
  have hshl : (1#u64 <<< UScalar.cast .U32 0#usize) = ok 1#u64 := by
    have hcast : (UScalar.cast .U32 0#usize).val = 0 := by simp [UScalar.cast_val_eq]
    change UScalar.shiftLeft_UScalar 1#u64 (UScalar.cast .U32 0#usize) = ok 1#u64
    unfold UScalar.shiftLeft_UScalar UScalar.shiftLeft
    simp only [UScalarTy.U64_numBits_eq, hcast, show (0 : Nat) < 64 by decide, ↓reduceIte]; rfl
  have hadd : (0#usize + 1#usize) = ok 1#usize := by
    change UScalar.add 0#usize 1#usize = ok 1#usize
    have hchk : UScalar.check_bounds UScalarTy.Usize ((0#usize).val + (1#usize).val) = true := by
      simp [UScalar.check_bounds]
      have := System.Platform.numBits_eq; rcases this with h | h <;> rw [h] <;> decide
    unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt ofOption
    simp only [hchk, ↓reduceDIte]; rfl
  unfold hasher.CvStack.push hasher.CvStack.set sampleStack core.mem.maybe_uninit.MaybeUninit.write at h
  simp only [depth_eq_55_w, massert, show (0#usize < 55#usize) by decide, ↓reduceIte, bind_ok,
             hmut, uncurry_apply_pair, Std.lift] at h
  rw [hshl, bind_ok, hadd, bind_ok] at h
  have hw : s'.wide = (0#u64 ||| 1#u64) :=
    (congrArg hasher.CvStack.wide (res_ok_inj h)).symm
  rw [hw]; decide
""",
    # 14. `CvStack::push`: adds 0 instead of 1 to `len`.
    'cv_stack_push_no_inc': """
theorem refutes :
    ∀ s', hasher.CvStack.push (sampleStack 0#usize 0#u64) oneBytes32 = ok s' →
      s'.len.val ≠ 1 := by
  intro s' h
  have hmut : Array.index_mut_usize (Array.repeat 55#usize (none : Option (Array U8 32#usize))) 0#usize =
      ok (none, (Array.repeat 55#usize (none : Option (Array U8 32#usize))).set 0#usize) := by
    unfold Array.index_mut_usize
    have hi : Array.index_usize (Array.repeat 55#usize (none : Option (Array U8 32#usize))) 0#usize = ok none := by
      unfold Array.index_usize; rfl
    rw [hi]; exact Aeneas.Std.bind_ok _ _
  unfold hasher.CvStack.push hasher.CvStack.set sampleStack core.mem.maybe_uninit.MaybeUninit.write at h
  simp only [depth_eq_55_w, massert, show (0#usize < 55#usize) by decide, ↓reduceIte, bind_ok,
             hmut, uncurry_apply_pair, Std.lift] at h
  have hl : s'.len = Std.Usize.wrapping_add 0#usize 0#usize :=
    (congrArg hasher.CvStack.len (res_ok_inj h)).symm
  rw [hl]
  have h0 : (Std.Usize.wrapping_add 0#usize 0#usize).val = 0 := by
    rw [show Std.Usize.wrapping_add 0#usize 0#usize = UScalar.wrapping_add 0#usize 0#usize from rfl,
        UScalar.wrapping_add_val_eq]; simp
  rw [h0]; decide
""",
    # 15. `TreeHasher::hash_blocks`: passes flags = 0 instead of `self.domain.flags()`.
    'tree_hasher_hash_blocks_zero_flags': """
def thBlocksHost : OutputHost := { baseHost with
  hash_serial_blocks_on := fun _ _ _ fl =>
    if fl = 16#u8 then ok zeroBytes32 else fail .panic
}

def sampleTreeHasherKeyed : throughput.TreeHasher := {
  domain := sampleDomain 16#u8
  platform := output_api.platform.Platform.NEON
}

theorem refutes :
    @throughput.TreeHasher.hash_blocks thBlocksHost sampleTreeHasherKeyed sampleBlocks ≠ ok zeroBytes32 := by
  have hs : @hash_serial_blocks_on thBlocksHost output_api.platform.Platform.NEON
      { sampleBlocks with _borrow := () } zeroCV 0#u8 = fail .panic := by
    change (if 0#u8 = 16#u8 then ok zeroBytes32 else fail .panic) = fail .panic; simp
  unfold throughput.TreeHasher.hash_blocks sampleTreeHasherKeyed sampleDomain
    domain.Domain.impl.key
  simp only [bind_ok]
  rw [hs]
  exact res_fail_ne_ok _ _
""",
})

WITNESS_BODIES.update({
    # 16. `TreeHasher::compressor`: forces `Platform::NEON` instead of preserving `self.platform`.
    'tree_hasher_compressor_force_neon': """
def sampleTreeHasher : throughput.TreeHasher := {
  domain := sampleDomain 0#u8
  platform := output_api.platform.Platform.SME2
}

theorem refutes :
    throughput.TreeHasher.compressor sampleTreeHasher ≠
      ok { domain := sampleDomain 0#u8, platform := output_api.platform.Platform.SME2 } := by
  unfold throughput.TreeHasher.compressor sampleTreeHasher
  intro h
  have hp := congrArg throughput.Compressor.platform (res_ok_inj h)
  cases hp
""",
    # 17. `Compressor::compress_at`: passes counter 0 instead of `counter`.
    'compressor_compress_at_zero_counter': """
def compHost : OutputHost := { baseHost with
  compress_one_at := fun out _ ctr _ _ _ =>
    if ctr = 1#u64 then ok (Array.repeat out 0#u8) else fail .panic
}

theorem refutes :
    @throughput.Compressor.compress_at compHost
      { domain := sampleDomain 0#u8, platform := output_api.platform.Platform.NEON }
      (Slice.from [] (by simp)) 1#u64 ≠ ok zeroBytes32 := by
  have hcomp : @ffi_packed.compress_one_at compHost 32#usize (Slice.from [] (by simp)) 0#u64
      (sampleDomain 0#u8).key (sampleDomain 0#u8).flags output_api.platform.Platform.NEON = fail .panic := by
    change (if 0#u64 = 1#u64 then ok (Array.repeat 32#usize 0#u8) else fail .panic) = fail .panic; simp
  unfold throughput.Compressor.compress_at throughput.Compressor.impl.platform
    domain.Domain.impl.key domain.Domain.impl.flags
  simp only [bind_ok]
  rw [hcomp, bind_fail]
  exact res_fail_ne_ok _ _
""",
    # 18. `Compressor::compress_at_16`: passes counter 0 instead of `counter`.
    'compressor_compress_at_16_zero_counter': """
def comp16Host : OutputHost := { baseHost with
  compress_one_at := fun out _ ctr _ _ _ =>
    if ctr = 1#u64 then ok (Array.repeat out 0#u8) else fail .panic
}

theorem refutes :
    @throughput.Compressor.compress_at_16 comp16Host
      { domain := sampleDomain 0#u8, platform := output_api.platform.Platform.NEON }
      (Slice.from [] (by simp)) 1#u64 ≠ ok (Array.repeat 16#usize 0#u8) := by
  have hcomp : @ffi_packed.compress_one_at comp16Host 16#usize (Slice.from [] (by simp)) 0#u64
      (sampleDomain 0#u8).key (sampleDomain 0#u8).flags output_api.platform.Platform.NEON = fail .panic := by
    change (if 0#u64 = 1#u64 then ok (Array.repeat 16#usize 0#u8) else fail .panic) = fail .panic; simp
  unfold throughput.Compressor.compress_at_16 throughput.Compressor.impl.platform
    domain.Domain.impl.key domain.Domain.impl.flags
  simp only [bind_ok]
  rw [hcomp]
  exact res_fail_ne_ok _ _
""",
    # 18b. `Mode::key`: returns nonzero flags (1) for `Mode::Plain`.
    'mode_key_plain_nonzero_flags': """
theorem refutes :
    @Mode.key baseHost Mode.Plain none ≠ ok ((IV, 0#u8), none) := by
  unfold Mode.key
  intro h
  have h1 := congrArg (fun p => p.1.2) (res_ok_inj h)
  cases h1
""",
    # 19. `hash_blocks`: passes flags = 0 instead of `flags`.
    'hash_blocks_zero_flags': WORDS_LE_HELPER + """
def blocksHost : OutputHost := { baseHost with
  hash_serial_blocks_on := fun _ _ _ fl =>
    if fl = 16#u8 then ok zeroBytes32 else fail .panic
}

theorem refutes :
    @throughput.hash_blocks blocksHost (Mode.Keyed zeroBytes32) sampleBlocks ≠ ok zeroBytes32 := by
  obtain ⟨w, hw⟩ := words_from_le_terminates zeroBytes32
  have h16 : KEYED_HASH = ok 16#u8 := by
    unfold KEYED_HASH
    obtain ⟨r, hr, hv, _⟩ := Checked.succeeds (U8.ShiftLeft_IScalar_spec 1#u8 4#i32 (by decide) (by decide))
    rw [hr]; congr 1; apply UScalar.eq_of_val_eq; simpa [U8.size, U8.numBits] using hv
  have hm : @Mode.key blocksHost (Mode.Keyed zeroBytes32) none = ok ((w, 16#u8), some w) := by
    unfold Mode.key Mode.key_and_flags domain.Domain.from_mode domain.Domain.impl.key
      domain.Domain.impl.flags core.mem.maybe_uninit.MaybeUninit.write
    dsimp only
    rw [hw, bind_ok, h16, bind_ok]
    simp only [bind_ok]; rfl
  have hdet : @platform.Platform.detect blocksHost = ok output_api.platform.Platform.NEON := rfl
  have hs : @hash_serial_blocks_on blocksHost output_api.platform.Platform.NEON
      { sampleBlocks with _borrow := () } w 0#u8 = fail .panic := by
    change (if 0#u8 = 16#u8 then ok zeroBytes32 else fail .panic) = fail .panic; simp
  unfold throughput.hash_blocks core.mem.maybe_uninit.MaybeUninit.uninit
  rw [bind_ok, hm, bind_ok]
  simp only [uncurry_apply_pair, hdet, bind_ok, hs]
  exact res_fail_ne_ok _ _
""",
    # 20. `hash_many_keyed_one`: weakens `keys.len() == out.len()` to `keys.len() <= out.len()`.
    'hash_many_keyed_one_drop_len_check': """
def mismatchHost : OutputHost := { baseHost with
  hash_many_keyed_one_block := fun _ _ _ o _ => ok (1#usize, o)
}

theorem refutes :
    @throughput.hash_many_keyed_one mismatchHost
      (Slice.from [] (by simp)) (Slice.from [] (by simp)) (Slice.from [zeroBytes32] (by scalar_tac)) ≠
      fail .panic := by
  have hdet : @platform.Platform.detect mismatchHost = ok output_api.platform.Platform.NEON := rfl
  have hbatch : ∀ b l, @output_common.hash_many_keyed_one_block mismatchHost
      (Slice.from [] (by simp)) b l (Slice.from [zeroBytes32] (by scalar_tac))
      output_api.platform.Platform.NEON = ok (1#usize, Slice.from [zeroBytes32] (by scalar_tac)) := fun _ _ => rfl
  let blk0 : Array U8 64#usize := Array.repeat 64#usize 0#u8
  have h1_sl : core.slice.index.SliceIndexRangeToUsizeSlice.index_mut { «end» := 0#usize } blk0.to_slice =
      ok (Slice.from [] (by simp),
          fun s' => Slice.from (blk0.val.setSlice! 0 s'.val) (by scalar_tac)) := by
    unfold core.slice.index.SliceIndexRangeToUsizeSlice.index_mut
    simp only [show (0#usize).val ≤ blk0.to_slice.length by simp [blk0], ↓reduceIte]; rfl
  have h1_idx : core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) blk0 { «end» := 0#usize } =
      ok (Slice.from [] (by simp),
          fun s' => blk0.from_slice (Slice.from (blk0.val.setSlice! 0 s'.val) (by scalar_tac))) := by
    unfold core.array.Array.index_mut core.ops.index.IndexMutSlice
      core.slice.index.Slice.index_mut core.slice.index.SliceIndexRangeToUsizeSlice
    dsimp only; rw [h1_sl]; exact Aeneas.Std.bind_ok _ _
  have hcp : core.slice.Slice.copy_from_slice core.marker.CopyU8 (Slice.from [] (by simp)) (Slice.from [] (by simp)) =
      ok (Slice.from [] (by simp)) := copy_slice_ok_w _ _ rfl
  have hlt_f : liftFun2 core.cmp.impls.PartialOrdUsize.lt 1#usize 1#usize = ok false := by
    simp [liftFun2, core.cmp.impls.PartialOrdUsize.lt]
  have hloop : @throughput.hash_many_keyed_one_loop0 mismatchHost { start := 1#usize, «end» := 1#usize }
      (Slice.from [] (by simp)) (Slice.from [] (by simp)) (Slice.from [zeroBytes32] (by scalar_tac))
      output_api.platform.Platform.NEON = ok (Slice.from [zeroBytes32] (by scalar_tac)) := by
    unfold throughput.hash_many_keyed_one_loop0
    rw [loop.eq_1]; dsimp only
    unfold throughput.hash_many_keyed_one_loop0.body core.iter.range.IteratorRange.next
      core.iter.range.StepUsize core.iter.range.UScalarStep
    dsimp only; rw [hlt_f, bind_ok]
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, uncurry_apply_pair]
  have hnemp : core.slice.Slice.is_empty (Slice.from [zeroBytes32] (by scalar_tac)) = ok false := by
    unfold core.slice.Slice.is_empty; simp
  unfold throughput.hash_many_keyed_one BLOCK_LEN
  simp only [Slice.len, Slice.from_val, List.length_nil, List.length_singleton,
             show (0#usize ≤ 1#usize) by decide, massert,
             show (0#usize ≤ 64#usize) by decide, ↓reduceIte, hdet, bind_ok, hnemp,
             Bool.false_eq_true, show Array.repeat 64#usize 0#u8 = blk0 from rfl,
             show Usize.ofNatCore 0 (by scalar_tac) = 0#usize from rfl,
             h1_idx, uncurry_apply_pair, hcp, Std.lift, hbatch,
             show Usize.ofNatCore 1 (by scalar_tac) = 1#usize from rfl, hloop]
  exact Ne.symm (res_fail_ne_ok _ _)
""",
    # 21. `hash_many_keyed_one`: changes `input.len() <= BLOCK_LEN` to `input.len() < BLOCK_LEN`.
    'hash_many_keyed_one_strict_block_len': """
def short64Host : OutputHost := { baseHost with
  take := fun _ _ => fail .panic
  hash_many_keyed_one_block := fun _ _ _ o _ => ok (1#usize, o)
}

theorem refutes :
    ∃ inp : Slice U8, inp.val.length = 64 ∧
      @throughput.hash_many_keyed_one short64Host
        (Slice.from [zeroBytes32] (by scalar_tac)) inp
        (Slice.from [zeroBytes32] (by scalar_tac)) ≠
        ok (Slice.from [zeroBytes32] (by scalar_tac)) := by
  refine ⟨Slice.from (List.replicate 64 0#u8) (by simp; scalar_tac), by simp, ?_⟩
  generalize hinp : Slice.from (List.replicate 64 0#u8) (by simp; scalar_tac) = inp
  have hlen : inp.val.length = 64 := by rw [← hinp]; simp
  have hdet : @platform.Platform.detect short64Host = ok output_api.platform.Platform.NEON := rfl
  have htake : ∀ b, @platform.Sme2Turn.take short64Host output_api.platform.Platform.NEON b = fail .panic := fun _ => rfl
  have hnot_lt : ¬ (inp.len < BLOCK_LEN) := by
    unfold BLOCK_LEN; intro h; have : inp.val.length < 64 := h; omega
  have hnemp : core.slice.Slice.is_empty (Slice.from [zeroBytes32] (by scalar_tac)) = ok false := by
    unfold core.slice.Slice.is_empty; simp
  unfold throughput.hash_many_keyed_one
  simp only [↓reduceIte, hdet, bind_ok, hnemp, Bool.false_eq_true, hnot_lt, sme2_sized_len_eq_w,
             htake, bind_fail]
  exact res_fail_ne_ok _ _
""",
    # 22. `hash_many_keyed_one` short scalar tail: passes flags 0 instead of `KEYED_HASH` (16).
    'hash_many_keyed_one_short_wrong_flags': WORDS_LE_HELPER + """
def shortFlagsHost : OutputHost := { baseHost with
  hash_many_keyed_one_block := fun _ _ _ o _ => ok (0#usize, o)
  compress_one_at := fun out _ _ _ fl _ =>
    if fl = 16#u8 then ok (Array.repeat out 0#u8) else fail .panic
}

theorem refutes :
    @throughput.hash_many_keyed_one shortFlagsHost
      (Slice.from [zeroBytes32] (by scalar_tac))
      (Slice.from [] (by simp))
      (Slice.from [zeroBytes32] (by scalar_tac)) ≠
      ok (Slice.from [zeroBytes32] (by scalar_tac)) := by
  have hdet : @platform.Platform.detect shortFlagsHost = ok output_api.platform.Platform.NEON := rfl
  have hbatch : ∀ b l, @output_common.hash_many_keyed_one_block shortFlagsHost
      (Slice.from [zeroBytes32] (by scalar_tac)) b l (Slice.from [zeroBytes32] (by scalar_tac))
      output_api.platform.Platform.NEON = ok (0#usize, Slice.from [zeroBytes32] (by scalar_tac)) := fun _ _ => rfl
  have hcomp : ∀ cv, @ffi_packed.compress_one_at shortFlagsHost 32#usize
      (Slice.from [] (by simp)) 0#u64 cv 0#u8 output_api.platform.Platform.NEON = fail .panic := by
    intro cv; change (if 0#u8 = 16#u8 then ok (Array.repeat 32#usize 0#u8) else fail .panic) = fail .panic; simp
  let blk0 : Array U8 64#usize := Array.repeat 64#usize 0#u8
  have h1_sl : core.slice.index.SliceIndexRangeToUsizeSlice.index_mut { «end» := 0#usize } blk0.to_slice =
      ok (Slice.from [] (by simp),
          fun s' => Slice.from (blk0.val.setSlice! 0 s'.val) (by scalar_tac)) := by
    unfold core.slice.index.SliceIndexRangeToUsizeSlice.index_mut
    simp only [show (0#usize).val ≤ blk0.to_slice.length by simp [blk0], ↓reduceIte]; rfl
  have h1_idx : core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) blk0 { «end» := 0#usize } =
      ok (Slice.from [] (by simp),
          fun s' => blk0.from_slice (Slice.from (blk0.val.setSlice! 0 s'.val) (by scalar_tac))) := by
    unfold core.array.Array.index_mut core.ops.index.IndexMutSlice
      core.slice.index.Slice.index_mut core.slice.index.SliceIndexRangeToUsizeSlice
    dsimp only; rw [h1_sl]; exact Aeneas.Std.bind_ok _ _
  have hcp : core.slice.Slice.copy_from_slice core.marker.CopyU8 (Slice.from [] (by simp)) (Slice.from [] (by simp)) =
      ok (Slice.from [] (by simp)) := copy_slice_ok_w _ _ rfl
  have hlt_t : liftFun2 core.cmp.impls.PartialOrdUsize.lt 0#usize 1#usize = ok true := by
    simp [liftFun2, core.cmp.impls.PartialOrdUsize.lt]
  have hfwd : core.iter.range.UScalarStep.forward_checked 0#usize 1#usize = ok (some 1#usize) := by
    unfold core.iter.range.UScalarStep.forward_checked
    simp only [show (0#usize).val + (1#usize).val ≤ UScalar.max UScalarTy.Usize by scalar_tac, ↓reduceDIte]; rfl
  obtain ⟨w0, hw0⟩ := words_from_le_terminates zeroBytes32
  have hloop_fail : @throughput.hash_many_keyed_one_loop0 shortFlagsHost { start := 0#usize, «end» := 1#usize }
      (Slice.from [zeroBytes32] (by scalar_tac)) (Slice.from [] (by simp))
      (Slice.from [zeroBytes32] (by scalar_tac)) output_api.platform.Platform.NEON = fail .panic := by
    unfold throughput.hash_many_keyed_one_loop0
    rw [loop.eq_1]; dsimp only
    unfold throughput.hash_many_keyed_one_loop0.body core.iter.range.IteratorRange.next
      core.iter.range.StepUsize core.iter.range.UScalarStep
    dsimp only; rw [hlt_t, bind_ok]
    simp only [↓reduceIte, liftFun1, core.clone.impls.CloneUsize.clone, bind_ok, hfwd,
               uncurry_apply_pair, Slice.index_usize,
               show (Slice.from [zeroBytes32] (by scalar_tac))[0#usize]? = some zeroBytes32 by rfl,
               hw0, hcomp, bind_fail]
  unfold throughput.hash_many_keyed_one core.slice.Slice.is_empty BLOCK_LEN
  simp only [Slice.len, Slice.from_val, List.length_nil, List.length_singleton,
             show (0#usize ≤ 64#usize) by decide, ↓reduceIte, hdet, bind_ok,
             show Array.repeat 64#usize 0#u8 = blk0 from rfl,
             show Usize.ofNatCore 0 (by scalar_tac) = 0#usize from rfl,
             h1_idx, uncurry_apply_pair, hcp, Std.lift, hbatch,
             show Usize.ofNatCore 1 (by scalar_tac) = 1#usize from rfl, hloop_fail]
  exact res_fail_ne_ok _ _
""",
    # 23. `hash_many_keyed_one` long serial loop: passes flags 0 instead of `KEYED_HASH` (16).
    'hash_many_keyed_one_long_wrong_flags': WORDS_LE_HELPER + """
def longFlagsHost : OutputHost := { baseHost with
  hash_serial_on := fun _ _ fl _ =>
    if fl = 16#u8 then ok zeroBytes32 else fail .panic
}

theorem refutes :
    ∃ inp : Slice U8, inp.val.length = 65 ∧
      @throughput.hash_many_keyed_one longFlagsHost
        (Slice.from [zeroBytes32] (by scalar_tac)) inp
        (Slice.from [zeroBytes32] (by scalar_tac)) ≠
        ok (Slice.from [zeroBytes32] (by scalar_tac)) := by
  refine ⟨Slice.from (List.replicate 65 0#u8) (by simp; scalar_tac), by simp, ?_⟩
  generalize hinp : Slice.from (List.replicate 65 0#u8) (by simp; scalar_tac) = inp
  have hlen : inp.val.length = 65 := by rw [← hinp]; simp
  have hdet : @platform.Platform.detect longFlagsHost = ok output_api.platform.Platform.NEON := rfl
  have htake : ∀ b, @platform.Sme2Turn.take longFlagsHost output_api.platform.Platform.NEON b =
      ok { platform := output_api.platform.Platform.NEON, held := false } := fun _ => rfl
  have hser : ∀ cv, @hash_serial_on longFlagsHost inp cv 0#u8 output_api.platform.Platform.NEON = fail .panic := by
    intro cv; change (if 0#u8 = 16#u8 then ok zeroBytes32 else fail .panic) = fail .panic; simp
  have hnot_le : ¬ (inp.len ≤ BLOCK_LEN) := by
    unfold BLOCK_LEN; intro h; have : inp.val.length ≤ 64 := h; omega
  have hnemp : core.slice.Slice.is_empty (Slice.from [zeroBytes32] (by scalar_tac)) = ok false := by
    unfold core.slice.Slice.is_empty; simp
  obtain ⟨w0, hw0⟩ := words_from_le_terminates zeroBytes32
  let ks : Slice (Array U8 32#usize) := Slice.from [zeroBytes32] (by scalar_tac)
  have hloop_fail : @throughput.hash_many_keyed_one_loop1 longFlagsHost
      ⟨⟨ks, 0⟩, ⟨ks, 0⟩⟩ (fun z => z) inp output_api.platform.Platform.NEON = fail .panic := by
    unfold throughput.hash_many_keyed_one_loop1
    rw [loop.eq_1]; dsimp only
    unfold throughput.hash_many_keyed_one_loop1.body
    simp only [output_api.core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
               output_api.core.iter.ZipStep.step, core.slice.iter.IteratorSliceIter.next,
               core.slice.iter.IteratorIterMut.next, show 0 < ks.len.val by simp [ks],
               ↓reduceDIte, bind_ok, uncurry_apply_pair, Option.map_some]
    erw [Slice.getElem_Nat_eq ks 0 (by simp [ks])]
    simp only [ks, Slice.from_val, List.getElem_cons_zero, hw0, bind_ok, hser, bind_fail]
  unfold throughput.hash_many_keyed_one
  simp only [↓reduceIte, hdet, bind_ok, hnemp, Bool.false_eq_true, hnot_le, sme2_sized_len_eq_w,
             htake, platform.Sme2Turn.impl.platform, core.slice.Slice.iter, core.slice.Slice.iter_mut,
             output_api.core.iter.traits.iterator.Iterator.zip.trait_default,
             output_api.core.iter.ZipConstruct.build,
             output_api.core.iter.traits.collect.IntoIterator.Blanket, uncurry_apply_pair]
  change (do let back ← @throughput.hash_many_keyed_one_loop1 longFlagsHost
                ⟨⟨ks, 0⟩, ⟨ks, 0⟩⟩ (fun z => z) inp output_api.platform.Platform.NEON
             ok back.snd.slice) ≠ ok ks
  rw [hloop_fail, bind_fail]
  exact res_fail_ne_ok _ _
""",
    # 24. `hash_many_keyed_one` long threshold: changes `>= SME2_SIZED_LEN` to `> SME2_SIZED_LEN`.
    'hash_many_keyed_one_long_wrong_threshold': """
def threshHost : OutputHost := { baseHost with
  take := fun p b => if b then ok { platform := p, held := false } else fail .panic
}

private theorem exists_slice_16384 : ∃ inp : Slice U8, inp.val.length = 16384 :=
  ⟨Slice.from (List.replicate 16384 0#u8) (by rw [List.length_replicate]; scalar_tac),
   by rw [Slice.from_val, List.length_replicate]⟩

theorem refutes :
    ∃ inp : Slice U8, inp.val.length = 16384 ∧
      @throughput.hash_many_keyed_one threshHost
        (Slice.from [zeroBytes32] (by scalar_tac)) inp
        (Slice.from [zeroBytes32] (by scalar_tac)) ≠
        ok (Slice.from [zeroBytes32] (by scalar_tac)) := by
  obtain ⟨inp, hlen⟩ := exists_slice_16384
  refine ⟨inp, hlen, ?_⟩
  have hdet : @platform.Platform.detect threshHost = ok output_api.platform.Platform.NEON := rfl
  have htake_f : @platform.Sme2Turn.take threshHost output_api.platform.Platform.NEON false = fail .panic := rfl
  have hnot_le : ¬ (inp.len ≤ BLOCK_LEN) := by
    unfold BLOCK_LEN; intro h; have : inp.val.length ≤ 64 := h; omega
  have hnot_gt : ¬ (inp.len > 16384#usize) := by
    intro h; have : (16384#usize).val < inp.len.val := h; simp [Slice.len, hlen] at this
  have hdec_f : decide (inp.len > 16384#usize) = false := decide_eq_false hnot_gt
  have hnemp : core.slice.Slice.is_empty (Slice.from [zeroBytes32] (by scalar_tac)) = ok false := by
    unfold core.slice.Slice.is_empty; simp
  unfold throughput.hash_many_keyed_one
  simp only [↓reduceIte, hdet, bind_ok, hnemp, Bool.false_eq_true, hnot_le, sme2_sized_len_eq_w,
             hdec_f, htake_f, bind_fail]
  exact res_fail_ne_ok _ _
""",
})


def witness_source(name: str) -> str:
    body = WITNESS_BODIES.get(name)
    if body is None:
        raise AssertionError(f'{name}: missing Lean refutation witness')
    return COMMON_HEADER + body + COMMON_FOOTER
