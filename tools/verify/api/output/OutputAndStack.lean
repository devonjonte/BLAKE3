/-
  Zero-runtime-axiom proofs for `src/hasher.rs` (`le_bytes`, `Output::{chaining_value,
  root_bytes, root_hash}`, `parent_output`, `ones`, `CvStack::{clear, value, push}`)
  plus `platform::words_from_le_bytes_32` exact bijection with `le_bytes`.

  Compiles against BOTH `dev` and `release` Charon + Aeneas extractions with
  strictly `[propext, Classical.choice, Quot.sound]`.
-/
import Checked
import Api.Funs

open Aeneas Aeneas.Std Result ControlFlow Error output_api Checked

set_option linter.concreteInstances false

namespace OutputVerify

abbrev CV := Array U32 8#usize
abbrev Bytes32 := Array U8 32#usize
abbrev Block64 := Array U8 64#usize
abbrev Four := Array U8 4#usize

private theorem res_bind_ok {α β : Type _} (x : α) (f : α → Result β) :
    (do let a ← ok x; f a) = f x := by
  simp [bind_ok]

private theorem uscalar_eq_of_bv {ty : UScalarTy} {a b : UScalar ty} (h : a.bv = b.bv) : a = b := by
  cases a; cases b; cases h; rfl

theorem copy_slice_ok (dst src : Slice U8) (h : dst.val.length = src.val.length) :
    core.slice.Slice.copy_from_slice core.marker.CopyU8 dst src = ok src := by
  have h1 : dst.len = src.len := UScalar.eq_of_val_eq (by simp [Slice.len, h])
  unfold core.slice.Slice.copy_from_slice
  simp only [h1, ↓reduceIte]

private theorem array_index_usize_ok {α : Type _} {n : Usize} (v : Array α n) (i : Usize)
    (hi : i.val < v.val.length) :
    Array.index_usize v i = ok (v.val[i.val]'hi) := by
  unfold Array.index_usize
  have hget : v[i]? = some (v.val[i.val]'hi) := by
    change v.val[i.val]? = some (v.val[i.val]'hi)
    exact List.getElem?_eq_getElem hi
  rw [hget]

/-! ### `hasher::le_bytes` & `platform::words_from_le_bytes_32` Exact Serialization & Bijection -/

/-- Exact 32-byte little-endian serialization of an 8-word chaining value. -/
def leBytesSpec (words : CV) : Bytes32 :=
  Array.from (words.val.flatMap fun w => (core.num.U32.to_le_bytes w).val) (by
    have hw : words.val.length = 8 := by have := words.property; simp
    have h4 : ∀ w : U32, (core.num.U32.to_le_bytes w).val.length = 4 := fun w => by
      have := (core.num.U32.to_le_bytes w).property; simp
    rw [List.length_flatMap]
    have hmap : List.map (fun w => (core.num.U32.to_le_bytes w).val.length) words.val =
        List.replicate 8 4 := by
      apply List.ext_getElem (by simp [hw])
      intro i hi _; simp [h4]
    rw [hmap]; simp)

/-- Exact 8-word little-endian decoding of a 32-byte key/digest. -/
def wordsFromLeSpec (bytes : Bytes32) : CV :=
  Array.from ((Chunks.full 4#usize bytes.to_slice).val.map core.num.U32.from_le_bytes) (by
    have hb : bytes.val.length = 32 := by have := bytes.property; simp
    simp [Chunks.full, Array.to_slice, hb])

private abbrev LePair :=
  core.iter.adapters.zip.Zip (core.slice.iter.ChunksExactMut U8) (core.slice.iter.Iter U32)

private def leIt (out : Slice U8) (cv : CV) (k : Nat) : LePair :=
  ⟨⟨out, 4, 4 * k⟩, ⟨cv.to_slice, k⟩⟩

private def lePut (k : Nat) (w : U32) (z : LePair) : LePair :=
  { z with fst := { z.fst with buf := z.fst.buf.setSlice! (4 * k) (core.num.U32.to_le_bytes w).val } }

private theorem le_write_drop (s : Slice U8) (i : Nat) (x : Four) (h : i + 4 ≤ s.val.length) :
    (s.setSlice! i x.val).val.drop i = x.val ++ s.val.drop (i + 4) := by
  have hx : x.val.length = 4 := by have := x.property; simp
  have hmin : min x.val.length (s.val.length - i) = 4 := by omega
  have htk : x.val.take 4 = x.val := List.take_of_length_le (by omega)
  have hlen_tk : (s.val.take i).length = i := by rw [List.length_take]; omega
  rw [Slice.setSlice!_val, List.setSlice!, hmin, htk, List.append_assoc, List.drop_left' hlen_tk]

private theorem le_step (out : Slice U8) (cv : CV) (k : Nat) (hk : k < 8)
    (hlen : out.val.length = 32) (back : LePair → LePair) :
    hasher.le_bytes_loop.body (leIt out cv k) back =
      ok (cont (leIt out cv (k + 1),
        fun z => back (lePut k (cv.val[k]'(by have := cv.property; simp; omega)) z))) := by
  have hcv : cv.val.length = 8 := by have := cv.property; simp
  have hi : k < cv.to_slice.len.val := by simp [Array.to_slice, Slice.len, hcv, hk]
  have hsp : 4 * k + 4 ≤ out.val.length := by omega
  let w : U32 := cv.val[k]'(by omega)
  have hcp := copy_slice_ok (Chunks.view out (4 * k) 4) (core.num.U32.to_le_bytes w).to_slice (by
    have h4 : (core.num.U32.to_le_bytes w).val.length = 4 := by have := (core.num.U32.to_le_bytes w).property; simp
    simp [Chunks.view, Array.to_slice, h4]; omega)
  unfold hasher.le_bytes_loop.body
  simp only [leIt,
    output_api.core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
    output_api.core.iter.ZipStep.step,
    core.slice.iter.ChunksExactMut.Insts.CoreIterTraitsIteratorIteratorMutASlice.next,
    hsp, ↓reduceIte, core.slice.iter.IteratorSliceIter.next, hi, ↓reduceDIte,
    bind_ok, uncurry_apply_pair, Std.lift, Option.map_some]
  erw [Slice.getElem_Nat_eq cv.to_slice k hi]
  simp only [Array.val_to_slice]
  rw [show (cv.val[k]'(by omega)) = w from rfl, hcp, res_bind_ok]
  simp only [lePut, Nat.mul_succ, Array.val_to_slice]

private theorem le_last (out : Slice U8) (cv : CV) (hlen : out.val.length = 32)
    (back : LePair → LePair) :
    hasher.le_bytes_loop.body (leIt out cv 8) back = ok (done (back (leIt out cv 8))) := by
  have hno : ¬ (4 * 8 + 4 ≤ out.val.length) := by omega
  unfold hasher.le_bytes_loop.body
  simp only [leIt,
    output_api.core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
    output_api.core.iter.ZipStep.step,
    core.slice.iter.ChunksExactMut.Insts.CoreIterTraitsIteratorIteratorMutASlice.next,
    hno, ↓reduceIte, bind_ok, uncurry_apply_pair]

private theorem le_loop_from (out : Slice U8) (cv : CV) (hlen : out.val.length = 32)
    (r k : Nat) (hkr : k + r = 8) (back : LePair → LePair) :
    ∃ z, hasher.le_bytes_loop (leIt out cv k) back = ok (back z) ∧
      z.fst.buf.val.length = 32 ∧
      z.fst.buf.val.drop (4 * k) =
        (cv.val.drop k).flatMap (fun w => (core.num.U32.to_le_bytes w).val) := by
  induction r generalizing k back with
  | zero =>
    have hk8 : k = 8 := by omega
    subst hk8
    refine ⟨leIt out cv 8, ?_, hlen, ?_⟩
    · unfold hasher.le_bytes_loop
      rw [loop.eq_1]; dsimp only
      simp only [le_last out cv hlen, bind_ok]
    · have hdrop1 : out.val.drop 32 = [] := List.drop_eq_nil_of_le (by omega)
      simp [leIt, hdrop1]
  | succ r ih =>
    have hk : k < 8 := by omega
    have hcv : cv.val.length = 8 := by have := cv.property; simp
    let w : U32 := cv.val[k]'(by omega)
    obtain ⟨z, hrun, hzlen, hpost⟩ := ih (k + 1) (by omega) (fun e => back (lePut k w e))
    refine ⟨lePut k w z, ?_, ?_, ?_⟩
    · unfold hasher.le_bytes_loop
      rw [loop.eq_1]; dsimp only
      simp only [le_step out cv k hk hlen, bind_ok]
      exact hrun
    · simp [lePut, hzlen]
    · rw [Nat.mul_succ] at hpost
      simp only [lePut, le_write_drop z.fst.buf (4 * k) (core.num.U32.to_le_bytes w) (by omega),
                 hpost, List.drop_eq_getElem_cons (by omega : k < cv.val.length),
                 List.flatMap_cons, w]

/-- **Theorem (`le_bytes_exact`):** `hasher::le_bytes` serializes all 8 `u32` words
    into their exact 32-byte little-endian concatenation. -/
theorem le_bytes_exact (words : CV) :
    hasher.le_bytes words = ok (leBytesSpec words) := by
  let init : Bytes32 := Array.repeat 32#usize 0#u8
  have hinit : init.to_slice.val.length = 32 := by simp [init, Array.to_slice]
  obtain ⟨z, hrun, hzlen, hpost⟩ := le_loop_from init.to_slice words hinit 8 0 rfl id
  have h4ne : (4#usize).val ≠ 0 := by decide
  have hval : (init.from_slice z.fst.buf).val = (leBytesSpec words).val := by
    rw [Array.from_slice_val _ _ (by simpa [init] using hzlen)]
    simpa [leBytesSpec] using hpost
  have heq : init.from_slice z.fst.buf = leBytesSpec words := Std.Array.ext _ _ hval
  change hasher.le_bytes_loop ⟨⟨init.to_slice, 4, 0⟩, ⟨words.to_slice, 0⟩⟩ (fun z => z) = ok z at hrun
  unfold hasher.le_bytes
  simp only [Std.lift, Array.to_slice_mut, core.slice.Slice.chunks_exact_mut, h4ne, ↓reduceIte,
             output_api.core.iter.traits.iterator.Iterator.zip.trait_default,
             output_api.core.iter.ZipConstruct.build,
             SharedArray.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
             bind_ok, uncurry_apply_pair]
  change (do let back ← hasher.le_bytes_loop ⟨⟨init.to_slice, 4, 0⟩, ⟨words.to_slice, 0⟩⟩ (fun z => z); ok (init.from_slice back.fst.buf)) = ok (leBytesSpec words)
  rw [hrun, bind_ok, heq]

private abbrev WordPair :=
  core.iter.adapters.zip.Zip (core.slice.iter.IterMut U32) (core.slice.iter.Iter Four)

private def wordIt (s : Slice U32) (p : Bytes32) (k : Nat) : WordPair :=
  ⟨⟨s, k⟩, ⟨Chunks.full 4#usize p.to_slice, k⟩⟩

private def wordStore (k : Nat) (x : U32) (e : WordPair) : WordPair :=
  { e with fst := { e.fst with slice := e.fst.slice.setAtNat k x } }

private theorem chunks_eight (p : Bytes32) : (Chunks.full 4#usize p.to_slice).val.length = 8 := by
  have hp : p.val.length = 32 := by have := p.property; simp
  simp [Chunks.full, Array.to_slice, hp]

private theorem word_body (s : Slice U32) (p : Bytes32) (hl : s.val.length = 8) (k : Nat) (hk : k < 8)
    (back : WordPair → WordPair) :
    platform.words_from_le_bytes_32_loop.body (wordIt s p k) back =
      ok (cont (wordIt s p (k + 1),
        fun e => back (wordStore k ((wordsFromLeSpec p).val[k]'(by have := (wordsFromLeSpec p).property; simp; omega)) e))) := by
  have h0 : k < s.len.val := by simp [Slice.len, hl, hk]
  have h1 : k < (Chunks.full 4#usize p.to_slice).len.val := by simp [Slice.len, chunks_eight, hk]
  unfold platform.words_from_le_bytes_32_loop.body
  simp only [wordIt,
    output_api.core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
    output_api.core.iter.ZipStep.step,
    core.slice.iter.IteratorIterMut.next, core.slice.iter.IteratorSliceIter.next,
    h0, h1, ↓reduceDIte, uncurry_apply_pair, bind_ok, Std.lift, Option.map_some,
    wordStore, wordsFromLeSpec, Array.from_val, List.getElem_map]
  rfl

private theorem word_last (s : Slice U32) (p : Bytes32) (hl : s.val.length = 8) (back : WordPair → WordPair) :
    platform.words_from_le_bytes_32_loop.body (wordIt s p 8) back = ok (done (back (wordIt s p 8))) := by
  have h0 : ¬ (8 < s.len.val) := by simp [Slice.len, hl]
  unfold platform.words_from_le_bytes_32_loop.body
  simp only [wordIt,
    output_api.core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
    output_api.core.iter.ZipStep.step,
    core.slice.iter.IteratorIterMut.next, h0, ↓reduceDIte, uncurry_apply_pair, bind_ok]

private theorem word_loop_from (s : Slice U32) (p : Bytes32) (hl : s.val.length = 8)
    (rem k : Nat) (hkr : k + rem = 8) (back : WordPair → WordPair) :
    ∃ e, platform.words_from_le_bytes_32_loop (wordIt s p k) back = ok (back e) ∧
      e.fst.slice.val.length = 8 ∧
      ∀ i (hi : i < 8), k ≤ i →
        e.fst.slice.val[i]? = some ((wordsFromLeSpec p).val[i]'(by have := (wordsFromLeSpec p).property; simp; omega)) := by
  induction rem generalizing k back with
  | zero =>
    have hk8 : k = 8 := by omega
    subst hk8
    refine ⟨wordIt s p 8, ?_, hl, fun i hi hge => by omega⟩
    unfold platform.words_from_le_bytes_32_loop
    rw [loop.eq_1]; dsimp only
    simp only [word_last s p hl, bind_ok]
  | succ rem ih =>
    have hk : k < 8 := by omega
    let x : U32 := (wordsFromLeSpec p).val[k]'(by have := (wordsFromLeSpec p).property; simp; omega)
    obtain ⟨e, he, hel, hpost⟩ := ih (k + 1) (by omega) (fun z => back (wordStore k x z))
    refine ⟨wordStore k x e, ?_, ?_, ?_⟩
    · unfold platform.words_from_le_bytes_32_loop
      rw [loop.eq_1]; dsimp only
      simp only [word_body s p hl k hk, bind_ok]
      exact he
    · simp [wordStore, Slice.setAtNat, hel]
    · intro i hi hge
      by_cases hki : k = i
      · subst hki; simp [wordStore, Slice.setAtNat, hel, hi, x]
      · simpa [wordStore, Slice.setAtNat, List.getElem?_set, hki, Ne.symm hki] using hpost i hi (by omega)

/-- **Theorem (`words_from_le_bytes_32_exact`):** `platform::words_from_le_bytes_32`
    decodes all 32 bytes into 8 little-endian `u32` words. -/
theorem words_from_le_bytes_32_exact (bytes : Bytes32) :
    platform.words_from_le_bytes_32 bytes = ok (wordsFromLeSpec bytes) := by
  let init : CV := Array.repeat 8#usize 0#u32
  have hread : core.slice.Slice.as_chunks 4#usize bytes.to_slice =
      ok (Chunks.full 4#usize bytes.to_slice, Chunks.tail 4#usize bytes.to_slice) := by
    simp [core.slice.Slice.as_chunks]
  obtain ⟨e, he, hel, hpost⟩ := word_loop_from init.to_slice bytes (by simp [init, Array.to_slice]) 8 0 rfl id
  have heq : init.from_slice e.fst.slice = wordsFromLeSpec bytes := by
    apply Std.Array.ext
    rw [Array.from_slice_val _ _ (by simpa [init] using hel)]
    have hwl : (wordsFromLeSpec bytes).val.length = 8 := by have := (wordsFromLeSpec bytes).property; simp
    apply List.ext_getElem (by omega)
    intro i hi _
    exact Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans (hpost i (by omega) (Nat.zero_le _)))
  change platform.words_from_le_bytes_32_loop ⟨⟨init.to_slice, 0⟩, ⟨Chunks.full 4#usize bytes.to_slice, 0⟩⟩ (fun z => z) = ok e at he
  unfold platform.words_from_le_bytes_32
  simp only [Std.lift, Array.to_slice_mut, core.slice.Slice.iter_mut, hread,
             output_api.core.iter.traits.iterator.Iterator.zip.trait_default,
             output_api.core.iter.ZipConstruct.build,
             SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter,
             bind_ok, uncurry_apply_pair]
  change (do let back ← platform.words_from_le_bytes_32_loop ⟨⟨init.to_slice, 0⟩, ⟨Chunks.full 4#usize bytes.to_slice, 0⟩⟩ (fun z => z); ok (init.from_slice back.fst.slice)) = ok (wordsFromLeSpec bytes)
  rw [he, bind_ok, heq]

private theorem u32_to_le_bytes_val (w : U32) :
    (core.num.U32.to_le_bytes w).val = w.bv.toLEBytes.map (@UScalar.mk UScalarTy.U8) := by
  simp only [core.num.U32.to_le_bytes, Array.from_val]

private theorem u32_from_le_bytes_bv (b : Four) :
    (core.num.U32.from_le_bytes b).bv = (BitVec.fromLEBytes (b.val.map U8.bv)).cast (by simp) := by
  simp only [core.num.U32.from_le_bytes]

private theorem fromLEBytes_getElem_congr {l₁ l₂ : List Byte} (heq : l₁ = l₂) (j : Nat)
    (h₁ : j < 8 * l₁.length) (h₂ : j < 8 * l₂.length) :
    (BitVec.fromLEBytes l₁)[j]'h₁ = (BitVec.fromLEBytes l₂)[j]'h₂ := by
  subst heq; rfl

private theorem u32_from_to_le_bytes (w : U32) :
    core.num.U32.from_le_bytes (core.num.U32.to_le_bytes w) = w := by
  apply uscalar_eq_of_bv
  apply BitVec.eq_of_getElem_eq
  intro j hj
  have hfb := u32_from_le_bytes_bv (core.num.U32.to_le_bytes w)
  have htb := u32_to_le_bytes_val w
  have hj32 : j < 32 := by rw [UScalarTy.U32_numBits_eq] at hj; exact hj
  have hget : (core.num.U32.from_le_bytes (core.num.U32.to_le_bytes w)).bv[j]'hj =
      ((BitVec.fromLEBytes ((core.num.U32.to_le_bytes w).val.map U8.bv)).cast (by simp))[j]'hj := by
    cases hfb; rfl
  have hlist : (core.num.U32.to_le_bytes w).val.map U8.bv = w.bv.toLEBytes := by
    rw [htb, List.map_map]
    have hid : (U8.bv ∘ @UScalar.mk UScalarTy.U8) = id := by funext x; rfl
    rw [hid, List.map_id]
  have hlen : w.bv.toLEBytes.length = 4 := by rw [BitVec.toLEBytes_length]
  have hj' : j < 8 * w.bv.toLEBytes.length := by rw [hlen]; omega
  rw [hget, BitVec.getElem_cast, fromLEBytes_getElem_congr hlist j _ hj',
      BitVec.fromLEBytes_getElem w.bv.toLEBytes j hj']
  have hdiv : j / 8 < w.bv.toLEBytes.length := by rw [hlen]; omega
  have hmod : j % 8 < 8 := Nat.mod_lt j (by decide)
  have hidx : 8 * (j / 8) + j % 8 = j := Nat.div_add_mod j 8
  have hbit := BitVec.toLEBytes_getElem_testBit w.bv (j / 8) (j % 8) hdiv (by constructor <;> omega)
  simp only [hidx] at hbit
  exact hbit

private theorem u32_to_from_le_bytes (b : Four) :
    core.num.U32.to_le_bytes (core.num.U32.from_le_bytes b) = b := by
  apply Std.Array.ext
  have hb : b.val.length = 4 := by have := b.property; simp
  rw [u32_to_le_bytes_val]
  have hlen : (core.num.U32.from_le_bytes b).bv.toLEBytes.length = 4 := by
    rw [BitVec.toLEBytes_length]
  apply List.ext_getElem (by rw [List.length_map, hlen, hb])
  intro i hi _
  simp only [List.getElem_map]
  apply uscalar_eq_of_bv
  apply BitVec.eq_of_getElem_eq
  intro k hk
  have hi4 : i < 4 := by rw [List.length_map, hlen] at hi; exact hi
  have hk8 : k < 8 := by simp [UScalarTy.U8_numBits_eq] at hk; exact hk
  have hbit := BitVec.toLEBytes_getElem_testBit (core.num.U32.from_le_bytes b).bv i k
    (by rw [hlen]; exact hi4) (by constructor <;> omega)
  change ((core.num.U32.from_le_bytes b).bv.toLEBytes[i]'(by rw [hlen]; exact hi4))[k] = (b.val[i]'(by omega)).bv[k]
  have hget_tb : ((core.num.U32.from_le_bytes b).bv.toLEBytes[i]'(by rw [hlen]; exact hi4))[k] =
      ((core.num.U32.from_le_bytes b).bv.toLEBytes[i]'(by rw [hlen]; exact hi4)).testBit k := rfl
  rw [hget_tb, hbit]
  have hlt32 : 8 * i + k < 8 * (b.val.map U8.bv).length := by simp [hb]; omega
  have hfb := u32_from_le_bytes_bv b
  have hget2 : (core.num.U32.from_le_bytes b).bv[8 * i + k]'(by omega) =
      ((BitVec.fromLEBytes (b.val.map U8.bv)).cast (by simp : 8 * (b.val.map U8.bv).length = 32))[8 * i + k]'(by omega) := by
    cases hfb; rfl
  rw [hget2, BitVec.getElem_cast, BitVec.fromLEBytes_getElem (b.val.map U8.bv) (8 * i + k) hlt32]
  have hdiv : (8 * i + k) / 8 = i := by omega
  have hmod : (8 * i + k) % 8 = k := by omega
  simp only [hdiv, hmod, List.getElem_map]; rfl

/-- **Round-trip (`le_bytes_words_roundtrip`):** `words_from_le_bytes_32 (le_bytes w) = ok w`. -/
theorem le_bytes_words_roundtrip (w : CV) :
    (do let bs ← hasher.le_bytes w; platform.words_from_le_bytes_32 bs) = ok w := by
  rw [le_bytes_exact, bind_ok, words_from_le_bytes_32_exact]
  congr 1; apply Std.Array.ext
  have hw : w.val.length = 8 := by have := w.property; simp
  have hwl : (wordsFromLeSpec (leBytesSpec w)).val.length = 8 := by
    have := (wordsFromLeSpec (leBytesSpec w)).property; simp
  apply List.ext_getElem (by omega)
  intro i hi _
  have hi8 : i < 8 := by omega
  have hchunk : Chunks.item 4#usize (leBytesSpec w).to_slice ⟨i, by simp [Array.to_slice, (leBytesSpec w).property]; omega⟩ =
      core.num.U32.to_le_bytes (w.val[i]'(by omega)) := by
    apply Std.Array.ext
    simp only [Chunks.item, Array.from_val, Array.val_to_slice, leBytesSpec]
    have htake : ∀ (l : List U32) (idx : Nat) (hidx : idx < l.length),
        ((l.flatMap fun x => (core.num.U32.to_le_bytes x).val).drop (idx * 4)).take 4 =
          (core.num.U32.to_le_bytes (l[idx]'hidx)).val := by
      intro l; induction l with
      | nil => intro idx hidx; cases hidx
      | cons a t ih =>
        intro idx hidx
        have ha4 : (core.num.U32.to_le_bytes a).val.length = 4 := by have := (core.num.U32.to_le_bytes a).property; simp
        cases idx with
        | zero => simp [List.flatMap_cons, List.take_left' ha4]
        | succ m =>
          simp only [List.flatMap_cons, Nat.succ_mul, Nat.add_comm (m * 4) 4, ← List.drop_drop,
                     List.drop_left' ha4, List.getElem_cons_succ]
          exact ih m (by simpa using hidx)
    exact htake w.val i (by omega)
  simp only [wordsFromLeSpec, Array.from_val, List.getElem_map, Chunks.full, Slice.from_val, List.getElem_ofFn]
  change core.num.U32.from_le_bytes (Chunks.item 4#usize (leBytesSpec w).to_slice ⟨i, _⟩) = w.val[i]'(by omega)
  rw [hchunk, u32_from_to_le_bytes]

/-- **Round-trip (`words_le_bytes_roundtrip`):** `le_bytes (words_from_le_bytes_32 b) = ok b`. -/
theorem words_le_bytes_roundtrip (b : Bytes32) :
    (do let w ← platform.words_from_le_bytes_32 b; hasher.le_bytes w) = ok b := by
  rw [words_from_le_bytes_32_exact, bind_ok, le_bytes_exact]
  congr 1; apply Std.Array.ext
  have hb : b.val.length = 32 := by have := b.property; simp
  simp only [leBytesSpec, wordsFromLeSpec, Array.from_val, List.flatMap_map]
  have hfg : (fun x : Four => (core.num.U32.to_le_bytes (core.num.U32.from_le_bytes x)).val) =
      (fun x : Four => x.val) := by
    funext x; rw [u32_to_from_le_bytes]
  rw [hfg]
  have hjoin : ∀ (n : Nat) (l : List U8), l.length = n * 4 →
      (List.ofFn fun i : Fin n => (l.drop (i.val * 4)).take 4).flatMap id = l := by
    intro n; induction n with
    | zero => intro l hl; cases l <;> simp at hl ⊢
    | succ m ih =>
      intro l hl
      rw [List.ofFn_succ, List.flatMap_cons, id_eq]
      simp only [Fin.val_zero, Nat.zero_mul, List.drop_zero, Fin.val_succ]
      have hshift : (List.ofFn fun i : Fin m => (l.drop ((i.val + 1) * 4)).take 4) =
          (List.ofFn fun i : Fin m => ((l.drop 4).drop (i.val * 4)).take 4) := by
        congr 1; funext i; rw [List.drop_drop, Nat.add_mul, Nat.one_mul, Nat.add_comm]
      rw [hshift, ih (l.drop 4) (by simp [hl]; omega), List.take_append_drop]
  have hmap : ((Chunks.full 4#usize b.to_slice).val.flatMap fun x => x.val) =
      (List.ofFn fun i : Fin 8 => (b.val.drop (i.val * 4)).take 4).flatMap id := by
    have hlists : ((Chunks.full 4#usize b.to_slice).val.map fun x => x.val) =
        List.ofFn fun i : Fin 8 => (b.val.drop (i.val * 4)).take 4 := by
      apply List.ext_getElem
      · simp [Chunks.full, Array.to_slice, hb]
      · intro i hi hi'
        simp only [List.getElem_map, Chunks.full, Slice.from_val, List.getElem_ofFn, Chunks.item,
                   Array.from_val, Array.val_to_slice]; rfl
    have hflat : ∀ (l : List Four), (l.flatMap fun x => x.val) = (l.map fun x => x.val).flatMap id := by
      intro l; induction l with
      | nil => rfl
      | cons a t ih => simp [List.flatMap_cons, ih]
    rw [hflat, hlists]
  rw [hmap, hjoin 8 b.val (by omega)]

/-! ### `hasher::Output::{chaining_value, root_bytes, root_hash}`, `parent_output`, `ones` -/

/-- **Theorem (`output_chaining_value_exact`):** `Output::chaining_value` invokes
    `compress_in_place` with the exact `Output` fields and serializes the resulting
    8-word CV via `leBytesSpec`. -/
theorem output_chaining_value_exact [host : OutputHost] (self : hasher.Output) (cv : CV)
    (hcomp : host.compress_in_place self.platform self.input_chaining_value
               self.block self.block_len self.counter self.flags = ok cv) :
    hasher.Output.chaining_value self = ok (leBytesSpec cv) := by
  unfold hasher.Output.chaining_value platform.Platform.compress_in_place
  rw [hcomp, bind_ok, le_bytes_exact]

private theorem root_flag_eq : ROOT = ok 8#u8 := by
  unfold ROOT; rfl

private theorem parent_flag_eq : PARENT = ok 4#u8 := by
  unfold PARENT; rfl

/-- **Theorem (`output_root_bytes_exact`):** `Output::root_bytes` forces
    `counter = 0#u64` and `flags = self.flags ||| 8#u8` (`ROOT`), then serializes via `leBytesSpec`. -/
theorem output_root_bytes_exact [host : OutputHost] (self : hasher.Output) (cv : CV)
    (hcomp : host.compress_in_place self.platform self.input_chaining_value
               self.block self.block_len 0#u64 (self.flags ||| 8#u8) = ok cv) :
    hasher.Output.root_bytes self = ok (leBytesSpec cv) := by
  unfold hasher.Output.root_bytes platform.Platform.compress_in_place
  rw [root_flag_eq, bind_ok]
  simp only [Std.lift, bind_ok]
  rw [hcomp, bind_ok, le_bytes_exact]

@[local simp]
private theorem massert_u64_refl (x : U64) : massert (x = x) = ok () := by
  simp [massert]

/-- **Theorem (`output_root_hash_exact`):** For `self.counter = 0#u64`,
    `Output::root_hash` agrees with `Output::root_bytes` in both `dev` and `release`. -/
theorem output_root_hash_exact [host : OutputHost] (self : hasher.Output)
    (hctr : self.counter = 0#u64) (cv : CV)
    (hcomp : host.compress_in_place self.platform self.input_chaining_value
               self.block self.block_len 0#u64 (self.flags ||| 8#u8) = ok cv) :
    hasher.Output.root_hash self = ok (leBytesSpec cv) := by
  have hrb := output_root_bytes_exact self cv hcomp
  rcases self with ⟨blk, icv, bl, ctr, fl, pl⟩
  dsimp only at hctr hrb ⊢
  subst hctr
  unfold hasher.Output.root_hash
  simp [hrb]

/-- Exact 64-byte concatenation of left and right 32-byte chaining values. -/
def concatBlock (left right : Bytes32) : Block64 :=
  Array.from (left.val ++ right.val) (by
    have hl : left.val.length = 32 := by have := left.property; simp
    have hr : right.val.length = 32 := by have := right.property; simp
    simp [hl, hr])

/-- **Theorem (`parent_output_exact`):** `hasher::parent_output` builds the exact
    64-byte block `left ++ right`, sets `block_len = 64`, `counter = 0`,
    `flags = flags ||| 4` (`PARENT`), and preserves `key` and `platform`. -/
theorem parent_output_exact (left right : Bytes32) (key : CV) (flags : U8)
    (plat : platform.Platform) :
    hasher.parent_output left right key flags plat =
      ok {
        block := concatBlock left right,
        input_chaining_value := key,
        block_len := 64#u8,
        counter := 0#u64,
        flags := flags ||| 4#u8,
        platform := plat
      } := by
  have hl : left.val.length = 32 := by have := left.property; simp
  have hr : right.val.length = 32 := by have := right.property; simp
  have htry : U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from BLOCK_LEN =
      ok (core.result.Result.Ok 64#u8) := by
    unfold U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from BLOCK_LEN core.num.tryFromUScalar
    split
    · congr 2; apply UScalar.eq_of_val_eq; simp [UScalar.cast_val_eq]
    · rename_i h; exfalso; apply h; scalar_tac
  let blk0 : Block64 := Array.repeat 64#usize 0#u8
  let blk1 : Block64 := Array.from (left.val ++ blk0.val.drop 32) (by simp [blk0, hl])
  have hfinal : Array.from (blk1.val.take 32 ++ right.val) (by
      have hb : blk1.val.length = 64 := by have := blk1.property; simp
      simp [hr, hb]) = concatBlock left right := by
    apply Std.Array.ext
    simp [blk1, concatBlock, List.take_left' hl]
  have h1_sl : core.slice.index.SliceIndexRangeToUsizeSlice.index_mut { «end» := 32#usize } blk0.to_slice =
      ok (Slice.from (blk0.val.slice 0 32) (by scalar_tac),
          fun s' => Slice.from (blk0.val.setSlice! 0 s'.val) (by scalar_tac)) := by
    unfold core.slice.index.SliceIndexRangeToUsizeSlice.index_mut
    have hle : (32#usize).val ≤ blk0.to_slice.length := by simp [blk0]
    simp only [hle, ↓reduceIte]; rfl
  have h1_idx : core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Std.U8)) blk0 { «end» := 32#usize } =
      ok (Slice.from (blk0.val.slice 0 32) (by scalar_tac),
          fun s' => blk0.from_slice (Slice.from (blk0.val.setSlice! 0 s'.val) (by scalar_tac))) := by
    unfold core.array.Array.index_mut core.ops.index.IndexMutSlice
      core.slice.index.Slice.index_mut core.slice.index.SliceIndexRangeToUsizeSlice
    dsimp only; rw [h1_sl]; exact Aeneas.Std.bind_ok _ _
  have hcp1 : core.slice.Slice.copy_from_slice core.marker.CopyU8
      (Slice.from (blk0.val.slice 0 32) (by scalar_tac)) left.to_slice = ok left.to_slice :=
    copy_slice_ok _ _ (by simp [blk0, List.slice, hl])
  have hblk1_eq : blk0.from_slice (Slice.from (blk0.val.setSlice! 0 left.val) (by scalar_tac)) = blk1 := by
    apply Std.Array.ext
    have hlen : (Slice.from (blk0.val.setSlice! 0 left.val) (by scalar_tac)).val.length = (64#usize).val := by simp [blk0]
    rw [Array.from_slice_val _ _ hlen, Slice.from_val, List.setSlice!]
    simp [blk1, hl, List.take_of_length_le (by omega : left.val.length ≤ 32)]
  have h2_sl : core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut { start := 32#usize } blk1.to_slice =
      ok (blk1.to_slice.drop 32#usize,
          fun s' => Slice.from (blk1.val.setSlice! 32 s'.val) (by scalar_tac)) := by
    unfold core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut
    have hle : 32 ≤ blk1.to_slice.length := by simp [blk1]
    simp only [Array.val_to_slice, show (32#usize).val = 32 from rfl, hle, ↓reduceIte]
  have h2_idx : core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeFromUsizeSlice Std.U8)) blk1 { start := 32#usize } =
      ok (blk1.to_slice.drop 32#usize,
          fun s' => blk1.from_slice (Slice.from (blk1.val.setSlice! 32 s'.val) (by scalar_tac))) := by
    unfold core.array.Array.index_mut core.ops.index.IndexMutSlice
      core.slice.index.Slice.index_mut core.slice.index.SliceIndexRangeFromUsizeSlice
    dsimp only; rw [h2_sl]; exact Aeneas.Std.bind_ok _ _
  have hcp2 : core.slice.Slice.copy_from_slice core.marker.CopyU8
      (blk1.to_slice.drop 32#usize) right.to_slice = ok right.to_slice :=
    copy_slice_ok _ _ (by simp [Slice.drop, blk1, hr])
  have hblk2_eq : blk1.from_slice (Slice.from (blk1.val.setSlice! 32 right.val) (by scalar_tac)) =
      concatBlock left right := by
    rw [← hfinal]; apply Std.Array.ext
    have hb : blk1.val.length = 64 := by have := blk1.property; simp
    have hlen : (Slice.from (blk1.val.setSlice! 32 right.val) (by scalar_tac)).val.length = (64#usize).val := by simp [hb]
    rw [Array.from_slice_val _ _ hlen, Slice.from_val, List.setSlice!]
    simp only [Array.from_val, hb, hr]
    simp [List.take_of_length_le (by omega : right.val.length ≤ 32)]
  unfold hasher.parent_output
  simp only [show Array.repeat 64#usize 0#u8 = blk0 from rfl, h1_idx, bind_ok, Std.lift,
             uncurry_apply_pair, hcp1, Array.val_to_slice, hblk1_eq, h2_idx, hcp2, hblk2_eq,
             htry, core.result.Result.unwrap, parent_flag_eq]

/-- **Theorem (`ones_exact`):** `hasher::ones` returns the exact 64-bit popcount
    as `Usize`, bounded by 64. -/
theorem ones_exact (x : U64) :
    ∃ r, hasher.ones x = ok r ∧ r.val = popcountAux x.val 64 ∧ r.val ≤ 64 := by
  have hle : ∀ (v m : Nat), popcountAux v m ≤ m := by
    intro v m; induction m generalizing v with
    | zero => simp [popcountAux]
    | succ m ih => simp only [popcountAux]; have := ih (v / 2); omega
  have h64 := hle x.val 64
  have hlt32 : popcountAux x.val 64 < 2 ^ UScalarTy.U32.numBits := by scalar_tac
  have hlt_u : popcountAux x.val 64 < 2 ^ System.Platform.numBits := by
    have := System.Platform.numBits_eq; rcases this with h | h <;> rw [h] <;> omega
  refine ⟨UScalar.cast .Usize (UScalar.ofNatCore (popcountAux x.val 64) hlt32), ?_, ?_, ?_⟩
  · unfold hasher.ones core.num.U64.count_ones; simp only [bind_ok]
  · simp [UScalar.cast_val_eq, Nat.mod_eq_of_lt hlt_u]
  · simp [UScalar.cast_val_eq, Nat.mod_eq_of_lt hlt_u]; omega

/-! ### `hasher::CvStack::{clear, value, push}` -/

/-- **Theorem (`cv_stack_clear_exact`):** `CvStack::clear` resets `len` to `0`
    while preserving `cvs` and `wide`. -/
theorem cv_stack_clear_exact (self : hasher.CvStack) :
    hasher.CvStack.clear self = ok { self with len := 0#usize } := by
  unfold hasher.CvStack.clear
  rfl

private theorem u64_and_one_eq_one (v : U64) :
    (v &&& 1#u64 = 1#u64) ↔ v.bv.getLsbD 0 = true := by
  constructor
  · intro h
    have h0 := congrArg (fun x : U64 => x.bv.getLsbD 0) h
    have hbit : (v &&& 1#u64).bv.getLsbD 0 = (v.bv.getLsbD 0 && (1#u64).bv.getLsbD 0) := by
      exact BitVec.getLsbD_and (x := v.bv) (y := (1#u64).bv) (i := 0)
    rw [hbit] at h0
    simpa using h0
  · intro h
    apply uscalar_eq_of_bv
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have hbit : (v &&& 1#u64).bv.getLsbD j = (v.bv.getLsbD j && (1#u64).bv.getLsbD j) :=
      BitVec.getLsbD_and (x := v.bv) (y := (1#u64).bv) (i := j)
    rw [hbit]
    cases j with
    | zero => simp [h]
    | succ m =>
      have h1z : (1#u64).bv.getLsbD (m + 1) = false := by
        change (BitVec.ofNat 64 1).getLsbD (m + 1) = false
        rw [BitVec.getLsbD_ofNat]
        have htb : Nat.testBit 1 (m + 1) = false := by
          rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
          have hpow : 1 < 2 ^ (m + 1) := by
            have : 2 ≤ 2 ^ (m + 1) := Nat.le_self_pow (by omega) 2
            omega
          simp [Nat.div_eq_of_lt hpow]
        simp [htb]
      rw [h1z]; simp

@[local simp]
private theorem u64_shr_ok (w : U64) (i : Usize) (hi : i.val < 64) :
    (w >>> (UScalar.cast .U32 i)) = ok ⟨w.bv >>> i.val⟩ := by
  have hcast : (UScalar.cast .U32 i).val = i.val := by
    simp [UScalar.cast_val_eq]; omega
  change UScalar.shiftRight_UScalar w (UScalar.cast .U32 i) = ok ⟨w.bv >>> i.val⟩
  unfold UScalar.shiftRight_UScalar UScalar.shiftRight
  simp only [UScalarTy.U64_numBits_eq, hcast, hi, ↓reduceIte]; rfl

@[local simp]
private theorem u64_wrapping_shr_cast (w : U64) (i : Usize) (hi : i.val < 64) :
    Std.U64.wrapping_shr w (UScalar.cast .U32 i) = ⟨w.bv >>> i.val⟩ := by
  have hcast : (UScalar.cast .U32 i).val = i.val := by
    simp [UScalar.cast_val_eq]; omega
  apply uscalar_eq_of_bv
  simp [Std.U64.wrapping_shr, hcast, UScalarTy.U64_numBits_eq, Nat.mod_eq_of_lt hi]

private theorem is_row_exact (self : hasher.CvStack) (i : Usize) (hi : i.val < 64) :
    hasher.CvStack.is_row self i = ok (self.wide.bv.getLsbD i.val) := by
  have hbit0 : (⟨self.wide.bv >>> i.val⟩ : U64).bv.getLsbD 0 = self.wide.bv.getLsbD i.val := by
    change (self.wide.bv >>> i.val).getLsbD 0 = self.wide.bv.getLsbD i.val
    rw [BitVec.getLsbD_ushiftRight]; simp
  have hdec : decide ((⟨self.wide.bv >>> i.val⟩ : U64) &&& 1#u64 = 1#u64) =
      self.wide.bv.getLsbD i.val := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff, u64_and_one_eq_one, hbit0]
  unfold hasher.CvStack.is_row
  simp [hi, Std.lift, bind_ok, hdec]

/-- **Theorem (`cv_stack_value_refuses_oob`):** `CvStack::value` refuses any index
    `i ≥ self.len`. -/
theorem cv_stack_value_refuses_oob (self : hasher.CvStack)
    (rows : Array Bytes32 8#usize) (i : Usize) (hoob : self.len.val ≤ i.val) :
    hasher.CvStack.value self rows i = fail .assertionFailure := by
  have hnot : ¬ (i < self.len) := by
    intro hlt; have : i.val < self.len.val := hlt; omega
  unfold hasher.CvStack.value
  simp [massert, hnot]

/-- **Theorem (`cv_stack_value_row_exact`):** When `i < self.len`, `i < 64`, and
    bit `i` of `self.wide` is set, `CvStack::value` returns `rows[i % 8]`. -/
theorem cv_stack_value_row_exact (self : hasher.CvStack)
    (rows : Array Bytes32 8#usize) (i : Usize)
    (hlt : i.val < self.len.val) (hi64 : i.val < 64)
    (hbit : self.wide.bv.getLsbD i.val = true) :
    hasher.CvStack.value self rows i =
      ok (rows.val[i.val % 8]'(by have := rows.property; simp; omega)) := by
  have hlt' : i < self.len := hlt
  have hrows : hasher.ROWS = 8#usize := by unfold hasher.ROWS; rfl
  have h8lt : i.val % 8 < 2 ^ UScalarTy.Usize.numBits := by scalar_tac
  have hmod : i % 8#usize = ok (UScalar.ofNatCore (i.val % 8) h8lt) := by
    change UScalar.rem i 8#usize = _
    unfold UScalar.rem
    split
    · congr 1
    · exfalso; rename_i h; exact h (by decide)
  have hidx_lt : i.val % 8 < rows.val.length := by have := rows.property; simp; omega
  unfold hasher.CvStack.value
  simp only [massert, hlt', ↓reduceIte, bind_ok, is_row_exact self i hi64, hbit, hrows, hmod]
  exact array_index_usize_ok rows (UScalar.ofNatCore (i.val % 8) h8lt) (by simpa using hidx_lt)

/-- **Theorem (`cv_stack_value_cv_exact`):** When `i < self.len`, `i < 55`, bit `i`
    of `self.wide` is clear, and `self.cvs[i] = some cv`, `CvStack::value` returns `ok cv`. -/
theorem cv_stack_value_cv_exact (self : hasher.CvStack)
    (rows : Array Bytes32 8#usize) (i : Usize) (cv : Bytes32)
    (hlt : i.val < self.len.val) (hi55 : i.val < 55)
    (hbit : self.wide.bv.getLsbD i.val = false)
    (hcv : self.cvs.val[i.val]'(by have := self.cvs.property; simp; omega) = some cv) :
    hasher.CvStack.value self rows i = ok cv := by
  have hlt' : i < self.len := hlt
  have hidx_lt : i.val < self.cvs.val.length := by have := self.cvs.property; simp; omega
  unfold hasher.CvStack.value hasher.CvStack.cv_at
  simp only [massert, hlt', ↓reduceIte, bind_ok, is_row_exact self i (by omega), hbit,
             Bool.false_eq_true]
  rw [array_index_usize_ok self.cvs i hidx_lt, bind_ok, hcv]; rfl

private theorem depth_eq_55 : hasher.DEPTH = ok 55#usize := by
  unfold hasher.DEPTH MAX_DEPTH
  change UScalar.add 54#usize 1#usize = ok 55#usize
  have hchk : UScalar.check_bounds UScalarTy.Usize ((54#usize).val + (1#usize).val) = true := by
    simp [UScalar.check_bounds]; scalar_tac
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt ofOption
  simp only [hchk, ↓reduceDIte]
  rfl

/-- **Theorem (`cv_stack_push_refuses_full`):** `CvStack::push` refuses when
    `self.len ≥ 55` (`DEPTH`). -/
theorem cv_stack_push_refuses_full (self : hasher.CvStack) (cv : Bytes32)
    (hfull : 55 ≤ self.len.val) :
    hasher.CvStack.push self cv = fail .assertionFailure := by
  have hnot : ¬ (self.len.val < 55) := by omega
  unfold hasher.CvStack.push hasher.CvStack.set
  simp [depth_eq_55, massert, hnot]

@[local simp]
private theorem u64_shl1_ok (n : Usize) (hn : n.val < 64) :
    (1#u64 <<< (UScalar.cast .U32 n)) = ok ⟨(1#u64).bv <<< n.val⟩ := by
  have hcast : (UScalar.cast .U32 n).val = n.val := by
    simp [UScalar.cast_val_eq]; omega
  change UScalar.shiftLeft_UScalar 1#u64 (UScalar.cast .U32 n) = ok ⟨(1#u64).bv <<< n.val⟩
  unfold UScalar.shiftLeft_UScalar UScalar.shiftLeft
  simp only [UScalarTy.U64_numBits_eq, hcast, hn, ↓reduceIte]; rfl

@[local simp]
private theorem bv64_shl1_mod (n : Nat) (hn : n < 64) :
    ((1#64 : BitVec 64) <<< (n % 64)) = (1#64 : BitVec 64) <<< n := by
  rw [Nat.mod_eq_of_lt hn]

@[local simp]
private theorem u64_wrapping_shl1_cast (n : Usize) (hn : n.val < 64) :
    Std.U64.wrapping_shl 1#u64 (UScalar.cast .U32 n) = ⟨(1#u64).bv <<< n.val⟩ := by
  have hcast : (UScalar.cast .U32 n).val = n.val := by
    simp [UScalar.cast_val_eq]; omega
  apply uscalar_eq_of_bv
  simp [Std.U64.wrapping_shl, hcast, UScalarTy.U64_numBits_eq, Nat.mod_eq_of_lt hn]

@[local simp]
private theorem usize_add1_ok (n : Usize) (hn : n.val < 55) :
    n + 1#usize = ok (UScalar.ofNatCore (n.val + 1) (by scalar_tac)) := by
  change UScalar.add n 1#usize = _
  have hchk : UScalar.check_bounds UScalarTy.Usize (n.val + (1#usize).val) = true := by
    simp [UScalar.check_bounds]; scalar_tac
  unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt ofOption
  simp only [hchk, ↓reduceDIte]
  rfl

@[local simp]
private theorem usize_wrapping_add1 (n : Usize) (hn : n.val < 55) :
    Std.Usize.wrapping_add n 1#usize = UScalar.ofNatCore (n.val + 1) (by scalar_tac) := by
  apply UScalar.eq_of_val_eq
  rw [show Std.Usize.wrapping_add n 1#usize = UScalar.wrapping_add n 1#usize from rfl,
      UScalar.wrapping_add_val_eq]
  simp only [UScalar.ofNatCore_val_eq, UScalar.size]
  exact Nat.mod_eq_of_lt (by scalar_tac)

/-- **Theorem (`cv_stack_push_exact`):** For `self.len < 55`, `CvStack::push` stores
    `some cv` at slot `self.len`, clears bit `self.len` of `wide` while preserving all
    other bits, and increments `len` by 1. -/
theorem cv_stack_push_exact (self : hasher.CvStack) (cv : Bytes32)
    (hcap : self.len.val < 55) :
    ∃ s', hasher.CvStack.push self cv = ok s' ∧
      s'.len.val = self.len.val + 1 ∧
      (∀ (j : Nat) (hj : j < 55),
        s'.cvs.val[j]'(by have := s'.cvs.property; simp; omega) =
          if j = self.len.val then some cv
          else self.cvs.val[j]'(by have := self.cvs.property; simp; omega)) ∧
      (∀ j : Nat, j < 64 →
        s'.wide.bv.getLsbD j =
          if j = self.len.val then false else self.wide.bv.getLsbD j) := by
  have hidx_lt : self.len.val < self.cvs.val.length := by have := self.cvs.property; simp; omega
  have hcap' : self.len < 55#usize := hcap
  let cvs' : Array (Option Bytes32) 55#usize :=
    Array.from (self.cvs.val.set self.len.val (some cv)) (by simp [self.cvs.property])
  have hidx_ok : Array.index_usize self.cvs self.len = ok (self.cvs.val[self.len.val]'hidx_lt) :=
    array_index_usize_ok self.cvs self.len hidx_lt
  have hmut : Array.index_mut_usize self.cvs self.len =
      ok (self.cvs.val[self.len.val]'hidx_lt, self.cvs.set self.len) := by
    unfold Array.index_mut_usize
    rw [hidx_ok]; exact Aeneas.Std.bind_ok _ _
  have hset : hasher.CvStack.set self self.len cv = ok { self with cvs := cvs' } := by
    unfold hasher.CvStack.set core.mem.maybe_uninit.MaybeUninit.write
    simp only [depth_eq_55, massert, hcap', ↓reduceIte, bind_ok, hmut]
    rfl
  let mask : U64 := ⟨(1#u64).bv <<< self.len.val⟩
  let wide' : U64 := self.wide &&& ~~~mask
  let len' : Usize := UScalar.ofNatCore (self.len.val + 1) (by scalar_tac)
  refine ⟨{ self with cvs := cvs', len := len', wide := wide' }, ?_, ?_, ?_, ?_⟩
  · unfold hasher.CvStack.push
    rw [hset, bind_ok]
    have h64 : self.len.val < 64 := by omega
    simp [-Result.ok.injEq, hcap, h64, Std.lift, bind_ok]
    rfl
  · simp [len']
  · intro j hj
    simp only [cvs', Array.from_val, List.getElem_set]
    by_cases hjeq : j = self.len.val
    · subst hjeq; simp
    · simp [hjeq, Ne.symm hjeq]
  · intro j hj
    have hbit : wide'.bv.getLsbD j = (self.wide.bv.getLsbD j && (~~~mask.bv).getLsbD j) :=
      BitVec.getLsbD_and (x := self.wide.bv) (y := (~~~mask).bv) (i := j)
    rw [hbit, BitVec.getLsbD_not]
    have hj64 : decide (j < 64) = true := decide_eq_true hj
    have hshl : mask.bv.getLsbD j = (decide (self.len.val ≤ j) && (1#u64).bv.getLsbD (j - self.len.val)) := by
      change ((1#u64).bv <<< self.len.val).getLsbD j = _
      rw [BitVec.getLsbD_shiftLeft]
      have hnotlt : (!decide (j < self.len.val)) = decide (self.len.val ≤ j) := by
        by_cases h : j < self.len.val
        · simp [h, show ¬ (self.len.val ≤ j) by omega]
        · simp [h, show self.len.val ≤ j by omega]
      simp [hj, hnotlt]
    rw [hshl, hj64]; simp only [Bool.true_and]
    by_cases hjeq : j = self.len.val
    · subst hjeq; simp
    · simp only [hjeq, ↓reduceIte]
      by_cases hle : self.len.val ≤ j
      · have hpos : j - self.len.val ≠ 0 := by omega
        simp [hle, hpos]
      · simp [hle]

/-- **Round-trip (`cv_stack_push_then_value`):** Pushing `cv` onto `self` (`len < 55`)
    yields `s'` whose `value s' rows self.len = ok cv`, while preserving `value`
    for every prior index `j < self.len`. -/
theorem cv_stack_push_then_value (self : hasher.CvStack) (rows : Array Bytes32 8#usize)
    (cv : Bytes32) (hcap : self.len.val < 55) :
    ∃ s', hasher.CvStack.push self cv = ok s' ∧
      hasher.CvStack.value s' rows self.len = ok cv ∧
      ∀ j : Usize, j.val < self.len.val →
        hasher.CvStack.value s' rows j = hasher.CvStack.value self rows j := by
  obtain ⟨s', hpush, hlen, hcvs, hwide⟩ := cv_stack_push_exact self cv hcap
  refine ⟨s', hpush, ?_, ?_⟩
  · apply cv_stack_value_cv_exact s' rows self.len cv (by omega) hcap
    · rw [hwide self.len.val (by omega)]; simp
    · rw [hcvs self.len.val hcap]; simp
  · intro j hj
    have hj55 : j.val < 55 := by omega
    have hjne : j.val ≠ self.len.val := by omega
    have hlt_s : j < self.len := hj
    have hlt_s' : j < s'.len := by show j.val < s'.len.val; omega
    cases hb : self.wide.bv.getLsbD j.val with
    | true =>
      rw [cv_stack_value_row_exact s' rows j (by omega) (by omega)
            (by rw [hwide j.val (by omega), ite_eq_right hjne]; exact hb),
          cv_stack_value_row_exact self rows j hj (by omega) hb]
    | false =>
      have h1 : j.val < s'.cvs.val.length := by have := s'.cvs.property; simp; omega
      have h2 : j.val < self.cvs.val.length := by have := self.cvs.property; simp; omega
      have hcv_eq : s'.cvs.val[j.val]'h1 = self.cvs.val[j.val]'h2 := by
        rw [hcvs j.val hj55, ite_eq_right hjne]
      cases hval : self.cvs.val[j.val]'h2 with
      | some v =>
        rw [cv_stack_value_cv_exact s' rows j v (by omega) hj55
              (by rw [hwide j.val (by omega), ite_eq_right hjne]; exact hb) (by rw [hcv_eq, hval]),
            cv_stack_value_cv_exact self rows j v hj hj55 hb hval]
      | none =>
        unfold hasher.CvStack.value hasher.CvStack.cv_at
        simp only [massert, hlt_s', hlt_s, ↓reduceIte, bind_ok,
                   is_row_exact s' j (by omega), is_row_exact self j (by omega),
                   hwide j.val (by omega), ite_eq_right hjne, hb, Bool.false_eq_true,
                   array_index_usize_ok s'.cvs j h1, array_index_usize_ok self.cvs j h2,
                   hcv_eq, hval]

end OutputVerify
