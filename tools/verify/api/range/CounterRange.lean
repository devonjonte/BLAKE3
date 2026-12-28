import Checked
import Api.Funs

open Aeneas Aeneas.Std Result ControlFlow range_api Checked

set_option linter.concreteInstances false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace RangeVerify

abbrev Spec := (OUT : Usize) → List U8 → U64 → Array U32 8#usize → U8 → Array U8 OUT

def ctrAt (start : U64) (idx : Nat) : U64 :=
  core.num.U64.wrapping_add start (UScalar.ofNatCore (idx % 2^64) (by
    rw [UScalarTy.U64_numBits_eq]; exact Nat.mod_lt _ (by decide)))

private theorem wrapAdd {ty : UScalarTy} (a b c : UScalar ty) (h : c.val = a.val + b.val) :
    UScalar.wrapping_add a b = c := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.wrapping_add_val_eq, ← h, UScalar.size, Nat.mod_eq_of_lt c.hBounds]

private theorem add_usize_both (a b : Usize) (h : a.val + b.val ≤ UScalar.max .Usize) :
    ∃ c : Usize, (a + b = ok c ∧ Std.Usize.wrapping_add a b = c ∧ Std.lift c = ok c) ∧
      c.val = a.val + b.val := by
  obtain ⟨c, hok, hv⟩ := Checked.succeeds (UScalar.add_spec (x := a) (y := b) h)
  exact ⟨c, ⟨hok, wrapAdd a b c hv, rfl⟩, hv⟩

private theorem sub_usize_both (a b : Usize) (h : b.val ≤ a.val) :
    ∃ c : Usize, (a - b = ok c ∧ Std.Usize.wrapping_sub a b = c ∧ Std.lift c = ok c) ∧
      c.val = a.val - b.val := by
  obtain ⟨c, hok, hv, _⟩ := Checked.succeeds (UScalar.sub_spec (x := a) (y := b) h)
  exact ⟨c, ⟨hok, Checked.wrapSub a b c h hv, rfl⟩, hv⟩

private theorem ord_usize_min_val (a b : Usize) :
    (core.cmp.impls.OrdUsize.min a b).val = min a.val b.val := by
  unfold core.cmp.impls.OrdUsize.min
  by_cases h : b.val < a.val
  · simp [h]; omega
  · simp [h]; omega

private theorem usize_val_lt_pow64 (x : Usize) : x.val < 2^64 := by
  have h := x.hBounds
  cases System.Platform.numBits_eq with
  | inl h32 => simp only [UScalarTy.Usize_numBits_eq, h32] at h; omega
  | inr h64 => simp only [UScalarTy.Usize_numBits_eq, h64] at h; exact h

private theorem usize_cast_u64_eq (x : Usize) :
    UScalar.cast .U64 x = UScalar.ofNatCore (x.val % 2^64) (by
      rw [UScalarTy.U64_numBits_eq]; exact Nat.mod_lt _ (by decide)) := by
  have hx := usize_val_lt_pow64 x
  apply UScalar.eq_of_val_eq
  rw [UScalar.cast_val_eq, UScalar.ofNatCore_val_eq, UScalarTy.U64_numBits_eq, Nat.mod_eq_of_lt hx]

private theorem usize_max_eq : Usize.max = UScalar.max .Usize := by
  simp [Usize.max, UScalar.max, Usize.numBits]

private theorem slice_len_from {T : Type _} (xs : List T) (h : xs.length ≤ Usize.max) :
    (Slice.from xs h).val = xs := by simp

private theorem slice_setAtNat_getElem?_ne {T : Type _} (s : Slice T) (k j : Nat) (v : T)
    (hne : j ≠ k) : (s.setAtNat k v).val[j]? = s.val[j]? := by
  simp only [Slice.setAtNat, slice_len_from]
  exact List.getElem?_set_ne (Ne.symm hne)

private theorem slice_setAtNat_getElem?_eq {T : Type _} (s : Slice T) (k : Nat) (v : T)
    (hk : k < s.val.length) : (s.setAtNat k v).val[k]? = some v := by
  simp only [Slice.setAtNat, slice_len_from]
  rw [List.getElem?_set_self hk]

/-- Inner loop of `compress_tiled_range`: fills `iter` slots `k..len` with
    `start_counter.wrapping_add (offset + k)`. -/
private theorem tiled_ctrs_loop_exact
    (start_counter : U64) (offset : Usize)
    (s : Slice U64) (k : Usize)
    (hk : k.val ≤ s.val.length)
    (hsum : offset.val + s.val.length ≤ UScalar.max .Usize) :
    ∀ rem, rem = s.val.length - k.val →
    ∀ (back : core.iter.adapters.enumerate.Enumerate (core.slice.iter.IterMut U64) →
              core.iter.adapters.enumerate.Enumerate (core.slice.iter.IterMut U64)),
    (∀ e1 e2, e1.iter.slice = e2.iter.slice → (back e1).iter.slice = (back e2).iter.slice) →
    ∃ e b,
      ffi_tweak.compress_tiled_range_loop0_loop0 ⟨⟨s, k.val⟩, k⟩ back start_counter offset = ok (e, b) ∧
      ∃ s' : Slice U64,
        (b e).iter.slice = (back ⟨⟨s', k.val⟩, k⟩).iter.slice ∧
        s'.val.length = s.val.length ∧
        (∀ j, j < k.val → s'.val[j]? = s.val[j]?) ∧
        (∀ j, k.val ≤ j → j < s.val.length → s'.val[j]? = some (ctrAt start_counter (offset.val + j))) := by
  intro rem
  induction rem generalizing k with
  | zero =>
    intro hrem back _
    have hge : ¬ k.val < s.val.length := by omega
    have hge_l : ¬ k.val < s.len.val := by change ¬ k.val < s.val.length; exact hge
    have hnext : range_api.core.iter.adapters.enumerate.IteratorEnumerate.next
        (core.slice.iter.IterMut.Insts.CoreIterTraitsIteratorIteratorMutAT U64) ⟨⟨s, k.val⟩, k⟩ =
        ok (none, ⟨⟨s, k.val⟩, k⟩, fun e _ => e) := by
      unfold range_api.core.iter.adapters.enumerate.IteratorEnumerate.next
      simp only [core.slice.iter.IteratorIterMut.next, hge_l, ↓reduceDIte, bind_ok]
      rfl
    refine ⟨⟨⟨s, k.val⟩, k⟩, fun e => back e, ?_, s, rfl, rfl, fun _ _ => rfl, fun j h1 h2 => by omega⟩
    have hbody : ffi_tweak.compress_tiled_range_loop0_loop0.body start_counter offset ⟨⟨s, k.val⟩, k⟩ back =
        ok (done (⟨⟨s, k.val⟩, k⟩, fun e => back e)) := by
      unfold ffi_tweak.compress_tiled_range_loop0_loop0.body
      rw [hnext, bind_ok]; rfl
    unfold ffi_tweak.compress_tiled_range_loop0_loop0
    rw [loop.eq_1]; dsimp only
    rw [hbody, bind_ok]
  | succ rem' ih =>
    intro hrem back hback
    have hlt : k.val < s.val.length := by omega
    have hlt_l : k.val < s.len.val := by change k.val < s.val.length; exact hlt
    have hk_le : k.val + 1 ≤ UScalar.max .Usize := by
      have hs := s.property; rw [usize_max_eq] at hs; omega
    obtain ⟨k1, ⟨hk1_ok, _, _⟩, hk1_v⟩ := add_usize_both k 1#usize hk_le
    have hk1_nat : k1.val = k.val + 1 := by simpa using hk1_v
    have hnext : range_api.core.iter.adapters.enumerate.IteratorEnumerate.next
        (core.slice.iter.IterMut.Insts.CoreIterTraitsIteratorIteratorMutAT U64) ⟨⟨s, k.val⟩, k⟩ =
        ok (some (k, s[k.val]'hlt_l), ⟨⟨s, k.val + 1⟩, k1⟩, fun e r =>
          match r with
          | none => { e with iter := e.iter }
          | some (_, a') => { e with iter := { e.iter with slice := e.iter.slice.setAtNat k.val a' } }) := by
      unfold range_api.core.iter.adapters.enumerate.IteratorEnumerate.next
      simp only [core.slice.iter.IteratorIterMut.next, hlt_l, ↓reduceDIte, bind_ok, hk1_ok]
      change ok _ = ok _
      congr 1; congr 1; congr 1; funext e r; cases r <;> rfl
    obtain ⟨i1, ⟨hi1_add, hi1_wrap, hi1_lift⟩, hi1_v⟩ := add_usize_both offset k (by omega)
    have hslot_eq : core.num.U64.wrapping_add start_counter (UScalar.cast .U64 i1) =
        ctrAt start_counter (offset.val + k.val) := by
      simp only [ctrAt, usize_cast_u64_eq, hi1_v]
    let slot := ctrAt start_counter (offset.val + k.val)
    let back' : core.iter.adapters.enumerate.Enumerate (core.slice.iter.IterMut U64) →
        core.iter.adapters.enumerate.Enumerate (core.slice.iter.IterMut U64) :=
      fun e => back { e with iter := { e.iter with slice := e.iter.slice.setAtNat k.val slot } }
    have hback' : ∀ e1 e2, e1.iter.slice = e2.iter.slice → (back' e1).iter.slice = (back' e2).iter.slice := by
      intro e1 e2 heq; exact hback _ _ (by simp [heq])
    obtain ⟨e, b, hloop, s1, hbe, hs1_len, hs1_pre, hs1_post⟩ :=
      ih k1 (by omega) (by omega) back' hback'
    refine ⟨e, b, ?_, s1.setAtNat k.val slot, ?_, ?_, ?_, ?_⟩
    · have hbody : ffi_tweak.compress_tiled_range_loop0_loop0.body start_counter offset ⟨⟨s, k.val⟩, k⟩ back =
          ok (cont (⟨⟨s, k.val + 1⟩, k1⟩, back')) := by
        unfold ffi_tweak.compress_tiled_range_loop0_loop0.body
        rw [hnext, bind_ok]
        change Std.bind (_ : Result Usize) _ = _
        first | rw [hi1_add, bind_ok] | (rw [hi1_wrap, hi1_lift, bind_ok])
        simp only [lift, bind_ok, hslot_eq]; rfl
      unfold ffi_tweak.compress_tiled_range_loop0_loop0
      rw [loop.eq_1]; dsimp only
      rw [hbody, bind_ok]; dsimp only; rw [← hk1_nat]
      exact hloop
    · rw [hbe]; exact hback _ _ rfl
    · simp [Slice.setAtNat, hs1_len]
    · intro j hj
      rw [slice_setAtNat_getElem?_ne _ _ _ _ (by omega)]
      exact hs1_pre j (by omega)
    · intro j hj1 hj2
      by_cases heq : j = k.val
      · subst j
        exact slice_setAtNat_getElem?_eq s1 k.val slot (by omega)
      · rw [slice_setAtNat_getElem?_ne _ _ _ _ heq]
        exact hs1_post j (by omega) hj2

/-- Generic loop of `compress_counter_range_on` (`_` branch): calls `compress_one_at`
    for each lane `k..len` with counter `start_counter.wrapping_add k`. -/
private theorem scalar_range_loop_exact [host : CounterRangeHost] (spec : Spec)
    {OUT : Usize}
    (input : Slice U8) (start_counter : U64) (key : Array U32 8#usize) (flags : U8) (platform : platform.Platform)
    (hone : ∀ c : U64, host.compress_one_at OUT input c key flags platform = ok (spec OUT input.val c key flags))
    (s : Slice (Array U8 OUT)) (k : Usize) (hk : k.val ≤ s.val.length) :
    ∀ rem, rem = s.val.length - k.val →
    ∀ (back : core.iter.adapters.enumerate.Enumerate (core.slice.iter.IterMut (Array U8 OUT)) →
              core.iter.adapters.enumerate.Enumerate (core.slice.iter.IterMut (Array U8 OUT))),
    (∀ e1 e2, e1.iter.slice = e2.iter.slice → (back e1).iter.slice = (back e2).iter.slice) →
    ∃ e,
      ffi_tweak.compress_counter_range_on_loop ⟨⟨s, k.val⟩, k⟩ back input start_counter key flags platform = ok e ∧
      ∃ s' : Slice (Array U8 OUT),
        e.iter.slice = (back ⟨⟨s', k.val⟩, k⟩).iter.slice ∧
        s'.val.length = s.val.length ∧
        (∀ j, j < k.val → s'.val[j]? = s.val[j]?) ∧
        (∀ j, k.val ≤ j → j < s.val.length →
          s'.val[j]? = some (spec OUT input.val (ctrAt start_counter j) key flags)) := by
  intro rem
  induction rem generalizing k with
  | zero =>
    intro hrem back _
    have hge : ¬ k.val < s.val.length := by omega
    have hge_l : ¬ k.val < s.len.val := by change ¬ k.val < s.val.length; exact hge
    have hnext : range_api.core.iter.adapters.enumerate.IteratorEnumerate.next
        (core.slice.iter.IterMut.Insts.CoreIterTraitsIteratorIteratorMutAT (Array U8 OUT)) ⟨⟨s, k.val⟩, k⟩ =
        ok (none, ⟨⟨s, k.val⟩, k⟩, fun e _ => e) := by
      unfold range_api.core.iter.adapters.enumerate.IteratorEnumerate.next
      simp only [core.slice.iter.IteratorIterMut.next, hge_l, ↓reduceDIte, bind_ok]
      rfl
    refine ⟨back ⟨⟨s, k.val⟩, k⟩, ?_, s, rfl, rfl, fun _ _ => rfl, fun j h1 h2 => by omega⟩
    have hbody : ffi_tweak.compress_counter_range_on_loop.body input start_counter key flags platform ⟨⟨s, k.val⟩, k⟩ back =
        ok (done (back ⟨⟨s, k.val⟩, k⟩)) := by
      unfold ffi_tweak.compress_counter_range_on_loop.body
      rw [hnext, bind_ok]; rfl
    unfold ffi_tweak.compress_counter_range_on_loop
    rw [loop.eq_1]; dsimp only
    rw [hbody, bind_ok]
  | succ rem' ih =>
    intro hrem back hback
    have hlt : k.val < s.val.length := by omega
    have hlt_l : k.val < s.len.val := by change k.val < s.val.length; exact hlt
    have hk_le : k.val + 1 ≤ UScalar.max .Usize := by
      have hs := s.property; rw [usize_max_eq] at hs; omega
    obtain ⟨k1, ⟨hk1_ok, _, _⟩, hk1_v⟩ := add_usize_both k 1#usize hk_le
    have hk1_nat : k1.val = k.val + 1 := by simpa using hk1_v
    have hnext : range_api.core.iter.adapters.enumerate.IteratorEnumerate.next
        (core.slice.iter.IterMut.Insts.CoreIterTraitsIteratorIteratorMutAT (Array U8 OUT)) ⟨⟨s, k.val⟩, k⟩ =
        ok (some (k, s[k.val]'hlt_l), ⟨⟨s, k.val + 1⟩, k1⟩, fun e r =>
          match r with
          | none => { e with iter := e.iter }
          | some (_, a') => { e with iter := { e.iter with slice := e.iter.slice.setAtNat k.val a' } }) := by
      unfold range_api.core.iter.adapters.enumerate.IteratorEnumerate.next
      simp only [core.slice.iter.IteratorIterMut.next, hlt_l, ↓reduceDIte, bind_ok, hk1_ok]
      change ok _ = ok _
      congr 1; congr 1; congr 1; funext e r; cases r <;> rfl
    have hctr : core.num.U64.wrapping_add start_counter (UScalar.cast .U64 k) = ctrAt start_counter k.val := by
      simp only [ctrAt, usize_cast_u64_eq]
    let slot := spec OUT input.val (ctrAt start_counter k.val) key flags
    let back' : core.iter.adapters.enumerate.Enumerate (core.slice.iter.IterMut (Array U8 OUT)) →
        core.iter.adapters.enumerate.Enumerate (core.slice.iter.IterMut (Array U8 OUT)) :=
      fun e => back { e with iter := { e.iter with slice := e.iter.slice.setAtNat k.val slot } }
    have hback' : ∀ e1 e2, e1.iter.slice = e2.iter.slice → (back' e1).iter.slice = (back' e2).iter.slice := by
      intro e1 e2 heq; exact hback _ _ (by simp [heq])
    obtain ⟨e, hloop, s1, he_eq, hs1_len, hs1_pre, hs1_post⟩ :=
      ih k1 (by omega) (by omega) back' hback'
    refine ⟨e, ?_, s1.setAtNat k.val slot, ?_, ?_, ?_, ?_⟩
    · have hbody : ffi_tweak.compress_counter_range_on_loop.body input start_counter key flags platform ⟨⟨s, k.val⟩, k⟩ back =
          ok (cont (⟨⟨s, k.val + 1⟩, k1⟩, back')) := by
        unfold ffi_tweak.compress_counter_range_on_loop.body
        rw [hnext, bind_ok]
        change Std.bind (_ : Result U64) _ = _
        simp only [lift, bind_ok, hctr, ffi_packed.compress_one_at, hone]; rfl
      unfold ffi_tweak.compress_counter_range_on_loop
      rw [loop.eq_1]; dsimp only
      rw [hbody, bind_ok]; dsimp only; rw [← hk1_nat]
      exact hloop
    · rw [he_eq]; exact hback _ _ rfl
    · simp [Slice.setAtNat, hs1_len]
    · intro j hj
      rw [slice_setAtNat_getElem?_ne _ _ _ _ (by omega)]
      exact hs1_pre j (by omega)
    · intro j hj1 hj2
      by_cases heq : j = k.val
      · subst j
        exact slice_setAtNat_getElem?_eq s1 k.val slot (by omega)
      · rw [slice_setAtNat_getElem?_ne _ _ _ _ heq]
        exact hs1_post j (by omega) hj2

/-- Conditional backend contract for the opaque `compress_many_at_on` helper used by `compress_tiled_range`. -/
def ManySpec [host : CounterRangeHost] (spec : Spec) (N OUT : Usize)
    (key : Array U32 8#usize) (flags : U8) (platform : platform.Platform) : Prop :=
  ∀ (xs : Slice (Array U8 N)) (cs : Slice U64) (ys : Slice (Array U8 OUT)),
    (hxs : xs.val.length = ys.val.length) → (hcs : cs.val.length = ys.val.length) →
    ∃ ys', host.compress_many_at_on xs cs key flags ys platform = ok ys' ∧
      ys'.val.length = ys.val.length ∧
      ∀ j (hj : j < ys.val.length),
        ys'.val[j]? = some (spec OUT (xs.val[j]'(by omega)).val (cs.val[j]'(by omega)) key flags)

private theorem array_index_mut_rangeTo {T : Type _} {N : Usize} (a : Array T N) (r : Usize)
    (hr : r.val ≤ N.val) :
    core.array.Array.index_mut (core.ops.index.IndexMutSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice T)) a { «end» := r } =
    ok (Slice.from (a.val.slice 0 r.val) (by scalar_tac),
        fun s' => Array.from_slice a (Slice.from (List.setSlice! a.val 0 s'.val) (by scalar_tac))) := by
  have hts : a.to_slice.val = a.val := by simp [Array.to_slice]
  have hle : r.val ≤ a.to_slice.length := by
    simp only [Slice.length, hts, a.property]; exact hr
  simp only [core.array.Array.index_mut, core.ops.index.IndexMutSlice,
             core.slice.index.Slice.index_mut,
             core.slice.index.SliceIndexRangeToUsizeSlice,
             core.slice.index.SliceIndexRangeToUsizeSlice.index_mut, hle, ↓reduceIte,
             hts]
  rw [bind_tc_ok]

private theorem array_index_rangeTo {T : Type _} {N : Usize} (a : Array T N) (r : Usize)
    (hr : r.val ≤ N.val) :
    core.array.Array.index (core.ops.index.IndexSlice
        (core.slice.index.SliceIndexRangeToUsizeSlice T)) a { «end» := r } =
    ok (Slice.from (a.val.slice 0 r.val) (by scalar_tac)) := by
  have hts : a.to_slice.val = a.val := by simp [Array.to_slice]
  have hle : r.val ≤ a.to_slice.length := by
    simp only [Slice.length, hts, a.property]; exact hr
  simp only [core.array.Array.index, core.ops.index.IndexSlice,
             core.slice.index.Slice.index,
             core.slice.index.SliceIndexRangeToUsizeSlice,
             core.slice.index.SliceIndexRangeToUsizeSlice.index, hle, ↓reduceIte, hts]

private theorem list_slice_len {T : Type _} (xs : List T) (a b : Nat) :
    (xs.slice a b).length = min b xs.length - a := by
  simp [List.slice, List.length_take, List.length_drop]
  omega

private theorem list_setSlice_getElem?_lt {T : Type _} (xs ys : List T) (off j : Nat)
    (hj : j < off) (hoff : off ≤ xs.length) :
    (List.setSlice! xs off ys)[j]? = xs[j]? := by
  simp only [List.setSlice!]
  have ht : (xs.take off).length = off := by simp [List.length_take]; omega
  rw [List.getElem?_append_left (by simp [List.length_append, ht]; omega),
      List.getElem?_append_left (by omega),
      List.getElem?_take_of_lt hj]

private theorem list_setSlice_getElem?_mid {T : Type _} (xs ys : List T) (off j : Nat)
    (hoff : off ≤ xs.length) (hge : off ≤ j) (hsub : j - off < ys.length) (hfit : off + ys.length ≤ xs.length) :
    (List.setSlice! xs off ys)[j]? = ys[j - off]? := by
  simp only [List.setSlice!]
  have ht : (xs.take off).length = off := by simp [List.length_take]; omega
  have hmin : min ys.length (xs.length - off) = ys.length := by omega
  rw [List.getElem?_append_left (by simp [List.length_append, ht, hmin]; omega),
      List.getElem?_append_right (by omega), ht,
      List.getElem?_take_of_lt (by omega)]

private theorem tiled_outer_loop_exact [host : CounterRangeHost] (spec : Spec)
    {N CHUNK OUT : Usize}
    (hchunk : 0 < CHUNK.val)
    (block : Array U8 N) (start_counter : U64) (key : Array U32 8#usize) (flags : U8)
    (platform : platform.Platform)
    (hmany : ManySpec spec N OUT key flags platform)
    (tile : Array (Array U8 N) CHUNK) (htile : ∀ j, j < CHUNK.val → tile.val[j]? = some block) :
    ∀ rem (outputs : Slice (Array U8 OUT)) (ctrs : Array U64 CHUNK) (offset : Usize),
      offset.val ≤ outputs.val.length →
      rem = outputs.val.length - offset.val →
      (∀ j, j < offset.val → outputs.val[j]? = some (spec OUT block.val (ctrAt start_counter j) key flags)) →
      ∃ out', ffi_tweak.compress_tiled_range_loop0 start_counter key flags outputs platform tile ctrs offset = ok out' ∧
        out'.val.length = outputs.val.length ∧
        ∀ j, j < outputs.val.length →
          out'.val[j]? = some (spec OUT block.val (ctrAt start_counter j) key flags) := by
  intro rem
  induction rem using Nat.strongRecOn with
  | ind rem ih =>
    intro outputs ctrs offset hoff hrem hpre
    by_cases hdone : offset.val < outputs.val.length
    · have hlt_u : offset < outputs.len := by change offset.val < outputs.val.length; exact hdone
      obtain ⟨i2, ⟨hi2_sub, hi2_wrap, hi2_lift⟩, hi2_v⟩ :=
        sub_usize_both outputs.len offset (by change offset.val ≤ outputs.val.length; exact hoff)
      have hi2_nat : i2.val = outputs.val.length - offset.val := hi2_v
      let take := core.cmp.impls.OrdUsize.min i2 CHUNK
      have htake_val : take.val = min (outputs.val.length - offset.val) CHUNK.val := by
        rw [← hi2_nat]; exact ord_usize_min_val i2 CHUNK
      have htake_pos : 0 < take.val := by omega
      have htake_le_chunk : take.val ≤ CHUNK.val := by omega
      have htake_le_rem : take.val ≤ outputs.val.length - offset.val := by omega
      have hctrs_len : ctrs.val.length = CHUNK.val := ctrs.property
      have htile_len : tile.val.length = CHUNK.val := tile.property
      have hctrs_idx := array_index_mut_rangeTo ctrs take htake_le_chunk
      let s0 : Slice U64 := Slice.from (ctrs.val.slice 0 take.val) (by scalar_tac)
      have hs0_len : s0.val.length = take.val := by
        simp only [s0, slice_len_from, list_slice_len, hctrs_len]; omega
      have hsum : offset.val + s0.val.length ≤ UScalar.max .Usize := by
        have ho := outputs.property; rw [usize_max_eq] at ho; omega
      obtain ⟨e, b, hinner, s2, hbe, hs2_len, _, hs2_post⟩ :=
        tiled_ctrs_loop_exact start_counter offset s0 0#usize (by simp) hsum s0.val.length (by simp) (fun e => e) (fun _ _ h => h)
      have htile_idx := array_index_rangeTo tile take htake_le_chunk
      let s1 : Slice (Array U8 N) := Slice.from (tile.val.slice 0 take.val) (by scalar_tac)
      have hs1_len : s1.val.length = take.val := by
        simp only [s1, slice_len_from, list_slice_len, htile_len]; omega
      let ctrs1 : Array U64 CHUNK := Array.from_slice ctrs
          (Slice.from (List.setSlice! ctrs.val 0 s2.val) (by scalar_tac))
      have hctrs1_val : ctrs1.val = List.setSlice! ctrs.val 0 s2.val := by
        simp only [ctrs1, Array.from_slice]
        have hlen : (Slice.from (List.setSlice! ctrs.val 0 s2.val) (by scalar_tac)).val.length = CHUNK.val := by
          simp [List.length_setSlice!, hctrs_len]
        rw [dite_eq_left hlen]
        simp
      have hctrs1_idx := array_index_rangeTo ctrs1 take htake_le_chunk
      let s3 : Slice U64 := Slice.from (ctrs1.val.slice 0 take.val) (by scalar_tac)
      have hs3_len : s3.val.length = take.val := by
        simp only [s3, slice_len_from, list_slice_len, ctrs1.property]; omega
      obtain ⟨i3, ⟨hi3_add, hi3_wrap, hi3_lift⟩, hi3_v⟩ := add_usize_both offset take (by
        have ho := outputs.property; rw [usize_max_eq] at ho; omega)
      have hout_cond1 : offset ≤ i3 := by change offset.val ≤ i3.val; omega
      have hout_cond2 : i3.val ≤ outputs.length := by change i3.val ≤ outputs.val.length; omega
      have hout_idx : core.slice.index.Slice.index_mut
          (core.slice.index.SliceIndexRangeUsizeSlice (Array U8 OUT)) outputs { start := offset, «end» := i3 } =
          ok (Slice.from (outputs.val.slice offset.val i3.val) (by scalar_tac),
              fun s5 => Slice.from (List.setSlice! outputs.val offset.val s5.val) (by scalar_tac)) := by
        simp only [core.slice.index.Slice.index_mut,
                   core.slice.index.SliceIndexRangeUsizeSlice.index_mut, hout_cond1, hout_cond2, and_self, ↓reduceIte]
      let s4 : Slice (Array U8 OUT) := Slice.from (outputs.val.slice offset.val i3.val) (by scalar_tac)
      have hs4_len : s4.val.length = take.val := by
        simp only [s4, slice_len_from, list_slice_len]; omega
      obtain ⟨s5, hmany_ok, hs5_len, hs5_spec⟩ := hmany s1 s3 s4 (by omega) (by omega)
      let outputs1 : Slice (Array U8 OUT) := Slice.from (List.setSlice! outputs.val offset.val s5.val) (by scalar_tac)
      have hout1_len : outputs1.val.length = outputs.val.length := by
        simp [outputs1, List.length_setSlice!]
      have hpre1 : ∀ j, j < i3.val →
          outputs1.val[j]? = some (spec OUT block.val (ctrAt start_counter j) key flags) := by
        intro j hj
        by_cases hjlt : j < offset.val
        · have hss := list_setSlice_getElem?_lt outputs.val s5.val offset.val j hjlt hoff
          simpa [outputs1, slice_len_from, hss] using hpre j hjlt
        · have hss := list_setSlice_getElem?_mid outputs.val s5.val offset.val j hoff (by omega) (by omega) (by omega)
          have hs1_j : s1.val[j - offset.val]'(by omega) = block := by
            have hjc : j - offset.val < CHUNK.val := by omega
            have hg := htile (j - offset.val) hjc
            have heq : s1.val[j - offset.val]? = tile.val[j - offset.val]? := by
              simp only [s1, slice_len_from, List.slice, List.drop_zero, Nat.sub_zero]
              exact List.getElem?_take_of_lt (by omega)
            rw [List.getElem?_eq_getElem (by omega)] at heq
            rw [hg] at heq
            exact Option.some.inj heq
          have hs3_j : s3.val[j - offset.val]'(by omega) = ctrAt start_counter j := by
            have hg := hs2_post (j - offset.val) (by simp) (by omega)
            have heq1 : ctrs1.val[j - offset.val]? = s2.val[j - offset.val]? := by
              rw [hctrs1_val]
              exact list_setSlice_getElem?_mid ctrs.val s2.val 0 (j - offset.val) (Nat.zero_le _) (Nat.zero_le _) (by omega) (by omega)
            have heq2 : s3.val[j - offset.val]? = ctrs1.val[j - offset.val]? := by
              simp only [s3, slice_len_from, List.slice, List.drop_zero, Nat.sub_zero]
              exact List.getElem?_take_of_lt (by omega)
            rw [List.getElem?_eq_getElem (by omega)] at heq2
            rw [heq1, hg] at heq2
            have : offset.val + (j - offset.val) = j := by omega
            simpa [this] using Option.some.inj heq2
          rw [show outputs1.val[j]? = s5.val[j - offset.val]? from by simp only [outputs1, slice_len_from]; exact hss]
          simpa [hs1_j, hs3_j] using hs5_spec (j - offset.val) (by omega)
      obtain ⟨out', hrec, hout'_len, hout'_spec⟩ :=
        ih (outputs.val.length - i3.val) (by omega) outputs1 ctrs1 i3 (by omega) (by omega) hpre1
      refine ⟨out', ?_, by omega, fun j hj => hout'_spec j (by omega)⟩
      have hbody : ffi_tweak.compress_tiled_range_loop0.body start_counter key flags platform tile outputs ctrs offset =
          ok (cont (outputs1, ctrs1, i3)) := by
        unfold ffi_tweak.compress_tiled_range_loop0.body
        simp only [Slice.len, hlt_u, ↓reduceIte]
        first | rw [hi2_sub, bind_ok] | (rw [hi2_wrap, hi2_lift, bind_ok])
        simp only [lift, bind_ok]
        rw [hctrs_idx, bind_ok]
        simp only [core.slice.Slice.iter_mut,
          range_api.core.iter.traits.iterator.Iterator.enumerate.trait_default,
          range_api.core.iter.traits.iterator.Iterator.enumerate.default, bind_ok]
        change Std.bind (ffi_tweak.compress_tiled_range_loop0_loop0 ⟨⟨s0, (0#usize).val⟩, 0#usize⟩ (fun e => e) start_counter offset) _ = _
        rw [hinner, bind_ok]
        change Std.bind (core.array.Array.index _ tile _) _ = _
        rw [htile_idx, bind_ok]
        change Std.bind (core.array.Array.index _ _ _) _ = _
        dsimp only
        have hctrs1_eq : ctrs.from_slice (Slice.from (ctrs.val.setSlice! 0 (b e).iter.slice.val) (by scalar_tac)) = ctrs1 := by
          simp only [ctrs1, hbe]
        rw [hctrs1_eq, hctrs1_idx, bind_ok]
        first | (rw [hi3_add, bind_ok]; rw [hout_idx, bind_ok]) | (rw [hi3_wrap]; rw [hout_idx, bind_ok])
        change Std.bind (ffi_packed.compress_many_at_on _ _ _ _ _ _) _ = _
        rw [show ffi_packed.compress_many_at_on s1 s3 key flags s4 platform = ok s5 from hmany_ok, bind_ok]
      unfold ffi_tweak.compress_tiled_range_loop0
      rw [loop.eq_1]; dsimp only
      rw [hbody, bind_ok]
      exact hrec
    · have heq : offset.val = outputs.val.length := by omega
      have hnlt : ¬ offset < outputs.len := by change ¬ offset.val < outputs.val.length; exact hdone
      refine ⟨outputs, ?_, rfl, fun j hj => hpre j (by omega)⟩
      unfold ffi_tweak.compress_tiled_range_loop0
      rw [loop.eq_1]
      simp only [ffi_tweak.compress_tiled_range_loop0.body, Slice.len, hnlt, ↓reduceIte, bind_ok]

theorem compress_tiled_range_exact [host : CounterRangeHost] (spec : Spec)
    (N CHUNK : Usize) {OUT : Usize}
    (hchunk : 0 < CHUNK.val)
    (input : Slice U8) (hin : input.val.length = N.val)
    (start_counter : U64) (key : Array U32 8#usize) (flags : U8)
    (outputs : Slice (Array U8 OUT)) (platform : platform.Platform)
    (hmany : ManySpec spec N OUT key flags platform) :
    ∃ out', ffi_tweak.compress_tiled_range N CHUNK input start_counter key flags outputs platform = ok out' ∧
      out'.val.length = outputs.val.length ∧
      ∀ j, j < outputs.val.length →
        out'.val[j]? = some (spec OUT input.val (ctrAt start_counter j) key flags) := by
  let block : Array U8 N := Array.from input.val hin
  have htry : core.array.TryFromArrayCopySlice.try_from N core.marker.CopyU8 input =
      ok (core.result.Result.Ok block) := by
    simp [core.array.TryFromArrayCopySlice.try_from, hin, block]
  have hexp : core.result.Result.expect core.fmt.DebugTryFromSliceError
      (core.result.Result.Ok block) (toStr "tiled input length matches N") = ok block := rfl
  have htile : ∀ j, j < CHUNK.val → (Array.repeat CHUNK block).val[j]? = some block := by
    intro j hj
    simp [Array.repeat, hj]
  obtain ⟨out', hloop, hlen, hspec⟩ :=
    tiled_outer_loop_exact spec hchunk block start_counter key flags platform hmany
      (Array.repeat CHUNK block) htile outputs.val.length outputs (Array.repeat CHUNK 0#u64) 0#usize
      (Nat.zero_le _) (by simp) (fun j hj => by simp at hj)
  refine ⟨out', ?_, hlen, fun j hj => by simpa [block] using hspec j hj⟩
  unfold ffi_tweak.compress_tiled_range
  simp only [htry, hexp, bind_ok]
  exact hloop

/-- Exact per-lane specification for `ffi_tweak::compress_counter_range_on` across all 5 input-length branches (`0`, `16`, `32`, `64`, `_`). -/
theorem compress_counter_range_on_exact [host : CounterRangeHost] (spec : Spec)
    {OUT : Usize} (hout : OUT = 16#usize ∨ OUT = 32#usize)
    (input : Slice U8) (hlen_in : input.val.length ≤ 64)
    (start_counter : U64) (key : Array U32 8#usize) (flags : U8)
    (outputs : Slice (Array U8 OUT)) (platform : platform.Platform)
    (hrange0 : input.val.length = 0 → ∃ out',
      host.compress_range0_on start_counter key flags outputs platform = ok out' ∧
      out'.val.length = outputs.val.length ∧
      ∀ j, j < outputs.val.length → out'.val[j]? = some (spec OUT input.val (ctrAt start_counter j) key flags))
    (hrange16 : input.val.length = 16 → ∃ out',
      host.compress_range16_on input start_counter key flags outputs platform = ok out' ∧
      out'.val.length = outputs.val.length ∧
      ∀ j, j < outputs.val.length → out'.val[j]? = some (spec OUT input.val (ctrAt start_counter j) key flags))
    (hmany32 : input.val.length = 32 → ManySpec spec 32#usize OUT key flags platform)
    (hmany64 : input.val.length = 64 → ManySpec spec 64#usize OUT key flags platform)
    (hone : ∀ c : U64, host.compress_one_at OUT input c key flags platform = ok (spec OUT input.val c key flags)) :
    ∃ out', ffi_tweak.compress_counter_range_on input start_counter key flags outputs platform = ok out' ∧
      out'.val.length = outputs.val.length ∧
      ∀ j, j < outputs.val.length →
        out'.val[j]? = some (spec OUT input.val (ctrAt start_counter j) key flags) := by
  have hle : input.len ≤ BLOCK_LEN := by
    rw [BLOCK_LEN]; change input.val.length ≤ 64; exact hlen_in
  unfold ffi_tweak.compress_counter_range_on
  rcases hout with rfl | rfl <;> (
    simp only [massert, decide_true, Bool.true_or, Bool.or_true, ↓reduceIte, Slice.len, hle, bind_ok]
    by_cases hemp : outputs.val.length = 0
    · have hbe : core.slice.Slice.is_empty outputs = ok true := by
        simp [core.slice.Slice.is_empty, hemp]
      simp only [hbe, bind_ok, ↓reduceIte]
      exact ⟨outputs, rfl, rfl, fun j hj => by omega⟩
    · have hbe : core.slice.Slice.is_empty outputs = ok false := by
        simp [core.slice.Slice.is_empty, hemp]
      simp only [hbe, bind_ok, Bool.false_eq_true, ↓reduceIte]
      have hlen_val : (Slice.len input).val = input.val.length := rfl
      by_cases h0 : input.val.length = 0
      · rw [show (Slice.len input).val = 0 from h0]; exact hrange0 h0
      · by_cases h16 : input.val.length = 16
        · rw [show (Slice.len input).val = 16 from h16]; exact hrange16 h16
        · by_cases h32 : input.val.length = 32
          · rw [show (Slice.len input).val = 32 from h32]
            exact compress_tiled_range_exact spec 32#usize 256#usize (by decide) input h32 start_counter key flags outputs platform (hmany32 h32)
          · by_cases h64 : input.val.length = 64
            · rw [show (Slice.len input).val = 64 from h64]
              exact compress_tiled_range_exact spec 64#usize 128#usize (by decide) input h64 start_counter key flags outputs platform (hmany64 h64)
            · split
              · exact absurd (by assumption : (Slice.len input).val = 0) h0
              · exact absurd (by assumption : (Slice.len input).val = 16) h16
              · exact absurd (by assumption : (Slice.len input).val = 32) h32
              · exact absurd (by assumption : (Slice.len input).val = 64) h64
              · obtain ⟨e, hloop, s', he_eq, hs'_len, _, hs'_post⟩ :=
                  scalar_range_loop_exact spec input start_counter key flags platform hone
                    outputs 0#usize (Nat.zero_le _) outputs.val.length (by simp) (fun e => e) (fun _ _ h => h)
                refine ⟨s', ?_, hs'_len, fun j hj => hs'_post j (Nat.zero_le _) hj⟩
                simp only [core.slice.Slice.iter_mut,
                           range_api.core.iter.traits.iterator.Iterator.enumerate.trait_default,
                           range_api.core.iter.traits.iterator.Iterator.enumerate.default,
                           bind_ok]
                exact (congrArg (fun x => Std.bind x fun e' => ok e'.iter.slice) hloop).trans
                  (by simp only [bind_ok]; exact congrArg ok he_eq))

theorem compress_counter_range_on_refuses_too_long [host : CounterRangeHost]
    {OUT : Usize} (hout : OUT = 16#usize ∨ OUT = 32#usize)
    (input : Slice U8) (hgt : 64 < input.val.length)
    (start_counter : U64) (key : Array U32 8#usize) (flags : U8)
    (outputs : Slice (Array U8 OUT)) (platform : platform.Platform) :
    ffi_tweak.compress_counter_range_on input start_counter key flags outputs platform = fail .panic := by
  have hnle : ¬ input.len ≤ BLOCK_LEN := by
    rw [BLOCK_LEN]; change ¬ input.val.length ≤ 64; omega
  unfold ffi_tweak.compress_counter_range_on
  rcases hout with rfl | rfl <;>
    simp only [massert, decide_true, Bool.true_or, Bool.or_true, ↓reduceIte, Slice.len, hnle,
               core.fmt.rt.Argument.new_display, core.fmt.Arguments.new,
               core.fmt.rt.Argument, core.fmt.Arguments, bind_ok]

theorem compress_counter_range_on_refuses_bad_width [host : CounterRangeHost]
    {OUT : Usize} (hbad : OUT ≠ 16#usize ∧ OUT ≠ 32#usize)
    (input : Slice U8) (start_counter : U64) (key : Array U32 8#usize) (flags : U8)
    (outputs : Slice (Array U8 OUT)) (platform : platform.Platform) :
    ffi_tweak.compress_counter_range_on input start_counter key flags outputs platform = fail .assertionFailure := by
  have hwidth : ((OUT = 16#usize) || (OUT = 32#usize)) = false := by
    simp [hbad.1, hbad.2]
  unfold ffi_tweak.compress_counter_range_on
  simp only [massert, hwidth, Bool.false_eq_true, ↓reduceIte, bind_fail]

/-- Public `Compressor::compress_counter_range` (`OUT = 32`) end-to-end exactness. -/
theorem compressor_compress_counter_range_exact [host : CounterRangeHost] (spec : Spec)
    (self : throughput.Compressor) (input : Slice U8) (hlen_in : input.val.length ≤ 64)
    (start_counter : U64) (out : Slice (Array U8 32#usize))
    (turn : platform.Sme2Turn)
    (hturn : host.turn_if self (decide (out.len ≥ SME2_SIZED_BATCH)) = ok turn)
    (hrange0 : input.val.length = 0 → ∃ out',
      host.compress_range0_on start_counter self.domain.key self.domain.flags out turn.platform = ok out' ∧
      out'.val.length = out.val.length ∧
      ∀ j, j < out.val.length → out'.val[j]? = some (spec 32#usize input.val (ctrAt start_counter j) self.domain.key self.domain.flags))
    (hrange16 : input.val.length = 16 → ∃ out',
      host.compress_range16_on input start_counter self.domain.key self.domain.flags out turn.platform = ok out' ∧
      out'.val.length = out.val.length ∧
      ∀ j, j < out.val.length → out'.val[j]? = some (spec 32#usize input.val (ctrAt start_counter j) self.domain.key self.domain.flags))
    (hmany32 : input.val.length = 32 → ManySpec spec 32#usize 32#usize self.domain.key self.domain.flags turn.platform)
    (hmany64 : input.val.length = 64 → ManySpec spec 64#usize 32#usize self.domain.key self.domain.flags turn.platform)
    (hone : ∀ c : U64, host.compress_one_at 32#usize input c self.domain.key self.domain.flags turn.platform =
      ok (spec 32#usize input.val c self.domain.key self.domain.flags)) :
    ∃ out', throughput.Compressor.compress_counter_range self input start_counter out = ok out' ∧
      out'.val.length = out.val.length ∧
      ∀ j, j < out.val.length →
        out'.val[j]? = some (spec 32#usize input.val (ctrAt start_counter j) self.domain.key self.domain.flags) := by
  unfold throughput.Compressor.compress_counter_range
  simp only [Slice.len, throughput.Compressor.turn_if, hturn, domain.Domain.impl.key,
             domain.Domain.impl.flags, platform.Sme2Turn.impl.platform, bind_ok]
  exact compress_counter_range_on_exact spec (Or.inr rfl) input hlen_in start_counter
    self.domain.key self.domain.flags out turn.platform hrange0 hrange16 hmany32 hmany64 hone

/-- Public `Compressor::compress_counter_range_trunc16` (`OUT = 16`) end-to-end exactness. -/
theorem compressor_compress_counter_range_trunc16_exact [host : CounterRangeHost] (spec : Spec)
    (self : throughput.Compressor) (input : Slice U8) (hlen_in : input.val.length ≤ 64)
    (start_counter : U64) (out : Slice (Array U8 16#usize))
    (turn : platform.Sme2Turn)
    (hturn : host.turn_if self (decide (out.len ≥ SME2_SIZED_BATCH)) = ok turn)
    (hrange0 : input.val.length = 0 → ∃ out',
      host.compress_range0_on start_counter self.domain.key self.domain.flags out turn.platform = ok out' ∧
      out'.val.length = out.val.length ∧
      ∀ j, j < out.val.length → out'.val[j]? = some (spec 16#usize input.val (ctrAt start_counter j) self.domain.key self.domain.flags))
    (hrange16 : input.val.length = 16 → ∃ out',
      host.compress_range16_on input start_counter self.domain.key self.domain.flags out turn.platform = ok out' ∧
      out'.val.length = out.val.length ∧
      ∀ j, j < out.val.length → out'.val[j]? = some (spec 16#usize input.val (ctrAt start_counter j) self.domain.key self.domain.flags))
    (hmany32 : input.val.length = 32 → ManySpec spec 32#usize 16#usize self.domain.key self.domain.flags turn.platform)
    (hmany64 : input.val.length = 64 → ManySpec spec 64#usize 16#usize self.domain.key self.domain.flags turn.platform)
    (hone : ∀ c : U64, host.compress_one_at 16#usize input c self.domain.key self.domain.flags turn.platform =
      ok (spec 16#usize input.val c self.domain.key self.domain.flags)) :
    ∃ out', throughput.Compressor.compress_counter_range_trunc16 self input start_counter out = ok out' ∧
      out'.val.length = out.val.length ∧
      ∀ j, j < out.val.length →
        out'.val[j]? = some (spec 16#usize input.val (ctrAt start_counter j) self.domain.key self.domain.flags) := by
  unfold throughput.Compressor.compress_counter_range_trunc16
  simp only [Slice.len, throughput.Compressor.turn_if, hturn, domain.Domain.impl.key,
             domain.Domain.impl.flags, platform.Sme2Turn.impl.platform, bind_ok]
  exact compress_counter_range_on_exact spec (Or.inl rfl) input hlen_in start_counter
    self.domain.key self.domain.flags out turn.platform hrange0 hrange16 hmany32 hmany64 hone

end RangeVerify
