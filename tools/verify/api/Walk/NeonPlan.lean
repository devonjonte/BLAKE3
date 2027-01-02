import Walk.Leaves

/-! Machine-checked Lean 4 verification of the extracted AArch64 NEON hybrid
    plan-table scheduler (`neon_hybrid::pack_flags`, `family_kind`, `chunk_plan`,
    `parent_plan`, `run_chunk_plan_step`, `run_parent_plan_step`,
    `hash_many_chunks_neon`, `hash_many_parents_neon`, and
    `hash_chunks_with_partial_slices`) on both `dev` and `release` profiles. -/
open Aeneas Aeneas.Std Result actual_api Checked OneBlock
namespace Walk

/-! ### Dev/release-uniform arithmetic and slice-update helpers -/

theorem uAdd (x y : Usize) (h : x.val + y.val ≤ Usize.max) :
    ∃ z : Usize, (x + y = ok z ∧ Usize.wrapping_add x y = z ∧ Std.lift z = ok z) ∧ z.val = x.val + y.val := by
  obtain ⟨z, hz, hv⟩ := Checked.succeeds (Usize.add_spec h)
  refine ⟨z, ⟨hz, ?_, rfl⟩, hv⟩
  apply UScalar.eq_of_val_eq
  rw [Usize.wrapping_add_val_eq, ← hv, UScalar.size]; exact Nat.mod_eq_of_lt z.hBounds

theorem uSub (x y : Usize) (h : y.val ≤ x.val) :
    ∃ z : Usize, (x - y = ok z ∧ Usize.wrapping_sub x y = z ∧ Std.lift z = ok z) ∧ z.val = x.val - y.val := by
  obtain ⟨z, hz, hv, hge⟩ := Checked.succeeds (UScalar.sub_spec (x := x) (y := y) h)
  exact ⟨z, ⟨hz, wrapSub x y z hge hv, rfl⟩, hv⟩

theorem uMul (x y : Usize) (h : x.val * y.val ≤ Usize.max) :
    ∃ z : Usize, (x * y = ok z ∧ Usize.wrapping_mul x y = z ∧ Std.lift z = ok z) ∧ z.val = x.val * y.val := by
  obtain ⟨z, hz, hv⟩ := Checked.succeeds (Usize.mul_spec h)
  refine ⟨z, ⟨hz, ?_, rfl⟩, hv⟩
  apply UScalar.eq_of_val_eq
  rw [Usize.wrapping_mul_val_eq, ← hv, UScalar.size]; exact Nat.mod_eq_of_lt z.hBounds

theorem u64Add (x y : U64) (h : x.val + y.val ≤ U64.max) :
    ∃ z : U64, (x + y = ok z ∧ U64.wrapping_add x y = z ∧ Std.lift z = ok z) ∧ z.val = x.val + y.val := by
  obtain ⟨z, hz, hv⟩ := Checked.succeeds (U64.add_spec h)
  refine ⟨z, ⟨hz, ?_, rfl⟩, hv⟩
  apply UScalar.eq_of_val_eq
  rw [U64.wrapping_add_val_eq, ← hv, UScalar.size]; exact Nat.mod_eq_of_lt z.hBounds

theorem u64Max_eq : U64.max = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]

theorem u64Shl (x : U64) (s : U32) (hs : s.val < 64) :
    x <<< s = ok (U64.wrapping_shl x s) := by
  obtain ⟨z, hz, _, hbv⟩ := Checked.succeeds (UScalar.ShiftLeft_spec x s _ (by rw [UScalarTy.U64_numBits_eq]; exact hs) rfl)
  have hw := wrapShift x s z hs hbv
  rw [hw]; exact hz

theorem u32Shl (x : U32) (s : U32) (hs : s.val < 32) :
    x <<< s = ok (U32.wrapping_shl x s) := by
  obtain ⟨z, hz, _, hbv⟩ := Checked.succeeds (UScalar.ShiftLeft_spec x s _ (by rw [UScalarTy.U32_numBits_eq]; exact hs) rfl)
  have hw : U32.wrapping_shl x s = z := by
    apply UScalar.eq_of_val_eq
    change (U32.bv _).toNat = (U32.bv _).toNat
    rw [U32.wrapping_shl_bv_eq, Nat.mod_eq_of_lt hs]
    exact congrArg BitVec.toNat hbv.symm
  rw [hw]; exact hz

theorem castU64_val (x : Usize) : (UScalar.cast .U64 x).val = x.val := by
  rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq]
  have hb := x.hBounds
  rcases System.Platform.numBits_eq with h | h <;> rw [UScalarTy.Usize_numBits_eq, h] at hb
  · exact Nat.mod_eq_of_lt (by omega)
  · exact Nat.mod_eq_of_lt hb

theorem usize_max_ge : 2 ^ 32 - 1 ≤ Usize.max := by
  rw [Usize.max, Usize.numBits, UScalarTy.Usize_numBits_eq]
  rcases System.Platform.numBits_eq with h | h <;> simp [h]

theorem fullChunksFlat_length (key : CV) (flags : U8) (cs : List ChunkArr) (t : Nat) :
    (fullChunksFlat key flags cs t).length = 32 * cs.length := by
  rw [fullChunksFlat, packFlat_length, fullChunksList_length]

theorem parentBlocksFlat_length (key : CV) (flags : U8) (bs : List BlockArr) :
    (parentBlocksFlat key flags bs).length = 32 * bs.length := by
  simp [parentBlocksFlat, packFlat_length]

theorem fullChunksFlat_append (key : CV) (flags : U8) (a b : List ChunkArr) (t : Nat) :
    fullChunksFlat key flags (a ++ b) t =
      fullChunksFlat key flags a t ++ fullChunksFlat key flags b (t + a.length) := by
  unfold fullChunksFlat
  rw [fullChunksList_append, packFlat_append]

theorem parentBlocksFlat_append (key : CV) (flags : U8) (a b : List BlockArr) :
    parentBlocksFlat key flags (a ++ b) =
      parentBlocksFlat key flags a ++ parentBlocksFlat key flags b := by
  simp [parentBlocksFlat, List.map_append, packFlat_append]

/-- Slice sub-range `[lo, hi)` update preserves prefix `[0, lo)`, writes `mid` at `[lo, hi)`,
    and preserves tail `[hi, len)`. -/
theorem flatWrites_subrange (old cur sub sub' out_next : Slice U8) (lo hi : Nat) (pref mid : List U8)
    (hcur : FlatWrites old cur pref)
    (hplen : pref.length = lo)
    (hlo : lo ≤ hi) (hhi : hi ≤ cur.val.length)
    (hsub_v : sub.val = List.slice lo hi cur.val)
    (hmidlen : mid.length = hi - lo)
    (hsub : FlatWrites sub sub' mid)
    (hout_v : out_next.val = cur.val.setSlice! lo sub'.val) :
    FlatWrites old out_next (pref ++ mid) := by
  have hclen : cur.val.length = old.val.length := hcur.1
  have hsublen : sub.val.length = hi - lo := by
    rw [hsub_v, List.slice, List.length_take, List.length_drop]; omega
  have hs'len : sub'.val.length = hi - lo := hsub.1.trans hsublen
  have hs'eq : sub'.val = mid := by
    have := hsub.2.2.1
    rw [hmidlen, ← hs'len, List.take_length] at this
    exact this
  refine ⟨by rw [hout_v, List.length_setSlice!, hclen], by rw [List.length_append, hplen, hmidlen]; omega, ?_, ?_⟩
  · rw [hout_v, List.setSlice!, hs'eq, hmidlen]
    have hmin : min (hi - lo) (cur.val.length - lo) = hi - lo := Nat.min_eq_left (by omega)
    rw [hmin, List.take_of_length_le (by omega : mid.length ≤ hi - lo)]
    have hpre : cur.val.take lo = pref := by rw [← hplen]; exact hcur.2.2.1
    rw [hpre, List.length_append, hplen, hmidlen]
    have hlen_pm : (pref ++ mid).length = lo + (hi - lo) := by rw [List.length_append, hplen, hmidlen]
    rw [← hlen_pm, List.take_append_of_le_length (le_refl _), List.take_length]
  · rw [hout_v, List.setSlice!, hs'eq, hmidlen]
    have hmin : min (hi - lo) (cur.val.length - lo) = hi - lo := Nat.min_eq_left (by omega)
    rw [hmin, List.take_of_length_le (by omega : mid.length ≤ hi - lo)]
    have hprelen : (cur.val.take lo ++ mid).length = lo + (hi - lo) := by
      rw [List.length_append, List.length_take, Nat.min_eq_left (by omega), hmidlen]
    rw [List.length_append, hplen, hmidlen, ← hprelen,
        List.drop_append_of_le_length (le_refl _), List.drop_length, List.nil_append,
        hprelen, Nat.add_sub_of_le hlo]
    have := congrArg (List.drop (hi - lo)) hcur.2.2.2
    rw [List.drop_drop, List.drop_drop, hplen, Nat.add_comm lo (hi - lo),
        Nat.sub_add_cancel hlo] at this
    exact this

/-- Slice tail `[lo, len)` update composes `FlatWrites` cleanly. -/
theorem flatWrites_tail (old cur sub sub' out_next : Slice U8) (lo : Nat) (pref tail : List U8)
    (hcur : FlatWrites old cur pref)
    (hplen : pref.length = lo)
    (hlo : lo ≤ cur.val.length)
    (hsub_v : sub.val = cur.val.drop lo)
    (hsub : FlatWrites sub sub' tail)
    (hout_v : out_next.val = cur.val.setSlice! lo sub'.val) :
    FlatWrites old out_next (pref ++ tail) := by
  have hclen : cur.val.length = old.val.length := hcur.1
  have hsublen : sub.val.length = cur.val.length - lo := by rw [hsub_v, List.length_drop]
  have hs'len : sub'.val.length = cur.val.length - lo := hsub.1.trans hsublen
  have htfit : tail.length ≤ cur.val.length - lo := hsublen ▸ hsub.2.1
  refine ⟨by rw [hout_v, List.length_setSlice!, hclen], by rw [List.length_append, hplen]; omega, ?_, ?_⟩
  · rw [hout_v, List.setSlice!, hs'len, Nat.min_self,
        List.take_of_length_le (le_of_eq hs'len), Nat.add_sub_of_le hlo,
        List.drop_length, List.append_nil]
    have hpre : cur.val.take lo = pref := by rw [← hplen]; exact hcur.2.2.1
    rw [hpre, List.length_append, List.take_append, List.take_of_length_le (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left, hsub.2.2.1]
  · rw [hout_v, List.setSlice!, hs'len, Nat.min_self,
        List.take_of_length_le (le_of_eq hs'len), Nat.add_sub_of_le hlo,
        List.drop_length, List.append_nil]
    have hprelen : (cur.val.take lo).length = lo := by
      rw [List.length_take]; exact Nat.min_eq_left hlo
    rw [List.length_append, hplen, List.drop_append, hprelen,
        List.drop_of_length_le (by omega), List.nil_append,
        Nat.add_sub_cancel_left, hsub.2.2.2, hsub_v, List.drop_drop, Nat.add_comm]
    have := congrArg (List.drop tail.length) hcur.2.2.2
    rw [List.drop_drop, List.drop_drop, hplen, Nat.add_comm lo tail.length] at this
    exact this

theorem sliceIndexRange {α : Type} (s : Slice α) (lo hi : Usize)
    (h1 : lo.val ≤ hi.val) (h2 : hi.val ≤ s.val.length) :
    ∃ sub, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice α) s
        { start := lo, «end» := hi } = ok sub ∧
      sub.val = List.slice lo.val hi.val s.val ∧ sub.val.length = hi.val - lo.val := by
  obtain ⟨sub, hok, hv, hl⟩ := Checked.succeeds
    (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec { start := lo, «end» := hi } s
      ((UScalar.le_equiv ..).mpr h1) (by simpa [Slice.length] using h2))
  exact ⟨sub, hok, hv, by simpa [Slice.length] using hl⟩

theorem sliceIndexMutRange {α : Type} (s : Slice α) (lo hi : Usize)
    (h1 : lo.val ≤ hi.val) (h2 : hi.val ≤ s.val.length) :
    ∃ sub back, core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice α) s
        { start := lo, «end» := hi } = ok (sub, back) ∧
      sub.val = List.slice lo.val hi.val s.val ∧ sub.val.length = hi.val - lo.val ∧
      ∀ s2, (back s2).val = s.val.setSlice! lo.val s2.val := by
  obtain ⟨⟨sub, back⟩, hok, hv, hl, hb⟩ := Checked.succeeds
    (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec { start := lo, «end» := hi } s
      ((UScalar.le_equiv ..).mpr h1) (by simpa [Slice.length] using h2))
  exact ⟨sub, back, hok, hv, by simpa [Slice.length] using hl, fun s2 => by rw [hb s2, Slice.setSlice!_val]⟩

theorem sliceIndexRangeTo {α : Type} (s : Slice α) (hi : Usize) (h : hi.val ≤ s.val.length) :
    ∃ sub, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice α) s
        { «end» := hi } = ok sub ∧
      sub.val = s.val.take hi.val ∧ sub.val.length = hi.val := by
  obtain ⟨sub, hok, hv, hl⟩ := Checked.succeeds
    (core.slice.index.SliceIndexRangeToUsizeSlice.index.step_spec { «end» := hi } s
      (by simpa [Slice.length] using h))
  exact ⟨sub, hok, by rw [hv, List.slice, List.drop_zero, Nat.sub_zero], by simpa [Slice.length] using hl⟩

theorem sliceIndexMutRangeTo {α : Type} (s : Slice α) (hi : Usize) (h : hi.val ≤ s.val.length) :
    ∃ sub back, core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice α) s
        { «end» := hi } = ok (sub, back) ∧
      sub.val = List.slice 0 hi.val s.val ∧ sub.val.length = hi.val ∧
      ∀ s2, (back s2).val = s.val.setSlice! 0 s2.val := by
  obtain ⟨⟨sub, back⟩, hok, hv, hl, hb⟩ := Checked.succeeds
    (core.slice.index.SliceIndexRangeToUsizeSlice.index_mut.step_spec { «end» := hi } s
      (by simpa [Slice.length] using h))
  exact ⟨sub, back, hok, hv, by simpa [Slice.length] using hl, hb⟩

theorem sliceIndexRangeFrom {α : Type} (s : Slice α) (lo : Usize) (h : lo.val ≤ s.val.length) :
    ∃ sub, core.slice.index.Slice.index (core.slice.index.SliceIndexRangeFromUsizeSlice α) s
        { start := lo } = ok sub ∧
      sub.val = s.val.drop lo.val ∧ sub.val.length = s.val.length - lo.val := by
  obtain ⟨sub, hok, hv, hl⟩ := Checked.succeeds
    (core.slice.index.SliceIndexRangeFromUsizeSlice.index.step_spec { start := lo } s
      (by simpa [Slice.length] using h))
  exact ⟨sub, hok, hv, by simpa [Slice.length] using hl⟩

theorem sliceIndexMutRangeFrom {α : Type} (s : Slice α) (lo : Usize) (h : lo.val ≤ s.val.length) :
    ∃ sub back, core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice α) s
        { start := lo } = ok (sub, back) ∧
      sub.val = s.val.drop lo.val ∧ sub.val.length = s.val.length - lo.val ∧
      ∀ s2, (back s2).val = s.val.setSlice! lo.val s2.val := by
  obtain ⟨⟨sub, back⟩, hok, hv, hl, hb⟩ := Checked.succeeds
    (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec { start := lo } s
      (by simpa [Slice.length] using h))
  exact ⟨sub, back, hok, hv, by simpa [Slice.length] using hl, hb⟩

theorem cmpMinUsize (x y : Usize) :
    ∃ z, core.cmp.min core.cmp.OrdUsize x y = ok z ∧ z.val = min x.val y.val := by
  refine ⟨core.cmp.impls.OrdUsize.min x y, rfl, ?_⟩
  simp only [core.cmp.impls.OrdUsize.min]
  split <;> rename_i h
  · have := (UScalar.lt_equiv ..).mp h; omega
  · have := mt (UScalar.lt_equiv ..).mpr h; omega

theorem pack_flags_spec (f s e : U8) :
    neon_hybrid.pack_flags f s e 64#u8 = ok (neonPackedFlags f s e) := by
  have hc : ∀ (x : U8), Std.lift (UScalar.cast .U64 x) = ok (UScalar.cast .U64 x) := fun _ => rfl
  have h8 : (UScalar.cast .U64 s <<< 8#u32 = ok (U64.wrapping_shl (UScalar.cast .U64 s) 8#u32)) ∧
      (Std.lift (U64.wrapping_shl (UScalar.cast .U64 s) 8#u32) = ok (U64.wrapping_shl (UScalar.cast .U64 s) 8#u32)) :=
    ⟨u64Shl _ 8#u32 (by decide), rfl⟩
  have h16 : (UScalar.cast .U64 e <<< 16#u32 = ok (U64.wrapping_shl (UScalar.cast .U64 e) 16#u32)) ∧
      (Std.lift (U64.wrapping_shl (UScalar.cast .U64 e) 16#u32) = ok (U64.wrapping_shl (UScalar.cast .U64 e) 16#u32)) :=
    ⟨u64Shl _ 16#u32 (by decide), rfl⟩
  have h24 : (UScalar.cast .U64 64#u8 <<< 24#u32 = ok (U64.wrapping_shl (UScalar.cast .U64 64#u8) 24#u32)) ∧
      (Std.lift (U64.wrapping_shl (UScalar.cast .U64 64#u8) 24#u32) = ok (U64.wrapping_shl (UScalar.cast .U64 64#u8) 24#u32)) :=
    ⟨u64Shl _ 24#u32 (by decide), rfl⟩
  simp only [neon_hybrid.pack_flags, hc, h8, h16, h24, bind_ok, neonPackedFlags]
  simp only [Std.lift, bind_ok]

/-! ### Plan-table validation and loop proofs -/

def planSteps (p : neon_hybrid.Plan) : List Nat :=
  (p.steps.val.take p.len.val).map UScalar.val

def planSum (p : neon_hybrid.Plan) (fromIdx : Nat) : Nat :=
  ((p.steps.val.take p.len.val).drop fromIdx).foldl (· + ·.val) 0

theorem planSum_nil (p : neon_hybrid.Plan) (i : Nat) (hi : p.len.val ≤ i) :
    planSum p i = 0 := by
  unfold planSum
  have : (p.steps.val.take p.len.val).drop i = [] :=
    List.drop_eq_nil_of_le (by rw [List.length_take]; omega)
  rw [this]; rfl

theorem foldl_add_shift (xs : List Usize) (init : Nat) :
    xs.foldl (· + ·.val) init = init + xs.foldl (· + ·.val) 0 := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (init + x.val), ih x.val, Nat.add_assoc]

theorem planSum_cons (p : neon_hybrid.Plan) (i : Nat) (hi : i < p.len.val) (h4 : p.len.val ≤ 4) :
    planSum p i = (p.steps.val[i]!).val + planSum p (i + 1) := by
  unfold planSum
  have hlen : (p.steps.val.take p.len.val).length = p.len.val := by
    rw [List.length_take, p.steps.property, lit]; exact Nat.min_eq_left h4
  have hlt : i < (p.steps.val.take p.len.val).length := by omega
  have hget : (p.steps.val.take p.len.val)[i] = p.steps.val[i]! := by
    rw [List.getElem_take, getElem!_pos p.steps.val i (by rw [p.steps.property, lit]; omega)]
  rw [List.drop_eq_getElem_cons hlt, hget, List.foldl_cons, Nat.zero_add, foldl_add_shift]

structure ValidPlan (pred : Nat → Prop) (p : neon_hybrid.Plan) (count : Nat) : Prop where
  len_le : p.len.val ≤ 4
  sum_eq : planSum p 0 = count
  steps_ok : ∀ j, j < p.len.val → pred (p.steps.val[j]!).val

private theorem eval_p0 : neon_hybrid.p0 = ok { len := 0#usize, steps := Std.Array.make 4#usize [0#usize, 0#usize, 0#usize, 0#usize] } := by
  unfold neon_hybrid.p0; rfl

private theorem check_plan_row (pred : Nat → Prop) (len : Usize) (a b c d : Usize) (count : Nat)
    (hlen : len.val ≤ 4) (hsum : planSum { len, steps := Std.Array.make 4#usize [a, b, c, d] } 0 = count)
    (h0 : 0 < len.val → pred a.val) (h1 : 1 < len.val → pred b.val)
    (h2 : 2 < len.val → pred c.val) (h3 : 3 < len.val → pred d.val) :
    ValidPlan pred { len, steps := Std.Array.make 4#usize [a, b, c, d] } count := by
  refine ⟨hlen, hsum, ?_⟩
  intro j hj
  dsimp only at hj
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by omega) with rfl | rfl | rfl | rfl
  · exact h0 hj
  · exact h1 hj
  · exact h2 hj
  · exact h3 hj

private theorem usize_le16_cases (count : Usize) (hc : count.val ≤ 16) :
    count = 0#usize ∨ count = 1#usize ∨ count = 2#usize ∨ count = 3#usize ∨
    count = 4#usize ∨ count = 5#usize ∨ count = 6#usize ∨ count = 7#usize ∨
    count = 8#usize ∨ count = 9#usize ∨ count = 10#usize ∨ count = 11#usize ∨
    count = 12#usize ∨ count = 13#usize ∨ count = 14#usize ∨ count = 15#usize ∨
    count = 16#usize := by
  have h : count.val = 0 ∨ count.val = 1 ∨ count.val = 2 ∨ count.val = 3 ∨
      count.val = 4 ∨ count.val = 5 ∨ count.val = 6 ∨ count.val = 7 ∨
      count.val = 8 ∨ count.val = 9 ∨ count.val = 10 ∨ count.val = 11 ∨
      count.val = 12 ∨ count.val = 13 ∨ count.val = 14 ∨ count.val = 15 ∨
      count.val = 16 := by omega
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact Or.inl (UScalar.eq_of_val_eq (by rw [h, lit]))
  · exact Or.inr (Or.inl (UScalar.eq_of_val_eq (by rw [h, lit])))
  · exact Or.inr (Or.inr (Or.inl (UScalar.eq_of_val_eq (by rw [h, lit]))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (UScalar.eq_of_val_eq (by rw [h, lit])))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UScalar.eq_of_val_eq (by rw [h, lit]))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UScalar.eq_of_val_eq (by rw [h, lit])))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UScalar.eq_of_val_eq (by rw [h, lit]))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UScalar.eq_of_val_eq (by rw [h, lit])))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UScalar.eq_of_val_eq (by rw [h, lit]))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UScalar.eq_of_val_eq (by rw [h, lit])))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UScalar.eq_of_val_eq (by rw [h, lit]))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UScalar.eq_of_val_eq (by rw [h, lit])))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UScalar.eq_of_val_eq (by rw [h, lit]))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UScalar.eq_of_val_eq (by rw [h, lit])))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UScalar.eq_of_val_eq (by rw [h, lit]))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (UScalar.eq_of_val_eq (by rw [h, lit])))))))))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (UScalar.eq_of_val_eq (by rw [h, lit])))))))))))))))))

theorem chunk_plan_spec (kind : neon_hybrid.FamilyKind) (count : Usize) (hc : count.val ≤ 16) :
    ∃ plan, neon_hybrid.chunk_plan kind count = ok plan ∧
      ValidPlan (ValidNeonChunkKernel kind) plan count.val := by
  cases kind <;>
  · rcases usize_le16_cases count hc with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp only [neon_hybrid.chunk_plan, neon_hybrid.CHUNK_PLAN_TABLE, neon_hybrid.OTHER_PLAN_TABLE,
        neon_hybrid.PLAIN_PLAN_TABLE, eval_p0, neon_hybrid.p1, neon_hybrid.p2, neon_hybrid.p3,
        neon_hybrid.p4, bind_ok, Std.Array.index_usize]
      refine ⟨_, rfl, ?_⟩
      apply check_plan_row <;> simp [planSum, ValidNeonChunkKernel]

theorem parent_plan_spec (kind : neon_hybrid.FamilyKind) (count : Usize) (hc : count.val ≤ 16) :
    ∃ plan, neon_hybrid.parent_plan kind count = ok plan ∧
      ValidPlan (ValidNeonParentKernel kind) plan count.val := by
  cases kind <;>
  · rcases usize_le16_cases count hc with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp only [neon_hybrid.parent_plan, neon_hybrid.PARENT_PLAN_TABLE, neon_hybrid.PLAIN_PLAN_TABLE,
        eval_p0, neon_hybrid.p1, neon_hybrid.p2, neon_hybrid.p3, bind_ok,
        Std.Array.index_usize]
      refine ⟨_, rfl, ?_⟩
      apply check_plan_row <;> simp [planSum, ValidNeonParentKernel]

theorem family_kind_spec [leaves : Pending] {host : Runtime} (hl : Leaves host leaves) :
    ∃ kind, neon_hybrid.family_kind = ok kind := by
  obtain ⟨hs, hsr⟩ := hl.sha3_ok
  obtain ⟨ha, har⟩ := hl.apple_ok
  cases hs
  · exact ⟨.Plain, by simp [neon_hybrid.family_kind, neon_hybrid.sha3_detected, hsr]⟩
  · cases ha
    · exact ⟨.Other, by simp [neon_hybrid.family_kind, neon_hybrid.sha3_detected,
        neon_hybrid.apple_cores, hsr, har]⟩
    · exact ⟨.WithSha3, by simp [neon_hybrid.family_kind, neon_hybrid.sha3_detected,
        neon_hybrid.apple_cores, hsr, har]⟩

theorem run_chunk_plan_step_loop_spec [leaves : Pending] {host : Runtime} (hl : Leaves host leaves)
    (kind : neon_hybrid.FamilyKind) (plan : neon_hybrid.Plan)
    (cs : Slice ChunkArr) (key : CV) (counter : U64) (flags : U8)
    (old cur : Slice U8) (done1 i : Usize)
    (hvp : ValidPlan (ValidNeonChunkKernel kind) plan cs.val.length)
    (hi : i.val ≤ plan.len.val)
    (hd : done1.val + planSum plan i.val = cs.val.length)
    (hctr : counter.val + cs.val.length ≤ 2 ^ 64)
    (hout : 32 * cs.val.length ≤ old.val.length)
    (hcur : FlatWrites old cur (fullChunksFlat key flags (cs.val.take done1.val) counter.val)) :
    ∃ out', neon_hybrid.run_chunk_plan_step_loop kind plan cs key counter
        (neonPackedFlags flags 1#u8 2#u8) cur done1 i = ok out' ∧
      FlatWrites old out' (fullChunksFlat key flags cs.val counter.val) := by
  by_cases hlt : i < plan.len
  · have hilt : i.val < plan.len.val := (UScalar.lt_equiv ..).mp hlt
    have hi4 : i.val < 4 := lt_of_lt_of_le hilt hvp.len_le
    have hidx : Std.Array.index_usize plan.steps i = ok (plan.steps.val[i.val]!) := by
      obtain ⟨v, hv, hveq⟩ := Checked.succeeds (Std.Array.index_usize_spec plan.steps i (by simp [Std.Array.length]; omega))
      rw [hv, hveq, getElem!_pos _ _ (by rw [plan.steps.property, lit]; exact hi4)]
    set size := plan.steps.val[i.val]!
    have hsum : planSum plan i.val = size.val + planSum plan (i.val + 1) := planSum_cons plan i.val hilt hvp.len_le
    have hsize_ok : ValidNeonChunkKernel kind size.val := hvp.steps_ok i.val hilt
    have hsize_pos : 1 ≤ size.val := by cases kind <;> simp [ValidNeonChunkKernel] at hsize_ok <;> omega
    have hmax := usize_max_ge
    obtain ⟨next_done, hnd, hnd_v⟩ := uAdd done1 size (by have := cs.property; omega)
    obtain ⟨sub_cs, hsub_cs, hsub_cs_v, hsub_len⟩ := sliceIndexRange cs done1 next_done (by omega) (by omega)
    have hsub_len' : sub_cs.val.length = size.val := by omega
    obtain ⟨ctr1, hctr1, hctr1_v⟩ := u64Add counter (UScalar.cast .U64 done1)
      (by rw [castU64_val, u64Max_eq]; omega)
    have h32 : OUT_LEN = 32#usize := by unfold OUT_LEN; rfl
    obtain ⟨lo, hlo, hlo_v⟩ := uMul done1 OUT_LEN (by rw [h32, lit]; have := old.property; omega)
    obtain ⟨hi_b, hhi, hhi_v⟩ := uMul next_done OUT_LEN (by rw [h32, lit, hnd_v]; have := old.property; omega)
    rw [h32, lit] at hlo_v hhi_v
    obtain ⟨sub_out, back, hsub_out, hsub_out_v, hsub_out_len, hback⟩ :=
      sliceIndexMutRange cur lo hi_b (by omega) (by rw [hcur.1]; omega)
    obtain ⟨sub_out', hk, hkw⟩ := hl.neon_chunk kind size sub_cs key ctr1 flags sub_out
      hsize_ok hsub_len' (by rw [hctr1_v, castU64_val]; omega) (by omega)
    obtain ⟨i_next, hi_next, hi_next_v⟩ := uAdd i 1#usize (by rw [lit]; omega)
    rw [lit] at hi_next_v
    have hsub_eq : sub_cs.val = (cs.val.drop done1.val).take size.val := by
      rw [hsub_cs_v, List.slice, hnd_v, Nat.add_sub_cancel_left]
    have htake_split : cs.val.take next_done.val = cs.val.take done1.val ++ sub_cs.val := by
      rw [hnd_v, List.take_add, hsub_eq]
    have hcur_next : FlatWrites old (back sub_out')
        (fullChunksFlat key flags (cs.val.take next_done.val) counter.val) := by
      rw [htake_split, fullChunksFlat_append]
      have htk_len : (cs.val.take done1.val).length = done1.val := by
        rw [List.length_take]; exact Nat.min_eq_left (by omega)
      rw [htk_len]
      have hkw' : FlatWrites sub_out sub_out'
          (fullChunksFlat key flags sub_cs.val (counter.val + done1.val)) := by
        rw [← castU64_val done1, ← hctr1_v]; exact hkw
      exact flatWrites_subrange old cur sub_out sub_out' (back sub_out') lo.val hi_b.val _ _ hcur
        (by rw [fullChunksFlat_length, htk_len, hlo_v]; omega)
        (by omega) (by rw [hcur.1]; omega) hsub_out_v
        (by rw [fullChunksFlat_length, hsub_len', hlo_v, hhi_v, hnd_v]; omega)
        hkw' (hback sub_out')
    have hbody : neon_hybrid.run_chunk_plan_step_loop.body kind plan cs key counter
        (neonPackedFlags flags 1#u8 2#u8) cur done1 i =
        ok (.cont (back sub_out', next_done, i_next)) := by
      unfold neon_hybrid.run_chunk_plan_step_loop.body
      simp only [hlt, ↓reduceIte, hidx, bind_ok, Std.lift, hnd, hsub_cs,
        hctr1, hlo, hhi, hsub_out, uncurry_apply_pair, neon_hybrid.call_neon_chunk_kernel, hk, hi_next]
    obtain ⟨out', hrec, hrecw⟩ := run_chunk_plan_step_loop_spec hl kind plan cs key counter flags
      old (back sub_out') next_done i_next hvp (by rw [hi_next_v]; omega)
      (by rw [hnd_v, hi_next_v]; omega) hctr hout hcur_next
    refine ⟨out', ?_, hrecw⟩
    rw [neon_hybrid.run_chunk_plan_step_loop, loop]
    simp only [hbody, bind_ok]
    exact hrec
  · have hge : plan.len.val ≤ i.val := by
      have := mt (UScalar.lt_equiv ..).mpr hlt; omega
    have hdone : done1.val = cs.val.length := by rw [planSum_nil plan i.val hge] at hd; omega
    refine ⟨cur, ?_, ?_⟩
    · rw [neon_hybrid.run_chunk_plan_step_loop, loop]
      simp only [neon_hybrid.run_chunk_plan_step_loop.body, hlt, ↓reduceIte, bind_ok]
    · rw [hdone, List.take_length] at hcur; exact hcur
termination_by plan.len.val - i.val
decreasing_by exact Nat.sub_lt_sub_left hilt (hi_next_v ▸ Nat.lt_succ_self i.val)

theorem run_chunk_plan_step_spec [leaves : Pending] {host : Runtime} (hl : Leaves host leaves)
    (kind : neon_hybrid.FamilyKind) (plan : neon_hybrid.Plan)
    (cs : Slice ChunkArr) (key : CV) (counter : U64) (flags : U8) (out : Slice U8)
    (hvp : ValidPlan (ValidNeonChunkKernel kind) plan cs.val.length)
    (hctr : counter.val + cs.val.length ≤ 2 ^ 64)
    (hout : 32 * cs.val.length ≤ out.val.length) :
    ∃ out', neon_hybrid.run_chunk_plan_step kind plan cs key counter
        (neonPackedFlags flags 1#u8 2#u8) out = ok out' ∧
      FlatWrites out out' (fullChunksFlat key flags cs.val counter.val) :=
  run_chunk_plan_step_loop_spec hl kind plan cs key counter flags out out 0#usize 0#usize
    hvp (Nat.zero_le _) (by simpa [lit] using hvp.sum_eq) hctr hout
    (by simpa [lit, fullChunksFlat, fullChunksList, packFlat] using flatWrites_empty out)

theorem run_parent_plan_step_loop_spec [leaves : Pending] {host : Runtime} (hl : Leaves host leaves)
    (kind : neon_hybrid.FamilyKind) (plan : neon_hybrid.Plan)
    (bs : Slice BlockArr) (key : CV) (flags : U8)
    (old cur : Slice U8) (done1 i : Usize)
    (hvp : ValidPlan (ValidNeonParentKernel kind) plan bs.val.length)
    (hi : i.val ≤ plan.len.val)
    (hd : done1.val + planSum plan i.val = bs.val.length)
    (hout : 32 * bs.val.length ≤ old.val.length)
    (hcur : FlatWrites old cur (parentBlocksFlat key flags (bs.val.take done1.val))) :
    ∃ out', neon_hybrid.run_parent_plan_step_loop kind plan bs key
        (neonPackedFlags flags 0#u8 0#u8) cur done1 i = ok out' ∧
      FlatWrites old out' (parentBlocksFlat key flags bs.val) := by
  by_cases hlt : i < plan.len
  · have hilt : i.val < plan.len.val := (UScalar.lt_equiv ..).mp hlt
    have hi4 : i.val < 4 := lt_of_lt_of_le hilt hvp.len_le
    have hidx : Std.Array.index_usize plan.steps i = ok (plan.steps.val[i.val]!) := by
      obtain ⟨v, hv, hveq⟩ := Checked.succeeds (Std.Array.index_usize_spec plan.steps i (by simp [Std.Array.length]; omega))
      rw [hv, hveq, getElem!_pos _ _ (by rw [plan.steps.property, lit]; exact hi4)]
    set size := plan.steps.val[i.val]!
    have hsum : planSum plan i.val = size.val + planSum plan (i.val + 1) := planSum_cons plan i.val hilt hvp.len_le
    have hsize_ok : ValidNeonParentKernel kind size.val := hvp.steps_ok i.val hilt
    have hmax := usize_max_ge
    obtain ⟨next_done, hnd, hnd_v⟩ := uAdd done1 size (by have := bs.property; omega)
    obtain ⟨sub_bs, hsub_bs, hsub_bs_v, hsub_len⟩ := sliceIndexRange bs done1 next_done (by omega) (by omega)
    have hsub_len' : sub_bs.val.length = size.val := by omega
    have h32 : OUT_LEN = 32#usize := by unfold OUT_LEN; rfl
    obtain ⟨lo, hlo, hlo_v⟩ := uMul done1 OUT_LEN (by rw [h32, lit]; have := old.property; omega)
    obtain ⟨hi_b, hhi, hhi_v⟩ := uMul next_done OUT_LEN (by rw [h32, lit, hnd_v]; have := old.property; omega)
    rw [h32, lit] at hlo_v hhi_v
    obtain ⟨sub_out, back, hsub_out, hsub_out_v, hsub_out_len, hback⟩ :=
      sliceIndexMutRange cur lo hi_b (by omega) (by rw [hcur.1]; omega)
    obtain ⟨sub_out', hk, hkw⟩ := hl.neon_parent kind size sub_bs key flags sub_out
      hsize_ok hsub_len' (by omega)
    obtain ⟨i_next, hi_next, hi_next_v⟩ := uAdd i 1#usize (by rw [lit]; omega)
    rw [lit] at hi_next_v
    have hsub_eq : sub_bs.val = (bs.val.drop done1.val).take size.val := by
      rw [hsub_bs_v, List.slice, hnd_v, Nat.add_sub_cancel_left]
    have htake_split : bs.val.take next_done.val = bs.val.take done1.val ++ sub_bs.val := by
      rw [hnd_v, List.take_add, hsub_eq]
    have hcur_next : FlatWrites old (back sub_out')
        (parentBlocksFlat key flags (bs.val.take next_done.val)) := by
      rw [htake_split, parentBlocksFlat_append]
      have htk_len : (bs.val.take done1.val).length = done1.val := by
        rw [List.length_take]; exact Nat.min_eq_left (by omega)
      exact flatWrites_subrange old cur sub_out sub_out' (back sub_out') lo.val hi_b.val _ _ hcur
        (by rw [parentBlocksFlat_length, htk_len, hlo_v]; omega)
        (by omega) (by rw [hcur.1]; omega) hsub_out_v
        (by rw [parentBlocksFlat_length, hsub_len', hlo_v, hhi_v, hnd_v]; omega)
        hkw (hback sub_out')
    have hbody : neon_hybrid.run_parent_plan_step_loop.body kind plan bs key
        (neonPackedFlags flags 0#u8 0#u8) cur done1 i =
        ok (.cont (back sub_out', next_done, i_next)) := by
      unfold neon_hybrid.run_parent_plan_step_loop.body
      simp only [hlt, ↓reduceIte, hidx, bind_ok, hnd, hsub_bs,
        hlo, hhi, hsub_out, uncurry_apply_pair, neon_hybrid.call_neon_parent_kernel, hk, hi_next]
    obtain ⟨out', hrec, hrecw⟩ := run_parent_plan_step_loop_spec hl kind plan bs key flags
      old (back sub_out') next_done i_next hvp (by rw [hi_next_v]; omega)
      (by rw [hnd_v, hi_next_v]; omega) hout hcur_next
    refine ⟨out', ?_, hrecw⟩
    rw [neon_hybrid.run_parent_plan_step_loop, loop]
    simp only [hbody, bind_ok]
    exact hrec
  · have hge : plan.len.val ≤ i.val := by
      have := mt (UScalar.lt_equiv ..).mpr hlt; omega
    have hdone : done1.val = bs.val.length := by rw [planSum_nil plan i.val hge] at hd; omega
    refine ⟨cur, ?_, ?_⟩
    · rw [neon_hybrid.run_parent_plan_step_loop, loop]
      simp only [neon_hybrid.run_parent_plan_step_loop.body, hlt, ↓reduceIte, bind_ok]
    · rw [hdone, List.take_length] at hcur; exact hcur
termination_by plan.len.val - i.val
decreasing_by exact Nat.sub_lt_sub_left hilt (hi_next_v ▸ Nat.lt_succ_self i.val)

theorem run_parent_plan_step_spec [leaves : Pending] {host : Runtime} (hl : Leaves host leaves)
    (kind : neon_hybrid.FamilyKind) (plan : neon_hybrid.Plan)
    (bs : Slice BlockArr) (key : CV) (flags : U8) (out : Slice U8)
    (hvp : ValidPlan (ValidNeonParentKernel kind) plan bs.val.length)
    (hout : 32 * bs.val.length ≤ out.val.length) :
    ∃ out', neon_hybrid.run_parent_plan_step kind plan bs key
        (neonPackedFlags flags 0#u8 0#u8) out = ok out' ∧
      FlatWrites out out' (parentBlocksFlat key flags bs.val) :=
  run_parent_plan_step_loop_spec hl kind plan bs key flags out out 0#usize 0#usize
    hvp (Nat.zero_le _) (by simpa [lit] using hvp.sum_eq) hout
    (by simpa [lit, parentBlocksFlat, packFlat] using flatWrites_empty out)

theorem hash_many_chunks_neon_loop_spec [leaves : Pending] {host : Runtime} (hl : Leaves host leaves)
    (cs : Slice ChunkArr) (key : CV) (counter : U64) (flags : U8)
    (old cur : Slice U8) (kind : neon_hybrid.FamilyKind) (done1 : Usize)
    (hd : done1.val ≤ cs.val.length)
    (hctr : counter.val + cs.val.length ≤ 2 ^ 64)
    (hout : 32 * cs.val.length ≤ old.val.length)
    (hcur : FlatWrites old cur (fullChunksFlat key flags (cs.val.take done1.val) counter.val)) :
    ∃ out', neon_hybrid.hash_many_chunks_neon_loop cs key counter cur cs.len kind
        (neonPackedFlags flags 1#u8 2#u8) done1 = ok out' ∧
      FlatWrites old out' (fullChunksFlat key flags cs.val counter.val) := by
  have hclen : cs.len.val = cs.val.length := by simp
  by_cases hlt : done1 < cs.len
  · have hdlt : done1.val < cs.val.length := by rw [← hclen]; exact (UScalar.lt_equiv ..).mp hlt
    obtain ⟨rem, hrem, hrem_v⟩ := uSub cs.len done1 (by omega)
    have hgrp : neon_hybrid.GROUP = 16#usize := by unfold neon_hybrid.GROUP; rfl
    obtain ⟨count, hcnt_ok, hcnt_v⟩ := cmpMinUsize neon_hybrid.GROUP rem
    have hcnt_val : count.val = min 16 (cs.val.length - done1.val) := by
      rw [hcnt_v, hgrp, lit, hrem_v, hclen]
    have hcnt_pos : 0 < count.val := by omega
    have hcnt_le16 : count.val ≤ 16 := by omega
    obtain ⟨plan, hplan_ok, hplan_v⟩ := chunk_plan_spec kind count hcnt_le16
    obtain ⟨next_done, hnd, hnd_v⟩ := uAdd done1 count (by have := cs.property; omega)
    obtain ⟨sub_cs, hsub_cs, hsub_cs_v, hsub_len⟩ := sliceIndexRange cs done1 next_done (by omega) (by omega)
    have hsub_len' : sub_cs.val.length = count.val := by omega
    obtain ⟨ctr1, hctr1, hctr1_v⟩ := u64Add counter (UScalar.cast .U64 done1)
      (by rw [castU64_val, u64Max_eq]; omega)
    have h32 : OUT_LEN = 32#usize := by unfold OUT_LEN; rfl
    obtain ⟨lo, hlo, hlo_v⟩ := uMul done1 OUT_LEN (by rw [h32, lit]; have := old.property; omega)
    obtain ⟨hi_b, hhi, hhi_v⟩ := uMul next_done OUT_LEN (by rw [h32, lit, hnd_v]; have := old.property; omega)
    rw [h32, lit] at hlo_v hhi_v
    obtain ⟨sub_out, back, hsub_out, hsub_out_v, hsub_out_len, hback⟩ :=
      sliceIndexMutRange cur lo hi_b (by omega) (by rw [hcur.1]; omega)
    obtain ⟨sub_out', hstep, hstepw⟩ := run_chunk_plan_step_spec hl kind plan sub_cs key ctr1 flags sub_out
      (hsub_len' ▸ hplan_v) (by rw [hctr1_v, castU64_val, hsub_len']; omega) (by omega)
    have hsub_eq : sub_cs.val = (cs.val.drop done1.val).take count.val := by
      rw [hsub_cs_v, List.slice, hnd_v, Nat.add_sub_cancel_left]
    have htake_split : cs.val.take next_done.val = cs.val.take done1.val ++ sub_cs.val := by
      rw [hnd_v, List.take_add, hsub_eq]
    have hcur_next : FlatWrites old (back sub_out')
        (fullChunksFlat key flags (cs.val.take next_done.val) counter.val) := by
      rw [htake_split, fullChunksFlat_append]
      have htk_len : (cs.val.take done1.val).length = done1.val := by
        rw [List.length_take]; exact Nat.min_eq_left (by omega)
      rw [htk_len]
      have hstepw' : FlatWrites sub_out sub_out'
          (fullChunksFlat key flags sub_cs.val (counter.val + done1.val)) := by
        rw [← castU64_val done1, ← hctr1_v]; exact hstepw
      exact flatWrites_subrange old cur sub_out sub_out' (back sub_out') lo.val hi_b.val _ _ hcur
        (by rw [fullChunksFlat_length, htk_len, hlo_v]; omega)
        (by omega) (by rw [hcur.1]; omega) hsub_out_v
        (by rw [fullChunksFlat_length, hsub_len', hlo_v, hhi_v, hnd_v]; omega)
        hstepw' (hback sub_out')
    have hbody : neon_hybrid.hash_many_chunks_neon_loop.body cs key counter cs.len kind
        (neonPackedFlags flags 1#u8 2#u8) cur done1 =
        ok (.cont (back sub_out', next_done)) := by
      unfold neon_hybrid.hash_many_chunks_neon_loop.body
      simp only [hlt, ↓reduceIte, Std.lift, bind_ok, hrem, hcnt_ok, hplan_ok,
        hnd, hsub_cs, hctr1, hlo, hhi, hsub_out, uncurry_apply_pair, hstep]
    obtain ⟨out', hrec, hrecw⟩ := hash_many_chunks_neon_loop_spec hl cs key counter flags
      old (back sub_out') kind next_done (by rw [hnd_v]; omega) hctr hout hcur_next
    refine ⟨out', ?_, hrecw⟩
    rw [neon_hybrid.hash_many_chunks_neon_loop, loop]
    simp only [hbody, bind_ok]
    exact hrec
  · have hge : cs.val.length ≤ done1.val := by
      have := mt (UScalar.lt_equiv ..).mpr hlt; omega
    have hdone : done1.val = cs.val.length := by omega
    refine ⟨cur, ?_, ?_⟩
    · rw [neon_hybrid.hash_many_chunks_neon_loop, loop]
      simp only [neon_hybrid.hash_many_chunks_neon_loop.body, hlt, ↓reduceIte, bind_ok]
    · rw [hdone, List.take_length] at hcur; exact hcur
termination_by cs.val.length - done1.val
decreasing_by rw [hnd_v]; omega

theorem hash_many_chunks_neon_spec [leaves : Pending] {host : Runtime} (hl : Leaves host leaves)
    (cs : Slice ChunkArr) (key : CV) (counter : U64) (flags : U8) (out : Slice U8)
    (hctr : counter.val + cs.val.length ≤ 2 ^ 64)
    (hout : 32 * cs.val.length ≤ out.val.length) :
    ∃ out', neon_hybrid.hash_many_chunks_neon cs key counter flags out = ok out' ∧
      FlatWrites out out' (fullChunksFlat key flags cs.val counter.val) := by
  have h32 : OUT_LEN = 32#usize := by unfold OUT_LEN; rfl
  obtain ⟨cap, hcap_ok, hcap_v⟩ := UScalar.div_spec (x := out.len) (y := OUT_LEN) (by rw [h32, lit]; decide)
  have hle : cs.len ≤ cap := (UScalar.le_equiv ..).mpr (by rw [hcap_v, h32, lit]; simp; omega)
  obtain ⟨kind, hkind⟩ := family_kind_spec hl
  have hbl : UScalar.cast .U8 BLOCK_LEN = 64#u8 := by
    apply UScalar.eq_of_val_eq; unfold BLOCK_LEN; simp [UScalar.cast_val_eq]
  have hcs : CHUNK_START = ok 1#u8 := by rw [CHUNK_START]; rfl
  have hce : CHUNK_END = ok 2#u8 := by rw [CHUNK_END]; rfl
  obtain ⟨out', hloop, hloopw⟩ := hash_many_chunks_neon_loop_spec hl cs key counter flags
    out out kind 0#usize (Nat.zero_le _) hctr hout
    (by simpa [lit, fullChunksFlat, fullChunksList, packFlat] using flatWrites_empty out)
  refine ⟨out', ?_, hloopw⟩
  simp only [neon_hybrid.hash_many_chunks_neon, Std.lift, bind_ok, hcap_ok, hle, massert,
    ↓reduceIte, hkind, hbl, hcs, hce, pack_flags_spec, hloop]

theorem hash_many_parents_neon_loop_spec [leaves : Pending] {host : Runtime} (hl : Leaves host leaves)
    (bs : Slice BlockArr) (key : CV) (flags : U8)
    (old cur : Slice U8) (kind : neon_hybrid.FamilyKind) (done1 : Usize)
    (hd : done1.val ≤ bs.val.length)
    (hout : 32 * bs.val.length ≤ old.val.length)
    (hcur : FlatWrites old cur (parentBlocksFlat key flags (bs.val.take done1.val))) :
    ∃ out', neon_hybrid.hash_many_parents_neon_loop bs key cur bs.len kind
        (neonPackedFlags flags 0#u8 0#u8) done1 = ok out' ∧
      FlatWrites old out' (parentBlocksFlat key flags bs.val) := by
  have hblen : bs.len.val = bs.val.length := by simp
  by_cases hlt : done1 < bs.len
  · have hdlt : done1.val < bs.val.length := by rw [← hblen]; exact (UScalar.lt_equiv ..).mp hlt
    obtain ⟨rem, hrem, hrem_v⟩ := uSub bs.len done1 (by omega)
    have hgrp : neon_hybrid.GROUP = 16#usize := by unfold neon_hybrid.GROUP; rfl
    obtain ⟨count, hcnt_ok, hcnt_v⟩ := cmpMinUsize neon_hybrid.GROUP rem
    have hcnt_val : count.val = min 16 (bs.val.length - done1.val) := by
      rw [hcnt_v, hgrp, lit, hrem_v, hblen]
    have hcnt_pos : 0 < count.val := by omega
    have hcnt_le16 : count.val ≤ 16 := by omega
    obtain ⟨plan, hplan_ok, hplan_v⟩ := parent_plan_spec kind count hcnt_le16
    obtain ⟨next_done, hnd, hnd_v⟩ := uAdd done1 count (by have := bs.property; omega)
    obtain ⟨sub_bs, hsub_bs, hsub_bs_v, hsub_len⟩ := sliceIndexRange bs done1 next_done (by omega) (by omega)
    have hsub_len' : sub_bs.val.length = count.val := by omega
    have h32 : OUT_LEN = 32#usize := by unfold OUT_LEN; rfl
    obtain ⟨lo, hlo, hlo_v⟩ := uMul done1 OUT_LEN (by rw [h32, lit]; have := old.property; omega)
    obtain ⟨hi_b, hhi, hhi_v⟩ := uMul next_done OUT_LEN (by rw [h32, lit, hnd_v]; have := old.property; omega)
    rw [h32, lit] at hlo_v hhi_v
    obtain ⟨sub_out, back, hsub_out, hsub_out_v, hsub_out_len, hback⟩ :=
      sliceIndexMutRange cur lo hi_b (by omega) (by rw [hcur.1]; omega)
    obtain ⟨sub_out', hstep, hstepw⟩ := run_parent_plan_step_spec hl kind plan sub_bs key flags sub_out
      (hsub_len' ▸ hplan_v) (by omega)
    have hsub_eq : sub_bs.val = (bs.val.drop done1.val).take count.val := by
      rw [hsub_bs_v, List.slice, hnd_v, Nat.add_sub_cancel_left]
    have htake_split : bs.val.take next_done.val = bs.val.take done1.val ++ sub_bs.val := by
      rw [hnd_v, List.take_add, hsub_eq]
    have hcur_next : FlatWrites old (back sub_out')
        (parentBlocksFlat key flags (bs.val.take next_done.val)) := by
      rw [htake_split, parentBlocksFlat_append]
      have htk_len : (bs.val.take done1.val).length = done1.val := by
        rw [List.length_take]; exact Nat.min_eq_left (by omega)
      exact flatWrites_subrange old cur sub_out sub_out' (back sub_out') lo.val hi_b.val _ _ hcur
        (by rw [parentBlocksFlat_length, htk_len, hlo_v]; omega)
        (by omega) (by rw [hcur.1]; omega) hsub_out_v
        (by rw [parentBlocksFlat_length, hsub_len', hlo_v, hhi_v, hnd_v]; omega)
        hstepw (hback sub_out')
    have hbody : neon_hybrid.hash_many_parents_neon_loop.body bs key bs.len kind
        (neonPackedFlags flags 0#u8 0#u8) cur done1 =
        ok (.cont (back sub_out', next_done)) := by
      unfold neon_hybrid.hash_many_parents_neon_loop.body
      simp only [hlt, ↓reduceIte, bind_ok, hrem, hcnt_ok, hplan_ok,
        hnd, hsub_bs, hlo, hhi, hsub_out, uncurry_apply_pair, hstep]
    obtain ⟨out', hrec, hrecw⟩ := hash_many_parents_neon_loop_spec hl bs key flags
      old (back sub_out') kind next_done (by rw [hnd_v]; omega) hout hcur_next
    refine ⟨out', ?_, hrecw⟩
    rw [neon_hybrid.hash_many_parents_neon_loop, loop]
    simp only [hbody, bind_ok]
    exact hrec
  · have hge : bs.val.length ≤ done1.val := by
      have := mt (UScalar.lt_equiv ..).mpr hlt; omega
    have hdone : done1.val = bs.val.length := by omega
    refine ⟨cur, ?_, ?_⟩
    · rw [neon_hybrid.hash_many_parents_neon_loop, loop]
      simp only [neon_hybrid.hash_many_parents_neon_loop.body, hlt, ↓reduceIte, bind_ok]
    · rw [hdone, List.take_length] at hcur; exact hcur
termination_by bs.val.length - done1.val
decreasing_by rw [hnd_v]; omega

theorem hash_many_parents_neon_spec [leaves : Pending] {host : Runtime} (hl : Leaves host leaves)
    (bs : Slice BlockArr) (key : CV) (flags : U8) (out : Slice U8)
    (hout : 32 * bs.val.length ≤ out.val.length) :
    ∃ out', neon_hybrid.hash_many_parents_neon bs key flags out = ok out' ∧
      FlatWrites out out' (parentBlocksFlat key flags bs.val) := by
  have h32 : OUT_LEN = 32#usize := by unfold OUT_LEN; rfl
  obtain ⟨cap, hcap_ok, hcap_v⟩ := UScalar.div_spec (x := out.len) (y := OUT_LEN) (by rw [h32, lit]; decide)
  have hle : bs.len ≤ cap := (UScalar.le_equiv ..).mpr (by rw [hcap_v, h32, lit]; simp; omega)
  obtain ⟨kind, hkind⟩ := family_kind_spec hl
  have hbl : UScalar.cast .U8 BLOCK_LEN = 64#u8 := by
    apply UScalar.eq_of_val_eq; unfold BLOCK_LEN; simp [UScalar.cast_val_eq]
  obtain ⟨out', hloop, hloopw⟩ := hash_many_parents_neon_loop_spec hl bs key flags
    out out kind 0#usize (Nat.zero_le _) hout
    (by simpa [lit, parentBlocksFlat, packFlat] using flatWrites_empty out)
  refine ⟨out', ?_, hloopw⟩
  simp only [neon_hybrid.hash_many_parents_neon, Std.lift, bind_ok, hcap_ok, hle, massert,
    ↓reduceIte, hkind, hbl, pack_flags_spec, hloop]

theorem hash_chunks_with_partial_slices_spec [leaves : Pending] {host : Runtime} (hl : Leaves host leaves)
    (cs : Slice ChunkArr) (part : Slice U8) (key : CV) (counter : U64) (flags : U8) (out : Slice U8)
    (hsha3 : leaves.sha3_detected = ok true)
    (hcov : 1 ≤ cs.val.length ∧ cs.val.length < 16 ∧ cs.val.length ≠ 10)
    (hpart : 1 ≤ part.val.length ∧ part.val.length < 1024)
    (hn1 : cs.val.length ≠ 1 ∨ 64 < part.val.length)
    (hctr : counter.val + cs.val.length + 1 ≤ 2 ^ 64)
    (hout : 32 * (cs.val.length + 1) ≤ out.val.length) :
    ∃ out', neon_hybrid.hash_chunks_with_partial_slices cs part key counter flags out = ok out' ∧
      FlatWrites out out' (fullChunksFlat key flags cs.val counter.val ++
        packFlat [partialChunkCv key flags part (counter.val + cs.val.length)]) := by
  have hmax := usize_max_ge
  have h32 : OUT_LEN = 32#usize := by unfold OUT_LEN; rfl
  have h64 : BLOCK_LEN = 64#usize := by unfold BLOCK_LEN; rfl
  have h1024 : CHUNK_LEN = 1024#usize := by unfold CHUNK_LEN; rfl
  have hgrp : neon_hybrid.GROUP = 16#usize := by unfold neon_hybrid.GROUP; rfl
  have hbl : UScalar.cast .U8 BLOCK_LEN = 64#u8 := by
    apply UScalar.eq_of_val_eq; unfold BLOCK_LEN; simp [UScalar.cast_val_eq]
  have hcs_flag : CHUNK_START = ok 1#u8 := by rw [CHUNK_START]; rfl
  have hce_flag : CHUNK_END = ok 2#u8 := by rw [CHUNK_END]; rfl
  have hp_cov : neon_hybrid.partial_covers cs.len = ok true := by
    simp only [neon_hybrid.partial_covers, hgrp, core.ops.range.Range.contains, bind_ok]
    simp [core.cmp.impls.PartialOrdUsize.le, core.cmp.impls.PartialOrdUsize.lt,
      hcov.1, hcov.2.1, hcov.2.2]
  have hp_nonempty : core.slice.Slice.is_empty part = ok false := by
    simp [core.slice.Slice.is_empty, show part.val.length ≠ 0 by omega]
  have hp_lt : part.len < CHUNK_LEN := (UScalar.lt_equiv ..).mpr (by rw [h1024, lit]; simp; omega)
  have hp_n1 : ((cs.len != 1#usize) || decide (part.len > BLOCK_LEN)) = true := by
    rcases hn1 with h | h
    · have : (cs.len != 1#usize) = true := by
        simp [bne_iff_ne]; intro e; exact h e
      simp [this]
    · have : part.len > BLOCK_LEN := (UScalar.lt_equiv ..).mpr (by rw [h64, lit]; simp; omega)
      simp [this]
  obtain ⟨cp1, hcp1, hcp1_v⟩ := uAdd cs.len 1#usize (by simp; omega)
  obtain ⟨need, hneed, hneed_v⟩ := uMul cp1 OUT_LEN (by rw [h32, lit, hcp1_v]; simp; omega)
  have hout_ge : out.len ≥ need := (UScalar.le_equiv ..).mpr (by rw [hneed_v, h32, lit, hcp1_v]; simp; omega)
  set lead := core.num.Usize.saturating_sub cs.len 9#usize with hlead_def
  have hlead_v : lead.val = cs.val.length - 9 := by
    have hlt2 : cs.val.length - 9 < 2 ^ System.Platform.numBits :=
      lt_of_le_of_lt (Nat.sub_le ..) (by simpa [UScalar.size] using cs.len.hBounds)
    have hsub : (UScalar.saturating_sub cs.len 9#usize).val = (cs.val.length - 9) % 2 ^ System.Platform.numBits := by
      change (BitVec.ofNat System.Platform.numBits (Max.max 0 (cs.len.val - (9#usize).val))).toNat = _
      simp [BitVec.toNat_ofNat]
    rw [hlead_def, core.num.Usize.saturating_sub, hsub, Nat.mod_eq_of_lt hlt2]
  obtain ⟨lb, hlb, hlb_v⟩ := uMul lead OUT_LEN (by rw [h32, lit]; omega)
  rw [h32, lit] at hlb_v
  -- Shared profile-agnostic reduction of `hash_chunks_with_partial_slices`:
  rw [neon_hybrid.hash_chunks_with_partial_slices]
  simp only [hp_cov, massert, ↓reduceIte, hp_nonempty, Bool.false_eq_true, not_false_eq_true,
    hp_lt, hp_n1, hcp1, hneed, hout_ge,
    neon_hybrid.sha3_detected, hsha3, Std.lift, bind_ok, hbl, hcs_flag, hce_flag,
    pack_flags_spec, ← hlead_def]
  by_cases hlp : lead > 0#usize
  on_goal 1 =>
    have hlp_v : 0 < lead.val := by simpa [lit] using (UScalar.lt_equiv ..).mp hlp
    obtain ⟨kind, hkind⟩ := family_kind_spec hl
    obtain ⟨plan, hplan_ok, hplan_v⟩ := chunk_plan_spec kind lead (by omega)
    obtain ⟨s_lead, hs_lead, hs_lead_eq, hs_lead_len⟩ := sliceIndexRangeTo cs lead (by omega)
    obtain ⟨s1, back, hs1, hs1_v, hs1_len, hback⟩ := sliceIndexMutRangeTo out lb (by rw [hlb_v]; omega)
    obtain ⟨s2, hstep, hstepw⟩ := run_chunk_plan_step_spec hl kind plan s_lead key counter flags s1
      (hs_lead_len ▸ hplan_v) (by rw [hs_lead_len]; omega) (by omega)
    have hstepw' : FlatWrites s1 s2 (fullChunksFlat key flags (cs.val.take lead.val) counter.val) := by
      rw [← hs_lead_eq]; exact hstepw
    have hout1_w : FlatWrites out (back s2) (fullChunksFlat key flags (cs.val.take lead.val) counter.val) := by
      have hsub := flatWrites_subrange out out s1 s2 (back s2) 0 lb.val [] _ (flatWrites_empty out) rfl
        (Nat.zero_le _) (by rw [hlb_v]; omega) hs1_v
        (by rw [fullChunksFlat_length, List.length_take, Nat.min_eq_left (by omega), hlb_v]; omega)
        hstepw' (hback s2)
      simpa using hsub
    simp only [hlp, ↓reduceIte, hkind, bind_ok, hplan_ok, hs_lead,
      hlb, hs1, uncurry_apply_pair, hstep]
    set out1 := back s2
  on_goal 2 =>
    have hl0 : lead.val = 0 := by
      have := mt (UScalar.lt_equiv ..).mpr hlp; rw [lit] at this; omega
    have hout1_w : FlatWrites out out (fullChunksFlat key flags (cs.val.take lead.val) counter.val) := by
      simpa [hl0, fullChunksFlat, fullChunksList, packFlat] using flatWrites_empty out
    simp only [hlp, ↓reduceIte, bind_ok]
    set out1 := out
  all_goals
    obtain ⟨tail_cs, htcs, htcs_eq, htcs_len⟩ := sliceIndexRangeFrom cs lead (by omega)
    obtain ⟨tctr, htctr, htctr_v⟩ := u64Add counter (UScalar.cast .U64 lead)
      (by rw [castU64_val, u64Max_eq]; omega)
    obtain ⟨tail_out, tback, htout, htout_v, htout_len, htback⟩ :=
      sliceIndexMutRangeFrom out1 lb (by rw [hlb_v, hout1_w.1]; omega)
    have hsplit_cs : cs.val = cs.val.take lead.val ++ tail_cs.val := by rw [htcs_eq, List.take_append_drop]
    have htk_len : (cs.val.take lead.val).length = lead.val := by
      rw [List.length_take]; exact Nat.min_eq_left (by omega)
    have hfull_eq : fullChunksFlat key flags cs.val counter.val =
        fullChunksFlat key flags (cs.val.take lead.val) counter.val ++
          fullChunksFlat key flags tail_cs.val (counter.val + lead.val) := by
      conv => lhs; rw [hsplit_cs]
      rw [fullChunksFlat_append, htk_len]
    by_cases hn_one : tail_cs.len = 1#usize
    · have hn1_v : tail_cs.val.length = 1 := by simpa [lit] using congrArg UScalar.val hn_one
      have hl0' : lead.val = 0 := by omega
      have hcs1 : cs.val.length = 1 := by omega
      have hp65 : 65 ≤ part.val.length := by omega
      obtain ⟨c0, hc0_ok, hc0_eq⟩ := Checked.succeeds (Slice.index_usize_spec tail_cs 0#usize (by simp [Slice.length]; omega))
      obtain ⟨tout', hk2, hk2w⟩ := hl.neon_whole_partial_k2 c0 part key tctr flags tail_out
        hp65 hpart.2 (by rw [htctr_v, castU64_val]; omega) (by rw [htout_len, hout1_w.1, hlb_v]; omega)
      have htcs_sing : tail_cs.val = [c0] := by
        cases h : tail_cs.val with
        | nil => simp [h] at hn1_v
        | cons a rest =>
            have hrest : rest = [] := by simpa [h] using hn1_v
            subst hrest; simp [h] at hc0_eq; rw [hc0_eq]
      have htail_want : packFlat [fullChunkCv key flags c0 tctr.val, partialChunkCv key flags part (tctr.val + 1)] =
          fullChunksFlat key flags tail_cs.val (counter.val + lead.val) ++
            packFlat [partialChunkCv key flags part (counter.val + cs.val.length)] := by
        rw [htcs_sing, htctr_v, castU64_val, fullChunksFlat, fullChunksList, fullChunksList]
        simp [packFlat_cons, packFlat_nil, show counter.val + lead.val + 1 = counter.val + cs.val.length by omega]
      refine ⟨tback tout', ?_, ?_⟩
      · simp only [htcs, bind_ok, htctr, hlb,
          htout, uncurry_apply_pair, hn_one, ↓reduceIte, hc0_ok, neon_hybrid.call_whole_and_partial_k2_leaf, hk2]
      · rw [hfull_eq, List.append_assoc]
        have hk2w' : FlatWrites tail_out tout'
            (fullChunksFlat key flags tail_cs.val (counter.val + lead.val) ++
              packFlat [partialChunkCv key flags part (counter.val + cs.val.length)]) := by
          rw [← htail_want]; exact hk2w
        exact flatWrites_tail out out1 tail_out tout' (tback tout') lb.val _ _ hout1_w
          (by rw [fullChunksFlat_length, htk_len, hlb_v]; omega) (by rw [hlb_v, hout1_w.1]; omega)
          htout_v hk2w' (htback tout')
    · have hn_ne : tail_cs.val.length ≠ 1 := fun e => hn_one (UScalar.eq_of_val_eq (by simpa [lit] using e))
      have hn_bounds : 2 ≤ tail_cs.val.length ∧ tail_cs.val.length ≤ 9 := by omega
      obtain ⟨tout', hq, hqw⟩ := hl.neon_partial_q tail_cs.len tail_cs part key tctr flags tail_out
        (by simpa using hn_bounds.1) (by simpa using hn_bounds.2) (by simp)
        hpart.1 hpart.2 (by rw [htctr_v, castU64_val]; simp; omega)
        (by rw [htout_len, hout1_w.1, hlb_v]; simp; omega)
      refine ⟨tback tout', ?_, ?_⟩
      · simp only [htcs, bind_ok, htctr, hlb,
          htout, uncurry_apply_pair, hn_one, ↓reduceIte, neon_hybrid.call_neon_partial_q, hq]
      · rw [hfull_eq, List.append_assoc]
        have hqw' : FlatWrites tail_out tout'
            (fullChunksFlat key flags tail_cs.val (counter.val + lead.val) ++
              packFlat [partialChunkCv key flags part (counter.val + cs.val.length)]) := by
          have h1 : tctr.val = counter.val + lead.val := by rw [htctr_v, castU64_val]
          have h2 : counter.val + lead.val + tail_cs.len.val = counter.val + cs.val.length := by
            simp; omega
          rw [h1, h2] at hqw
          exact hqw
        exact flatWrites_tail out out1 tail_out tout' (tback tout') lb.val _ _ hout1_w
          (by rw [fullChunksFlat_length, htk_len, hlb_v]; omega) (by rw [hlb_v, hout1_w.1]; omega)
          htout_v hqw' (htback tout')

end Walk
