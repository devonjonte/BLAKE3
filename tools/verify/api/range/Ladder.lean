import Checked
import Api.Funs

open Aeneas Aeneas.Std Result range_api Checked
namespace RangeVerify

private theorem wrapAdd {ty : UScalarTy} (a b c : UScalar ty) (h : c.val = a.val + b.val) :
    UScalar.wrapping_add a b = c := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.wrapping_add_val_eq, ← h, UScalar.size, Nat.mod_eq_of_lt c.hBounds]

private theorem wrapMulUsize (a b c : Usize) (h : c.val = a.val * b.val) :
    UScalar.wrapping_mul a b = c := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.wrapping_mul_val_eq, ← h, UScalar.size, Nat.mod_eq_of_lt c.hBounds]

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

private theorem mul_usize_both (a b : Usize) (h : a.val * b.val ≤ UScalar.max .Usize) :
    ∃ c : Usize, (a * b = ok c ∧ Std.Usize.wrapping_mul a b = c ∧ Std.lift c = ok c) ∧
      c.val = a.val * b.val := by
  obtain ⟨c, hok, hv⟩ := Checked.succeeds (UScalar.mul_spec (x := a) (y := b) h)
  exact ⟨c, ⟨hok, wrapMulUsize a b c hv, rfl⟩, hv⟩

private theorem div_usize_ok (a b : Usize) (hb : b.val ≠ 0) :
    ∃ c : Usize, a / b = ok c ∧ c.val = a.val / b.val :=
  UScalar.div_spec (x := a) (y := b) hb

private theorem u64_from_u32_val (x : U32) : (core.convert.num.FromU64U32.from x).val = x.val := by
  change (BitVec.setWidth 64 x.bv).toNat = x.bv.toNat
  rw [BitVec.toNat_setWidth]
  have hx : x.bv.toNat < 2 ^ 32 := x.hBounds
  exact Nat.mod_eq_of_lt (by omega)

private theorem u64_from_u32_max_val :
    (core.convert.num.FromU64U32.from core.num.U32.MAX).val = 2 ^ 32 - 1 := by
  rw [u64_from_u32_val]; decide

private theorem u64_and_u32_max_val (x : U64) :
    (x &&& core.convert.num.FromU64U32.from core.num.U32.MAX).val = x.val % 2 ^ 32 := by
  have hm : (core.convert.num.FromU64U32.from core.num.U32.MAX).bv = BitVec.ofNat 64 (2 ^ 32 - 1) := by
    apply BitVec.eq_of_toNat_eq
    change (core.convert.num.FromU64U32.from core.num.U32.MAX).val = (2 ^ 32 - 1) % 2 ^ 64
    rw [u64_from_u32_max_val]; decide
  change (x.bv &&& (core.convert.num.FromU64U32.from core.num.U32.MAX).bv).toNat = x.val % 2 ^ 32
  rw [hm]
  change (x.bv &&& BitVec.ofNat 64 (2 ^ 32 - 1)).toNat = x.bv.toNat % 2 ^ 32
  rw [BitVec.toNat_and, BitVec.toNat_ofNat]
  have hpow : (2 ^ 32 - 1) % 2 ^ 64 = 2 ^ 32 - 1 := by decide
  rw [hpow, Nat.and_two_pow_sub_one_eq_mod]

private theorem add_u64_both (a b : U64) (h : a.val + b.val < 2 ^ 64) :
    ∃ c : U64, (a + b = ok c ∧ Std.U64.wrapping_add a b = c ∧ Std.lift c = ok c) ∧
      c.val = a.val + b.val := by
  have hm : UScalar.max .U64 = 2 ^ 64 - 1 := by rw [UScalar.max, UScalarTy.U64_numBits_eq]
  obtain ⟨c, hok, hv⟩ := Checked.succeeds (UScalar.add_spec (x := a) (y := b) (by rw [hm]; omega))
  exact ⟨c, ⟨hok, wrapAdd a b c hv, rfl⟩, hv⟩

private theorem sub_u64_both (a b : U64) (h : b.val ≤ a.val) :
    ∃ c : U64, (a - b = ok c ∧ Std.U64.wrapping_sub a b = c ∧ Std.lift c = ok c) ∧
      c.val = a.val - b.val := by
  obtain ⟨c, hok, hv, _⟩ := Checked.succeeds (UScalar.sub_spec (x := a) (y := b) h)
  exact ⟨c, ⟨hok, Checked.wrapSub a b c h hv, rfl⟩, hv⟩

private theorem ord_usize_min_val (a b : Usize) :
    (core.cmp.impls.OrdUsize.min a b).val = min a.val b.val := by
  unfold core.cmp.impls.OrdUsize.min
  by_cases h : b.val < a.val
  · simp [h]; omega
  · simp [h]; omega

private theorem non_wrap_u32_len_no_carry (cur_ctr : U64) (rem : Usize) :
    ∃ out : Usize,
      ffi_packed.non_wrap_u32_len cur_ctr rem = ok out ∧
      out.val ≤ rem.val ∧
      (0 < rem.val → 0 < out.val) ∧
      (∀ i : Nat, i < out.val → (cur_ctr.val + i) / 2 ^ 32 = cur_ctr.val / 2 ^ 32) := by
  let m := core.convert.num.FromU64U32.from core.num.U32.MAX
  have hm : m.val = 2 ^ 32 - 1 := u64_from_u32_max_val
  let lo := cur_ctr &&& m
  have hlo : lo.val = cur_ctr.val % 2 ^ 32 := u64_and_u32_max_val cur_ctr
  obtain ⟨d, hd, hdv⟩ := sub_u64_both m lo (by rw [hm, hlo]; omega)
  have h1_64 : (1#u64).val = 1 := rfl
  obtain ⟨nw, hnw, hnwv⟩ := add_u64_both d 1#u64 (by rw [hdv, hm, hlo, h1_64]; omega)
  have hnwv' : nw.val = 2 ^ 32 - cur_ctr.val % 2 ^ 32 := by rw [hnwv, hdv, hm, hlo, h1_64]; omega
  dsimp only [m, lo] at hd
  have hrem_le : rem.val ≤ UScalar.max .Usize := by
    have := rem.hBounds; rw [UScalar.max]; omega
  have hex : ∃ out : Usize, ffi_packed.non_wrap_u32_len cur_ctr rem = ok out ∧
      out.val = min rem.val (2 ^ 32 - cur_ctr.val % 2 ^ 32) := by
    by_cases hfit : nw.val ≤ UScalar.max .Usize
    · have hcast : (UScalar.cast .Usize nw).val = nw.val := by
        rw [UScalar.cast_val_eq]
        have hsz : UScalar.max .Usize + 1 = 2 ^ UScalarTy.Usize.numBits := by
          rw [UScalar.max]; have := Nat.two_pow_pos UScalarTy.Usize.numBits; omega
        exact Nat.mod_eq_of_lt (by omega)
      refine ⟨core.cmp.impls.OrdUsize.min rem (UScalar.cast .Usize nw), ?_, ?_⟩
      · unfold ffi_packed.non_wrap_u32_len
        simp only [Std.lift, hd, hnw, Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from,
                   core.num.tryFromUScalar, hfit, ↓reduceIte, core.result.Result.unwrap_or, bind_ok]
      · rw [ord_usize_min_val, hcast, hnwv']
    · refine ⟨core.cmp.impls.OrdUsize.min rem core.num.Usize.MAX, ?_, ?_⟩
      · unfold ffi_packed.non_wrap_u32_len
        simp only [Std.lift, hd, hnw, Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from,
                   core.num.tryFromUScalar, hfit, ↓reduceIte, core.result.Result.unwrap_or, bind_ok]
      · rw [ord_usize_min_val]
        have hmax : core.num.Usize.MAX.val = UScalar.max .Usize := by
          rw [core.num.Usize.MAX, UScalar.ofNatCore_val_eq, Usize.max, UScalar.max,
              Usize.numBits, UScalarTy.Usize_numBits_eq]
        rw [hmax, hnwv'] at *; omega
  obtain ⟨out, hok, hv⟩ := hex
  refine ⟨out, hok, by omega, fun h => by omega, fun i hi => ?_⟩
  have hmod : cur_ctr.val % 2 ^ 32 + i < 2 ^ 32 := by omega
  have hdiv : cur_ctr.val = 2 ^ 32 * (cur_ctr.val / 2 ^ 32) + cur_ctr.val % 2 ^ 32 :=
    (Nat.div_add_mod cur_ctr.val (2 ^ 32)).symm
  omega

/-! ## 1. `ffi_tweak::for_non_wrap_u32_segments` -/

private theorem for_non_wrap_loop_exact
    {T1 : Type _} {OUT : Usize}
    (fnInst : FnMutWithRow OUT T1 (Usize × U64 × Slice (Std.Array U8 OUT)) Unit)
    (start_counter : U64) (spec : Nat → Std.Array U8 OUT) (Inv : T1 → Prop)
    (hcall : ∀ (st : T1) (off : Usize) (cur_ctr : U64) (seg : Slice (Std.Array U8 OUT)),
      Inv st →
      cur_ctr.val = (start_counter.val + off.val) % 2 ^ 64 →
      (∀ i : Nat, i < seg.val.length → (cur_ctr.val + i) / 2 ^ 32 = cur_ctr.val / 2 ^ 32) →
      ∃ (st' : T1) (seg' : Slice (Std.Array U8 OUT)),
        fnInst.call_mut st (off, cur_ctr, seg) = ok ((), st', seg') ∧
        Inv st' ∧
        seg'.val.length = seg.val.length ∧
        ∀ i : Nat, (hi : i < seg'.val.length) → seg'.val[i] = spec (off.val + i)) :
    ∀ (rem : Nat) (outputs : Slice (Std.Array U8 OUT)) (st : T1) (offset : Usize),
      (hle : offset.val ≤ outputs.val.length) →
      outputs.val.length - offset.val ≤ rem →
      Inv st →
      (∀ j : Nat, (hj : j < offset.val) → outputs.val[j]'(Nat.lt_of_lt_of_le hj hle) = spec j) →
      ∃ out' : Slice (Std.Array U8 OUT),
        ffi_tweak.for_non_wrap_u32_segments_loop fnInst start_counter outputs st offset = ok out' ∧
        out'.val.length = outputs.val.length ∧
        ∀ j : Nat, (hj : j < out'.val.length) → out'.val[j] = spec j := by
  intro rem
  induction rem with
  | zero =>
    intro outputs st offset hle hrem _ hpre
    have hnotlt : ¬ (offset < Slice.len outputs) := by
      have hlen_eq : (Slice.len outputs).val = outputs.val.length := by simp [Slice.len]
      change ¬ (offset.val < (Slice.len outputs).val); omega
    refine ⟨outputs, ?_, rfl, fun j hj => hpre j (by omega)⟩
    unfold ffi_tweak.for_non_wrap_u32_segments_loop
    rw [loop.eq_1]
    unfold ffi_tweak.for_non_wrap_u32_segments_loop.body
    simp only [hnotlt, ↓reduceIte, bind_ok]
  | succ rem ih =>
    intro outputs st offset hle hrem hinv hpre
    by_cases hlt : offset < Slice.len outputs
    · have hlen_eq : (Slice.len outputs).val = outputs.val.length := by simp [Slice.len]
      have hltv : offset.val < outputs.val.length := by
        have : offset.val < (Slice.len outputs).val := hlt; omega
      have hlen_le : outputs.val.length ≤ UScalar.max .Usize := by
        have := outputs.property
        rw [Usize.max, UScalar.max, Usize.numBits, UScalarTy.Usize_numBits_eq] at *
        exact this
      obtain ⟨rem_u, hrem_u, hrem_uv⟩ := sub_usize_both (Slice.len outputs) offset (by omega)
      have hrem_uv' : rem_u.val = outputs.val.length - offset.val := by omega
      let off64 := UScalar.cast .U64 offset
      have hoff64 : off64.val = offset.val := by
        rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq]
        have hb := offset.hBounds
        rcases System.Platform.numBits_eq with e | e <;> rw [UScalarTy.Usize_numBits_eq, e] at hb <;>
          exact Nat.mod_eq_of_lt (by omega)
      let cur_ctr := core.num.U64.wrapping_add start_counter off64
      have hcur_val : cur_ctr.val = (start_counter.val + offset.val) % 2 ^ 64 := by
        change (UScalar.wrapping_add start_counter off64).val = _
        rw [UScalar.wrapping_add_val_eq, UScalar.size, UScalarTy.U64_numBits_eq, hoff64]
      obtain ⟨seg_len, hseg, hseg_le, hseg_pos, hseg_nc⟩ := non_wrap_u32_len_no_carry cur_ctr rem_u
      have hseg_pos' : 0 < seg_len.val := hseg_pos (by omega)
      obtain ⟨next_off, hnext, hnext_v⟩ := add_usize_both offset seg_len (by omega)
      have hrange_ok : offset ≤ next_off ∧ next_off.val ≤ outputs.length := by
        refine ⟨?_, ?_⟩
        · change offset.val ≤ next_off.val; omega
        · change next_off.val ≤ outputs.val.length; omega
      have hidx_mut :
          ∃ (sub_slice : Slice (Std.Array U8 OUT)) (back : Slice (Std.Array U8 OUT) → Slice (Std.Array U8 OUT)),
            core.slice.index.Slice.index_mut
              (core.slice.index.SliceIndexRangeUsizeSlice (Std.Array U8 OUT)) outputs
              { start := offset, «end» := next_off } = ok (sub_slice, back) ∧
            sub_slice.val.length = seg_len.val ∧
            ∀ s' : Slice (Std.Array U8 OUT),
              (back s').val = List.setSlice! outputs.val offset.val s'.val := by
        refine ⟨Slice.from (outputs.val.slice offset.val next_off.val) (by
            have h1 := List.slice_length_le offset.val next_off.val outputs.val
            have h2 := outputs.property; omega),
          fun s' => Slice.from (List.setSlice! outputs.val offset.val s'.val) (by simp), ?_, ?_, ?_⟩
        · unfold core.slice.index.Slice.index_mut core.slice.index.SliceIndexRangeUsizeSlice
                 core.slice.index.SliceIndexRangeUsizeSlice.index_mut
          simp only [hrange_ok.1, hrange_ok.2, and_self, ↓reduceIte]
        · simp [List.slice]; omega
        · intro s'; simp
      obtain ⟨sub_slice, back, hidx_mut_eq, hsub_len, hback_val⟩ := hidx_mut
      obtain ⟨st', seg', hcall_eq, hinv', hseg'_len, hseg'_spec⟩ :=
        hcall st offset cur_ctr sub_slice hinv hcur_val (fun i hi => hseg_nc i (by omega))
      let outputs1 := back seg'
      have hout1_val : outputs1.val = List.setSlice! outputs.val offset.val seg'.val := hback_val seg'
      have hout1_len : outputs1.val.length = outputs.val.length := by
        rw [hout1_val, List.length_setSlice!]
      have hle_next : next_off.val ≤ outputs1.val.length := by omega
      have hout1_pre : ∀ j : Nat, (hj : j < next_off.val) → outputs1.val[j]'(Nat.lt_of_lt_of_le hj hle_next) = spec j := by
        intro j hj
        by_cases hjo : j < offset.val
        · simp only [hout1_val]
          rw [List.getElem_setSlice!_prefix outputs.val seg'.val offset.val j ⟨hjo, by omega⟩]
          exact hpre j hjo
        · simp only [hout1_val]
          rw [List.getElem_setSlice!_middle outputs.val seg'.val offset.val j ⟨by omega, by omega, by omega⟩]
          have h := hseg'_spec (j - offset.val) (by omega)
          rw [show offset.val + (j - offset.val) = j by omega] at h
          exact h
      obtain ⟨out', hout'_eq, hout'_len, hout'_spec⟩ :=
        ih outputs1 st' next_off hle_next (by omega) hinv' hout1_pre
      refine ⟨out', ?_, by omega, hout'_spec⟩
      have hstep :
          ffi_tweak.for_non_wrap_u32_segments_loop.body fnInst start_counter outputs st offset =
          ok (ControlFlow.cont (outputs1, st', next_off)) := by
        unfold ffi_tweak.for_non_wrap_u32_segments_loop.body
        dsimp only [cur_ctr, off64] at hseg hcall_eq
        simp only [hlt, ↓reduceIte, Std.lift, bind_ok, hrem_u, hseg, hnext, hidx_mut_eq,
                   uncurry_apply_pair, hcall_eq]; rfl
      unfold ffi_tweak.for_non_wrap_u32_segments_loop
      rw [loop.eq_1]
      dsimp only
      rw [hstep, bind_ok]
      simpa [ffi_tweak.for_non_wrap_u32_segments_loop] using hout'_eq
    · have hlen_eq : (Slice.len outputs).val = outputs.val.length := by simp [Slice.len]
      have hnotlt : ¬ (offset.val < outputs.val.length) := by
        intro hc; exact hlt (by change offset.val < (Slice.len outputs).val; omega)
      refine ⟨outputs, ?_, rfl, fun j hj => hpre j (by omega)⟩
      unfold ffi_tweak.for_non_wrap_u32_segments_loop
      rw [loop.eq_1]
      unfold ffi_tweak.for_non_wrap_u32_segments_loop.body
      simp only [hlt, ↓reduceIte, bind_ok]

theorem for_non_wrap_u32_segments_exact
    {T1 : Type _} {OUT : Usize}
    (fnInst : FnMutWithRow OUT T1 (Usize × U64 × Slice (Std.Array U8 OUT)) Unit)
    (start_counter : U64) (outputs : Slice (Std.Array U8 OUT)) (run_segment : T1)
    (spec : Nat → Std.Array U8 OUT) (Inv : T1 → Prop)
    (hinv0 : Inv run_segment)
    (hcall : ∀ (st : T1) (off : Usize) (cur_ctr : U64) (seg : Slice (Std.Array U8 OUT)),
      Inv st →
      cur_ctr.val = (start_counter.val + off.val) % 2 ^ 64 →
      (∀ i : Nat, i < seg.val.length → (cur_ctr.val + i) / 2 ^ 32 = cur_ctr.val / 2 ^ 32) →
      ∃ (st' : T1) (seg' : Slice (Std.Array U8 OUT)),
        fnInst.call_mut st (off, cur_ctr, seg) = ok ((), st', seg') ∧
        Inv st' ∧
        seg'.val.length = seg.val.length ∧
        ∀ i : Nat, (hi : i < seg'.val.length) → seg'.val[i] = spec (off.val + i)) :
    ∃ out' : Slice (Std.Array U8 OUT),
      ffi_tweak.for_non_wrap_u32_segments fnInst start_counter outputs run_segment = ok out' ∧
      out'.val.length = outputs.val.length ∧
      ∀ j : Nat, (hj : j < out'.val.length) → out'.val[j] = spec j := by
  unfold ffi_tweak.for_non_wrap_u32_segments
  exact for_non_wrap_loop_exact fnInst start_counter spec Inv hcall
    outputs.val.length outputs run_segment 0#usize (Nat.zero_le _) (by simp) hinv0 (fun j hj => by
      have : (0#usize).val = 0 := rfl; omega)

/-! ## 2. `ffi_tweak::run_seq_aarch64_ladder` -/

/-- Specification for a SIMD range callback writing `[off .. off + count * stride)` to `spec`
    while preserving the prefix `[0 .. off)` and buffer length. -/
structure WritesRange {OUT : Usize} (spec : Nat → Std.Array U8 OUT)
    (buf buf' : Slice (Std.Array U8 OUT)) (off count stride : Nat) : Prop where
  len_eq : buf'.val.length = buf.val.length
  prefix_eq : ∀ j : Nat, (hj : j < buf'.val.length) → j < off → buf'.val[j] = buf.val[j]'(len_eq ▸ hj)
  range_eq : ∀ j : Nat, (hj : j < buf'.val.length) → off ≤ j → j < off + count * stride → buf'.val[j] = spec j

private theorem prefix_after_writes {OUT : Usize} {spec : Nat → Std.Array U8 OUT}
    {buf buf' : Slice (Std.Array U8 OUT)} {prev off count stride : Nat}
    (hle : prev ≤ buf.val.length)
    (hpre : ∀ j : Nat, (hj : j < prev) → buf.val[j]'(Nat.lt_of_lt_of_le hj hle) = spec j)
    (hwr : WritesRange spec buf buf' off count stride)
    (hnogap : off ≤ prev) :
    ∀ j : Nat, (hj : j < off + count * stride) → (hj' : j < buf'.val.length) →
      buf'.val[j]'hj' = spec j := by
  intro j hj hj'
  by_cases hjo : j < off
  · rw [hwr.prefix_eq j hj' hjo]; exact hpre j (by omega)
  · exact hwr.range_eq j hj' (by omega) hj

private theorem neon_tail_phase
    {T3 : Type _} {OUT : Usize}
    (mulU addU subU : Usize → Usize → Result Usize)
    (hmul : ∀ a b : Usize, a.val * b.val ≤ UScalar.max .Usize → ∃ c : Usize, mulU a b = ok c ∧ c.val = a.val * b.val)
    (hadd : ∀ a b : Usize, a.val + b.val ≤ UScalar.max .Usize → ∃ c : Usize, addU a b = ok c ∧ c.val = a.val + b.val)
    (hsub : ∀ a b : Usize, b.val ≤ a.val → ∃ c : Usize, subU a b = ok c ∧ c.val = a.val - b.val)
    (fn3 : FnMutWithRow OUT T3 (Usize × Usize × Slice (Std.Array U8 OUT)) Unit)
    (spec : Nat → Std.Array U8 OUT) (Inv3 : T3 → Prop)
    (hcall3 : ∀ (st : T3) (off g : Usize) (buf : Slice (Std.Array U8 OUT)),
      Inv3 st → 0 < g.val → off.val + g.val * 11 ≤ buf.val.length →
      ∃ (st' : T3) (buf' : Slice (Std.Array U8 OUT)),
        fn3.call_mut st (off, g, buf) = ok ((), st', buf') ∧ Inv3 st' ∧
        WritesRange spec buf buf' off.val g.val 11)
    (seg_out : Slice (Std.Array U8 OUT)) (seg_len done : Usize) (overlap_tail : Bool)
    (st3 : T3) (hlen : seg_len.val = seg_out.val.length)
    (hdone_le : done.val ≤ seg_out.val.length)
    (hdone_ge : done.val = 0 ∨ 11 ≤ done.val)
    (hinv3 : Inv3 st3)
    (hpre : ∀ j : Nat, (hj : j < done.val) → seg_out.val[j]'(Nat.lt_of_lt_of_le hj hdone_le) = spec j)
    (rem_u : Usize) (hrem_v : rem_u.val = seg_len.val - done.val) :
    ∃ (done_f : Usize) (out' : Slice (Std.Array U8 OUT)),
      (do
        let g11 ← rem_u / 11#usize
        let (seg_out3, run_neon_111, done3) ←
          if g11 > 0#usize
          then
            do
            let (_, run_neon_112, seg_out4) ← fn3.call_mut st3 (done, g11, seg_out)
            let i1 ← mulU g11 11#usize
            let done4 ← addU done i1
            ok (seg_out4, run_neon_112, done4)
          else ok (seg_out, st3, done)
        if overlap_tail
        then
          if done3 > 0#usize
          then
            let i1 ← subU seg_len done3
            if i1 >= 4#usize
            then
              let i2 ← subU seg_len 11#usize
              let (_, _, seg_out4) ← fn3.call_mut run_neon_111 (i2, 1#usize, seg_out3)
              ok (seg_len, seg_out4)
            else ok (done3, seg_out3)
          else ok (done3, seg_out3)
        else ok (done3, seg_out3)) = ok (done_f, out') ∧
      out'.val.length = seg_out.val.length ∧
      ∃ (hd : done_f.val ≤ out'.val.length),
        out'.val.length - done_f.val < 11 ∧
        (overlap_tail = true → 11 ≤ out'.val.length → out'.val.length - done_f.val < 4) ∧
        ∀ j : Nat, (hj : j < done_f.val) → out'.val[j]'(Nat.lt_of_lt_of_le hj hd) = spec j := by
  have h11 : (11#usize).val = 11 := rfl
  have h0u : (0#usize).val = 0 := rfl
  have h1u : (1#usize).val = 1 := rfl
  have h4u : (4#usize).val = 4 := rfl
  have hlen_max : seg_out.val.length ≤ UScalar.max .Usize := by
    have := seg_out.property
    rw [Usize.max, UScalar.max, Usize.numBits, UScalarTy.Usize_numBits_eq] at *; exact this
  obtain ⟨g11, hg11, hg11v⟩ := div_usize_ok rem_u 11#usize (by omega)
  have hg11v' : g11.val = (seg_len.val - done.val) / 11 := by rw [hg11v, hrem_v, h11]
  have hphase1 : ∃ (seg3 : Slice (Std.Array U8 OUT)) (st3' : T3) (done3 : Usize),
      (if g11 > 0#usize
       then do
         let (_, run_neon_112, seg_out4) ← fn3.call_mut st3 (done, g11, seg_out)
         let i1 ← mulU g11 11#usize
         let done4 ← addU done i1
         ok (seg_out4, run_neon_112, done4)
       else ok (seg_out, st3, done)) = ok (seg3, st3', done3) ∧
      Inv3 st3' ∧ seg3.val.length = seg_out.val.length ∧
      ∃ (hd3 : done3.val ≤ seg3.val.length),
        seg_len.val - done3.val < 11 ∧
        (done3.val = 0 ∨ 11 ≤ done3.val) ∧
        (∀ j : Nat, (hj : j < done3.val) → seg3.val[j]'(Nat.lt_of_lt_of_le hj hd3) = spec j) := by
    by_cases hgt : g11 > 0#usize
    · have hgpos : 0 < g11.val := by have : (0#usize).val < g11.val := hgt; omega
      have hmul_le : g11.val * 11 ≤ seg_len.val - done.val := by
        rw [hg11v']; exact Nat.div_mul_le_self _ 11
      obtain ⟨st3', seg3, hcall_eq, hinv3', hwr3⟩ :=
        hcall3 st3 done g11 seg_out hinv3 hgpos (by omega)
      obtain ⟨m11, hm11, hm11v⟩ := hmul g11 11#usize (by rw [h11]; omega)
      obtain ⟨done4, hdone4, hdone4v⟩ := hadd done m11 (by rw [hm11v, h11]; omega)
      have hdone4_val : done4.val = done.val + g11.val * 11 := by rw [hdone4v, hm11v, h11]
      have hd4_le : done4.val ≤ seg3.val.length := by rw [hwr3.len_eq, hdone4_val]; omega
      have hrem4 : seg_len.val - done4.val < 11 := by
        rw [hdone4_val, hg11v']; omega
      refine ⟨seg3, st3', done4, ?_, hinv3', hwr3.len_eq, hd4_le, hrem4, Or.inr (by omega), ?_⟩
      · simp only [hgt, ↓reduceIte, hcall_eq, bind_ok, uncurry_apply_pair, hm11, hdone4]
      · intro j hj
        exact prefix_after_writes hdone_le hpre hwr3 (Nat.le_refl _) j (by omega) (Nat.lt_of_lt_of_le hj hd4_le)
    · have hg0 : g11.val = 0 := by have : ¬ ((0#usize).val < g11.val) := hgt; omega
      refine ⟨seg_out, st3, done, ?_, hinv3, rfl, hdone_le, by omega, hdone_ge, hpre⟩
      simp only [hgt, ↓reduceIte]
  obtain ⟨seg3, st3', done3, hp1, hinv3', hlen3, hle3, hrem3, hge3, hpre3⟩ := hphase1
  cases overlap_tail with
  | false =>
    refine ⟨done3, seg3, ?_, hlen3, hle3, by omega, fun h => Bool.noConfusion h, hpre3⟩
    simp only [hg11, bind_ok, hp1, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
  | true =>
    by_cases hdpos : done3 > 0#usize
    · have hdposv : 0 < done3.val := by have : (0#usize).val < done3.val := hdpos; omega
      have hdge11 : 11 ≤ done3.val := by omega
      obtain ⟨r3, hr3, hr3v⟩ := hsub seg_len done3 (by omega)
      by_cases hge4 : r3 >= 4#usize
      · obtain ⟨ov_start, hov_start, hov_start_v⟩ := hsub seg_len 11#usize (by omega)
        obtain ⟨st3'', seg4, hcall4, _, hwr4⟩ :=
          hcall3 st3' ov_start 1#usize seg3 hinv3' (by omega) (by rw [hov_start_v, h11, h1u]; omega)
        have hlen4 : seg4.val.length = seg_out.val.length := by rw [hwr4.len_eq, hlen3]
        have hd4 : seg_len.val ≤ seg4.val.length := by omega
        refine ⟨seg_len, seg4, ?_, hlen4, hd4, by omega, fun _ _ => by omega, ?_⟩
        · simp only [hg11, bind_ok, hp1, uncurry_apply_pair, ↓reduceIte, hdpos, hr3, hge4,
                     hov_start, hcall4]
        · intro j hj
          exact prefix_after_writes hle3 hpre3 hwr4 (by omega) j (by rw [hov_start_v, h11, h1u]; omega) (Nat.lt_of_lt_of_le hj hd4)
      · have hr3lt4 : r3.val < 4 := by
          have : ¬ ((4#usize).val ≤ r3.val) := hge4; omega
        refine ⟨done3, seg3, ?_, hlen3, hle3, by omega, fun _ _ => by omega, hpre3⟩
        simp only [hg11, bind_ok, hp1, uncurry_apply_pair, ↓reduceIte, hdpos, hr3, hge4]
    · have hd0 : done3.val = 0 := by
        have : ¬ ((0#usize).val < done3.val) := hdpos; omega
      refine ⟨done3, seg3, ?_, hlen3, hle3, by omega, fun _ h11len => by omega, hpre3⟩
      simp only [hg11, bind_ok, hp1, uncurry_apply_pair, ↓reduceIte, hdpos]

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unusedSimpArgs false in
/-- **Theorem (`run_seq_aarch64_ladder_exact`):** On both `Platform::NEON` and `Platform::SME2`
    (and both `dev` and `release` profiles), whenever any hybrid width satisfies `11 ≤ w` and the
    three SIMD callbacks satisfy their range-writing contracts, `run_seq_aarch64_ladder` terminates
    cleanly without underflow, preserves buffer length, returns `done ≤ seg_out.length` with
    progress bounds `out'.length - done < 11` (and `< 4` whenever `overlap_tail = true` and
    `11 ≤ out'.length`), and fills every prefix index `j < done` with `spec j` (with zero gaps
    across overlapping tails). -/
theorem run_seq_aarch64_ladder_exact
    {T1 T2 T3 : Type _} {OUT : Usize}
    (fn1 : FnMutWithRow OUT T1 (Usize × Usize × Slice (Std.Array U8 OUT)) Bool)
    (fn2 : FnMutWithRow OUT T2 (Usize × Usize × Slice (Std.Array U8 OUT)) Bool)
    (fn3 : FnMutWithRow OUT T3 (Usize × Usize × Slice (Std.Array U8 OUT)) Unit)
    (seg_out : Slice (Std.Array U8 OUT)) (platform : platform.Platform)
    (hybrid_spec : Option (Usize × Usize)) (overlap_tail : Bool)
    (sme2_overlap_min hybrid_overlap_min : Usize)
    (st1 : T1) (st2 : T2) (st3 : T3)
    (spec : Nat → Std.Array U8 OUT) (Inv1 : T1 → Prop) (Inv2 : T2 → Prop) (Inv3 : T3 → Prop)
    (hw_ge11 : ∀ w min_g, hybrid_spec = some (w, min_g) → 11 ≤ w.val)
    (hinv1 : Inv1 st1) (hinv2 : Inv2 st2) (hinv3 : Inv3 st3)
    (hcall1 : ∀ w min_g, hybrid_spec = some (w, min_g) →
      ∀ (st : T1) (off g : Usize) (buf : Slice (Std.Array U8 OUT)),
        Inv1 st → off.val + g.val * w.val ≤ buf.val.length →
        ∃ (ran : Bool) (st' : T1) (buf' : Slice (Std.Array U8 OUT)),
          fn1.call_mut st (off, g, buf) = ok (ran, st', buf') ∧ Inv1 st' ∧
          (if ran then WritesRange spec buf buf' off.val g.val w.val else buf' = buf))
    (hcall2 : ∀ (st : T2) (off g : Usize) (buf : Slice (Std.Array U8 OUT)),
      Inv2 st → 0 < g.val → off.val + g.val * 16 ≤ buf.val.length →
      ∃ (ran : Bool) (st' : T2) (buf' : Slice (Std.Array U8 OUT)),
        fn2.call_mut st (off, g, buf) = ok (ran, st', buf') ∧ Inv2 st' ∧
        (if ran then WritesRange spec buf buf' off.val g.val 16 else buf' = buf))
    (hcall3 : ∀ (st : T3) (off g : Usize) (buf : Slice (Std.Array U8 OUT)),
      Inv3 st → 0 < g.val → off.val + g.val * 11 ≤ buf.val.length →
      ∃ (st' : T3) (buf' : Slice (Std.Array U8 OUT)),
        fn3.call_mut st (off, g, buf) = ok ((), st', buf') ∧ Inv3 st' ∧
        WritesRange spec buf buf' off.val g.val 11) :
    ∃ (done : Usize) (out' : Slice (Std.Array U8 OUT)),
      ffi_tweak.run_seq_aarch64_ladder fn1 fn2 fn3 seg_out platform hybrid_spec
        overlap_tail sme2_overlap_min hybrid_overlap_min st1 st2 st3 = ok (done, out') ∧
      out'.val.length = seg_out.val.length ∧
      ∃ (hd : done.val ≤ out'.val.length),
        out'.val.length - done.val < 11 ∧
        (overlap_tail = true → 11 ≤ out'.val.length → out'.val.length - done.val < 4) ∧
        ∀ j : Nat, (hj : j < done.val) → out'.val[j]'(Nat.lt_of_lt_of_le hj hd) = spec j := by
  have h0u : (0#usize).val = 0 := rfl
  have h1u : (1#usize).val = 1 := rfl
  have h16 : (16#usize).val = 16 := rfl
  have hlen_eq : (Slice.len seg_out).val = seg_out.val.length := by simp [Slice.len]
  have hlen_max : seg_out.val.length ≤ UScalar.max .Usize := by
    have := seg_out.property
    rw [Usize.max, UScalar.max, Usize.numBits, UScalarTy.Usize_numBits_eq] at *; exact this
  have hmul_b : ∀ a b : Usize, a.val * b.val ≤ UScalar.max .Usize →
      ∃ c : Usize, (a * b = ok c ∧ Std.lift (Std.Usize.wrapping_mul a b) = ok c) ∧ c.val = a.val * b.val := by
    intro a b h; obtain ⟨c, hc, hv⟩ := mul_usize_both a b h; exact ⟨c, ⟨hc.1, by rw [hc.2.1]; exact hc.2.2⟩, hv⟩
  have hadd_b : ∀ a b : Usize, a.val + b.val ≤ UScalar.max .Usize →
      ∃ c : Usize, (a + b = ok c ∧ Std.lift (Std.Usize.wrapping_add a b) = ok c) ∧ c.val = a.val + b.val := by
    intro a b h; obtain ⟨c, hc, hv⟩ := add_usize_both a b h; exact ⟨c, ⟨hc.1, by rw [hc.2.1]; exact hc.2.2⟩, hv⟩
  have hsub_b : ∀ a b : Usize, b.val ≤ a.val →
      ∃ c : Usize, (a - b = ok c ∧ Std.lift (Std.Usize.wrapping_sub a b) = ok c) ∧ c.val = a.val - b.val := by
    intro a b h; obtain ⟨c, hc, hv⟩ := sub_usize_both a b h; exact ⟨c, ⟨hc.1, by rw [hc.2.1]; exact hc.2.2⟩, hv⟩
  have finish_neon : ∀ (seg : Slice (Std.Array U8 OUT)) (done : Usize) (rem_u : Usize),
      (hlen_s : (Slice.len seg_out).val = seg.val.length) →
      (hdone_le : done.val ≤ seg.val.length) →
      (done.val = 0 ∨ 11 ≤ done.val) →
      (∀ j : Nat, (hj : j < done.val) → seg.val[j]'(Nat.lt_of_lt_of_le hj hdone_le) = spec j) →
      rem_u.val = (Slice.len seg_out).val - done.val →
      ∀ (mulU addU subU : Usize → Usize → Result Usize),
        (∀ a b : Usize, a.val * b.val ≤ UScalar.max .Usize → ∃ c : Usize, mulU a b = ok c ∧ c.val = a.val * b.val) →
        (∀ a b : Usize, a.val + b.val ≤ UScalar.max .Usize → ∃ c : Usize, addU a b = ok c ∧ c.val = a.val + b.val) →
        (∀ a b : Usize, b.val ≤ a.val → ∃ c : Usize, subU a b = ok c ∧ c.val = a.val - b.val) →
        ∃ (done_f : Usize) (out' : Slice (Std.Array U8 OUT)),
          (do
            let g11 ← rem_u / 11#usize
            let (seg_out3, run_neon_111, done3) ←
              if g11 > 0#usize
              then do
                let (_, run_neon_112, seg_out4) ← fn3.call_mut st3 (done, g11, seg)
                let i1 ← mulU g11 11#usize
                let done4 ← addU done i1
                ok (seg_out4, run_neon_112, done4)
              else ok (seg, st3, done)
            if overlap_tail
            then
              if done3 > 0#usize
              then
                let i1 ← subU (Slice.len seg_out) done3
                if i1 >= 4#usize
                then
                  let i2 ← subU (Slice.len seg_out) 11#usize
                  let (_, _, seg_out4) ← fn3.call_mut run_neon_111 (i2, 1#usize, seg_out3)
                  ok (Slice.len seg_out, seg_out4)
                else ok (done3, seg_out3)
              else ok (done3, seg_out3)
            else ok (done3, seg_out3)) = ok (done_f, out') ∧
          out'.val.length = seg_out.val.length ∧
          ∃ (hd : done_f.val ≤ out'.val.length),
            out'.val.length - done_f.val < 11 ∧
            (overlap_tail = true → 11 ≤ out'.val.length → out'.val.length - done_f.val < 4) ∧
            ∀ j : Nat, (hj : j < done_f.val) → out'.val[j]'(Nat.lt_of_lt_of_le hj hd) = spec j := by
    intro seg done rem_u hls hdl hdg hpr hrv mU aU sU hm ha hs
    obtain ⟨df, out', heq, hol, hdl', hrem11, hrem4, hpr'⟩ :=
      neon_tail_phase mU aU sU hm ha hs fn3 spec Inv3 hcall3 seg (Slice.len seg_out) done
        overlap_tail st3 hls hdl hdg hinv3 hpr rem_u hrv
    exact ⟨df, out', heq, by omega, hdl', hrem11, hrem4, hpr'⟩
  cases platform with
  | NEON =>
    obtain ⟨r0, hr0, hr0v⟩ := sub_usize_both (Slice.len seg_out) 0#usize (by omega)
    unfold ffi_tweak.run_seq_aarch64_ladder
    simp only [bind_ok, hr0]
    first
    | exact finish_neon seg_out 0#usize r0 hlen_eq (by omega) (Or.inl h0u) (fun j hj => by omega)
        (by rw [hr0v, h0u]) (· * ·) (· + ·) (· - ·)
        (fun a b h => by obtain ⟨c, hc, hv⟩ := hmul_b a b h; exact ⟨c, hc.1, hv⟩)
        (fun a b h => by obtain ⟨c, hc, hv⟩ := hadd_b a b h; exact ⟨c, hc.1, hv⟩)
        (fun a b h => by obtain ⟨c, hc, hv⟩ := hsub_b a b h; exact ⟨c, hc.1, hv⟩)
    | exact finish_neon seg_out 0#usize r0 hlen_eq (by omega) (Or.inl h0u) (fun j hj => by omega)
        (by rw [hr0v, h0u])
        (fun a b => Std.lift (Std.Usize.wrapping_mul a b))
        (fun a b => Std.lift (Std.Usize.wrapping_add a b))
        (fun a b => Std.lift (Std.Usize.wrapping_sub a b))
        (fun a b h => by obtain ⟨c, hc, hv⟩ := hmul_b a b h; exact ⟨c, hc.2, hv⟩)
        (fun a b h => by obtain ⟨c, hc, hv⟩ := hadd_b a b h; exact ⟨c, hc.2, hv⟩)
        (fun a b h => by obtain ⟨c, hc, hv⟩ := hsub_b a b h; exact ⟨c, hc.2, hv⟩)
  | SME2 =>
    have hfinish_both : ∀ (seg : Slice (Std.Array U8 OUT)) (done : Usize) (rem_u : Usize),
        (hlen_s : (Slice.len seg_out).val = seg.val.length) →
        (hdone_le : done.val ≤ seg.val.length) →
        (done.val = 0 ∨ 11 ≤ done.val) →
        (∀ j : Nat, (hj : j < done.val) → seg.val[j]'(Nat.lt_of_lt_of_le hj hdone_le) = spec j) →
        rem_u.val = (Slice.len seg_out).val - done.val →
        (∃ (done_f : Usize) (out' : Slice (Std.Array U8 OUT)),
          (do
            let g11 ← rem_u / 11#usize
            let (seg_out3, run_neon_111, done3) ←
              if g11 > 0#usize then do
                let (_, run_neon_112, seg_out4) ← fn3.call_mut st3 (done, g11, seg)
                let i1 ← g11 * 11#usize
                let done4 ← done + i1
                ok (seg_out4, run_neon_112, done4)
              else ok (seg, st3, done)
            if overlap_tail then
              if done3 > 0#usize then
                let i1 ← (Slice.len seg_out) - done3
                if i1 >= 4#usize then
                  let i2 ← (Slice.len seg_out) - 11#usize
                  let (_, _, seg_out4) ← fn3.call_mut run_neon_111 (i2, 1#usize, seg_out3)
                  ok (Slice.len seg_out, seg_out4)
                else ok (done3, seg_out3)
              else ok (done3, seg_out3)
            else ok (done3, seg_out3)) = ok (done_f, out') ∧
          out'.val.length = seg_out.val.length ∧
          ∃ (hd : done_f.val ≤ out'.val.length),
            out'.val.length - done_f.val < 11 ∧
            (overlap_tail = true → 11 ≤ out'.val.length → out'.val.length - done_f.val < 4) ∧
            ∀ j : Nat, (hj : j < done_f.val) → out'.val[j]'(Nat.lt_of_lt_of_le hj hd) = spec j) ∧
        (∃ (done_f : Usize) (out' : Slice (Std.Array U8 OUT)),
          (do
            let g11 ← rem_u / 11#usize
            let (seg_out3, run_neon_111, done3) ←
              if g11 > 0#usize then do
                let (_, run_neon_112, seg_out4) ← fn3.call_mut st3 (done, g11, seg)
                ok (seg_out4, run_neon_112, Std.Usize.wrapping_add done (Std.Usize.wrapping_mul g11 11#usize))
              else ok (seg, st3, done)
            if overlap_tail then
              if done3 > 0#usize then
                if Std.Usize.wrapping_sub (Slice.len seg_out) done3 >= 4#usize then
                  let (_, _, seg_out4) ← fn3.call_mut run_neon_111 (Std.Usize.wrapping_sub (Slice.len seg_out) 11#usize, 1#usize, seg_out3)
                  ok (Slice.len seg_out, seg_out4)
                else ok (done3, seg_out3)
              else ok (done3, seg_out3)
            else ok (done3, seg_out3)) = ok (done_f, out') ∧
          out'.val.length = seg_out.val.length ∧
          ∃ (hd : done_f.val ≤ out'.val.length),
            out'.val.length - done_f.val < 11 ∧
            (overlap_tail = true → 11 ≤ out'.val.length → out'.val.length - done_f.val < 4) ∧
            ∀ j : Nat, (hj : j < done_f.val) → out'.val[j]'(Nat.lt_of_lt_of_le hj hd) = spec j) := by
      intro seg done rem_u hls hdl hdg hpr hrv
      refine ⟨finish_neon seg done rem_u hls hdl hdg hpr hrv (· * ·) (· + ·) (· - ·)
                (fun a b h => by obtain ⟨c, hc, hv⟩ := hmul_b a b h; exact ⟨c, hc.1, hv⟩)
                (fun a b h => by obtain ⟨c, hc, hv⟩ := hadd_b a b h; exact ⟨c, hc.1, hv⟩)
                (fun a b h => by obtain ⟨c, hc, hv⟩ := hsub_b a b h; exact ⟨c, hc.1, hv⟩),
              (by
                obtain ⟨df, out', heq, hol, hd, hr11, hr4, hpr⟩ :=
                  finish_neon seg done rem_u hls hdl hdg hpr hrv
                    (fun a b => ok (Std.Usize.wrapping_mul a b))
                    (fun a b => ok (Std.Usize.wrapping_add a b))
                    (fun a b => ok (Std.Usize.wrapping_sub a b))
                    (fun a b h => by obtain ⟨c, hc, hv⟩ := hmul_b a b h; exact ⟨c, hc.2, hv⟩)
                    (fun a b h => by obtain ⟨c, hc, hv⟩ := hadd_b a b h; exact ⟨c, hc.2, hv⟩)
                    (fun a b h => by obtain ⟨c, hc, hv⟩ := hsub_b a b h; exact ⟨c, hc.2, hv⟩)
                exact ⟨df, out', by simpa only [bind_ok] using heq, hol, hd, hr11, hr4, hpr⟩)⟩
    have hphase1_step : ∀ (hs_opt : Option (Usize × Usize)),
        (∀ w min_g, hs_opt = some (w, min_g) → 11 ≤ w.val) →
        (∀ w min_g, hs_opt = some (w, min_g) →
          ∀ (st : T1) (off g : Usize) (buf : Slice (Std.Array U8 OUT)),
            Inv1 st → off.val + g.val * w.val ≤ buf.val.length →
            ∃ (ran : Bool) (st' : T1) (buf' : Slice (Std.Array U8 OUT)),
              fn1.call_mut st (off, g, buf) = ok (ran, st', buf') ∧ Inv1 st' ∧
              (if ran then WritesRange spec buf buf' off.val g.val w.val else buf' = buf)) →
        ∃ (seg1 : Slice (Std.Array U8 OUT)) (done1 : Usize) (hyb_ran : Bool),
        (Option.casesOn hs_opt
          (ok (seg_out, 0#usize, false))
          (fun p => do
           let (w, min_g) := p
           let i ← (Slice.len seg_out) - 0#usize
           let g ← i / w
           if g >= min_g then do
             let (b1, _, seg_out2) ← fn1.call_mut st1 (0#usize, g, seg_out)
             let i1 ← if b1 then do let i2 ← g * w; 0#usize + i2 else ok 0#usize
             ok (seg_out2, i1, b1)
           else ok (seg_out, 0#usize, false))) = ok (seg1, done1, hyb_ran) ∧
        (Option.casesOn hs_opt
          (ok (seg_out, 0#usize, false))
          (fun p => do
           let (w, min_g) := p
           let g ← Std.Usize.wrapping_sub (Slice.len seg_out) 0#usize / w
           if g >= min_g then do
             let (b1, _, seg_out2) ← fn1.call_mut st1 (0#usize, g, seg_out)
             let i1 ← if b1 then ok (Std.Usize.wrapping_add 0#usize (Std.Usize.wrapping_mul g w)) else ok 0#usize
             ok (seg_out2, i1, b1)
           else ok (seg_out, 0#usize, false))) = ok (seg1, done1, hyb_ran) ∧
        seg1.val.length = seg_out.val.length ∧
        ∃ (hd1 : done1.val ≤ seg1.val.length),
          (done1.val = 0 ∨ 11 ≤ done1.val) ∧
          (∀ j : Nat, (hj : j < done1.val) → seg1.val[j]'(Nat.lt_of_lt_of_le hj hd1) = spec j) := by
      intro hs_opt hw_g hc1
      cases hs_opt with
      | none =>
        exact ⟨seg_out, 0#usize, false, rfl, rfl, rfl, by omega, Or.inl h0u, fun j hj => by omega⟩
      | some p =>
        rcases p with ⟨w, min_g⟩
        have hw11 : 11 ≤ w.val := hw_g w min_g rfl
        obtain ⟨r0, hr0, hr0v⟩ := sub_usize_both (Slice.len seg_out) 0#usize (by omega)
        obtain ⟨g, hg, hgv⟩ := div_usize_ok r0 w (by omega)
        have hgw_le : g.val * w.val ≤ seg_out.val.length := by
          rw [hgv, hr0v, hlen_eq, h0u, Nat.sub_zero]; exact Nat.div_mul_le_self _ _
        by_cases hge : g >= min_g
        · obtain ⟨b1, _, seg2, hcall1_eq, _, hwr1⟩ := hc1 w min_g rfl st1 0#usize g seg_out hinv1 (by omega)
          cases b1 with
          | false =>
            rw [hwr1] at hcall1_eq
            refine ⟨seg_out, 0#usize, false, ?_, ?_, rfl, by omega, Or.inl h0u, fun j hj => by omega⟩ <;>
              simp only [uncurry_apply_pair, hr0, hg, hge, ↓reduceIte, hcall1_eq, bind_ok, Bool.false_eq_true, Std.lift]
          | true =>
            obtain ⟨gw, hgw, hgwv⟩ := mul_usize_both g w (by omega)
            obtain ⟨d1, hd1, hd1v⟩ := add_usize_both 0#usize gw (by omega)
            have hd1_le : d1.val ≤ seg2.val.length := by rw [hwr1.len_eq, hd1v, h0u, hgwv]; omega
            have hd1_ge : d1.val = 0 ∨ 11 ≤ d1.val := by
              by_cases hg0 : g.val = 0
              · left; rw [hd1v, h0u, hgwv, hg0]; simp
              · right; have : 1 * 11 ≤ g.val * w.val := Nat.mul_le_mul (by omega) hw11; omega
            refine ⟨seg2, d1, true, ?_, ?_, hwr1.len_eq, hd1_le, hd1_ge, ?_⟩
            · simp only [uncurry_apply_pair, hr0, hg, hge, ↓reduceIte, hcall1_eq, bind_ok, hgw, hd1]
            · simp only [uncurry_apply_pair, hr0, hg, hge, ↓reduceIte, hcall1_eq, bind_ok, hgw, hd1, Std.lift]
            · intro j hj
              exact hwr1.range_eq j (Nat.lt_of_lt_of_le hj hd1_le) (by omega) (by rw [hd1v, h0u, hgwv] at hj; omega)
        · refine ⟨seg_out, 0#usize, false, ?_, ?_, rfl, by omega, Or.inl h0u, fun j hj => by omega⟩ <;>
            simp only [uncurry_apply_pair, hr0, hg, hge, ↓reduceIte, bind_ok, Std.lift]
    obtain ⟨seg1, done1, hyb_ran, hp1_dev, hp1_rel, hlen1, hle1, hge1, hpre1⟩ := hphase1_step hybrid_spec hw_ge11 hcall1
    obtain ⟨r1, hr1, hr1v⟩ := sub_usize_both (Slice.len seg_out) done1 (by omega)
    obtain ⟨g16, hg16, hg16v⟩ := div_usize_ok r1 16#usize (by omega)
    have hphase2_step : ∃ (seg2 : Slice (Std.Array U8 OUT)) (st2' : T2) (done2 : Usize),
        (if g16 > 0#usize then do
           let (b1, run_sme2_162, seg_out3) ← fn2.call_mut st2 (done1, g16, seg1)
           let i1 ← if b1 then do let i2 ← g16 * 16#usize; done1 + i2 else ok done1
           ok (seg_out3, run_sme2_162, i1)
         else ok (seg1, st2, done1)) = ok (seg2, st2', done2) ∧
        (if g16 > 0#usize then do
           let (b1, run_sme2_162, seg_out3) ← fn2.call_mut st2 (done1, g16, seg1)
           let i1 ← if b1 then ok (Std.Usize.wrapping_add done1 (Std.Usize.wrapping_mul g16 16#usize)) else ok done1
           ok (seg_out3, run_sme2_162, i1)
         else ok (seg1, st2, done1)) = ok (seg2, st2', done2) ∧
        Inv2 st2' ∧ seg2.val.length = seg_out.val.length ∧
        ∃ (hd2 : done2.val ≤ seg2.val.length),
          (done2.val = 0 ∨ 11 ≤ done2.val) ∧
          (∀ j : Nat, (hj : j < done2.val) → seg2.val[j]'(Nat.lt_of_lt_of_le hj hd2) = spec j) := by
      by_cases hg16pos : g16 > 0#usize
      · have hgpos : 0 < g16.val := by have : (0#usize).val < g16.val := hg16pos; omega
        have hmul16 : g16.val * 16 ≤ seg1.val.length - done1.val := by
          rw [hg16v, hr1v, h16, hlen_eq, hlen1]; exact Nat.div_mul_le_self _ 16
        obtain ⟨b1, st2', seg3, hc2, hinv2', hwr2⟩ := hcall2 st2 done1 g16 seg1 hinv2 hgpos (by omega)
        cases b1 with
        | false =>
          rw [hwr2] at hc2
          refine ⟨seg1, st2', done1, ?_, ?_, hinv2', hlen1, hle1, hge1, hpre1⟩ <;>
            simp only [hg16pos, ↓reduceIte, hc2, bind_ok, uncurry_apply_pair, Bool.false_eq_true]
        | true =>
          obtain ⟨m16, hm16, hm16v⟩ := mul_usize_both g16 16#usize (by rw [h16]; omega)
          obtain ⟨d2, hd2, hd2v⟩ := add_usize_both done1 m16 (by rw [hm16v, h16]; omega)
          have hlen3 : seg3.val.length = seg_out.val.length := by rw [hwr2.len_eq, hlen1]
          have hd2_le : d2.val ≤ seg3.val.length := by rw [hd2v, hm16v, h16]; omega
          refine ⟨seg3, st2', d2, ?_, ?_, hinv2', hlen3, hd2_le, Or.inr (by rw [hd2v, hm16v, h16]; omega), ?_⟩
          · simp only [hg16pos, ↓reduceIte, hc2, bind_ok, uncurry_apply_pair, hm16, hd2]
          · simp only [hg16pos, ↓reduceIte, hc2, bind_ok, uncurry_apply_pair, hm16, hd2, Std.lift]
          · intro j hj
            exact prefix_after_writes hle1 hpre1 hwr2 (Nat.le_refl _) j (by rw [hm16v, h16] at hd2v; omega) (Nat.lt_of_lt_of_le hj hd2_le)
      · refine ⟨seg1, st2, done1, ?_, ?_, hinv2, hlen1, hle1, hge1, hpre1⟩ <;> simp only [hg16pos, ↓reduceIte]
    obtain ⟨seg2, st2', done2, hp2_dev, hp2_rel, hinv2', hlen2, hle2, hge2, hpre2⟩ := hphase2_step
    clear hw_ge11 hcall1 hphase1_step
    unfold ffi_tweak.run_seq_aarch64_ladder
    cases hybrid_spec <;> (
      dsimp only at hp1_dev hp1_rel ⊢
      simp only [bind_ok, ↓reduceIte, hp1_dev, hp1_rel, uncurry_apply_pair, hr1, hg16, Std.lift, hp2_dev, hp2_rel]
      by_cases hd16 : done2 >= 16#usize
      · have hd16v : 16 ≤ done2.val := by have : (16#usize).val ≤ done2.val := hd16; omega
        obtain ⟨rem_u, hrem_u, hrem_uv⟩ := sub_usize_both (Slice.len seg_out) done2 (by omega)
        simp only [hd16, ↓reduceIte, hrem_u, bind_ok, Std.lift]
        by_cases hrem0 : rem_u = 0#usize
        · have hrem0v : rem_u.val = 0 := by rw [hrem0]; rfl
          have hd_end : (Slice.len seg_out).val ≤ seg2.val.length := by omega
          refine ⟨Slice.len seg_out, seg2, ?_, hlen2, hd_end, by omega, fun _ _ => by omega, fun j hj => hpre2 j (by omega)⟩
          simp only [hrem0, ↓reduceIte]
        · simp only [hrem0, ↓reduceIte]
          by_cases hrem16 : rem_u < 16#usize
          · have hrem16v : rem_u.val < 16 := by have : rem_u.val < (16#usize).val := hrem16; omega
            simp only [hrem16, ↓reduceIte]
            let min_ov := if hyb_ran then hybrid_overlap_min else sme2_overlap_min
            have hmin_ov : (if hyb_ran then ok hybrid_overlap_min else ok sme2_overlap_min) = ok min_ov := by
              cases hyb_ran <;> rfl
            simp only [hmin_ov, bind_ok]
            by_cases hge_ov : rem_u >= min_ov
            · obtain ⟨ov16, hov16, hov16v⟩ := sub_usize_both (Slice.len seg_out) 16#usize (by omega)
              obtain ⟨b1, _, seg3, hc2_ov, _, hwr2_ov⟩ :=
                hcall2 st2' ov16 1#usize seg2 hinv2' (by omega) (by rw [hov16v, h16, h1u]; omega)
              simp only [hge_ov, ↓reduceIte, hov16, hc2_ov, bind_ok, uncurry_apply_pair, Std.lift]
              cases b1 with
              | true =>
                have hlen3 : seg3.val.length = seg_out.val.length := by rw [hwr2_ov.len_eq, hlen2]
                have hd3 : (Slice.len seg_out).val ≤ seg3.val.length := by omega
                refine ⟨Slice.len seg_out, seg3, ?_, hlen3, hd3, by omega, fun _ _ => by omega, ?_⟩
                · simp only [↓reduceIte]
                · intro j hj
                  exact prefix_after_writes hle2 hpre2 hwr2_ov (by omega) j (by rw [hov16v, h16, h1u]; omega) (Nat.lt_of_lt_of_le hj hd3)
              | false =>
                rw [hwr2_ov]
                have hnotlt : ¬ (rem_u < min_ov) := by
                  change ¬ (rem_u.val < min_ov.val); have : min_ov.val ≤ rem_u.val := hge_ov; omega
                simp only [Bool.false_eq_true, ↓reduceIte]
                cases hyb_ran <;> simp only [hnotlt, Bool.false_eq_true, ↓reduceIte, bind_ok, hrem_u, Std.lift] <;>
                  first | exact (hfinish_both seg2 done2 rem_u (by omega) hle2 hge2 hpre2 hrem_uv).1
                        | exact (hfinish_both seg2 done2 rem_u (by omega) hle2 hge2 hpre2 hrem_uv).2
            · simp only [hge_ov, ↓reduceIte]
              cases hyb_ran with
              | true =>
                have hlt_ov : rem_u < min_ov := by
                  change rem_u.val < min_ov.val; have : ¬ (min_ov.val ≤ rem_u.val) := hge_ov; omega
                simp only [hlt_ov, ↓reduceIte]
                by_cases hpad : hybrid_overlap_min <= ffi_packed.NEON_TWEAK_PAD_MIN
                · have hpad_lt4 : rem_u.val < 4 := by
                    have h1 : rem_u.val < hybrid_overlap_min.val := by
                      have : ¬ (min_ov.val ≤ rem_u.val) := hge_ov; simpa [min_ov] using this
                    have h2 : hybrid_overlap_min.val ≤ ffi_packed.NEON_TWEAK_PAD_MIN.val := hpad
                    have h3 : ffi_packed.NEON_TWEAK_PAD_MIN.val = 3 := by
                      rw [ffi_packed.NEON_TWEAK_PAD_MIN]; rfl
                    omega
                  refine ⟨done2, seg2, ?_, hlen2, hle2, by omega, fun _ _ => by omega, hpre2⟩
                  simp only [hpad, ↓reduceIte]
                · simp only [hpad, ↓reduceIte, hrem_u, bind_ok, Std.lift]
                  first | exact (hfinish_both seg2 done2 rem_u (by omega) hle2 hge2 hpre2 hrem_uv).1
                        | exact (hfinish_both seg2 done2 rem_u (by omega) hle2 hge2 hpre2 hrem_uv).2
              | false =>
                simp only [Bool.false_eq_true, ↓reduceIte, hrem_u, bind_ok, Std.lift]
                first | exact (hfinish_both seg2 done2 rem_u (by omega) hle2 hge2 hpre2 hrem_uv).1
                      | exact (hfinish_both seg2 done2 rem_u (by omega) hle2 hge2 hpre2 hrem_uv).2
          · simp only [hrem16, ↓reduceIte, hrem_u, bind_ok, Std.lift]
            first | exact (hfinish_both seg2 done2 rem_u (by omega) hle2 hge2 hpre2 hrem_uv).1
                  | exact (hfinish_both seg2 done2 rem_u (by omega) hle2 hge2 hpre2 hrem_uv).2
      · obtain ⟨r2, hr2, hr2v⟩ := sub_usize_both (Slice.len seg_out) done2 (by omega)
        simp only [hd16, ↓reduceIte, hr2, bind_ok, Std.lift]
        first | exact (hfinish_both seg2 done2 r2 (by omega) hle2 hge2 hpre2 hr2v).1
              | exact (hfinish_both seg2 done2 r2 (by omega) hle2 hge2 hpre2 hr2v).2)

end RangeVerify
