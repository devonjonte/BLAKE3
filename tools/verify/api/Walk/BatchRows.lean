import Walk.NeonPlan
import Root.Parent

/-! Pure Lean 4 proofs of `PlatformKernels::parents` and `PlatformKernels::chunks`
    (`Walk.Batches.parents` and `Walk.Batches.chunks`), covering both NEON and SME2
    dispatch paths (including `sme2::hash_block_run`, `sme2::hash_chunks_run`,
    `compress_parents_parallel`, `compress_chunks_tail`, `ChunkState` partial-chunk
    compression under `OneBlock.C1` + `Leaves.compress_blocks`, and
    `compress_chunks_parallel`). -/

open Aeneas Aeneas.Std Result actual_api Checked OneBlock
namespace Walk

/-! ### Small arithmetic and slice helpers -/

theorem u32ShlStep (x : U32) (s : U32) (hs : s.val < 32) :
    (x <<< s = ok (U32.wrapping_shl x s)) ∧
      (Std.lift (U32.wrapping_shl x s) = ok (U32.wrapping_shl x s)) := by
  refine ⟨?_, rfl⟩
  obtain ⟨z, hz, _, hbv⟩ := Checked.succeeds (UScalar.ShiftLeft_spec x s _ hs rfl)
  rw [hz]; congr 1; apply UScalar.eq_of_val_eq
  change (z.bv).toNat = ((U32.wrapping_shl x s).bv).toNat
  rw [U32.wrapping_shl_bv_eq, Nat.mod_eq_of_lt hs, hbv]; rfl

theorem u8Add (x y : U8) (h : x.val + y.val ≤ U8.max) :
    ∃ z : U8, (x + y = ok z ∧ U8.wrapping_add x y = z ∧ Std.lift z = ok z) ∧ z.val = x.val + y.val := by
  obtain ⟨z, hz, hv⟩ := Checked.succeeds (U8.add_spec h)
  refine ⟨z, ⟨hz, ?_, rfl⟩, hv⟩
  apply UScalar.eq_of_val_eq
  rw [U8.wrapping_add_val_eq, ← hv, UScalar.size]; exact Nat.mod_eq_of_lt z.hBounds

theorem uDiv (x y : Usize) (hy : 0 < y.val) :
    ∃ z : Usize, x / y = ok z ∧ z.val = x.val / y.val :=
  UScalar.div_spec (x := x) (y := y) (by omega)

theorem uRem (x y : Usize) (hy : 0 < y.val) :
    ∃ z : Usize, x % y = ok z ∧ z.val = x.val % y.val :=
  Checked.succeeds (UScalar.rem_spec (x := x) (y := y) (by omega))

theorem u8TryFromUsize (x : Usize) (hx : x.val ≤ 255) :
    ∃ z : U8, U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from x = ok (.Ok z) ∧
      z.val = x.val := by
  have hle : x.val ≤ UScalar.max .U8 := by rw [UScalar.max, UScalarTy.U8_numBits_eq]; omega
  refine ⟨UScalar.cast .U8 x, ?_, ?_⟩
  · simp only [U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from, core.num.tryFromUScalar,
      hle, ↓reduceIte]
  · rw [UScalar.cast_val_eq, UScalarTy.U8_numBits_eq]; exact Nat.mod_eq_of_lt (by omega)

theorem flags_or_parent (f : U8) :
    (f ||| 4#u8).val.toUInt32 = f.val.toUInt32 ||| Blake3.PARENT := by
  apply UInt32.toNat_inj.mp
  have h (a : U8) : a.val.toUInt32.toNat = a.val := by
    have : a.val < 256 := a.hBounds
    rw [Nat.toUInt32_eq, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  rw [h, UScalar.val_or, UInt32.toNat_or, h]; rfl

theorem flags_or_chunk_end (f : U8) :
    (f ||| 2#u8).val.toUInt32 = f.val.toUInt32 ||| Blake3.CHUNK_END := by
  apply UInt32.toNat_inj.mp
  have h (a : U8) : a.val.toUInt32.toNat = a.val := by
    have : a.val < 256 := a.hBounds
    rw [Nat.toUInt32_eq, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  rw [h, UScalar.val_or, UInt32.toNat_or, h]; rfl

theorem flags_or_start_end (f : U8) :
    (f ||| 1#u8 ||| 2#u8).val.toUInt32 = f.val.toUInt32 ||| Blake3.CHUNK_START ||| Blake3.CHUNK_END := by
  apply UInt32.toNat_inj.mp
  have h (a : U8) : a.val.toUInt32.toNat = a.val := by
    have : a.val < 256 := a.hBounds
    rw [Nat.toUInt32_eq, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  rw [h, UScalar.val_or, UScalar.val_or, UInt32.toNat_or, UInt32.toNat_or, h]; rfl

theorem as_chunks_spec {T : Type} (n : Usize) (s : Slice T) (hn : 0 < n.val) :
    core.slice.Slice.as_chunks n s = ok (Chunks.full n s, Chunks.tail n s) ∧
      (Chunks.full n s).val.length = s.val.length / n.val ∧
      (Chunks.tail n s).val.length = s.val.length % n.val := by
  refine ⟨?_, ?_, ?_⟩
  · simp [core.slice.Slice.as_chunks, show n.val ≠ 0 by omega]
  · simp [Chunks.full]
  · simp [Chunks.tail, Nat.mod_eq_sub_mul_div, Nat.mul_comm]

theorem as_flattened_full_eq {T : Type} (n : Usize) (s : Slice T) (hn : 0 < n.val)
    (hdiv : s.val.length % n.val = 0) :
    (Chunks.full n s).val.flatMap Std.Array.val = s.val := by
  have hlen : ((Chunks.full n s).val.flatMap Std.Array.val).length = s.val.length := by
    rw [flatMap_array_length, Chunks.full, Slice.from_val, List.length_ofFn,
      Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hdiv)]
  apply List.ext_getElem hlen
  intro k hk1 hk2
  have hk_div : k / n.val < s.val.length / n.val := Nat.div_lt_of_lt_mul (by
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hdiv)]; exact hk2)
  have hk_mod : k % n.val < n.val := Nat.mod_lt k hn
  have hget : ∀ (xs : List (Std.Array T n)) (j : Nat)
      (hj : j < (xs.flatMap Std.Array.val).length),
      (xs.flatMap Std.Array.val)[j]'hj =
        (xs[j / n.val]'(by rw [flatMap_array_length] at hj; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hj))).val[j % n.val]'(by
          rw [Std.Array.property]; exact Nat.mod_lt j hn) := by
    intro xs
    induction xs with
    | nil => intro j hj; simp at hj
    | cons a xs ih =>
      intro j hj
      simp only [List.flatMap_cons]
      by_cases hlt : j < n.val
      · have hm0 : j / n.val = 0 := Nat.div_eq_of_lt hlt
        rw [List.getElem_append_left (by rw [a.property]; exact hlt)]
        simp [hm0, Nat.mod_eq_of_lt hlt]
      · have hge : n.val ≤ j := Nat.le_of_not_lt hlt
        have hal : a.val.length = n.val := a.property
        rw [List.getElem_append_right (by rw [hal]; exact hge)]
        have hj' : j - a.val.length < (xs.flatMap Std.Array.val).length := by
          rw [List.flatMap_cons, List.length_append] at hj; omega
        have hdiv_sub : (j - n.val) / n.val + 1 = j / n.val := by
          rw [Nat.div_eq_sub_div hn hge]
        have hmod_sub : (j - n.val) % n.val = j % n.val := (Nat.mod_eq_sub_mod hge).symm
        have hrec := ih (j - n.val) (by simpa [hal] using hj')
        have hj'' : j - n.val < xs.length * n.val := by
          rw [flatMap_array_length] at hj'; rw [hal] at hj'; exact hj'
        have hidx : (a :: xs)[j / n.val]'(by rw [flatMap_array_length] at hj; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hj)) =
            xs[(j - n.val) / n.val]'(Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hj'')) := by
          have : j / n.val = (j - n.val) / n.val + 1 := hdiv_sub.symm
          simp [this]
        simpa [hal, hmod_sub, hidx] using hrec
  rw [hget _ k hk1]
  simp only [Chunks.full, Slice.from_val, List.getElem_ofFn, Chunks.item, Std.Array.from_val,
    List.getElem_take, List.getElem_drop]
  congr 1; rw [Nat.mul_comm, Nat.div_add_mod]

/-! ### Part 1: `sme2::hash_block_run`, `compress_parents_parallel`, and `PlatformKernels::parents` -/

theorem sme2_hash_block_run_spec [leaves : Pending] {host : Runtime} (hl : Leaves host leaves)
    (run : Slice U8) (key : CV) (flags : U8) (out : Slice U8)
    (hdiv : run.val.length % 64 = 0)
    (hout : 32 * (run.val.length / 64) ≤ out.val.length) :
    ∃ (used : Bool) (out' : Slice U8),
      sme2.hash_block_run run key flags out = ok (used, out') ∧
        FlatWrites out out' (parentBlocksFlat key flags (Chunks.full 64#usize run).val) := by
  have hmax := usize_max_ge
  have h32 : OUT_LEN = 32#usize := by unfold OUT_LEN; rfl
  have h16 : sme2.GROUP = 16#usize := by unfold sme2.GROUP; rfl
  have hmin : sme2.BLOCK_RUN_OVERLAP_MIN = 5#usize := by unfold sme2.BLOCK_RUN_OVERLAP_MIN; rfl
  obtain ⟨has, hbl_len, hbey_len⟩ := as_chunks_spec 64#usize run (by rw [lit]; decide)
  rw [lit] at hbl_len hbey_len
  set blocks := Chunks.full 64#usize run
  set beyond := Chunks.tail 64#usize run
  have hbey_empty : core.slice.Slice.is_empty beyond = ok true := by
    simp [core.slice.Slice.is_empty, beyond, hbey_len, hdiv]
  obtain ⟨cap, hcap_ok, hcap_v⟩ := uDiv out.len OUT_LEN (by rw [h32, lit]; decide)
  have hle_cap : blocks.len ≤ cap := (UScalar.le_equiv ..).mpr (by
    rw [hcap_v, h32, lit]; simp [hbl_len]; omega)
  obtain ⟨fg, hfg_ok, hfg_v⟩ := uDiv blocks.len sme2.GROUP (by rw [h16, lit]; decide)
  obtain ⟨rem, hrem_ok, hrem_v⟩ := uRem blocks.len sme2.GROUP (by rw [h16, lit]; decide)
  rw [h16, lit] at hfg_v hrem_v
  simp only [Slice.len_val, Slice.length] at hfg_v hrem_v
  have hrun_eq : run.val = blocks.val.flatMap Std.Array.val :=
    (as_flattened_full_eq 64#usize run (by rw [lit]; decide) (by simpa [lit] using hdiv)).symm
  rw [sme2.hash_block_run]
  simp only [has, bind_ok, uncurry_apply_pair, hbey_empty, massert, ↓reduceIte, hcap_ok, hle_cap, hfg_ok, hrem_ok]
  -- Evaluate `(tail_rem, out1, done1)` by splitting `fg > 0`
  by_cases hfg_pos : fg > 0#usize
  on_goal 1 =>
    have hfg_gt0 : 0 < fg.val := by simpa [lit] using (UScalar.lt_equiv ..).mp hfg_pos
    set tail_rem := if rem ≥ sme2.BLOCK_RUN_OVERLAP_MIN then rem else 0#usize
    have htr_eq : (if rem ≥ sme2.BLOCK_RUN_OVERLAP_MIN then ok rem else ok 0#usize) = ok tail_rem := by
      by_cases h : rem ≥ sme2.BLOCK_RUN_OVERLAP_MIN <;> simp [tail_rem, h]
    have htr_ok : tail_rem.val = 0 ∨ (5 ≤ tail_rem.val ∧ tail_rem.val < 16) := by
      by_cases h : rem ≥ sme2.BLOCK_RUN_OVERLAP_MIN
      · right
        have hge : 5 ≤ rem.val := by have := (UScalar.le_equiv ..).mp h; rw [hmin, lit] at this; exact this
        simp [tail_rem, h]; omega
      · left; simp [tail_rem, h]
    have hfg_bound : 16 * fg.val + tail_rem.val ≤ blocks.val.length := by
      have : tail_rem.val ≤ rem.val := by by_cases h : rem ≥ sme2.BLOCK_RUN_OVERLAP_MIN <;> simp [tail_rem, h]
      rw [hfg_v, hrem_v] at *; omega
    have hshl := u32ShlStep (UScalar.cast .U32 tail_rem) 12#u32 (by decide)
    have hcast_u32 : ∀ (x : U8), Std.lift (UScalar.cast .U32 x) = ok (UScalar.cast .U32 x) := fun _ => rfl
    have hcast_u32_us : Std.lift (UScalar.cast .U32 tail_rem) = ok (UScalar.cast .U32 tail_rem) := rfl
    have hor_lift : ∀ a b : U32, Std.lift (a ||| b) = ok (a ||| b) := fun _ _ => rfl
    obtain ⟨b1, out2, hk, hkb_t, hkb_f⟩ := hl.sme2_packed64 run blocks.val key flags fg tail_rem out
      hrun_eq hfg_gt0 htr_ok hfg_bound (by omega)
    obtain ⟨fg16, hfg16, hfg16_v⟩ := uMul fg sme2.GROUP (by rw [h16, lit]; have := blocks.property; omega)
    rw [h16, lit] at hfg16_v
    obtain ⟨tot, htot, htot_v⟩ := uAdd fg16 tail_rem (by have := blocks.property; omega)
    rw [hfg16_v] at htot_v
    simp only [hfg_pos, ↓reduceIte, htr_eq, bind_ok, hcast_u32, hcast_u32_us, hshl, hor_lift,
      show (UScalar.cast .U32 flags ||| U32.wrapping_shl (UScalar.cast .U32 tail_rem) 12#u32) =
        sme2Packed64Flags flags tail_rem from rfl,
      sme2.call_sme2_packed64, hk, uncurry_apply_pair]
    cases b1
  on_goal 1 =>
    have hout2_eq : out2 = out := hkb_f rfl
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, hout2_eq, uncurry_apply_pair]
    let out1 := out
    let done1 := 0#usize
    have hdone_le : done1.val ≤ blocks.val.length := by simp [done1]
    have hout1_w : FlatWrites out out1 (parentBlocksFlat key flags (blocks.val.take done1.val)) := by
      simpa [out1, done1, parentBlocksFlat, packFlat] using flatWrites_empty out
  on_goal 2 =>
    have hout2_w : FlatWrites out out2 (parentBlocksFlat key flags (blocks.val.take (16 * fg.val + tail_rem.val))) := hkb_t rfl
    simp only [↓reduceIte, hfg16, htot, bind_ok, uncurry_apply_pair]
    let out1 := out2
    let done1 := tot
    have hdone_le : done1.val ≤ blocks.val.length := by rw [htot_v]; omega
    have hout1_w : FlatWrites out out1 (parentBlocksFlat key flags (blocks.val.take done1.val)) := by
      have hcomm : done1.val = 16 * fg.val + tail_rem.val := by rw [htot_v, Nat.mul_comm]
      rw [hcomm]; exact hout2_w
  on_goal 3 =>
    simp only [hfg_pos, ↓reduceIte, bind_ok, uncurry_apply_pair]
    let out1 := out
    let done1 := 0#usize
    have hdone_le : done1.val ≤ blocks.val.length := by simp [done1]
    have hout1_w : FlatWrites out out1 (parentBlocksFlat key flags (blocks.val.take done1.val)) := by
      simpa [out1, done1, parentBlocksFlat, packFlat] using flatWrites_empty out
  all_goals
    obtain ⟨left, hleft, hleft_v⟩ := uSub blocks.len done1 (by simp; exact hdone_le)
    simp only [Slice.len_val, Slice.length] at hleft_v
    by_cases hlp : left > 0#usize
    · have hlp_v : 0 < left.val := by simpa [lit] using (UScalar.lt_equiv ..).mp hlp
      obtain ⟨rem_bl, hrem_bl, hrem_bl_eq, hrem_bl_len⟩ := sliceIndexRangeFrom blocks done1 hdone_le
      obtain ⟨off, hoff, hoff_v⟩ := uMul done1 OUT_LEN (by rw [h32, lit]; have := out.property; omega)
      simp only [h32, lit] at hoff_v
      obtain ⟨tail_out, tback, htout, htout_v, htout_len, htback⟩ :=
        sliceIndexMutRangeFrom out1 off (by rw [hoff_v, hout1_w.1]; omega)
      obtain ⟨s2, hneon, hneonw⟩ := hash_many_parents_neon_spec hl rem_bl key flags tail_out
        (by rw [htout_len, hout1_w.1, hoff_v, hrem_bl_len]; omega)
      refine ⟨done1 > 0#usize, tback s2, ?_, ?_⟩
      · simp only [out1, done1] at hleft hrem_bl hoff htout hneon ⊢
        simp only [hleft, bind_ok, hlp, ↓reduceIte, hrem_bl, hoff, htout, uncurry_apply_pair, hneon]
      · have hsplit : blocks.val = blocks.val.take done1.val ++ rem_bl.val := by
          rw [hrem_bl_eq, List.take_append_drop]
        have htk : (blocks.val.take done1.val).length = done1.val := by
          rw [List.length_take]; exact Nat.min_eq_left hdone_le
        have hall : parentBlocksFlat key flags blocks.val =
            parentBlocksFlat key flags (blocks.val.take done1.val) ++ parentBlocksFlat key flags rem_bl.val := by
          conv => lhs; rw [hsplit]
          rw [parentBlocksFlat_append]
        rw [hall]
        exact flatWrites_tail out out1 tail_out s2 (tback s2) off.val _ _ hout1_w
          (by rw [parentBlocksFlat_length, htk, hoff_v]; omega) (by rw [hoff_v, hout1_w.1]; omega)
          htout_v hneonw (htback s2)
    · have hl0 : left.val = 0 := by
        have := mt (UScalar.lt_equiv ..).mpr hlp; rw [lit] at this; omega
      have hdone_all : done1.val = blocks.val.length := by omega
      refine ⟨done1 > 0#usize, out1, ?_, ?_⟩
      · simp only [out1, done1] at hleft ⊢
        simp only [hleft, bind_ok, hlp, ↓reduceIte]
      · rw [hdone_all, List.take_length] at hout1_w; exact hout1_w

/-- Relating `as_chunks::<64>` on flattened 32-byte CVs to `Walk.layer`. -/
theorem parentBlockCv_joined (key : CV) (flags : U8) (x y : Words) :
    parentBlockCv key (flags ||| 4#u8) (Top.joined (pack x) (pack y)) =
      (Blake3.parentNode (words key) flags.val.toUInt32 x y).cv := by
  unfold parentBlockCv Blake3.parentNode Blake3.Node.cv
  rw [Top.blockWords, flags_or_parent]

theorem chunks64_packFlat_layer (key : CV) (flags : U8) (xs : List Words) (s : Slice U8)
    (hs : s.val = packFlat xs) :
    parentBlocksFlat key (flags ||| 4#u8) (Chunks.full 64#usize s).val ++
      (Chunks.tail 64#usize s).val =
    packFlat (layer ⟨words key, flags.val.toUInt32⟩ xs) := by
  match xs with
  | [] =>
    have h0 : s.val = [] := by simpa [packFlat] using hs
    have hf : (Chunks.full 64#usize s).val = [] := by
      simp [Chunks.full, h0]
    have ht : (Chunks.tail 64#usize s).val = [] := by
      simp [Chunks.tail, h0]
    simp [hf, ht, parentBlocksFlat, layer, packFlat]
  | [x] =>
    have hlen : s.val.length = 32 := by rw [hs, packFlat_length]; rfl
    have hf : (Chunks.full 64#usize s).val = [] := by
      simp [Chunks.full, hlen]
    have ht : (Chunks.tail 64#usize s).val = (pack x).val := by
      simp [Chunks.tail, hs, packFlat_cons, packFlat_nil]
    simp [hf, ht, parentBlocksFlat, layer, packFlat_cons, packFlat_nil]
  | x :: y :: ys =>
    have hxy : s.val = (Top.joined (pack x) (pack y)).val ++ packFlat ys := by
      rw [hs, packFlat_cons, packFlat_cons, ← List.append_assoc, Top.joined, Std.Array.from_val]
    have hlen_xy : (Top.joined (pack x) (pack y)).val.length = 64 := by
      rw [Std.Array.property, lit]
    have hlen_s : s.val.length = 64 + (packFlat ys).length := by
      rw [hxy, List.length_append, hlen_xy]
    have hsub_fit : (packFlat ys).length ≤ Usize.max := by
      have := s.property; omega
    let s' : Slice U8 := .from (packFlat ys) hsub_fit
    have hdiv : s.val.length / 64 = 1 + s'.val.length / 64 := by
      rw [hlen_s, Slice.from_val]; omega
    have hfull_cons : (Chunks.full 64#usize s).val =
        Top.joined (pack x) (pack y) :: (Chunks.full 64#usize s').val := by
      apply List.ext_getElem
      · simp only [Chunks.full, Slice.from_val, List.length_ofFn, List.length_cons, lit, hdiv]; omega
      · intro i hi1 hi2
        cases i with
        | zero =>
          simp only [Chunks.full, Slice.from_val, List.getElem_ofFn, List.getElem_cons_zero,
            Chunks.item]
          apply array_ext
          simp only [Std.Array.from_val, Nat.zero_mul, List.drop_zero, hxy, lit]
          rw [List.take_left' hlen_xy]
        | succ j =>
          simp only [Chunks.full, Slice.from_val, List.getElem_ofFn, List.getElem_cons_succ,
            Chunks.item]
          apply array_ext
          simp only [Std.Array.from_val, lit, hxy]
          rw [Nat.succ_mul, Nat.add_comm (j * 64) 64, ← List.drop_drop,
            List.drop_left' hlen_xy]
          simp [s']
    have htail_eq : (Chunks.tail 64#usize s).val = (Chunks.tail 64#usize s').val := by
      simp only [Chunks.tail, Slice.from_val, lit, hdiv]
      rw [Nat.add_mul, Nat.one_mul, hxy, ← List.drop_drop, List.drop_left' hlen_xy]
      simp [s']
    rw [hfull_cons, htail_eq, parentBlocksFlat, List.map_cons, packFlat_cons, List.append_assoc]
    rw [parentBlockCv_joined, layer, packFlat_cons]
    congr 1
    exact chunks64_packFlat_layer key flags ys s' (by simp [s'])
termination_by xs.length

theorem compress_parents_parallel_spec [leaves : Pending] {host : Runtime} (hl : Leaves host leaves)
    (xs : List Words) (s : Slice U8) (key : CV) (flags : U8) (plat : platform.Platform) (out : Slice U8)
    (hs : s.val = packFlat xs)
    (hlo : 2 ≤ xs.length) (hhi : xs.length ≤ 256)
    (hout : 32 * ((xs.length + 1) / 2) ≤ out.val.length) :
    ∃ n out', compress_parents_parallel s key flags plat out = ok (n, out') ∧
      n.val = (xs.length + 1) / 2 ∧
      FlatWrites out out' (packFlat (layer ⟨words key, flags.val.toUInt32⟩ xs)) := by
  have hmax := usize_max_ge
  have h32 : OUT_LEN = 32#usize := by unfold OUT_LEN; rfl
  have hslen : s.val.length = 32 * xs.length := by rw [hs, packFlat_length]
  obtain ⟨lv, hlv_ok, hlv_v⟩ := uRem s.len OUT_LEN (by rw [h32, lit]; decide)
  rw [h32, lit] at hlv_v; simp only [Slice.len_val, Slice.length] at hlv_v
  have hlv0 : lv = 0#usize := UScalar.eq_of_val_eq (by rw [hlv_v, hslen, lit]; omega)
  obtain ⟨nc, hnc_ok, hnc_v⟩ := uDiv s.len OUT_LEN (by rw [h32, lit]; decide)
  rw [h32, lit] at hnc_v; simp only [Slice.len_val, Slice.length] at hnc_v
  have hnc_eq : nc.val = xs.length := by rw [hnc_v, hslen]; omega
  have hmpc : MAX_PARENTS_CHILDREN = ok 256#usize := by
    have h2 : (2#usize : Usize) * 128#usize = ok 256#usize ∧
        Usize.wrapping_mul 2#usize 128#usize = 256#usize ∧ Std.lift 256#usize = ok 256#usize := by
      obtain ⟨z, hz, hv⟩ := uMul 2#usize 128#usize (by rw [lit, lit]; omega)
      have hz256 : z = 256#usize := UScalar.eq_of_val_eq (by rw [hv, lit, lit, lit])
      subst hz256; exact hz
    simp only [MAX_PARENTS_CHILDREN, platform.MAX_SIMD_DEGREE, sme2.DEGREE, h2]
  have hri : core.ops.range.RangeInclusive.new 2#usize 256#usize = ok { start := 2#usize, «end» := 256#usize, exhausted := false } := rfl
  have hcont : core.ops.range.RangeInclusive.contains core.cmp.PartialOrdUsize
      core.cmp.PartialOrdUsize core.cmp.PartialOrdUsize
      { start := 2#usize, «end» := 256#usize, exhausted := false } nc = ok true := by
    unfold core.ops.range.RangeInclusive.contains
    simp [core.cmp.impls.PartialOrdUsize.le, hnc_eq, hlo, hhi]
  obtain ⟨has, hpb_len, hrem_len⟩ := as_chunks_spec 64#usize s (by rw [lit]; decide)
  rw [lit] at hpb_len hrem_len
  set pb := Chunks.full 64#usize s
  set rem := Chunks.tail 64#usize s
  have hpb_val : pb.val.length = xs.length / 2 := by rw [hpb_len, hslen]; omega
  have hrem_val : rem.val.length = if xs.length % 2 = 0 then 0 else 32 := by
    rw [hrem_len, hslen]; split <;> omega
  have hpflag : PARENT = ok 4#u8 := by rw [PARENT]; rfl
  have hlayer_eq := chunks64_packFlat_layer key flags xs s hs
  -- Both NEON and SME2 compute `parentBlocksFlat key (flags ||| 4#u8) pb.val`
  let run_plat : Result (Slice U8) :=
    match plat with
    | platform.Platform.NEON => neon_hybrid.hash_many_parents_neon pb key (flags ||| 4#u8) out
    | platform.Platform.SME2 => do
        let sf ← core.slice.SliceArray.as_flattened pb
        let (_, out2) ← sme2.hash_block_run sf key (flags ||| 4#u8) out
        ok out2
  obtain ⟨out1, hplat_eq, hout1_w⟩ :
      ∃ out1, run_plat = ok out1 ∧
      FlatWrites out out1 (parentBlocksFlat key (flags ||| 4#u8) pb.val) := by
    cases plat with
    | NEON =>
      exact hash_many_parents_neon_spec hl pb key (flags ||| 4#u8) out (by rw [hpb_val]; omega)
    | SME2 =>
      have hflat_len : (pb.val.flatMap Std.Array.val).length = 64 * (xs.length / 2) := by
        rw [flatMap_array_length, hpb_val, lit, Nat.mul_comm]
      have hflat_fit : (pb.val.flatMap Std.Array.val).length ≤ Usize.max := by omega
      have hflat_ok : core.slice.SliceArray.as_flattened pb = ok (.from (pb.val.flatMap Std.Array.val) hflat_fit) := by
        simp only [core.slice.SliceArray.as_flattened, hflat_fit, ↓reduceDIte]
      set sf : Slice U8 := .from (pb.val.flatMap Std.Array.val) hflat_fit
      have hsf_len : sf.val.length = 64 * (xs.length / 2) := by simp [sf, hflat_len]
      have hchunks_sf : (Chunks.full 64#usize sf).val = pb.val := by
        have h1 : (Chunks.full 64#usize sf).val.length = pb.val.length := by
          simp [Chunks.full, hsf_len, hpb_val]
        apply List.ext_getElem h1
        intro i hi1 hi2
        simp only [Chunks.full, Slice.from_val, List.getElem_ofFn, Chunks.item]
        apply array_ext
        have hdrop : (pb.val.flatMap Std.Array.val).drop (i * 64) =
            (pb.val[i]'hi2).val ++ (pb.val.drop (i + 1)).flatMap Std.Array.val := by
          conv => lhs; rw [← List.take_append_drop i pb.val, List.flatMap_append]
          rw [List.drop_left' (by
            rw [flatMap_array_length, List.length_take, Nat.min_eq_left (by omega), lit]),
            List.drop_eq_getElem_cons hi2, List.flatMap_cons]
        simp only [sf, Slice.from_val, Std.Array.from_val, lit]
        rw [hdrop, List.take_left' (by rw [Std.Array.property, lit])]
      obtain ⟨used, out2, hrun, hrunw⟩ := sme2_hash_block_run_spec hl sf key (flags ||| 4#u8) out
        (by rw [hsf_len]; omega) (by rw [hsf_len]; omega)
      refine ⟨out2, ?_, ?_⟩
      · simp only [run_plat, hflat_ok, bind_ok, hrun, uncurry_apply_pair]
      · rw [hchunks_sf] at hrunw; exact hrunw
  dsimp only [run_plat] at hplat_eq
  by_cases heven : xs.length % 2 = 0
  · have hrem_empty : core.slice.Slice.is_empty rem = ok true := by
      simp [core.slice.Slice.is_empty, hrem_val, heven]
    have hrem_nil : rem.val = [] := List.eq_nil_of_length_eq_zero (by simp [hrem_val, heven])
    refine ⟨pb.len, out1, ?_, by simp [hpb_val]; omega, ?_⟩
    · rw [compress_parents_parallel]
      simp only [hlv_ok, bind_ok, hlv0, ↓reduceIte, hnc_ok, hmpc, hri, hcont, massert,
        has, uncurry_apply_pair, hpflag, Std.lift, hrem_empty]
      cases plat <;> simp only [hplat_eq, bind_ok]
    · rw [← hlayer_eq, hrem_nil, List.append_nil]; exact hout1_w
  · have hrem_nonempty : core.slice.Slice.is_empty rem = ok false := by
      simp [core.slice.Slice.is_empty, hrem_val, heven]
    have hrem32 : rem.val.length = 32 := by simp [hrem_val, heven]
    obtain ⟨next, hnext, hnext_v⟩ := uAdd pb.len 1#usize (by simp [hpb_val]; omega)
    simp only [Slice.len_val, Slice.length, lit] at hnext_v
    obtain ⟨lo, hlo, hlo_v⟩ := uMul pb.len OUT_LEN (by rw [h32, lit]; simp [hpb_val]; omega)
    obtain ⟨hi, hhi, hhi_v⟩ := uMul next OUT_LEN (by rw [h32, lit, hnext_v]; omega)
    simp only [h32, lit, Slice.len_val, Slice.length] at hlo_v hhi_v
    obtain ⟨sub, back, hsub, hsub_v, hsub_len, hback⟩ :=
      sliceIndexMutRange out1 lo hi (by omega) (by rw [hout1_w.1]; omega)
    have hcopy : core.slice.Slice.copy_from_slice core.marker.CopyU8 sub rem = ok rem :=
      OneBlock.copy sub rem (by omega)
    refine ⟨next, back rem, ?_, by omega, ?_⟩
    · rw [compress_parents_parallel]
      simp only [hlv_ok, bind_ok, hlv0, ↓reduceIte, hnc_ok, hmpc, hri, hcont, massert,
        has, hpflag, Std.lift, hrem_nonempty, Bool.false_eq_true, hnext, hlo, hhi,
        uncurry_apply_pair]
      cases plat <;> simp only [hplat_eq, bind_ok, hsub, uncurry_apply_pair, hcopy]
    · rw [← hlayer_eq]
      have hsub_w : FlatWrites sub rem rem.val := by
        refine ⟨by omega, by omega, by simp, ?_⟩
        rw [List.drop_eq_nil_of_le (Nat.le_of_eq rfl), List.drop_eq_nil_of_le (by omega)]
      exact flatWrites_subrange out out1 sub rem (back rem) lo.val hi.val _ _ hout1_w
        (by rw [parentBlocksFlat_length, hpb_val, hlo_v]; omega)
        (by omega) (by rw [hout1_w.1]; omega) hsub_v
        (by rw [hrem32]; omega) hsub_w (hback rem)

/-- **Theorem (`Walk.parents_spec`):** Pure Lean 4 proof of `Batches.parents` for
    `tree::PlatformKernels` on both NEON and SME2. -/
theorem parents_spec [leaves : Pending] {host : Runtime} (hl : Leaves host leaves)
    (k : tree.PlatformKernels) (xs : List Words) (src out : Row)
    (hsrc : src.val = xs.map pack)
    (hlo : 2 ≤ xs.length) (hhi : xs.length ≤ 2 * (match k.platform with | .NEON => 16 | .SME2 => 128))
    (hout : (xs.length + 1) / 2 ≤ out.val.length) (hflat : Flat out) :
    ∃ n buf, tree.PlatformKernels.Insts.Blake3_servil_coreTreeKernels.parents k src out = ok (n, buf) ∧
      n.val = (xs.length + 1) / 2 ∧ Filled out buf (layer ⟨words k.key, k.flags.val.toUInt32⟩ xs) := by
  have hmax := usize_max_ge
  have hxs_le256 : xs.length ≤ 256 := by cases hp : k.platform <;> rw [hp] at hhi <;> dsimp only at hhi <;> omega
  have hsrc_flat_eq : src.val.flatMap Std.Array.val = packFlat xs := by
    rw [hsrc, packFlat, List.flatMap_map]
  have hsrc_fit : (src.val.flatMap Std.Array.val).length ≤ Usize.max := by
    rw [hsrc_flat_eq, packFlat_length]; omega
  have hsrc_ok : core.slice.SliceArray.as_flattened src =
      ok (.from (src.val.flatMap Std.Array.val) hsrc_fit) := by
    simp only [core.slice.SliceArray.as_flattened, hsrc_fit, ↓reduceDIte]
  have hout_fit : (out.val.flatMap Std.Array.val).length ≤ Usize.max := by
    rw [flatMap_array_length, lit, Nat.mul_comm]; exact hflat
  have hout_ok : core.slice.SliceArray.as_flattened_mut out =
      ok (.from (out.val.flatMap Std.Array.val) hout_fit, fun flat' =>
        let rows := unflattenChunks 32#usize out.val.length flat'.val
        if hr : rows.length ≤ Usize.max then .from rows hr else out) := by
    simp only [core.slice.SliceArray.as_flattened_mut, hout_fit, ↓reduceDIte]
  set s_src : Slice U8 := .from (src.val.flatMap Std.Array.val) hsrc_fit
  set s_out : Slice U8 := .from (out.val.flatMap Std.Array.val) hout_fit
  have hs_out_len : s_out.val.length = 32 * out.val.length := by
    simp only [s_out, Slice.from_val, flatMap_array_length, lit, Nat.mul_comm]
  obtain ⟨n, s2, hpar, hn_v, hs2_w⟩ := compress_parents_parallel_spec hl xs s_src k.key k.flags
    k.platform s_out (by simpa [s_src] using hsrc_flat_eq) hlo hxs_le256 (by rw [hs_out_len]; omega)
  obtain ⟨hr, hfilled⟩ := flatWrites_to_filled out s_out s2
    (layer ⟨words k.key, k.flags.val.toUInt32⟩ xs) (by simp [s_out]) hs2_w
  refine ⟨n, Slice.from (unflattenChunks 32#usize out.val.length s2.val) hr, ?_, hn_v, hfilled⟩
  simp only [tree.PlatformKernels.Insts.Blake3_servil_coreTreeKernels.parents,
    hsrc_ok, hout_ok, bind_ok, uncurry_apply_pair, hpar, hr, ↓reduceDIte]

/-! ### Part 2: `sme2::hash_chunks_run`, `ChunkState` partial chunk, and `PlatformKernels::chunks` -/

theorem sme2_hash_chunks_run_spec [leaves : Pending] {host : Runtime} (hl : Leaves host leaves)
    (cs : Slice ChunkArr) (key : CV) (counter : U64) (flags : U8) (out : Slice U8)
    (hcs128 : cs.val.length ≤ 128)
    (hctr : counter.val + cs.val.length ≤ 2 ^ 64)
    (hout : 32 * cs.val.length ≤ out.val.length) :
    ∃ out', sme2.hash_chunks_run cs key counter flags out = ok out' ∧
      FlatWrites out out' (fullChunksFlat key flags cs.val counter.val) := by
  have hmax := usize_max_ge
  have h32 : OUT_LEN = 32#usize := by unfold OUT_LEN; rfl
  have h16 : sme2.GROUP = 16#usize := by unfold sme2.GROUP; rfl
  obtain ⟨cap, hcap_ok, hcap_v⟩ := uDiv out.len OUT_LEN (by rw [h32, lit]; decide)
  have hle_cap : cs.len ≤ cap := (UScalar.le_equiv ..).mpr (by
    rw [hcap_v, h32, lit]; simp; omega)
  obtain ⟨fg, hfg_ok, hfg_v⟩ := uDiv cs.len sme2.GROUP (by rw [h16, lit]; decide)
  rw [h16, lit] at hfg_v; simp only [Slice.len_val, Slice.length] at hfg_v
  rw [sme2.hash_chunks_run]
  simp only [hcap_ok, bind_ok, massert, hle_cap, ↓reduceIte, hfg_ok]
  by_cases hfg_pos : fg > 0#usize
  on_goal 1 =>
    have hfg_gt0 : 0 < fg.val := by simpa [lit] using (UScalar.lt_equiv ..).mp hfg_pos
    have hcs_flag : CHUNK_START = ok 1#u8 := by rw [CHUNK_START]; rfl
    have hce_flag : CHUNK_END = ok 2#u8 := by rw [CHUNK_END]; rfl
    have hcast_u32 : ∀ (x : U8), Std.lift (UScalar.cast .U32 x) = ok (UScalar.cast .U32 x) := fun _ => rfl
    have hor_lift : ∀ a b : U32, Std.lift (a ||| b) = ok (a ||| b) := fun _ _ => rfl
    have hshl8 := u32ShlStep 1#u32 8#u32 (by decide)
    have hshl16 := u32ShlStep 2#u32 16#u32 (by decide)
    have hcast1 : UScalar.cast .U32 1#u8 = 1#u32 := by apply UScalar.eq_of_val_eq; simp [UScalar.cast_val_eq]
    have hcast2 : UScalar.cast .U32 2#u8 = 2#u32 := by apply UScalar.eq_of_val_eq; simp [UScalar.cast_val_eq]
    obtain ⟨b, out2, hk, hkb_t, hkb_f⟩ := hl.sme2_hash16_chunks cs key counter flags fg out
      hfg_gt0 (by omega) (by omega) (by omega) (by omega)
    obtain ⟨fg16, hfg16, hfg16_v⟩ := uMul fg sme2.GROUP (by rw [h16, lit]; have := cs.property; omega)
    rw [h16, lit] at hfg16_v
    simp only [hfg_pos, ↓reduceIte, hcast_u32, hcs_flag, hce_flag, bind_ok, hshl8, hshl16,
      hor_lift, hcast1, hcast2,
      show (UScalar.cast .U32 flags ||| U32.wrapping_shl 1#u32 8#u32 ||| U32.wrapping_shl 2#u32 16#u32) =
        sme2ChunkFlags flags from rfl,
      sme2.call_sme2_hash16_chunks, hk, uncurry_apply_pair]
    cases b
  on_goal 1 =>
    have hout2_eq : out2 = out := hkb_f rfl
    simp only [Bool.false_eq_true, ↓reduceIte, bind_ok, hout2_eq, uncurry_apply_pair]
    let out1 := out
    let done1 := 0#usize
    have hdone_le : done1.val ≤ cs.val.length := by simp [done1]
    have hout1_w : FlatWrites out out1 (fullChunksFlat key flags (cs.val.take done1.val) counter.val) := by
      simpa [out1, done1, fullChunksFlat, fullChunksList, packFlat] using flatWrites_empty out
  on_goal 2 =>
    have hout2_w : FlatWrites out out2 (fullChunksFlat key flags (cs.val.take (16 * fg.val)) counter.val) := hkb_t rfl
    simp only [↓reduceIte, hfg16, bind_ok, uncurry_apply_pair]
    let out1 := out2
    let done1 := fg16
    have hdone_le : done1.val ≤ cs.val.length := by rw [hfg16_v]; omega
    have hout1_w : FlatWrites out out1 (fullChunksFlat key flags (cs.val.take done1.val) counter.val) := by
      have hcomm : done1.val = 16 * fg.val := by rw [hfg16_v, Nat.mul_comm]
      rw [hcomm]; exact hout2_w
  on_goal 3 =>
    simp only [hfg_pos, ↓reduceIte, bind_ok, uncurry_apply_pair]
    let out1 := out
    let done1 := 0#usize
    have hdone_le : done1.val ≤ cs.val.length := by simp [done1]
    have hout1_w : FlatWrites out out1 (fullChunksFlat key flags (cs.val.take done1.val) counter.val) := by
      simpa [out1, done1, fullChunksFlat, fullChunksList, packFlat] using flatWrites_empty out
  all_goals
    by_cases hlt : done1 < cs.len
    · have hdlt : done1.val < cs.val.length := by simpa using (UScalar.lt_equiv ..).mp hlt
      obtain ⟨rem_cs, hrem_cs, hrem_cs_eq, hrem_cs_len⟩ := sliceIndexRangeFrom cs done1 hdone_le
      obtain ⟨ctr1, hctr1, hctr1_v⟩ := u64Add counter (UScalar.cast .U64 done1)
        (by rw [castU64_val, u64Max_eq]; omega)
      obtain ⟨off, hoff, hoff_v⟩ := uMul done1 OUT_LEN (by rw [h32, lit]; have := out.property; omega)
      simp only [h32, lit] at hoff_v
      obtain ⟨tail_out, tback, htout, htout_v, htout_len, htback⟩ :=
        sliceIndexMutRangeFrom out1 off (by rw [hoff_v, hout1_w.1]; omega)
      obtain ⟨s2, hneon, hneonw⟩ := hash_many_chunks_neon_spec hl rem_cs key ctr1 flags tail_out
        (by rw [hctr1_v, castU64_val, hrem_cs_len]; omega)
        (by rw [htout_len, hout1_w.1, hoff_v, hrem_cs_len]; omega)
      refine ⟨tback s2, ?_, ?_⟩
      · simp only [out1, done1] at hlt hrem_cs hctr1 hoff htout hneon ⊢
        simp only [hlt, ↓reduceIte, hrem_cs, bind_ok, Std.lift, hctr1, hoff, htout, uncurry_apply_pair, hneon]
      · have hsplit : cs.val = cs.val.take done1.val ++ rem_cs.val := by
          rw [hrem_cs_eq, List.take_append_drop]
        have htk : (cs.val.take done1.val).length = done1.val := by
          rw [List.length_take]; exact Nat.min_eq_left hdone_le
        have hall : fullChunksFlat key flags cs.val counter.val =
            fullChunksFlat key flags (cs.val.take done1.val) counter.val ++
              fullChunksFlat key flags rem_cs.val (counter.val + done1.val) := by
          conv => lhs; rw [hsplit]
          rw [fullChunksFlat_append, htk]
        rw [hall]
        have hneonw' : FlatWrites tail_out s2 (fullChunksFlat key flags rem_cs.val (counter.val + done1.val)) := by
          rw [← castU64_val done1, ← hctr1_v]; exact hneonw
        exact flatWrites_tail out out1 tail_out s2 (tback s2) off.val _ _ hout1_w
          (by rw [fullChunksFlat_length, htk, hoff_v]; omega) (by rw [hoff_v, hout1_w.1]; omega)
          htout_v hneonw' (htback s2)
    · have hge : cs.val.length ≤ done1.val := by
        have := mt (UScalar.lt_equiv ..).mpr hlt; simp at this; omega
      have hdone_all : done1.val = cs.val.length := by omega
      refine ⟨out1, ?_, ?_⟩
      · simp only [out1, done1] at hlt ⊢
        simp only [hlt, ↓reduceIte]
      · rw [hdone_all, List.take_length] at hout1_w; exact hout1_w

/-- `wordsLE (bytes (pad64 xs)) 0 16 = wordsLE (bytes xs) 0 16` whenever `xs.length ≤ 64`. -/
theorem wordsLE_pad64 (xs : List U8) (hlen : xs.length ≤ 64) :
    Blake3.wordsLE (bytes (xs ++ List.replicate (64 - xs.length) 0#u8)) 0 16 =
      Blake3.wordsLE (bytes xs) 0 16 := by
  have hget (i : Nat) (hi : i < 64) :
      (bytes (xs ++ List.replicate (64 - xs.length) 0#u8)).get! i = (bytes xs).get! i := by
    rw [OneBlock.get, OneBlock.get]
    by_cases hlt : i < xs.length
    · rw [List.map_append, List.getElem?_append_left (by simp; exact hlt)]
    · have hge : xs.length ≤ i := Nat.le_of_not_lt hlt
      have hnone : (xs.map byte)[i]? = none := List.getElem?_eq_none (by simp; exact hge)
      rw [List.map_append, List.getElem?_append_right (by simp; exact hge), hnone]
      simp [show i - xs.length < 64 - xs.length by omega, byte]
  apply Vector.ext; intro j hj
  simp only [Blake3.wordsLE, Vector.getElem_ofFn, Nat.zero_add]
  rw [hget (4 * j + 0) (by omega), hget (4 * j + 1) (by omega),
    hget (4 * j + 2) (by omega), hget (4 * j + 3) (by omega)]

/-- Filling a zeroed 64-byte `ChunkState` buffer with `src` (`src.length ≤ 64`). -/
theorem chunkState_fill_buf_zero (cs : hasher.ChunkState) (src : Slice U8)
    (hbuf0 : cs.buf = Std.Array.repeat 64#usize 0#u8)
    (hbl0 : cs.buf_len = 0#u8)
    (hlen : src.val.length ≤ 64) :
    ∃ (take : Usize) (bl : U8) (buf' : Block),
      hasher.ChunkState.fill_buf cs src = ok (take, { cs with buf := buf', buf_len := bl }) ∧
        take.val = src.val.length ∧ bl.val = src.val.length ∧
        buf'.val = src.val ++ List.replicate (64 - src.val.length) 0#u8 := by
  have hmax := usize_max_ge
  have h64 : BLOCK_LEN = 64#usize := by unfold BLOCK_LEN; rfl
  have hcast0 : UScalar.cast .Usize 0#u8 = 0#usize := by
    apply UScalar.eq_of_val_eq; simp [UScalar.cast_val_eq]
  obtain ⟨want, hwant, hwant_v⟩ := uSub BLOCK_LEN 0#usize (by rw [h64, lit, lit]; omega)
  rw [h64, lit, lit] at hwant_v
  have htake_is : core.cmp.impls.OrdUsize.min want src.len = src.len := by
    simp only [core.cmp.impls.OrdUsize.min]
    split <;> rename_i h
    · rfl
    · apply UScalar.eq_of_val_eq; have := mt (UScalar.lt_equiv ..).mpr h; simp at this; simp; omega
  obtain ⟨end_i, hend, hend_v⟩ := uAdd 0#usize src.len (by simp)
  simp only [lit, Slice.len_val, Slice.length] at hend_v
  obtain ⟨⟨s, back⟩, hsub_arr, _, hs_len, hback⟩ := Checked.succeeds
    (Array.index_mut_SliceIndexRangeUsizeSlice.step cs.buf { start := 0#usize, «end» := end_i }
      (by simp [UScalar.le_equiv]) (by simp [UScalar.le_equiv]; omega))
  obtain ⟨s1, hs1_ok, hs1_eq, hs1_len⟩ := sliceIndexRangeTo src src.len (by simp)
  have hcopy : core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1 = ok s1 :=
    OneBlock.copy s s1 (by simp only [Slice.length] at hs_len; rw [hs_len, lit]; simp [hs1_len]; omega)
  obtain ⟨bl, hbl_try, hbl_v⟩ := u8TryFromUsize src.len (by simp; omega)
  have hu8max : U8.max = 255 := by simp [U8.max, U8.numBits]
  obtain ⟨bl', hbl_add, hbl'_v⟩ := u8Add 0#u8 bl (by rw [lit, hbl_v, hu8max]; simp; omega)
  simp only [lit, Nat.zero_add, hbl_v, Slice.len_val, Slice.length] at hbl'_v
  have hbuf'_val : (back s1).val = src.val ++ List.replicate (64 - src.val.length) 0#u8 := by
    rw [hback s1, hbuf0, Std.Array.repeat_val, List.setSlice!]
    have hs1_all : s1.val = src.val := by rw [hs1_eq]; simp
    simp only [hs1_all, lit, List.take_zero, List.nil_append, List.length_replicate,
      Nat.min_eq_left hlen, List.take_length, List.drop_replicate, Nat.zero_add]
  refine ⟨src.len, bl', back s1, ?_, by simp, hbl'_v, hbuf'_val⟩
  simp only [hasher.ChunkState.fill_buf, hbl0, hcast0, Std.lift, bind_ok, hwant, htake_is,
    hend, hsub_arr, uncurry_apply_pair, hs1_ok, hcopy, hbl_try, core.result.Result.expect, hbl_add]

/-- Fresh `ChunkState` hashing one partial chunk (`1 ≤ part.len < 1024`) produces
    `pack (partialChunkCv key flags part counter.val)` under `OneBlock.C1` + `Leaves`. -/
theorem chunkState_partial_spec [leaves : Pending] {host : Runtime}
    (hc1 : OneBlock.C1 host) (hl : Leaves host leaves)
    (key : CV) (counter : U64) (flags : U8) (plat : platform.Platform) (part : Slice U8)
    (hlo : 1 ≤ part.val.length) (hhi : part.val.length < 1024) :
    ∃ cs0 cs1 cs2 o a,
      hasher.ChunkState.new key counter flags plat = ok cs0 ∧
      hasher.ChunkState.update cs0 part = ok (cs1, cs2) ∧
      hasher.ChunkState.output (cs2 cs1) = ok o ∧
      hasher.Output.chaining_value o = ok a ∧
      a = pack (partialChunkCv key flags part counter.val) := by
  have hmax := usize_max_ge
  have h64 : BLOCK_LEN = 64#usize := by unfold BLOCK_LEN; rfl
  have h1024 : CHUNK_LEN = 1024#usize := by unfold CHUNK_LEN; rfl
  let cs0 : hasher.ChunkState := {
    buf := Std.Array.repeat 64#usize 0#u8, cv := key, chunk_counter := counter,
    buf_len := 0#u8, blocks_compressed := 0#u8, flags := flags, platform := plat }
  have hnew : hasher.ChunkState.new key counter flags plat = ok cs0 := rfl
  have hcast0 : UScalar.cast .Usize 0#u8 = 0#usize := by
    apply UScalar.eq_of_val_eq; simp [UScalar.cast_val_eq]
  obtain ⟨m0, hm0, hm0_v⟩ := uMul BLOCK_LEN 0#usize (by rw [h64, lit, lit]; omega)
  obtain ⟨cnt0, hcnt0, hcnt0_v⟩ := uAdd m0 0#usize (by rw [hm0_v, h64, lit, lit]; omega)
  rw [hm0_v, h64, lit, lit] at hcnt0_v
  have hcount0 : hasher.ChunkState.count cs0 = ok cnt0 := by
    simp only [hasher.ChunkState.count, cs0, hcast0, Std.lift, bind_ok, hm0, hcnt0]
  obtain ⟨room, hroom, hroom_v⟩ := uSub CHUNK_LEN cnt0 (by rw [h1024, lit, hcnt0_v]; omega)
  rw [h1024, lit, hcnt0_v] at hroom_v
  have hle_room : part.len ≤ room := (UScalar.le_equiv ..).mpr (by simp; omega)
  have hbl0_not_gt : ¬ (cs0.buf_len > 0#u8) := by simp [cs0]
  have hcs_flag : CHUNK_START = ok 1#u8 := by rw [CHUNK_START]; rfl
  have hce_flag : CHUNK_END = ok 2#u8 := by rw [CHUNK_END]; rfl
  have hchain := Stream.Chunk.chunkNode_eq_chain (words key) flags.val.toUInt32 part.val counter.val
  by_cases hgt64 : part.len > BLOCK_LEN
  · have hpart_gt64 : 64 < part.val.length := by
      have := (UScalar.lt_equiv ..).mp hgt64; rw [h64, lit] at this; simpa using this
    obtain ⟨pm1, hpm1, hpm1_v⟩ := uSub part.len 1#usize (by simp; omega)
    simp only [Slice.len_val, Slice.length, lit] at hpm1_v
    obtain ⟨cnt, hcnt_ok, hcnt_v⟩ := uDiv pm1 BLOCK_LEN (by rw [h64, lit]; decide)
    rw [h64, lit, hpm1_v] at hcnt_v
    have hcnt_range : 1 ≤ cnt.val ∧ cnt.val ≤ 15 := by omega
    have hri16 : core.ops.range.RangeInclusive.new 1#usize 16#usize =
        ok { start := 1#usize, «end» := 16#usize, exhausted := false } := rfl
    have hcont16 : core.ops.range.RangeInclusive.contains core.cmp.PartialOrdUsize
        core.cmp.PartialOrdUsize core.cmp.PartialOrdUsize
        { start := 1#usize, «end» := 16#usize, exhausted := false } cnt = ok true := by
      unfold core.ops.range.RangeInclusive.contains
      simp [core.cmp.impls.PartialOrdUsize.le,
        hcnt_range.1, show cnt.val ≤ 16 by omega]
    obtain ⟨bbytes, hbbytes, hbbytes_v⟩ := uMul cnt BLOCK_LEN (by rw [h64, lit]; omega)
    rw [h64, lit] at hbbytes_v
    have hpart_ge : part.len ≥ bbytes := (UScalar.le_equiv ..).mpr (by simp; omega)
    obtain ⟨cv1, hcb_ok, hcb_w⟩ := hl.compress_blocks key part cnt counter flags
      hcnt_range.1 (by omega) (by omega)
    have hcomp_bl : platform.Platform.compress_blocks plat key part cnt counter flags 1#u8 = ok cv1 := by
      simp only [platform.Platform.compress_blocks, trace.counted, bind_ok, hri16, hcont16,
        massert, ↓reduceIte, hbbytes, hpart_ge, core.slice.Slice.as_ptr, hcb_ok]
    obtain ⟨cnt_u8, hcnt_try, hcnt_u8_v⟩ := u8TryFromUsize cnt (by omega)
    have hu8max : U8.max = 255 := by simp [U8.max, U8.numBits]
    obtain ⟨bc1, hbc1, hbc1_v⟩ := u8Add 0#u8 cnt_u8 (by rw [lit, hcnt_u8_v, hu8max]; omega)
    rw [lit, Nat.zero_add, hcnt_u8_v] at hbc1_v
    obtain ⟨rem_p, hrem_p, hrem_p_eq, hrem_p_len⟩ := sliceIndexRangeFrom part bbytes (by omega)
    have hrem_le64 : rem_p.val.length ≤ 64 := by omega
    let cs1_mid : hasher.ChunkState := { cs0 with cv := cv1, blocks_compressed := bc1 }
    obtain ⟨take, bl, buf', hfill, htake_v, hbl_v, hbuf'_v⟩ :=
      chunkState_fill_buf_zero cs1_mid rem_p rfl rfl hrem_le64
    let cs1 := { cs1_mid with buf := buf', buf_len := bl }
    have hbc1_ne0 : bc1 ≠ 0#u8 := fun e => by have := congrArg UScalar.val e; rw [hbc1_v, lit] at this; omega
    have hsf1 : hasher.ChunkState.start_flag cs1 = ok 0#u8 := by
      simp only [hasher.ChunkState.start_flag, cs1, cs1_mid, hbc1_ne0, ↓reduceIte]
    have hfl0 : flags ||| 0#u8 = flags := by apply UScalar.eq_of_val_eq; simp
    let o : hasher.Output := {
      block := buf', input_chaining_value := cv1, block_len := bl,
      counter := counter, flags := flags ||| 2#u8, platform := plat }
    have hout_eq : hasher.ChunkState.output cs1 = ok o := by
      simp only [hasher.ChunkState.output, hasher.ChunkState.output_parts, hsf1, bind_ok,
        Std.lift, hfl0, hce_flag, cs1, cs1_mid, cs0, o, uncurry_apply_pair]
    have hcv_eq : hasher.Output.chaining_value o =
        ok (pack (words (OneBlock.compressed cv1 buf' counter bl.val (flags ||| 2#u8).val))) := by
      simp only [hasher.Output.chaining_value, o,
        OneBlock.dispatch plat cv1 buf' bl counter (flags ||| 2#u8) (by omega),
        hc1 cv1 buf' counter bl (flags ||| 2#u8) (by omega), bind_ok, Top.encode]
    have hblocks_eq : Blake3.blockCount part.val.length - 1 = cnt.val := by
      unfold Blake3.blockCount; omega
    have hchain_take : Stream.Chunk.chainBlocks (words key) flags.val.toUInt32
        (part.val.take (64 * cnt.val)) counter.val 0 cnt.val =
        Stream.Chunk.chainBlocks (words key) flags.val.toUInt32 part.val counter.val 0 cnt.val := by
      have hsplit : part.val = part.val.take (64 * cnt.val) ++ part.val.drop (64 * cnt.val) :=
        (List.take_append_drop ..).symm
      conv => rhs; rw [hsplit]
      exact (Stream.Chunk.chainBlocks_append_right (words key) flags.val.toUInt32
        (part.val.take (64 * cnt.val)) (part.val.drop (64 * cnt.val)) counter.val 0 cnt.val
        (by rw [List.length_take]; omega)).symm
    have hcv_match : words (OneBlock.compressed cv1 buf' counter bl.val (flags ||| 2#u8).val) =
        partialChunkCv key flags part counter.val := by
      unfold partialChunkCv Blake3.Node.cv
      rw [hchain, hblocks_eq]
      simp only [show cnt.val ≠ 0 by omega, ↓reduceIte, UInt32.or_zero]
      rw [OneBlock.compressed, words_rust, hcb_w, hchain_take, hbuf'_v,
        wordsLE_pad64 rem_p.val hrem_le64, hrem_p_eq, hbbytes_v, Nat.mul_comm cnt.val 64,
        hbl_v, hrem_p_len, hbbytes_v, Nat.mul_comm cnt.val 64, flags_or_chunk_end]
    refine ⟨cs0, cs1, fun x => x, o, pack (partialChunkCv key flags part counter.val), hnew, ?_, hout_eq, ?_, rfl⟩
    · simp only [hasher.ChunkState.update, hcount0, bind_ok, hroom, massert, hle_room, ↓reduceIte,
        hbl0_not_gt, hgt64, hpm1, hcnt_ok, hasher.ChunkState.start_flag, cs0, hcs_flag,
        hcomp_bl, hcnt_try, core.result.Result.expect, hbc1, hbbytes, hrem_p, uncurry_apply_pair]
      dsimp only [cs1_mid, cs0] at hfill
      rw [hfill, bind_ok]; rfl
    · rw [hcv_eq, hcv_match]
  · have hpart_le64 : part.val.length ≤ 64 := by
      have := mt (UScalar.lt_equiv ..).mpr hgt64; rw [h64, lit] at this; simp at this; omega
    obtain ⟨take, bl, buf', hfill, htake_v, hbl_v, hbuf'_v⟩ :=
      chunkState_fill_buf_zero cs0 part rfl rfl hpart_le64
    let cs1 := { cs0 with buf := buf', buf_len := bl }
    have hsf1 : hasher.ChunkState.start_flag cs1 = ok 1#u8 := by
      simp only [hasher.ChunkState.start_flag, cs1, cs0, ↓reduceIte, hcs_flag]
    let o : hasher.Output := {
      block := buf', input_chaining_value := key, block_len := bl,
      counter := counter, flags := flags ||| 1#u8 ||| 2#u8, platform := plat }
    have hout_eq : hasher.ChunkState.output cs1 = ok o := by
      simp only [hasher.ChunkState.output, hasher.ChunkState.output_parts, hsf1, bind_ok,
        Std.lift, hce_flag, cs1, cs0, o, uncurry_apply_pair]
    have hcv_eq : hasher.Output.chaining_value o =
        ok (pack (words (OneBlock.compressed key buf' counter bl.val (flags ||| 1#u8 ||| 2#u8).val))) := by
      simp only [hasher.Output.chaining_value, o,
        OneBlock.dispatch plat key buf' bl counter (flags ||| 1#u8 ||| 2#u8) (by omega),
        hc1 key buf' counter bl (flags ||| 1#u8 ||| 2#u8) (by omega), bind_ok, Top.encode]
    have hblocks0 : Blake3.blockCount part.val.length - 1 = 0 := by
      unfold Blake3.blockCount; omega
    have hcv_match : words (OneBlock.compressed key buf' counter bl.val (flags ||| 1#u8 ||| 2#u8).val) =
        partialChunkCv key flags part counter.val := by
      unfold partialChunkCv Blake3.Node.cv
      rw [hchain, hblocks0]
      simp only [↓reduceIte, Stream.Chunk.chainBlocks, Nat.mul_zero, List.drop_zero, Nat.sub_zero]
      rw [OneBlock.compressed, words_rust, hbuf'_v, wordsLE_pad64 part.val hpart_le64,
        hbl_v, flags_or_start_end]
    refine ⟨cs0, cs1, fun x => x, o, pack (partialChunkCv key flags part counter.val), hnew, ?_, hout_eq, ?_, rfl⟩
    · simp only [hasher.ChunkState.update, hcount0, bind_ok, hroom, massert, hle_room, ↓reduceIte,
        hbl0_not_gt, hgt64, hfill, uncurry_apply_pair, cs1]
    · rw [hcv_eq, hcv_match]


/-- Relating `as_chunks::<1024>` on `x` (`0 < x.val.length`) to `Walk.singles`. -/
theorem fullChunksList_getElem (key : CV) (flags : U8) (cs : List ChunkArr) (t j : Nat)
    (hj : j < cs.length) :
    (fullChunksList key flags cs t)[j]'(by rw [fullChunksList_length]; exact hj) =
      fullChunkCv key flags (cs[j]'hj) (t + j) := by
  induction cs generalizing t j with
  | nil => simp at hj
  | cons c cs ih =>
    cases j with
    | zero => simp [fullChunksList]
    | succ j =>
      simp only [fullChunksList, List.getElem_cons_succ, ih (t + 1) j (by simpa using hj),
        Nat.add_assoc, Nat.add_comm 1]

theorem chunks1024_singles (key : CV) (flags : U8) (x : Input) (t : Nat)
    (hpos : 0 < x.val.length) :
    let d : Domain := ⟨words key, flags.val.toUInt32⟩
    let whole := Chunks.full 1024#usize x
    let part := Chunks.tail 1024#usize x
    (part.val.length = 0 →
      whole.val.length = count x ∧
      fullChunksList key flags whole.val t = singles d x t) ∧
    (0 < part.val.length →
      whole.val.length + 1 = count x ∧
      fullChunksList key flags whole.val t ++ [partialChunkCv key flags part (t + whole.val.length)] =
        singles d x t) := by
  intro d whole part
  have hw_len : whole.val.length = x.val.length / 1024 := by simp [whole, Chunks.full]
  have hp_len : part.val.length = x.val.length % 1024 := by
    simp [part, Chunks.tail, Nat.mod_eq_sub_mul_div, Nat.mul_comm]
  have hwhole_get (j : Nat) (hj : j < whole.val.length) :
      fullChunkCv key flags (whole.val[j]'hj) (t + j) = (chunk d x t j).cv := by
    unfold fullChunkCv chunk
    congr 2
    apply ByteArray.ext; apply Array.toList_inj.mp
    rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop,
      bytes, bytes, List.toList_toArray, List.toList_toArray,
      Nat.mul_succ, Nat.add_sub_cancel_left, ← List.map_drop, ← List.map_take]
    congr 1
    simp only [whole, Chunks.full, Slice.from_val, List.getElem_ofFn, Chunks.item,
      Std.Array.from_val, Fin.val_cast, lit, Nat.mul_comm j 1024]
  constructor
  · intro hp0
    have hcnt : whole.val.length = count x := by unfold count; omega
    refine ⟨hcnt, ?_⟩
    apply List.ext_getElem (by rw [fullChunksList_length, singles_size, hcnt])
    intro j hj1 hj2
    rw [fullChunksList_length] at hj1
    rw [fullChunksList_getElem key flags whole.val t j hj1, hwhole_get j hj1]
    simp [singles]
  · intro hp_pos
    have hcnt : whole.val.length + 1 = count x := by unfold count; omega
    refine ⟨hcnt, ?_⟩
    apply List.ext_getElem (by rw [List.length_append, fullChunksList_length, List.length_singleton, singles_size, hcnt])
    intro j hj1 hj2
    rw [singles_size, ← hcnt] at hj2
    by_cases hlt : j < whole.val.length
    · rw [List.getElem_append_left (by rw [fullChunksList_length]; exact hlt),
        fullChunksList_getElem key flags whole.val t j hlt, hwhole_get j hlt]
      simp [singles]
    · have hj_eq : j = whole.val.length := by omega
      subst hj_eq
      rw [List.getElem_append_right (by rw [fullChunksList_length])]
      simp only [fullChunksList_length, Nat.sub_self, List.getElem_cons_zero, singles,
        List.getElem_map, List.getElem_range]
      unfold partialChunkCv chunk
      congr 2
      apply ByteArray.ext; apply Array.toList_inj.mp
      rw [ByteArray.data_extract, Array.toList_extract, List.extract_eq_take_drop,
        bytes, bytes, List.toList_toArray, List.toList_toArray,
        Nat.mul_succ, Nat.add_sub_cancel_left, ← List.map_drop, ← List.map_take]
      congr 1
      simp only [part, Chunks.tail, Slice.from_val, lit, hw_len, Nat.mul_comm (x.val.length / 1024) 1024]
      rw [List.take_of_length_le (by rw [List.length_drop]; omega)]

theorem compress_chunks_tail_spec [leaves : Pending] {host : Runtime}
    (hc1 : OneBlock.C1 host) (hl : Leaves host leaves)
    (whole : Slice ChunkArr) (part : Slice U8) (key : CV) (counter : U64)
    (flags : U8) (plat : platform.Platform) (out : Slice U8)
    (hw128 : whole.val.length ≤ 128)
    (hpart_lt : part.val.length < 1024)
    (hctr : counter.val + whole.val.length + (if part.val.length = 0 then 0 else 1) ≤ 2 ^ 64)
    (hout : 32 * (whole.val.length + (if part.val.length = 0 then 0 else 1)) ≤ out.val.length) :
    ∃ n out', compress_chunks_tail whole part key counter flags plat out = ok (n, out') ∧
      n.val = whole.val.length + (if part.val.length = 0 then 0 else 1) ∧
      FlatWrites out out' (fullChunksFlat key flags whole.val counter.val ++
        (if part.val.length = 0 then [] else packFlat [partialChunkCv key flags part (counter.val + whole.val.length)])) := by
  have hmax := usize_max_ge
  have h32 : OUT_LEN = 32#usize := by unfold OUT_LEN; rfl
  let run_plat : Result (Slice U8) :=
    match plat with
    | platform.Platform.NEON => neon_hybrid.hash_many_chunks_neon whole key counter flags out
    | platform.Platform.SME2 => sme2.hash_chunks_run whole key counter flags out
  obtain ⟨out1, hplat_eq, hout1_w⟩ :
      ∃ out1, run_plat = ok out1 ∧
      FlatWrites out out1 (fullChunksFlat key flags whole.val counter.val) := by
    cases plat with
    | NEON => exact hash_many_chunks_neon_spec hl whole key counter flags out (by split at hctr <;> omega) (by split at hout <;> omega)
    | SME2 => exact sme2_hash_chunks_run_spec hl whole key counter flags out hw128 (by split at hctr <;> omega) (by split at hout <;> omega)
  dsimp only [run_plat] at hplat_eq
  by_cases hp0 : part.val.length = 0
  · have hp_empty : core.slice.Slice.is_empty part = ok true := by
      simp [core.slice.Slice.is_empty, hp0]
    refine ⟨whole.len, out1, ?_, by simp [hp0], by simpa [hp0] using hout1_w⟩
    unfold compress_chunks_tail
    cases plat <;> simp only [hplat_eq, bind_ok, hp_empty, ↓reduceIte]
  · have hp_pos : 1 ≤ part.val.length := by omega
    have hp_nonempty : core.slice.Slice.is_empty part = ok false := by
      simp [core.slice.Slice.is_empty, hp0]
    simp only [hp0, ↓reduceIte] at hctr hout ⊢
    obtain ⟨ctr1, hctr1, hctr1_v⟩ := u64Add counter (UScalar.cast .U64 whole.len)
      (by rw [castU64_val, Slice.len_val, Slice.length, u64Max_eq]; omega)
    rw [castU64_val, Slice.len_val, Slice.length] at hctr1_v
    obtain ⟨cs0, cs1, cs2, o, a, hnew, hupd, hout_o, hcv_a, ha_eq⟩ :=
      chunkState_partial_spec hc1 hl key ctr1 flags plat part hp_pos hpart_lt
    obtain ⟨next, hnext, hnext_v⟩ := uAdd whole.len 1#usize (by simp; have := out.property; omega)
    simp only [Slice.len_val, Slice.length, lit] at hnext_v
    obtain ⟨lo, hlo, hlo_v⟩ := uMul whole.len OUT_LEN (by rw [h32, lit]; simp; have := out.property; omega)
    obtain ⟨hi, hhi, hhi_v⟩ := uMul next OUT_LEN (by rw [h32, lit, hnext_v]; have := out.property; omega)
    simp only [h32, lit, Slice.len_val, Slice.length] at hlo_v hhi_v
    obtain ⟨sub, back, hsub, hsub_v, hsub_len, hback⟩ :=
      sliceIndexMutRange out1 lo hi (by omega) (by rw [hout1_w.1]; omega)
    have hcopy : core.slice.Slice.copy_from_slice core.marker.CopyU8 sub a.to_slice = ok a.to_slice :=
      OneBlock.copy sub a.to_slice (by simp [hsub_len]; omega)
    refine ⟨next, back a.to_slice, ?_, hnext_v, ?_⟩
    · unfold compress_chunks_tail
      cases plat <;> simp only [hplat_eq, bind_ok, hp_nonempty, Bool.false_eq_true, ↓reduceIte, Std.lift,
        hctr1, hnew, hupd, hnext, hlo, hhi, hsub, uncurry_apply_pair, hout_o, hcv_a, hcopy]
    · have ha_flat : a.to_slice.val = packFlat [partialChunkCv key flags part (counter.val + whole.val.length)] := by
        rw [Std.Array.val_to_slice, ha_eq, hctr1_v, packFlat_cons, packFlat_nil, List.append_nil]
      have hsub_w : FlatWrites sub a.to_slice (packFlat [partialChunkCv key flags part (counter.val + whole.val.length)]) := by
        rw [← ha_flat]
        refine ⟨by simp [hsub_len]; omega, by simp [hsub_len]; omega, by simp, ?_⟩
        rw [List.drop_eq_nil_of_le (Nat.le_of_eq rfl), List.drop_eq_nil_of_le (by simp [hsub_len]; omega)]
      exact flatWrites_subrange out out1 sub a.to_slice (back a.to_slice) lo.val hi.val _ _ hout1_w
        (by rw [fullChunksFlat_length, hlo_v]; omega) (by omega) (by rw [hout1_w.1]; omega) hsub_v
        (by simp only [packFlat_length, List.length_singleton]; omega) hsub_w (hback a.to_slice)

theorem partial_pays_spec [leaves : Pending] {host : Runtime} (hl : Leaves host leaves)
    (n len : Usize) :
    ∃ b : Bool, neon_hybrid.partial_pays n len = ok b ∧
      (b = true → leaves.sha3_detected = ok true ∧
        (1 ≤ n.val ∧ n.val < 16 ∧ n.val ≠ 10) ∧ (n.val ≠ 1 ∨ 64 < len.val)) := by
  have hgrp : neon_hybrid.GROUP = 16#usize := by unfold neon_hybrid.GROUP; rfl
  have h64 : BLOCK_LEN = 64#usize := by unfold BLOCK_LEN; rfl
  obtain ⟨sha3, hsha3⟩ := hl.sha3_ok
  obtain ⟨apple, happle⟩ := hl.apple_ok
  cases sha3 with
  | false =>
    refine ⟨false, ?_, by intro h; cases h⟩
    simp [neon_hybrid.partial_pays, neon_hybrid.sha3_detected, hsha3]
  | true =>
    have hcov_eq : neon_hybrid.partial_covers n =
        ok (decide (1 ≤ n.val ∧ n.val < 16 ∧ n.val ≠ 10)) := by
      simp only [neon_hybrid.partial_covers, hgrp, core.ops.range.Range.contains, bind_ok]
      by_cases h1 : 1 ≤ n.val <;> by_cases h2 : n.val < 16 <;> by_cases h3 : n.val ≠ 10 <;>
        simp [core.cmp.impls.PartialOrdUsize.le, core.cmp.impls.PartialOrdUsize.lt, h1, h2, h3]
      exact UScalar.eq_of_val_eq (by rw [lit]; omega)
    by_cases hcov : 1 ≤ n.val ∧ n.val < 16 ∧ n.val ≠ 10
    · by_cases hgt1 : n > 1#usize
      · have hn_ne1 : n.val ≠ 1 := by have := (UScalar.lt_equiv ..).mp hgt1; rw [lit] at this; omega
        by_cases hle2 : n ≤ 2#usize
        · refine ⟨true, ?_, fun _ => ⟨hsha3, hcov, Or.inl hn_ne1⟩⟩
          simp [neon_hybrid.partial_pays, neon_hybrid.sha3_detected, hsha3,
            neon_hybrid.apple_cores, happle, neon_hybrid.partial_pays_for,
            hcov_eq, hcov, hgt1, hle2]
        · refine ⟨apple, ?_, fun _ => ⟨hsha3, hcov, Or.inl hn_ne1⟩⟩
          simp [neon_hybrid.partial_pays, neon_hybrid.sha3_detected, hsha3,
            neon_hybrid.apple_cores, happle, neon_hybrid.partial_pays_for,
            hcov_eq, hcov, hgt1, hle2]
      · by_cases hlen64 : len > BLOCK_LEN
        · have hlen_gt : 64 < len.val := by have := (UScalar.lt_equiv ..).mp hlen64; rw [h64, lit] at this; exact this
          by_cases hle2 : n ≤ 2#usize
          · refine ⟨true, ?_, fun _ => ⟨hsha3, hcov, Or.inr hlen_gt⟩⟩
            simp [neon_hybrid.partial_pays, neon_hybrid.sha3_detected, hsha3,
              neon_hybrid.apple_cores, happle, neon_hybrid.partial_pays_for,
              hcov_eq, hcov, hgt1, hlen64, hle2]
          · refine ⟨apple, ?_, fun _ => ⟨hsha3, hcov, Or.inr hlen_gt⟩⟩
            simp [neon_hybrid.partial_pays, neon_hybrid.sha3_detected, hsha3,
              neon_hybrid.apple_cores, happle, neon_hybrid.partial_pays_for,
              hcov_eq, hcov, hgt1, hlen64, hle2]
        · refine ⟨false, ?_, by intro h; cases h⟩
          simp [neon_hybrid.partial_pays, neon_hybrid.sha3_detected, hsha3,
            neon_hybrid.apple_cores, happle, neon_hybrid.partial_pays_for,
            hcov_eq, hcov, hgt1, hlen64]
    · refine ⟨false, ?_, by intro h; cases h⟩
      simp [neon_hybrid.partial_pays, neon_hybrid.sha3_detected, hsha3,
        neon_hybrid.apple_cores, happle, neon_hybrid.partial_pays_for, hcov_eq, hcov]

theorem compress_chunks_parallel_spec [leaves : Pending] {host : Runtime}
    (hc1 : OneBlock.C1 host) (hl : Leaves host leaves)
    (x : Input) (key : CV) (counter : U64) (flags : U8) (plat : platform.Platform) (out : Slice U8)
    (hpos : 0 < x.val.length) (hcnt_le : count x ≤ 128)
    (hctr : counter.val + count x ≤ 2 ^ 64) (hout : 32 * count x ≤ out.val.length) :
    ∃ n out', compress_chunks_parallel x key counter flags plat out = ok (n, out') ∧
      n.val = count x ∧
      FlatWrites out out' (packFlat (singles ⟨words key, flags.val.toUInt32⟩ x counter.val)) := by
  have hmax := usize_max_ge
  have h1024 : CHUNK_LEN = 1024#usize := by unfold CHUNK_LEN; rfl
  have hmsd : platform.MAX_SIMD_DEGREE = 128#usize := by unfold platform.MAX_SIMD_DEGREE sme2.DEGREE; rfl
  have hx_nonempty : core.slice.Slice.is_empty x = ok false := by
    simp [core.slice.Slice.is_empty, show x.val.length ≠ 0 by omega]
  obtain ⟨lim, hlim, hlim_v⟩ := uMul platform.MAX_SIMD_DEGREE CHUNK_LEN (by rw [hmsd, h1024, lit, lit]; omega)
  rw [hmsd, h1024, lit, lit] at hlim_v
  have hx_le : x.len ≤ lim := (UScalar.le_equiv ..).mpr (by
    rw [hlim_v]; simp; unfold count at hcnt_le; omega)
  obtain ⟨has, hw_len, hp_len⟩ := as_chunks_spec 1024#usize x (by rw [lit]; decide)
  rw [lit] at hw_len hp_len
  set whole := Chunks.full 1024#usize x
  set part := Chunks.tail 1024#usize x
  have hsing := chunks1024_singles key flags x counter.val hpos
  change (part.val.length = 0 → whole.val.length = count x ∧ fullChunksList key flags whole.val counter.val = singles ⟨words key, flags.val.toUInt32⟩ x counter.val) ∧
    (0 < part.val.length → whole.val.length + 1 = count x ∧ fullChunksList key flags whole.val counter.val ++ [partialChunkCv key flags part (counter.val + whole.val.length)] = singles ⟨words key, flags.val.toUInt32⟩ x counter.val) at hsing
  have hp_lt : part.val.length < 1024 := by rw [hp_len]; omega
  by_cases hp0 : part.val.length = 0
  · have hp_empty : core.slice.Slice.is_empty part = ok true := by
      simp [core.slice.Slice.is_empty, hp0]
    obtain ⟨hcnt, hfl⟩ := hsing.1 hp0
    obtain ⟨n, out', htail, hn_v, htail_w⟩ := compress_chunks_tail_spec hc1 hl whole part key
      counter flags plat out (by rw [hcnt]; exact hcnt_le) hp_lt
      (by simp only [hp0, ↓reduceIte, Nat.add_zero, hcnt]; exact hctr)
      (by simp only [hp0, ↓reduceIte, Nat.add_zero, hcnt]; exact hout)
    refine ⟨n, out', ?_, by simp only [hp0, ↓reduceIte, Nat.add_zero, hcnt] at hn_v; exact hn_v, ?_⟩
    · rw [compress_chunks_parallel]
      simp only [hx_nonempty, Bool.false_eq_true, not_false_eq_true, massert, ↓reduceIte,
        hlim, hx_le, has, uncurry_apply_pair, bind_ok, hp_empty, htail]
    · simp only [hp0, ↓reduceIte, List.append_nil, fullChunksFlat, hfl] at htail_w
      exact htail_w
  · have hp_nonempty : core.slice.Slice.is_empty part = ok false := by
      simp [core.slice.Slice.is_empty, hp0]
    have hp_pos : 1 ≤ part.val.length := by omega
    obtain ⟨hcnt, hfl⟩ := hsing.2 (by omega)
    obtain ⟨pays, hpays_ok, hpays_imp⟩ := partial_pays_spec hl whole.len part.len
    cases pays with
    | true =>
      obtain ⟨hsha3, hcov, hn1⟩ := hpays_imp rfl
      simp only [Slice.len_val, Slice.length] at hcov hn1
      obtain ⟨out', hpart_ok, hpart_w⟩ := hash_chunks_with_partial_slices_spec hl whole part
        key counter flags out hsha3 hcov ⟨hp_pos, hp_lt⟩ hn1
        (by rw [Nat.add_assoc, hcnt]; exact hctr) (by rw [hcnt]; exact hout)
      obtain ⟨wp1, hwp1, hwp1_v⟩ := uAdd whole.len 1#usize (by simp; omega)
      simp only [Slice.len_val, Slice.length, lit] at hwp1_v
      refine ⟨wp1, out', ?_, by omega, ?_⟩
      · rw [compress_chunks_parallel]
        simp only [hx_nonempty, Bool.false_eq_true, not_false_eq_true, massert, ↓reduceIte,
          hlim, hx_le, has, uncurry_apply_pair, bind_ok, hp_nonempty, hpays_ok, hpart_ok, hwp1]
      · rw [← hfl, packFlat_append]; exact hpart_w
    | false =>
      obtain ⟨n, out', htail, hn_v, htail_w⟩ := compress_chunks_tail_spec hc1 hl whole part key
        counter flags plat out (by omega) hp_lt
        (by simp only [hp0, ↓reduceIte]; rw [Nat.add_assoc, hcnt]; exact hctr)
        (by simp only [hp0, ↓reduceIte, hcnt]; exact hout)
      refine ⟨n, out', ?_, by simp only [hp0, ↓reduceIte, hcnt] at hn_v; exact hn_v, ?_⟩
      · rw [compress_chunks_parallel]
        simp only [hx_nonempty, Bool.false_eq_true, not_false_eq_true, massert, ↓reduceIte,
          hlim, hx_le, has, uncurry_apply_pair, bind_ok, hp_nonempty, Bool.false_eq_true, hpays_ok, htail]
      · simp only [hp0, ↓reduceIte] at htail_w
        rw [← hfl, packFlat_append]; exact htail_w

/-- **Theorem (`Walk.chunks_spec`):** Pure Lean 4 proof of `Batches.chunks` for
    `tree::PlatformKernels` on both NEON and SME2. -/
theorem chunks_spec [leaves : Pending] {host : Runtime}
    (hc1 : OneBlock.C1 host) (hl : Leaves host leaves)
    (k : tree.PlatformKernels) (x : Input) (t : U64) (out : Row)
    (hpos : 0 < x.val.length)
    (hw : count x ≤ (match k.platform with | .NEON => 16 | .SME2 => 128))
    (hctr : t.val + count x ≤ 2 ^ 64)
    (hout : count x ≤ out.val.length) (hflat : Flat out) :
    ∃ n buf, tree.PlatformKernels.Insts.Blake3_servil_coreTreeKernels.chunks k x t out = ok (n, buf) ∧
      n.val = count x ∧ Filled out buf (singles ⟨words k.key, k.flags.val.toUInt32⟩ x t.val) := by
  have hcnt128 : count x ≤ 128 := by cases hp : k.platform <;> rw [hp] at hw <;> dsimp only at hw <;> omega
  have hout_fit : (out.val.flatMap Std.Array.val).length ≤ Usize.max := by
    rw [flatMap_array_length, lit, Nat.mul_comm]; exact hflat
  have hout_ok : core.slice.SliceArray.as_flattened_mut out =
      ok (.from (out.val.flatMap Std.Array.val) hout_fit, fun flat' =>
        let rows := unflattenChunks 32#usize out.val.length flat'.val
        if hr : rows.length ≤ Usize.max then .from rows hr else out) := by
    simp only [core.slice.SliceArray.as_flattened_mut, hout_fit, ↓reduceDIte]
  set s_out : Slice U8 := .from (out.val.flatMap Std.Array.val) hout_fit
  have hs_out_len : s_out.val.length = 32 * out.val.length := by
    simp only [s_out, Slice.from_val, flatMap_array_length, lit, Nat.mul_comm]
  obtain ⟨n, s1, hpar, hn_v, hs1_w⟩ := compress_chunks_parallel_spec hc1 hl x k.key t k.flags
    k.platform s_out hpos hcnt128 hctr (by rw [hs_out_len]; omega)
  obtain ⟨hr, hfilled⟩ := flatWrites_to_filled out s_out s1
    (singles ⟨words k.key, k.flags.val.toUInt32⟩ x t.val) (by simp [s_out]) hs1_w
  refine ⟨n, Slice.from (unflattenChunks 32#usize out.val.length s1.val) hr, ?_, hn_v, hfilled⟩
  simp only [tree.PlatformKernels.Insts.Blake3_servil_coreTreeKernels.chunks,
    hout_ok, bind_ok, uncurry_apply_pair, hpar, hr, ↓reduceDIte]

end Walk
