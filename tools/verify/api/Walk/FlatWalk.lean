import Walk.BatchRows

/-! Pure Lean 4 proofs of `PlatformKernels::subtree` and `PlatformKernels::children`
    (`Walk.Batches.subtree` and `Walk.Batches.children`), covering `sme2::flat_takes`,
    `sme2::flat_subtree_takes`, `sme2::scratch_layout`, `sme2::walk_in_reduce_slices`,
    `sme2::walk_neon_contended` (with exact binary-bit Merkle stack invariant),
    `sme2::flat_walk`, `sme2::compress_subtree_flat`, and
    `sme2::compress_subtree_flat_to_parent`. -/

open Aeneas Aeneas.Std Result ControlFlow actual_api Checked OneBlock
namespace Walk

/-! ### Part 1: Power-of-two subtree rows (`subNodes`) and `Walk.Cut` / `Walk.layer` bridges -/

/-- Exact list of `keep` subtree root CVs, each spanning `sub` consecutive chunks
    starting at `i + slot * sub`. -/
def subNodes (d : Domain) (a : Forest) (i keep sub : Nat) : List Words :=
  (List.range keep).map fun slot => (node d a (i + slot * sub) sub).cv

@[simp] theorem subNodes_length (d : Domain) (a : Forest) (i keep sub : Nat) :
    (subNodes d a i keep sub).length = keep := by
  simp [subNodes]

theorem subNodes_zero (d : Domain) (a : Forest) (i sub : Nat) :
    subNodes d a i 0 sub = [] := rfl

theorem subNodes_add (d : Domain) (a : Forest) (i k1 k2 sub : Nat) :
    subNodes d a i (k1 + k2) sub =
      subNodes d a i k1 sub ++ subNodes d a (i + k1 * sub) k2 sub := by
  apply List.ext_getElem (by simp)
  intro j hj1 hj2
  simp only [subNodes, List.getElem_map, List.getElem_range]
  by_cases hlt : j < k1
  · rw [List.getElem_append_left (by simp; exact hlt)]
    simp
  · rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range]
    congr 2
    have hmul : (j - k1) * sub = j * sub - k1 * sub := Nat.sub_mul j k1 sub
    have hle : k1 * sub ≤ j * sub := Nat.mul_le_mul_right sub (by omega)
    omega

theorem subNodes_one_keep (d : Domain) (a : Forest) (i sub : Nat) :
    subNodes d a i 1 sub = [(node d a i sub).cv] := by
  simp [subNodes]

/-- Any power-of-two `keep = 2^k` and `sub = 2^s` forms a valid `Walk.Cut` of
    `keep * sub` leaves starting at `i`. -/
theorem subNodes_cut (d : Domain) (a : Forest) (i k s : Nat)
    (hfit : i + 2 ^ k * 2 ^ s ≤ a.size) :
    Cut d a i (2 ^ k * 2 ^ s) (subNodes d a i (2 ^ k) (2 ^ s)) := by
  induction k generalizing i with
  | zero =>
    simp only [Nat.pow_zero, Nat.one_mul, subNodes_one_keep] at hfit ⊢
    exact Cut.tip (Nat.two_pow_pos s) hfit
  | succ k ih =>
    have hdouble : 2 ^ (k + 1) * 2 ^ s = 2 * (2 ^ k * 2 ^ s) := by
      rw [Nat.pow_succ]; ring
    have hpow : 2 ^ (k + 1) * 2 ^ s = 2 ^ (k + 1 + s) := by rw [← Nat.pow_add]
    have hge2 : 2 ≤ 2 ^ (k + 1) * 2 ^ s := by
      have : 1 ≤ 2 ^ k * 2 ^ s := Nat.mul_pos (Nat.two_pow_pos k) (Nat.two_pow_pos s)
      omega
    have hleft : Blake3.leftCount (2 ^ (k + 1) * 2 ^ s) = 2 ^ k * 2 ^ s := by
      rw [hpow, show k + 1 + s = (k + s) + 1 by omega, Blake3.full_splits_in_half, Nat.pow_add]
    have hright : 2 ^ (k + 1) * 2 ^ s - 2 ^ k * 2 ^ s = 2 ^ k * 2 ^ s := by omega
    have hsplit : subNodes d a i (2 ^ (k + 1)) (2 ^ s) =
        subNodes d a i (2 ^ k) (2 ^ s) ++ subNodes d a (i + 2 ^ k * 2 ^ s) (2 ^ k) (2 ^ s) := by
      rw [Nat.pow_succ, Nat.mul_two, subNodes_add]
    rw [hsplit]
    have hl : Cut d a i (2 ^ k * 2 ^ s) (subNodes d a i (2 ^ k) (2 ^ s)) :=
      ih i (by omega)
    have hr : Cut d a (i + 2 ^ k * 2 ^ s) (2 ^ k * 2 ^ s) (subNodes d a (i + 2 ^ k * 2 ^ s) (2 ^ k) (2 ^ s)) :=
      ih (i + 2 ^ k * 2 ^ s) (by omega)
    refine Cut.fork hge2 (hleft ▸ hl) ?_ ⟨k, subNodes_length ..⟩ (by simp)
    rw [hleft, hright]; exact hr

/-- Horizontal parent-layer reduction halves `keep` and doubles `sub` whenever `sub = 2^s`. -/
theorem layer_subNodes (d : Domain) (a : Forest) (i p s : Nat) :
    layer d (subNodes d a i (2 * p) (2 ^ s)) = subNodes d a i p (2 ^ (s + 1)) := by
  induction p generalizing i with
  | zero => rfl
  | succ p ih =>
    have h2p : 2 * (p + 1) = 2 + 2 * p := by omega
    have h1p : p + 1 = 1 + p := by omega
    rw [h2p, subNodes_add, h1p, subNodes_add]
    have hpair : subNodes d a i 2 (2 ^ s) =
        [(node d a i (2 ^ s)).cv, (node d a (i + 2 ^ s) (2 ^ s)).cv] := by
      simp [subNodes, List.range_succ]
    rw [hpair, List.cons_append, List.cons_append, List.nil_append, layer]
    have hge2 : 2 ≤ 2 ^ (s + 1) := by rw [Nat.pow_succ]; have := Nat.two_pow_pos s; omega
    have hleft : Blake3.leftCount (2 ^ (s + 1)) = 2 ^ s := Blake3.full_splits_in_half s
    have hright : 2 ^ (s + 1) - 2 ^ s = 2 ^ s := by rw [Nat.pow_succ]; omega
    have hmerge : (Blake3.parentNode d.key d.mode (node d a i (2 ^ s)).cv
        (node d a (i + 2 ^ s) (2 ^ s)).cv).cv = (node d a i (2 ^ (s + 1))).cv := by
      rw [forkNode d a i (2 ^ (s + 1)) hge2, hleft, hright]
    rw [hmerge, subNodes_one_keep, List.cons_append, List.nil_append]
    congr 1
    have hoff : i + 2 * 2 ^ s = i + 1 * 2 ^ (s + 1) := by rw [Nat.pow_succ]; omega
    rw [hoff]
    exact ih (i + 1 * 2 ^ (s + 1))

/-- At `sub = 1`, `subNodes d a i n 1` equals `singles d x t.val` under `View d a i x t`. -/
theorem subNodes_one_eq_singles (d : Domain) (a : Forest) (i : Nat) (x : Input) (t : U64)
    (hv : View d a i x t) :
    subNodes d a i (count x) 1 = singles d x t.val := by
  apply List.ext_getElem (by simp)
  intro j hj1 hj2
  simp only [subNodes, singles, List.getElem_map, List.getElem_range, Nat.mul_one]
  rw [node, Blake3.tree.go, dite_eq_left (by decide), ← hv.same j (by simpa using hj1)]

/-- At `keep = 2` and `n = 2 * 2^s`, `subNodes d a i 2 (2^s) = pair d a i n`. -/
theorem subNodes_two_eq_pair (d : Domain) (a : Forest) (i s : Nat) :
    subNodes d a i 2 (2 ^ s) = pair d a i (2 ^ (s + 1)) := by
  have hleft : Blake3.leftCount (2 ^ (s + 1)) = 2 ^ s := Blake3.full_splits_in_half s
  have hright : 2 ^ (s + 1) - 2 ^ s = 2 ^ s := by rw [Nat.pow_succ]; omega
  simp [subNodes, List.range_succ, pair, hleft, hright]

/-! ### Part 2: `flat_takes`, `flat_subtree_takes`, `scratch_layout`, and `n ∈ {32..1024}` -/

theorem flat_min_bytes_eq : sme2.FLAT_MIN_BYTES = ok 32768#usize := by
  have hmax := usize_max_ge
  obtain ⟨z, hz, hv⟩ := uMul 32#usize 1024#usize (by rw [lit, lit]; omega)
  have hz_eq : z = 32768#usize := UScalar.eq_of_val_eq (by rw [hv, lit, lit, lit])
  subst hz_eq
  simp only [sme2.FLAT_MIN_BYTES, sme2.FLAT_MIN_CHUNKS, CHUNK_LEN, hz]

theorem flat_max_bytes_eq : sme2.FLAT_MAX_BYTES = ok 1048576#usize := by
  have hmax := usize_max_ge
  obtain ⟨z, hz, hv⟩ := uMul 1024#usize 1024#usize (by rw [lit]; omega)
  have hz_eq : z = 1048576#usize := UScalar.eq_of_val_eq (by rw [hv, lit, lit])
  subst hz_eq
  simp only [sme2.FLAT_MAX_BYTES, sme2.FLAT_MAX_CHUNKS, CHUNK_LEN, hz]

theorem degree_bytes_eq : sme2.DEGREE_BYTES = ok 131072#usize := by
  have hmax := usize_max_ge
  obtain ⟨z, hz, hv⟩ := uMul 128#usize 1024#usize (by rw [lit, lit]; omega)
  have hz_eq : z = 131072#usize := UScalar.eq_of_val_eq (by rw [hv, lit, lit, lit])
  subst hz_eq
  simp only [sme2.DEGREE_BYTES, sme2.DEGREE, CHUNK_LEN, hz]

theorem scratch_eq : sme2.SCRATCH = ok 65536#usize := by
  have hmax := usize_max_ge
  obtain ⟨z, hz, hv⟩ := uMul 64#usize 1024#usize (by rw [lit, lit]; omega)
  have hz_eq : z = 65536#usize := UScalar.eq_of_val_eq (by rw [hv, lit, lit, lit])
  subst hz_eq
  simp only [sme2.SCRATCH, hz]

/-- Exact characterization of `sme2.flat_takes len`: succeeds with `b = true` iff
    `len ∈ {32768, 65536, 131072, 262144, 524288, 1048576}`. -/
theorem flat_takes_spec (len : Usize) :
    ∃ b : Bool, sme2.flat_takes len = ok b ∧
      (b = true ↔ len.val.isPowerOfTwo ∧ 32768 ≤ len.val ∧ len.val ≤ 1048576) := by
  have hpot : core.num.Usize.is_power_of_two len = ok (decide len.val.isPowerOfTwo) := rfl
  refine ⟨decide len.val.isPowerOfTwo && decide (32768 ≤ len.val) && decide (len.val ≤ 1048576), ?_, ?_⟩
  · rw [sme2.flat_takes]
    simp only [hpot, bind_ok]
    cases hp : decide len.val.isPowerOfTwo with
    | false => simp
    | true =>
      simp only [flat_min_bytes_eq, flat_max_bytes_eq, bind_ok,
        core.ops.range.RangeInclusive.new, core.ops.range.RangeInclusive.contains,
        liftFun2, core.cmp.impls.PartialOrdUsize.le, lit, Bool.true_and]
      by_cases h1 : 32768 ≤ len.val <;> by_cases h2 : len.val ≤ 1048576 <;> simp [h1, h2]
  · simp [Bool.and_eq_true]

theorem flat_subtree_takes_spec (len : Usize) :
    ∃ b : Bool, sme2.flat_subtree_takes len = ok b ∧
      (b = true ↔ len.val.isPowerOfTwo ∧ 131072 < len.val ∧ len.val ≤ 1048576) := by
  obtain ⟨b1, hb1, hb1_iff⟩ := flat_takes_spec len
  refine ⟨b1 && decide (131072 < len.val), ?_, ?_⟩
  · rw [sme2.flat_subtree_takes]
    simp only [hb1, bind_ok]
    cases b1 with
    | false => simp
    | true =>
      simp only [↓reduceIte, degree_bytes_eq, bind_ok, Bool.true_and, UScalar.lt_equiv, lit]
  · simp only [Bool.and_eq_true, decide_eq_true_eq, hb1_iff]
    constructor
    · rintro ⟨⟨hp, _, hle⟩, hgt⟩; exact ⟨hp, hgt, hle⟩
    · rintro ⟨hp, hgt, hle⟩; exact ⟨⟨hp, by omega, hle⟩, hgt⟩

/-- Every power-of-two byte length in `[32768, 1048576]` is one of the 6 exact sizes
    `n * 1024` with `n ∈ {32, 64, 128, 256, 512, 1024}`. -/
theorem flat_len_cases (len : Nat) (hpot : len.isPowerOfTwo) (hlo : 32768 ≤ len) (hhi : len ≤ 1048576) :
    len = 32768 ∨ len = 65536 ∨ len = 131072 ∨ len = 262144 ∨ len = 524288 ∨ len = 1048576 := by
  obtain ⟨e, he⟩ := hpot
  subst he
  have h1 : 15 ≤ e := by
    by_contra h; have : e ≤ 14 := by omega
    have := Nat.pow_le_pow_right (by decide : 0 < 2) this; omega
  have h2 : e ≤ 20 := by
    by_contra h; have : 21 ≤ e := by omega
    have := Nat.pow_le_pow_right (by decide : 0 < 2) this; omega
  have he_cases : e = 15 ∨ e = 16 ∨ e = 17 ∨ e = 18 ∨ e = 19 ∨ e = 20 := by omega
  rcases he_cases with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem next_multiple_4096_spec (x : Usize) (hx : x.val ≤ 65536) :
    ∃ z : Usize, core.num.Usize.next_multiple_of x 4096#usize = ok z ∧
      z.val = ((x.val + 4095) / 4096) * 4096 := by
  have hmax := usize_max_ge
  have hval_eq : (if x.val % 4096 = 0 then x.val else x.val + (4096 - x.val % 4096)) =
      ((x.val + 4095) / 4096) * 4096 := by split <;> omega
  have hfit : (if x.val % 4096 = 0 then x.val else x.val + (4096 - x.val % 4096)) ≤ Usize.max := by
    rw [hval_eq]; omega
  refine ⟨⟨BitVec.ofNat _ (if x.val % 4096 = 0 then x.val else x.val + (4096 - x.val % 4096))⟩, ?_, ?_⟩
  · simp only [core.num.Usize.next_multiple_of, lit, Nat.reduceEqDiff, ↓reduceIte, hfit]
  · change (BitVec.ofNat System.Platform.numBits _).toNat = _
    have hbits : 2 ^ 32 ≤ 2 ^ System.Platform.numBits := by
      have hm : Usize.max = 2 ^ System.Platform.numBits - 1 := by
        simp [Usize.max, Usize.numBits, UScalarTy.Usize_numBits_eq]
      omega
    rw [BitVec.toNat_ofNat, hval_eq, Nat.mod_eq_of_lt (by omega)]

/-- Exact layout bounds for `sme2.scratch_layout n 65536` on all 6 valid flat chunk counts. -/
theorem scratch_layout_spec (n : Usize)
    (hn : n.val = 32 ∨ n.val = 64 ∨ n.val = 128 ∨ n.val = 256 ∨ n.val = 512 ∨ n.val = 1024) :
    ∃ cvs half : Usize, sme2.scratch_layout n 65536#usize = ok (cvs, half) ∧
      8 * n.val ≤ cvs.val ∧ cvs.val ≤ half.val ∧ half.val ≤ 65536 ∧
      max (32 * n.val) 1024 ≤ half.val - cvs.val ∧
      max (16 * n.val) 1024 ≤ 65536 - half.val := by
  have hmax := usize_max_ge
  have hn_le : n.val ≤ 1024 := by rcases hn with h | h | h | h | h | h <;> omega
  obtain ⟨i, hi, hi_v⟩ := uMul 8#usize n (by rw [lit]; omega)
  rw [lit] at hi_v
  obtain ⟨i1, hi1_ok, hi1_v⟩ := next_multiple_4096_spec i (by omega)
  obtain ⟨cvs, hcvs, hcvs_v⟩ := uAdd i1 1024#usize (by rw [lit, hi1_v]; omega)
  rw [lit] at hcvs_v
  have hi2_v : (core.cmp.impls.OrdUsize.max n 32#usize).val = max n.val 32 := by
    rw [core.cmp.impls.OrdUsize.max_val, lit]
  obtain ⟨i3, hi3, hi3_v⟩ := uMul 32#usize (core.cmp.impls.OrdUsize.max n 32#usize)
    (by rw [lit, hi2_v]; omega)
  rw [lit, hi2_v] at hi3_v
  have hi4_v : (core.num.Usize.saturating_sub i3 2048#usize).val = i3.val - 2048 := by
    have hlt : i3.val - 2048 < 2 ^ System.Platform.numBits :=
      lt_of_le_of_lt (Nat.sub_le ..) (by simpa [UScalar.size] using i3.hBounds)
    have hsub : (UScalar.saturating_sub i3 2048#usize).val = (i3.val - 2048) % 2 ^ System.Platform.numBits := by
      change (BitVec.ofNat System.Platform.numBits (Max.max 0 (i3.val - (2048#usize).val))).toNat = _
      simp [BitVec.toNat_ofNat]
    rw [show core.num.Usize.saturating_sub i3 2048#usize = UScalar.saturating_sub i3 2048#usize from rfl,
      hsub, Nat.mod_eq_of_lt hlt]
  obtain ⟨i5, hi5_ok, hi5_v⟩ := next_multiple_4096_spec (core.num.Usize.saturating_sub i3 2048#usize) (by omega)
  obtain ⟨i6, hi6, hi6_v⟩ := uAdd cvs i5 (by omega)
  obtain ⟨half, hhalf, hhalf_v⟩ := uAdd i6 2048#usize (by rw [lit]; omega)
  rw [lit] at hhalf_v
  have hi7_v : (core.cmp.impls.OrdUsize.max n 64#usize).val = max n.val 64 := by
    rw [core.cmp.impls.OrdUsize.max_val, lit]
  obtain ⟨i8, hi8, hi8_v⟩ := uMul 16#usize (core.cmp.impls.OrdUsize.max n 64#usize)
    (by rw [lit, hi7_v]; omega)
  rw [lit, hi7_v] at hi8_v
  obtain ⟨i9, hi9, hi9_v⟩ := uAdd half i8 (by omega)
  have hle_lim : i9 ≤ 65536#usize := (UScalar.le_equiv ..).mpr (by rw [lit]; omega)
  refine ⟨cvs, half, ?_, by omega, by omega, by omega, by omega, by omega⟩
  rw [sme2.scratch_layout]
  simp only [hi, bind_ok, hi1_ok, hcvs, Std.lift, hi3, hi5_ok, hi6, hhalf, hi8, hi9,
    massert, hle_lim, ↓reduceIte]

/-! ### Part 3: Path A — `sme2::walk_in_reduce_slices` (SME2 flat workspace) -/

/-- Split a list of `2 * p` words into `p` 64-byte parent blocks whose flat bytes equal
    `packFlat vs` and whose `parentBlocksFlat` equals `packFlat (layer d vs)`. -/
def pairBlocks : List Words → List BlockArr
  | x :: y :: rest => Top.joined (pack x) (pack y) :: pairBlocks rest
  | _ => []

theorem pairBlocks_length (vs : List Words) (heven : vs.length % 2 = 0) :
    (pairBlocks vs).length = vs.length / 2 := by
  match vs with
  | [] => rfl
  | [_] => simp at heven
  | _ :: _ :: rest =>
    simp only [pairBlocks, List.length_cons] at heven ⊢
    rw [pairBlocks_length rest (by omega)]; omega
termination_by vs.length

theorem pairBlocks_flatMap (vs : List Words) (heven : vs.length % 2 = 0) :
    (pairBlocks vs).flatMap Std.Array.val = packFlat vs := by
  match vs with
  | [] => rfl
  | [_] => simp at heven
  | x :: y :: rest =>
    simp only [List.length_cons] at heven
    rw [pairBlocks, List.flatMap_cons, pairBlocks_flatMap rest (by omega),
      packFlat_cons, packFlat_cons, ← List.append_assoc, Top.joined, Std.Array.from_val]
termination_by vs.length

theorem pairBlocks_parentBlocksFlat (key : CV) (flags : U8) (vs : List Words) (heven : vs.length % 2 = 0) :
    parentBlocksFlat key (flags ||| 4#u8) (pairBlocks vs) =
      packFlat (layer ⟨words key, flags.val.toUInt32⟩ vs) := by
  match vs with
  | [] => rfl
  | [_] => simp at heven
  | x :: y :: rest =>
    simp only [List.length_cons] at heven
    rw [pairBlocks, parentBlocksFlat, List.map_cons, packFlat_cons, parentBlockCv_joined,
      layer, packFlat_cons]
    congr 1
    exact pairBlocks_parentBlocksFlat key flags rest (by omega)
termination_by vs.length

theorem div_ceil_spec_val (x y : Usize) (hy : 0 < y.val) :
    ∃ z : Usize, core.num.Usize.div_ceil x y = ok z ∧ z.val = (x.val + y.val - 1) / y.val := by
  obtain ⟨z, hz, hle, hlt⟩ := Checked.succeeds (UScalar.div_ceil.spec_bounds x y (by omega))
  refine ⟨z, hz, ?_⟩
  by_cases hx : x.val = 0
  · rw [hx] at hle hlt ⊢
    have hz0 : z.val = 0 := by
      by_contra hnz
      have : y.val ≤ z.val * y.val := Nat.le_mul_of_pos_left y.val (by omega)
      omega
    rw [hz0]; symm; exact Nat.div_eq_of_lt (by omega)
  · have hq_le : (x.val + y.val - 1) / y.val ≤ z.val := by
      have : x.val + y.val - 1 < (z.val + 1) * y.val := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have h1 := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at this)
      omega
    have hz_le : z.val ≤ (x.val + y.val - 1) / y.val := by
      have hrem : (x.val + y.val - 1) / y.val * y.val + (x.val + y.val - 1) % y.val = x.val + y.val - 1 := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod ..
      have hmod : (x.val + y.val - 1) % y.val < y.val := Nat.mod_lt _ hy
      have h1 : z.val * y.val < ((x.val + y.val - 1) / y.val + 1) * y.val := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have h2 := Nat.lt_of_mul_lt_mul_right h1
      omega
    omega

/-- Reduction loop inside `sme2::walk_in_reduce_slices`: halves a power-of-two row of
    CVs from `count = 2^c` down to `keep = 2^k` while maintaining `subNodes`. -/
theorem walk_in_reduce_slices_loop_spec [leaves : Pending] {host : Runtime} (hl : Leaves host leaves)
    (to_ws : Slice U8 → Std.Array U8 65536#usize)
    (back0 back1 : (Slice U8 × Slice U8) → Slice U8)
    (key : CV) (flags : U8) (keep : Usize) (out tb cvs half : Slice U8)
    (a : Forest) (i n k c s : Nat)
    (count : Usize) (src_is_cvs : Bool)
    (hk : keep.val = 2 ^ k) (hc : count.val = 2 ^ c) (hkn : k ≤ c)
    (hn : count.val * 2 ^ s = n)
    (hcvs_len : max (32 * n) 1024 ≤ cvs.val.length)
    (hhalf_len : max (16 * n) 1024 ≤ half.val.length)
    (hsrc_half : src_is_cvs = false → count.val ≤ n / 2)
    (hout : 32 * keep.val ≤ out.val.length)
    (hcur : (if src_is_cvs then cvs else half).val.take (32 * count.val) =
      packFlat (subNodes ⟨words key, flags.val.toUInt32⟩ a i count.val (2 ^ s))) :
    ∃ res out' ws',
      sme2.walk_in_reduce_slices_loop to_ws back0 back1 key keep out tb cvs half
          (UScalar.cast .U32 (flags ||| 4#u8)) count src_is_cvs = ok (res, out', ws') ∧
        ((res = none ∧ out' = out) ∨
         (res = some keep ∧ FlatWrites out out' (packFlat (subNodes ⟨words key, flags.val.toUInt32⟩ a i keep.val (n / keep.val))))) := by
  have hmax := usize_max_ge
  have h32 : OUT_LEN = 32#usize := by unfold OUT_LEN; rfl
  have h16 : sme2.GROUP = 16#usize := by unfold sme2.GROUP; rfl
  by_cases hgt : count > keep
  · have hgt_v : keep.val < count.val := (UScalar.lt_equiv ..).mp hgt
    have hc_pos : 1 ≤ c := by
      rcases c with _ | c'
      · rw [hc, Nat.pow_zero] at hgt_v; have := Nat.two_pow_pos k; omega
      · omega
    have hcnt_even : count.val % 2 = 0 := by
      rw [hc, show c = (c - 1) + 1 by omega, Nat.pow_succ]; omega
    obtain ⟨parents, hpar_ok, hpar_v⟩ := uDiv count 2#usize (by rw [lit]; decide)
    rw [lit] at hpar_v
    have hpar_pow : parents.val = 2 ^ (c - 1) := by
      have h2 : count.val = 2 * 2 ^ (c - 1) := by
        conv => lhs; rw [hc, show c = (c - 1) + 1 by omega, Nat.pow_succ]
        omega
      omega
    have hpar_pos : 1 ≤ parents.val := by rw [hpar_pow]; exact Nat.two_pow_pos _
    obtain ⟨groups, hgrp_ok, hgrp_v⟩ := div_ceil_spec_val parents sme2.GROUP (by rw [h16, lit]; decide)
    rw [h16, lit] at hgrp_v
    have hgrp_pos : 1 ≤ groups.val := by omega
    have hpar_le_16g : parents.val ≤ 16 * groups.val := by omega
    have h16g_bound : 16 * groups.val ≤ max parents.val 16 := by
      by_cases hle16 : parents.val ≤ 16
      · have : groups.val = 1 := by omega
        omega
      · have : 16 ≤ parents.val := by omega
        have hdiv16 : parents.val % 16 = 0 := by
          rw [hpar_pow] at this ⊢
          have hge4 : 4 ≤ c - 1 := by
            by_contra hlt4; have : c - 1 ≤ 3 := by omega
            have := Nat.pow_le_pow_right (by decide : 0 < 2) this; omega
          have h16_eq : 2 ^ (c - 1) = 2 ^ (c - 5) * 2 ^ 4 := by
            rw [← Nat.pow_add, show c - 5 + 4 = c - 1 by omega]
          rw [h16_eq]; omega
        omega
    set vs := subNodes ⟨words key, flags.val.toUInt32⟩ a i count.val (2 ^ s)
    have hvs_len : vs.length = count.val := subNodes_length ..
    have hvs_even : vs.length % 2 = 0 := by rw [hvs_len]; exact hcnt_even
    set bs := pairBlocks vs
    have hbs_len : bs.length = parents.val := by rw [pairBlocks_length vs hvs_even, hvs_len, hpar_v]
    have hbs_flat : bs.flatMap Std.Array.val = packFlat vs := pairBlocks_flatMap vs hvs_even
    have hbs_pflat : parentBlocksFlat key (flags ||| 4#u8) bs =
        packFlat (subNodes ⟨words key, flags.val.toUInt32⟩ a i parents.val (2 ^ (s + 1))) := by
      rw [pairBlocks_parentBlocksFlat key flags vs hvs_even]
      have h2p : count.val = 2 * parents.val := by omega
      simp only [vs, h2p, layer_subNodes]
    have hsrc_ok : (if src_is_cvs then cvs else half).val.take (64 * bs.length) = bs.flatMap Std.Array.val := by
      rw [hbs_len, hbs_flat, show 64 * parents.val = 32 * count.val by omega]; exact hcur
    -- Dispatch both `src_is_cvs = true` and `src_is_cvs = false` via `hl.sme2_hash16_parents`
    cases hdir : src_is_cvs with
    | true =>
      rw [hdir] at hsrc_ok hcur
      simp only [↓reduceIte] at hsrc_ok hcur
      have hpar_le_halfn : parents.val ≤ n / 2 := by
        have h1 : 1 ≤ 2 ^ s := Nat.two_pow_pos s
        have h2 : count.val ≤ n := by rw [← hn]; exact Nat.le_mul_of_pos_right _ h1
        omega
      obtain ⟨ok2, half2, hcall, hok_t, hok_f⟩ := hl.sme2_hash16_parents cvs bs key (flags ||| 4#u8) half groups
        hgrp_pos (by omega) (by omega) hsrc_ok (by rw [hbs_len]; exact hpar_le_16g)
      cases ok2 with
      | false =>
        have hbody : sme2.walk_in_reduce_slices_loop.body to_ws back0 back1 key keep out tb
            (UScalar.cast .U32 (flags ||| 4#u8)) cvs half count true =
            ok (.done (none, out, to_ws (back0 (tb, back1 (cvs, half2))))) := by
          unfold sme2.walk_in_reduce_slices_loop.body
          simp only [hgt, ↓reduceIte, hpar_ok, bind_ok, hgrp_ok, sme2.call_sme2_hash16_parents,
            hcall, uncurry_apply_pair, Bool.false_eq_true]
        refine ⟨none, out, to_ws (back0 (tb, back1 (cvs, half2))), ?_, Or.inl ⟨rfl, rfl⟩⟩
        rw [sme2.walk_in_reduce_slices_loop, loop]
        simp only [hbody, bind_ok]
      | true =>
        obtain ⟨hh2_len, hh2_take⟩ := hok_t rfl
        rw [hbs_len, hbs_pflat] at hh2_take
        have hbody : sme2.walk_in_reduce_slices_loop.body to_ws back0 back1 key keep out tb
            (UScalar.cast .U32 (flags ||| 4#u8)) cvs half count true =
            ok (.cont (cvs, half2, parents, false)) := by
          unfold sme2.walk_in_reduce_slices_loop.body
          simp only [hgt, ↓reduceIte, hpar_ok, bind_ok, hgrp_ok, sme2.call_sme2_hash16_parents,
            hcall, uncurry_apply_pair, not_true_eq_false, decide_false]
        obtain ⟨res, out', ws', hrec, hpost⟩ := walk_in_reduce_slices_loop_spec hl to_ws back0 back1
          key flags keep out tb cvs half2 a i n k (c - 1) (s + 1) parents false
          hk hpar_pow (by
            by_contra hlt; have hkc : k = c := by omega
            subst hkc; rw [hk, hc] at hgt_v; omega)
          (by rw [hpar_pow, ← Nat.pow_add, show c - 1 + (s + 1) = c + s by omega, Nat.pow_add, ← hc]; exact hn)
          hcvs_len (by rw [hh2_len]; exact hhalf_len) (fun _ => hpar_le_halfn) hout
          (by simpa using hh2_take)
        refine ⟨res, out', ws', ?_, hpost⟩
        rw [sme2.walk_in_reduce_slices_loop, loop]
        simp only [hbody, bind_ok]
        exact hrec
    | false =>
      rw [hdir] at hsrc_ok hcur
      simp only [Bool.false_eq_true, ↓reduceIte] at hsrc_ok hcur
      have hcnt_le_halfn : count.val ≤ n / 2 := hsrc_half hdir
      have hpar_le_qtrn : parents.val ≤ n / 4 := by omega
      obtain ⟨ok2, cvs2, hcall, hok_t, hok_f⟩ := hl.sme2_hash16_parents half bs key (flags ||| 4#u8) cvs groups
        hgrp_pos (by omega) (by omega) hsrc_ok (by rw [hbs_len]; exact hpar_le_16g)
      cases ok2 with
      | false =>
        have hbody : sme2.walk_in_reduce_slices_loop.body to_ws back0 back1 key keep out tb
            (UScalar.cast .U32 (flags ||| 4#u8)) cvs half count false =
            ok (.done (none, out, to_ws (back0 (tb, back1 (cvs2, half))))) := by
          unfold sme2.walk_in_reduce_slices_loop.body
          simp only [hgt, ↓reduceIte, hpar_ok, bind_ok, hgrp_ok, Bool.false_eq_true,
            sme2.call_sme2_hash16_parents, hcall, uncurry_apply_pair]
        refine ⟨none, out, to_ws (back0 (tb, back1 (cvs2, half))), ?_, Or.inl ⟨rfl, rfl⟩⟩
        rw [sme2.walk_in_reduce_slices_loop, loop]
        simp only [hbody, bind_ok]
      | true =>
        obtain ⟨hc2_len, hc2_take⟩ := hok_t rfl
        rw [hbs_len, hbs_pflat] at hc2_take
        have hbody : sme2.walk_in_reduce_slices_loop.body to_ws back0 back1 key keep out tb
            (UScalar.cast .U32 (flags ||| 4#u8)) cvs half count false =
            ok (.cont (cvs2, half, parents, true)) := by
          unfold sme2.walk_in_reduce_slices_loop.body
          simp only [hgt, ↓reduceIte, hpar_ok, bind_ok, hgrp_ok, Bool.false_eq_true,
            sme2.call_sme2_hash16_parents, hcall, uncurry_apply_pair, not_false_eq_true, decide_true]
        obtain ⟨res, out', ws', hrec, hpost⟩ := walk_in_reduce_slices_loop_spec hl to_ws back0 back1
          key flags keep out tb cvs2 half a i n k (c - 1) (s + 1) parents true
          hk hpar_pow (by
            by_contra hlt; have hkc : k = c := by omega
            subst hkc; rw [hk, hc] at hgt_v; omega)
          (by rw [hpar_pow, ← Nat.pow_add, show c - 1 + (s + 1) = c + s by omega, Nat.pow_add, ← hc]; exact hn)
          (by rw [hc2_len]; exact hcvs_len) hhalf_len (by intro h; cases h) hout
          (by simpa using hc2_take)
        refine ⟨res, out', ws', ?_, hpost⟩
        rw [sme2.walk_in_reduce_slices_loop, loop]
        simp only [hbody, bind_ok]
        exact hrec
  · -- Loop finished: `count = keep`, copy `32 * keep` bytes from active buffer to `out`.
    have hcnt_eq : count.val = keep.val := by
      have hle : count.val ≤ keep.val := by have := mt (UScalar.lt_equiv ..).mpr hgt; omega
      have hge : keep.val ≤ count.val := by rw [hk, hc]; exact Nat.pow_le_pow_right (by decide) hkn
      omega
    have hsub_eq : 2 ^ s = n / keep.val := by
      rw [← hn, hcnt_eq, Nat.mul_div_cancel_left _ (by rw [hk]; exact Nat.two_pow_pos k)]
    obtain ⟨ob, hob, hob_v⟩ := uMul keep OUT_LEN (by rw [h32, lit]; have := out.property; omega)
    rw [h32, lit] at hob_v
    obtain ⟨so, back_o, hso, hso_v, hso_len, hback_o⟩ := sliceIndexMutRangeTo out ob (by rw [hob_v]; omega)
    have hactive_len : ob.val ≤ (if src_is_cvs then cvs else half).val.length := by
      cases hdir : src_is_cvs with
      | true =>
        simp only [↓reduceIte]
        have h1 : count.val ≤ n := by rw [← hn]; exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos s)
        omega
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        have := hsrc_half hdir; omega
    obtain ⟨sa, hsa, hsa_eq, hsa_len⟩ := sliceIndexRangeTo (if src_is_cvs then cvs else half) ob hactive_len
    have hcopy : core.slice.Slice.copy_from_slice core.marker.CopyU8 so sa = ok sa :=
      OneBlock.copy so sa (by omega)
    have hsa_want : sa.val = packFlat (subNodes ⟨words key, flags.val.toUInt32⟩ a i keep.val (n / keep.val)) := by
      rw [hsa_eq, hob_v, Nat.mul_comm, ← hcnt_eq, hcur, hcnt_eq, hsub_eq]
    have hfw : FlatWrites out (back_o sa) (packFlat (subNodes ⟨words key, flags.val.toUInt32⟩ a i keep.val (n / keep.val))) := by
      have hsub_w : FlatWrites so sa (packFlat (subNodes ⟨words key, flags.val.toUInt32⟩ a i keep.val (n / keep.val))) := by
        rw [← hsa_want]
        refine ⟨by omega, by omega, by simp, ?_⟩
        rw [List.drop_eq_nil_of_le (Nat.le_of_eq rfl), List.drop_eq_nil_of_le (by omega)]
      have h0 := flatWrites_subrange out out so sa (back_o sa) 0 ob.val [] _ (flatWrites_empty out) rfl
        (Nat.zero_le _) (by rw [hob_v]; omega) hso_v
        (by rw [packFlat_length, subNodes_length, hob_v]; omega) hsub_w (hback_o sa)
      simpa using h0
    refine ⟨some keep, back_o sa, to_ws (back0 (tb, back1 (cvs, half))), ?_, Or.inr ⟨rfl, hfw⟩⟩
    rw [sme2.walk_in_reduce_slices_loop, loop]
    cases hdir : src_is_cvs <;> simp only [hdir, ↓reduceIte, Bool.false_eq_true] at hsa hcopy ⊢ <;>
      simp only [sme2.walk_in_reduce_slices_loop.body, hgt, ↓reduceIte, Bool.false_eq_true,
        hob, bind_ok, hso, uncurry_apply_pair, hsa, hcopy]
termination_by count.val
decreasing_by
  all_goals rw [hpar_v]; exact Nat.div_lt_self (by omega) (by decide)

/-- Full `sme2::walk_in_reduce_slices` spec when `first.val = []` and `chunks = Chunks.full 1024 x`. -/
theorem walk_in_reduce_slices_spec [leaves : Pending] {host : Runtime} (hl : Leaves host leaves)
    (first chunks : Slice ChunkArr) (x : Input) (a : Forest) (i k c : Nat)
    (key : CV) (counter : U64) (flags : U8) (keep : Usize) (out : Slice U8)
    (n cvs_at half_at lg pg : Usize) (ws : Std.Array U8 65536#usize)
    (hfirst : first.val = [])
    (hchunks : chunks = Chunks.full 1024#usize x)
    (hview : View ⟨words key, flags.val.toUInt32⟩ a i x counter)
    (hxlen : x.val.length = 1024 * n.val)
    (hn_pow : n.val = 2 ^ c) (hk_pow : keep.val = 2 ^ k) (hkn : k ≤ c)
    (hn_pos : 1 ≤ n.val)
    (hpart : 18 * lg.val + 16 * pg.val = n.val)
    (hlay1 : 8 * n.val ≤ cvs_at.val) (hlay2 : cvs_at.val ≤ half_at.val) (hlay3 : half_at.val ≤ 65536)
    (hlay4 : max (32 * n.val) 1024 ≤ half_at.val - cvs_at.val)
    (hlay5 : max (16 * n.val) 1024 ≤ 65536 - half_at.val)
    (hctr : counter.val + n.val ≤ 2 ^ 64)
    (hout : 32 * keep.val ≤ out.val.length) :
    ∃ res out' ws',
      sme2.walk_in_reduce_slices first chunks key counter flags keep out n (cvs_at, half_at) lg pg ws =
          ok (res, out', ws') ∧
        ((res = none ∧ out' = out) ∨
         (res = some keep ∧ FlatWrites out out' (packFlat (subNodes ⟨words key, flags.val.toUInt32⟩ a i keep.val (n.val / keep.val))))) := by
  have hmax := usize_max_ge
  cases hto : Std.Array.to_slice_mut ws with
  | mk ws_s to_ws =>
  have hws_len : ws_s.val.length = 65536 := by
    have : ws_s = (Std.Array.to_slice_mut ws).1 := by rw [hto]
    rw [this]; simp [Std.Array.to_slice_mut]
  obtain ⟨⟨⟨tb, rest⟩, back0⟩, hsp0, htb_len, hrest_len, _, _, _⟩ := Checked.succeeds
    (core.slice.Slice.split_at_mut.spec ws_s cvs_at (by simp [Slice.length, hws_len]; omega))
  simp only [Slice.length, hws_len] at htb_len hrest_len
  obtain ⟨cvs_sz, hcvs_sz, hcvs_sz_v⟩ := uSub half_at cvs_at hlay2
  obtain ⟨⟨⟨cvs, half⟩, back1⟩, hsp1, hcvs_len, hhalf_len, _, _, _⟩ := Checked.succeeds
    (core.slice.Slice.split_at_mut.spec rest cvs_sz (by simp [Slice.length, hrest_len, hcvs_sz_v]; omega))
  simp only [Slice.length, hrest_len, hcvs_sz_v] at hcvs_len hhalf_len
  have hcs_flag : CHUNK_START = ok 1#u8 := by rw [CHUNK_START]; rfl
  have hce_flag : CHUNK_END = ok 2#u8 := by rw [CHUNK_END]; rfl
  have hcast_u32 : ∀ (b : U8), Std.lift (UScalar.cast .U32 b) = ok (UScalar.cast .U32 b) := fun _ => rfl
  have hor_lift : ∀ a b : U32, Std.lift (a ||| b) = ok (a ||| b) := fun _ _ => rfl
  have hshl8 := u32ShlStep 1#u32 8#u32 (by decide)
  have hshl16 := u32ShlStep 2#u32 16#u32 (by decide)
  have hcast1 : UScalar.cast .U32 1#u8 = 1#u32 := by apply UScalar.eq_of_val_eq; simp [UScalar.cast_val_eq]
  have hcast2 : UScalar.cast .U32 2#u8 = 2#u32 := by apply UScalar.eq_of_val_eq; simp [UScalar.cast_val_eq]
  have hlift_ws : Std.lift (Std.Array.to_slice_mut ws) = ok (ws_s, to_ws) := by rw [Std.lift, hto]
  have hchunks_len : chunks.val.length = n.val := by rw [hchunks]; simp [Chunks.full, hxlen]
  obtain ⟨b, tb1, cvs1, hflat, htb1_len, hflat_t, hflat_f⟩ := hl.sme2_flat_chunks first chunks key
    counter flags tb cvs n lg pg (by rw [hfirst]; simp) (by rw [hfirst, hchunks_len]; simp) hpart
    (by omega) (by omega) hctr
  have hflags_eq : (UScalar.cast .U32 flags ||| U32.wrapping_shl 1#u32 8#u32 ||| U32.wrapping_shl 2#u32 16#u32) =
      sme2ChunkFlags flags := rfl
  cases b with
  | false =>
    refine ⟨none, out, to_ws (back0 (tb1, back1 (cvs1, half))), ?_, Or.inl ⟨rfl, rfl⟩⟩
    rw [sme2.walk_in_reduce_slices]
    simp only [hlift_ws, bind_ok, hsp0, uncurry_apply_pair, hcvs_sz, hsp1, hcast_u32, hcs_flag,
      hce_flag, hcast1, hcast2, hshl8, hshl16, hor_lift, hflags_eq, sme2.call_sme2_flat_chunks,
      hflat, Bool.false_eq_true, ↓reduceIte]
  | true =>
    have hcvs1_w : FlatWrites cvs cvs1 (fullChunksFlat key flags (first.val ++ chunks.val) counter.val) := hflat_t rfl
    have hcnt_x : count x = n.val := by unfold count; omega
    have hpart0 : (Chunks.tail 1024#usize x).val.length = 0 := by
      simp [Chunks.tail, hxlen, Nat.mul_comm 1024 n.val]
    have hsing_eq : fullChunksFlat key flags (first.val ++ chunks.val) counter.val =
        packFlat (subNodes ⟨words key, flags.val.toUInt32⟩ a i n.val 1) := by
      rw [hfirst, List.nil_append, hchunks, fullChunksFlat]
      have h1 := (chunks1024_singles key flags x counter.val (by omega)).1 hpart0
      rw [h1.2, ← hcnt_x, subNodes_one_eq_singles ⟨words key, flags.val.toUInt32⟩ a i x counter hview]
    have hcvs1_take : cvs1.val.take (32 * n.val) =
        packFlat (subNodes ⟨words key, flags.val.toUInt32⟩ a i n.val (2 ^ 0)) := by
      have hlen_f : (fullChunksFlat key flags (first.val ++ chunks.val) counter.val).length = 32 * n.val := by
        rw [hsing_eq, packFlat_length, subNodes_length]
      have htake := hcvs1_w.2.2.1
      rw [hlen_f, hsing_eq] at htake
      exact htake
    have hpflag : PARENT = ok 4#u8 := by rw [PARENT]; rfl
    have hlift_p : Std.lift (flags ||| 4#u8) = ok (flags ||| 4#u8) := rfl
    obtain ⟨res, out', ws', hloop, hpost⟩ := walk_in_reduce_slices_loop_spec hl to_ws back0 back1
      key flags keep out tb1 cvs1 half a i n.val k c 0 n true
      hk_pow hn_pow hkn (by simp) (by rw [hcvs1_w.1]; omega) (by omega)
      (by intro h; cases h) hout (by simpa using hcvs1_take)
    refine ⟨res, out', ws', ?_, hpost⟩
    rw [sme2.walk_in_reduce_slices]
    simp only [hlift_ws, bind_ok, hsp0, uncurry_apply_pair, hcvs_sz, hsp1, hcast_u32, hcs_flag,
      hce_flag, hcast1, hcast2, hshl8, hshl16, hor_lift, hflags_eq, sme2.call_sme2_flat_chunks,
      hflat, ↓reduceIte, hpflag, hlift_p, hloop]

/-! ### Part 4: Path B — `sme2::walk_neon_contended` (exact binary-bit Merkle stack) -/

/-- Exact number of trailing zero bits of a positive natural number. -/
def natCtz : Nat → Nat
  | 0 => 0
  | n + 1 => if (n + 1) % 2 = 0 then 1 + natCtz ((n + 1) / 2) else 0
termination_by n => n

theorem natCtz_odd (k : Nat) : natCtz (2 * k + 1) = 0 := by
  unfold natCtz; simp

theorem natCtz_even (k : Nat) (hk : 0 < k) : natCtz (2 * k) = 1 + natCtz k := by
  rcases k with _ | k'
  · omega
  · conv => lhs; rw [show 2 * (k' + 1) = (2 * k' + 1) + 1 by omega, natCtz]
    have hmod : (2 * k' + 1 + 1) % 2 = 0 := by omega
    have hdiv : (2 * k' + 1 + 1) / 2 = k' + 1 := by omega
    simp [hmod, hdiv]

theorem natCtz_testBit_true (n : Nat) (hn : 0 < n) : n.testBit (natCtz n) = true := by
  rcases Nat.even_or_odd' n with ⟨k, h | h⟩
  · have hk : 0 < k := by omega
    have hlt : k < n := by omega
    rw [h, natCtz_even k hk, Nat.add_comm 1, Nat.testBit_succ]
    simpa [Nat.mul_div_cancel_left k (by decide : 0 < 2)] using natCtz_testBit_true k hk
  · rw [h, natCtz_odd]; simp [Nat.testBit_zero]
termination_by n

theorem natCtz_testBit_false (n j : Nat) (hj : j < natCtz n) : n.testBit j = false := by
  match hn : n with
  | 0 => simp [natCtz] at hj
  | n' + 1 =>
    rcases Nat.even_or_odd' (n' + 1) with ⟨k, heq | heq⟩
    · have hk : 0 < k := by omega
      have hlt : k < n'.succ := by omega
      rw [heq] at hj ⊢
      rw [natCtz_even k hk] at hj
      cases j with
      | zero => simp [Nat.testBit_zero]
      | succ j' =>
        rw [Nat.testBit_succ]
        simpa [Nat.mul_div_cancel_left k (by decide : 0 < 2)] using
          natCtz_testBit_false k j' (by omega)
    · rw [heq, natCtz_odd] at hj; omega
termination_by n
decreasing_by exact hlt

theorem usize_trailing_zeros_val (n : Usize) (hn : 0 < n.val) (hlt : n.val < 2 ^ 32) :
    ∃ z : U32, core.num.Usize.trailing_zeros n = ok z ∧ z.val = natCtz n.val := by
  have hnz : n.bv ≠ 0 := by
    intro e; change 0 < n.bv.toNat at hn; rw [e] at hn; exact Nat.lt_irrefl _ hn
  have h1 : n.val.testBit n.bv.ctz.toNat = true := BitVec.getLsbD_true_ctz_of_ne_zero hnz
  have h2 : ∀ j < n.bv.ctz.toNat, n.val.testBit j = false := fun j hj =>
    BitVec.getLsbD_false_of_lt_ctz hj
  have hctz : n.bv.ctz.toNat = natCtz n.val := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt' | hgt'
    · exact absurd h1 (by rw [natCtz_testBit_false n.val _ hlt']; decide)
    · exact absurd (natCtz_testBit_true n.val hn) (by rw [h2 _ hgt']; decide)
  have hctz_lt32 : natCtz n.val < 32 := by
    by_contra hge
    have hpow : 2 ^ 32 ≤ 2 ^ natCtz n.val := Nat.pow_le_pow_right (by decide) (by omega)
    have hdiv : 2 ^ natCtz n.val ≤ n.val := by
      have htb := natCtz_testBit_true n.val hn
      rw [Nat.testBit, Nat.shiftRight_eq_div_pow] at htb
      by_contra hlt2; have : n.val / 2 ^ natCtz n.val = 0 := Nat.div_eq_of_lt (by omega)
      simp [this] at htb
    omega
  refine ⟨⟨BitVec.ofNat 32 n.bv.ctz.toNat⟩, rfl, ?_⟩
  change (BitVec.ofNat 32 n.bv.ctz.toNat).toNat = natCtz n.val
  rw [hctz, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- Canonical BLAKE3 Merkle stack after pushing `m` subtrees of size `2^h` starting at `base`. -/
def bitStack (d : Domain) (a : Forest) (base : Nat) : Nat → Nat → List Words
  | _, 0 => []
  | h, m + 1 =>
    let half := bitStack d a base (h + 1) ((m + 1) / 2)
    if (m + 1) % 2 = 1 then half ++ [(node d a (base + m * 2 ^ h) (2 ^ h)).cv] else half
termination_by _ m => m

theorem bitStack_zero (d : Domain) (a : Forest) (base h : Nat) :
    bitStack d a base h 0 = [] := by unfold bitStack; rfl

theorem bitStack_even (d : Domain) (a : Forest) (base h k : Nat) :
    bitStack d a base h (2 * k) = bitStack d a base (h + 1) k := by
  cases k with
  | zero => simp [bitStack_zero]
  | succ k' =>
    rw [show 2 * (k' + 1) = (2 * k' + 1) + 1 by omega, bitStack]
    have hmod : (2 * k' + 1 + 1) % 2 ≠ 1 := by omega
    have hdiv : (2 * k' + 1 + 1) / 2 = k' + 1 := by omega
    simp [hmod, hdiv]

theorem bitStack_odd (d : Domain) (a : Forest) (base h k : Nat) :
    bitStack d a base h (2 * k + 1) =
      bitStack d a base (h + 1) k ++ [(node d a (base + (2 * k) * 2 ^ h) (2 ^ h)).cv] := by
  rw [bitStack]
  simp [show (2 * k + 1) / 2 = k by omega]

theorem bitStack_pow2 (d : Domain) (a : Forest) (base h s : Nat) :
    bitStack d a base h (2 ^ s) = [(node d a base (2 ^ (h + s))).cv] := by
  induction s generalizing h with
  | zero =>
    rw [Nat.pow_zero, show (1 : Nat) = 2 * 0 + 1 by rfl, bitStack_odd, bitStack_zero]
    simp
  | succ s ih =>
    rw [Nat.pow_succ, Nat.mul_comm _ 2, bitStack_even, ih (h + 1),
      show h + 1 + s = h + (s + 1) by omega]

theorem bitStack_length_lt (d : Domain) (a : Forest) (base k m h : Nat) (hm : m < 2 ^ k) :
    (bitStack d a base h m).length ≤ k := by
  induction k generalizing m h with
  | zero =>
    have hm0 : m = 0 := by rw [Nat.pow_zero] at hm; omega
    subst hm0; simp [bitStack_zero]
  | succ k ih =>
    rcases Nat.even_or_odd' m with ⟨q, rfl | rfl⟩
    · rw [bitStack_even]
      have hq : q < 2 ^ k := by rw [Nat.pow_succ] at hm; omega
      exact Nat.le_trans (ih q (h + 1) hq) (Nat.le_succ k)
    · rw [bitStack_odd, List.length_append, List.length_singleton]
      have hq : q < 2 ^ k := by rw [Nat.pow_succ] at hm; omega
      exact Nat.add_le_add_right (ih q (h + 1) hq) 1

/-- Pure functional model of `merge_stack` doing `r` merges on top of a word stack. -/
def mergeTop (d : Domain) : Nat → List Words → List Words
  | 0, st => st
  | r + 1, st =>
    match st.reverse with
    | right :: left :: rest =>
      mergeTop d r (rest.reverse ++ [(Blake3.parentNode d.key d.mode left right).cv])
    | _ => st

theorem mergeTop_step (d : Domain) (r : Nat) (init : List Words) (left right : Words) :
    mergeTop d (r + 1) (init ++ [left, right]) =
      mergeTop d r (init ++ [(Blake3.parentNode d.key d.mode left right).cv]) := by
  have hrev : (init ++ [left, right]).reverse = right :: left :: init.reverse := by simp
  rw [mergeTop, hrev]; simp [List.reverse_reverse]

/-- Core Merkle stack recurrence: pushing chunk `m` of size `2^h` and merging `natCtz (m + 1)`
    times transitions `bitStack d a base h m` to `bitStack d a base h (m + 1)`. -/
theorem mergeTop_bitStack (d : Domain) (a : Forest) (base h m : Nat) :
    mergeTop d (natCtz (m + 1)) (bitStack d a base h m ++ [(node d a (base + m * 2 ^ h) (2 ^ h)).cv]) =
      bitStack d a base h (m + 1) := by
  rcases Nat.even_or_odd' m with ⟨q, h_m | h_m⟩
  · rw [h_m, natCtz_odd, mergeTop, bitStack_odd, bitStack_even]
  · have hq1 : 0 < q + 1 := Nat.succ_pos q
    have hlt : q < m := by omega
    have heq : 2 * q + 1 + 1 = 2 * (q + 1) := by omega
    rw [h_m, heq, natCtz_even (q + 1) hq1, Nat.add_comm 1, bitStack_odd, bitStack_even,
      List.append_assoc, List.singleton_append, mergeTop_step]
    have hge2 : 2 ≤ 2 ^ (h + 1) := by rw [Nat.pow_succ]; have := Nat.two_pow_pos h; omega
    have hleft : Blake3.leftCount (2 ^ (h + 1)) = 2 ^ h := Blake3.full_splits_in_half h
    have hright : 2 ^ (h + 1) - 2 ^ h = 2 ^ h := by rw [Nat.pow_succ]; omega
    have hoff1 : base + 2 * q * 2 ^ h = base + q * 2 ^ (h + 1) := by
      rw [Nat.pow_succ]; ring_nf
    have hoff2 : base + (2 * q + 1) * 2 ^ h = base + q * 2 ^ (h + 1) + 2 ^ h := by
      rw [Nat.pow_succ]; ring_nf
    have hparent : (Blake3.parentNode d.key d.mode
        (node d a (base + 2 * q * 2 ^ h) (2 ^ h)).cv
        (node d a (base + (2 * q + 1) * 2 ^ h) (2 ^ h)).cv).cv =
        (node d a (base + q * 2 ^ (h + 1)) (2 ^ (h + 1))).cv := by
      rw [hoff1, hoff2, forkNode d a (base + q * 2 ^ (h + 1)) (2 ^ (h + 1)) hge2, hleft, hright]
    rw [hparent]
    exact mergeTop_bitStack d a base (h + 1) q
termination_by m

theorem natCtz_le_bitStack (d : Domain) (a : Forest) (base h m : Nat) :
    natCtz (m + 1) ≤ (bitStack d a base h m).length := by
  rcases Nat.even_or_odd' m with ⟨q, h_m | h_m⟩
  · rw [h_m, natCtz_odd]; exact Nat.zero_le _
  · have hlt : q < m := by omega
    rw [h_m, show 2 * q + 1 + 1 = 2 * (q + 1) by omega, natCtz_even (q + 1) (Nat.succ_pos q),
      bitStack_odd, List.length_append, List.length_singleton, Nat.add_comm 1]
    exact Nat.add_le_add_right (natCtz_le_bitStack d a base (h + 1) q) 1
termination_by m

private theorem merge_parent_neon_aux {host : Runtime} (hc1 : OneBlock.C1 host)
    (key : CV) (flags : U8) (l r : Words) (pb0 : Std.Array U8 64#usize) :
    (do
      let (s, index_mut_back) ←
        core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeToUsizeSlice U8)) pb0 { «end» := OUT_LEN }
      let s1 ← Std.lift (Std.Array.to_slice (pack l))
      let s2 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s s1
      let parent_block1 := index_mut_back s2
      let (s3, index_mut_back1) ←
        core.array.Array.index_mut (core.ops.index.IndexMutSlice
          (core.slice.index.SliceIndexRangeFromUsizeSlice U8)) parent_block1 { start := OUT_LEN }
      let s4 ← Std.lift (Std.Array.to_slice (pack r))
      let s5 ← core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 s4
      let parent_block2 := index_mut_back1 s5
      let i ← Std.lift (UScalar.cast .U8 BLOCK_LEN)
      let i1 ← PARENT
      let i2 ← Std.lift (flags ||| i1)
      let key1 ← platform.Platform.compress_in_place platform.Platform.NEON key parent_block2 i 0#u64 i2
      hasher.le_bytes key1) =
      ok (pack (Blake3.parentNode (words key) flags.val.toUInt32 l r).cv) := by
  have h32 : OUT_LEN = 32#usize := by unfold OUT_LEN; rfl
  have hle32_64 : OUT_LEN ≤ 64#usize := by
    rw [h32, UScalar.le_equiv, UScalar.ofNatCore_val_eq, UScalar.ofNatCore_val_eq]; decide
  obtain ⟨⟨s, back0⟩, hidx0, _, hs_len, hback0⟩ := Checked.succeeds
    (Array.index_mut_SliceIndexRangeToUsizeSlice pb0 { «end» := OUT_LEN } hle32_64)
  have hcp0 : core.slice.Slice.copy_from_slice core.marker.CopyU8 s (pack l).to_slice = ok (pack l).to_slice :=
    OneBlock.copy s (pack l).to_slice (by simp only [Slice.length] at hs_len; rw [hs_len, h32, lit]; simp)
  set pb1 := back0 (pack l).to_slice
  obtain ⟨⟨s3, back1⟩, hidx1, _, hs3_len, hback1⟩ := Checked.succeeds
    (Array.index_mut_SliceIndexRangeFromUsizeSlice pb1 { start := OUT_LEN } hle32_64)
  have hcp1 : core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 (pack r).to_slice = ok (pack r).to_slice :=
    OneBlock.copy s3 (pack r).to_slice (by simp only [Slice.length] at hs3_len; rw [hs3_len, h32, lit]; simp)
  set pb2 := back1 (pack r).to_slice
  have hpb2_eq : pb2 = Top.joined (pack l) (pack r) := by
    apply array_ext
    have hlen_pl : (pack l).val.length = 32 := by simp
    have hlen_pr : (pack r).val.length = 32 := by simp
    have hlen_l : (pack l).to_slice.val.length = 32 := by rw [Std.Array.val_to_slice]; exact hlen_pl
    have hlen_r : (pack r).to_slice.val.length = 32 := by rw [Std.Array.val_to_slice]; exact hlen_pr
    have hpb0_len : pb0.val.length = 64 := by simp
    have hpb1_v : pb1.val = (pack l).val ++ pb0.val.drop 32 := by
      rw [hback0 (pack l).to_slice, List.setSlice!, List.take_zero, List.nil_append, Nat.sub_zero,
        Nat.min_eq_left (by omega), List.take_length, Nat.zero_add, hlen_l, Std.Array.val_to_slice]
    have hpb1_len : pb1.val.length = 64 := by simp
    have htr : (pack r).to_slice.val.take 32 = (pack r).val := by
      rw [Std.Array.val_to_slice, List.take_of_length_le (by omega)]
    have hout32 : OUT_LEN.val = 32 := by rw [h32]; rfl
    rw [hback1 (pack r).to_slice, List.setSlice!, hout32, hlen_r, Nat.min_eq_left (by omega),
      htr, show 32 + 32 = 64 by decide, List.drop_eq_nil_of_le (by omega),
      List.append_nil, hpb1_v, List.take_left' hlen_pl,
      Top.joined, Std.Array.from_val]
  have hbl : UScalar.cast .U8 BLOCK_LEN = 64#u8 := by
    apply UScalar.eq_of_val_eq; unfold BLOCK_LEN; simp [UScalar.cast_val_eq]
  have hpflag : PARENT = ok 4#u8 := by rw [PARENT]; rfl
  dsimp only [pb1, pb2] at hidx1 hpb2_eq
  simp only [hidx0, bind_ok, uncurry_apply_pair, Std.lift, hcp0, hidx1, hcp1, hbl, hpflag, hpb2_eq]
  rw [OneBlock.dispatch platform.Platform.NEON key _ 64#u8 0#u64 (flags ||| 4#u8) (by decide),
    hc1 key _ 0#u64 64#u8 (flags ||| 4#u8) (by decide), bind_ok, Top.encode,
    OneBlock.compressed, words_rust, Top.blockWords, flags_or_parent]
  rfl

theorem merge_parent_neon_spec {host : Runtime} (hc1 : OneBlock.C1 host)
    (key : CV) (flags : U8) (l r : Words) :
    sme2.merge_parent_neon (pack l) (pack r) key flags =
      ok (pack (Blake3.parentNode (words key) flags.val.toUInt32 l r).cv) :=
  merge_parent_neon_aux hc1 key flags l r (Std.Array.repeat 64#usize 0#u8)

/-- `sme2::merge_stack_loop` merges the top `merges - m` pairs on `stack[..sp]`. -/
theorem merge_stack_loop_spec {host : Runtime} (hc1 : OneBlock.C1 host)
    (key : CV) (flags : U8) (stack : Std.Array Digest 11#usize) (sp : Usize)
    (merges m : U32) (vs : List Words)
    (hm : m.val ≤ merges.val)
    (hsp : sp.val = vs.length) (hsp11 : sp.val ≤ 11)
    (henough : merges.val - m.val < vs.length)
    (hstk : stack.val.take sp.val = vs.map pack) :
    ∃ sp' stack', sme2.merge_stack_loop stack sp merges key flags m = ok (sp', stack') ∧
      sp'.val = vs.length - (merges.val - m.val) ∧
      stack'.val.take sp'.val = (mergeTop ⟨words key, flags.val.toUInt32⟩ (merges.val - m.val) vs).map pack := by
  have hmax := usize_max_ge
  by_cases hlt : m < merges
  · have hmlt : m.val < merges.val := (UScalar.lt_equiv ..).mp hlt
    have hsp2 : 2 ≤ sp.val := by omega
    obtain ⟨sp1, hsp1, hsp1_v⟩ := uSub sp 1#usize (by rw [lit]; omega)
    rw [lit] at hsp1_v
    obtain ⟨prev, hprev, hprev_v⟩ := uSub sp1 1#usize (by rw [lit]; omega)
    rw [lit] at hprev_v
    obtain ⟨r_dig, hr_ok, hr_eq⟩ := Checked.succeeds (Std.Array.index_usize_spec stack sp1 (by simp; omega))
    obtain ⟨l_dig, hl_ok, hl_eq⟩ := Checked.succeeds (Std.Array.index_usize_spec stack prev (by simp; omega))
    have hvs_len2 : 2 ≤ vs.length := by omega
    have hvs_split : ∃ init l r, vs = init ++ [l, r] ∧ init.length = prev.val := by
      have h1 : vs = vs.take prev.val ++ vs.drop prev.val := (List.take_append_drop ..).symm
      have hdlen : (vs.drop prev.val).length = 2 := by rw [List.length_drop]; omega
      cases hd : vs.drop prev.val with
      | nil => simp [hd] at hdlen
      | cons l rest =>
        cases hrest : rest with
        | nil => simp [hd, hrest] at hdlen
        | cons r rest2 =>
          have hnil : rest2 = [] := by
            have hlen2 : (l :: r :: rest2).length = 2 := by rw [← hrest, ← hd, hdlen]
            cases rest2 with
            | nil => rfl
            | cons _ _ => simp at hlen2
          subst hnil
          exact ⟨vs.take prev.val, l, r, by rw [← hrest, ← hd]; exact h1, by rw [List.length_take]; omega⟩
    obtain ⟨init, l, r, hvs_eq, hinit_len⟩ := hvs_split
    have hprev_lt_stk : prev.val < stack.val.length := by rw [stack.property, lit]; omega
    have hsp1_lt_stk : sp1.val < stack.val.length := by rw [stack.property, lit]; omega
    have hl_dig : l_dig = pack l := by
      have hget : (stack.val.take sp.val)[prev.val]? = (vs.map pack)[prev.val]? :=
        congrArg (·[prev.val]?) hstk
      rw [List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hprev_lt_stk,
        hvs_eq, List.map_append, List.getElem?_append_right (by rw [List.length_map]; omega),
        List.length_map, hinit_len, Nat.sub_self, List.map_cons, List.getElem?_cons_zero] at hget
      rw [hl_eq]
      exact Option.some.inj hget
    have hr_dig : r_dig = pack r := by
      have hget : (stack.val.take sp.val)[sp1.val]? = (vs.map pack)[sp1.val]? :=
        congrArg (·[sp1.val]?) hstk
      rw [List.getElem?_take_of_lt (by omega), List.getElem?_eq_getElem hsp1_lt_stk,
        hvs_eq, List.map_append, List.getElem?_append_right (by rw [List.length_map]; omega),
        List.length_map, show sp1.val - init.length = 1 by omega, List.map_cons, List.map_cons,
        List.getElem?_cons_succ, List.getElem?_cons_zero] at hget
      rw [hr_eq]
      exact Option.some.inj hget
    have hmerge := merge_parent_neon_spec hc1 key flags l r
    let merged := (Blake3.parentNode (words key) flags.val.toUInt32 l r).cv
    obtain ⟨stack1, hupd_ok, hupd_v⟩ := Checked.succeeds
      (Std.Array.update_spec stack prev (pack merged) (by simp; omega))
    have hu32max : U32.max = 2 ^ 32 - 1 := by simp [U32.max, U32.numBits]
    have hm1_bound : m.val + 1 ≤ U32.max := by
      have := merges.hBounds; rw [UScalarTy.U32_numBits_eq] at this; rw [hu32max]; omega
    obtain ⟨m1, hm1_ok, hm1_v⟩ := Checked.succeeds (U32.add_spec (x := m) (y := 1#u32) (by rw [lit]; exact hm1_bound))
    have hm1_w : U32.wrapping_add m 1#u32 = m1 := by
      apply UScalar.eq_of_val_eq
      rw [U32.wrapping_add_val_eq, ← hm1_v, UScalar.size]; exact Nat.mod_eq_of_lt m1.hBounds
    have hm1_all : m + 1#u32 = ok m1 ∧ U32.wrapping_add m 1#u32 = m1 ∧ Std.lift m1 = ok m1 :=
      ⟨hm1_ok, hm1_w, rfl⟩
    rw [lit] at hm1_v
    have hstk1 : stack1.val.take sp1.val = (init ++ [merged]).map pack := by
      apply List.ext_getElem?
      intro idx
      by_cases hlt_idx : idx < sp1.val
      · rw [List.getElem?_take_of_lt hlt_idx, hupd_v, Std.Array.set_val_eq]
        by_cases hlast : idx = prev.val
        · subst hlast
          rw [List.getElem?_set_self (by rw [stack.property, lit]; omega),
            List.map_append, List.getElem?_append_right (by rw [List.length_map]; omega),
            List.length_map, hinit_len, Nat.sub_self, List.map_cons, List.getElem?_cons_zero]
        · rw [List.getElem?_set_ne (by omega)]
          have hget : (stack.val.take sp.val)[idx]? = (vs.map pack)[idx]? :=
            congrArg (·[idx]?) hstk
          rw [List.getElem?_take_of_lt (by omega), hvs_eq, List.map_append,
            List.getElem?_append_left (by rw [List.length_map]; omega)] at hget
          rw [List.map_append, List.getElem?_append_left (by rw [List.length_map]; omega), hget]
      · rw [List.getElem?_eq_none (by rw [List.length_take]; omega),
          List.getElem?_eq_none (by rw [List.length_map, List.length_append, List.length_singleton]; omega)]
    have hbody : sme2.merge_stack_loop.body merges key flags stack sp m = ok (.cont (stack1, sp1, m1)) := by
      unfold sme2.merge_stack_loop.body
      dsimp only [merged] at hupd_ok
      simp only [hlt, ↓reduceIte, hsp1, bind_ok, hprev, hr_ok, hl_ok, hl_dig, hr_dig,
        hmerge, hupd_ok, hm1_all]
    obtain ⟨sp', stack', hrec, hsp'_v, hstk'⟩ := merge_stack_loop_spec hc1 key flags stack1 sp1 merges m1
      (init ++ [merged]) (by omega) (by rw [List.length_append, List.length_singleton]; omega)
      (by omega) (by rw [List.length_append, List.length_singleton]; omega) hstk1
    refine ⟨sp', stack', ?_, by rw [hsp'_v, List.length_append, List.length_singleton]; omega, ?_⟩
    · rw [sme2.merge_stack_loop, loop]; simp only [hbody, bind_ok]; exact hrec
    · rw [hstk', show merges.val - m.val = (merges.val - m1.val) + 1 by omega, hvs_eq, mergeTop_step]
  · have hmeq : m.val = merges.val := by have := mt (UScalar.lt_equiv ..).mpr hlt; omega
    refine ⟨sp, stack, ?_, by omega, by simp [show merges.val - m.val = 0 by omega, mergeTop, hstk]⟩
    rw [sme2.merge_stack_loop, loop]
    simp only [sme2.merge_stack_loop.body, hlt, ↓reduceIte, bind_ok]
termination_by merges.val - m.val
decreasing_by exact Nat.sub_lt_sub_left hmlt (hm1_v ▸ Nat.lt_succ_self m.val)


/-- `sme2::push_group_cvs_loop` pushes `step - j` consecutive 32-byte chunk CVs from
    `group_cvs[32*j .. 32*step]` onto the Merkle stack and collapses trailing zeros. -/
theorem push_group_cvs_loop_spec {host : Runtime} (hc1 : OneBlock.C1 host)
    (group_cvs : Std.Array U8 512#usize) (step : Usize)
    (stack : Std.Array Digest 11#usize) (sp pushed : Usize)
    (key : CV) (flags : U8) (j : Usize)
    (a : Forest) (base : Nat)
    (hj : j.val ≤ step.val) (hstep16 : step.val ≤ 16)
    (hpushed_bound : pushed.val + (step.val - j.val) ≤ 512)
    (hsp : sp.val = (bitStack ⟨words key, flags.val.toUInt32⟩ a base 0 pushed.val).length)
    (hstk : stack.val.take sp.val = (bitStack ⟨words key, flags.val.toUInt32⟩ a base 0 pushed.val).map pack)
    (hgcvs : ∀ u, j.val ≤ u → u < step.val →
      (group_cvs.val.drop (32 * u)).take 32 =
        (pack (node ⟨words key, flags.val.toUInt32⟩ a (base + pushed.val + (u - j.val)) 1).cv).val) :
    ∃ stack' sp' pushed',
      sme2.push_group_cvs_loop group_cvs step stack sp pushed key flags j = ok (stack', sp', pushed') ∧
        pushed'.val = pushed.val + (step.val - j.val) ∧
        sp'.val = (bitStack ⟨words key, flags.val.toUInt32⟩ a base 0 pushed'.val).length ∧
        stack'.val.take sp'.val = (bitStack ⟨words key, flags.val.toUInt32⟩ a base 0 pushed'.val).map pack := by
  have hmax := usize_max_ge
  have h32 : OUT_LEN = 32#usize := by unfold OUT_LEN; rfl
  let d : Domain := ⟨words key, flags.val.toUInt32⟩
  by_cases hlt : j < step
  · have hjlt : j.val < step.val := (UScalar.lt_equiv ..).mp hlt
    have hpushed_lt512 : pushed.val < 512 := by omega
    have hsp_le9 : sp.val ≤ 9 := by
      rw [hsp]; exact bitStack_length_lt d a base 9 pushed.val 0 (by omega)
    obtain ⟨next_j, hnj, hnj_v⟩ := uAdd j 1#usize (by rw [lit]; omega)
    rw [lit] at hnj_v
    obtain ⟨⟨elem, idx_back⟩, hidx, _, hidx_back⟩ := Checked.succeeds
      (Std.Array.index_mut_usize_spec stack sp (by simp; omega))
    obtain ⟨lo, hlo, hlo_v⟩ := uMul j OUT_LEN (by rw [h32, lit]; omega)
    obtain ⟨hi, hhi, hhi_v⟩ := uMul next_j OUT_LEN (by rw [h32, lit, hnj_v]; omega)
    rw [h32, lit] at hlo_v hhi_v
    have hsp_d : sp.val = (bitStack d a base 0 pushed.val).length := hsp
    have hstk_d : stack.val.take sp.val = (bitStack d a base 0 pushed.val).map pack := hstk
    obtain ⟨s1, hs1_ok, hs1_eq, hs1_len⟩ := Checked.succeeds
      (Array.index_SliceIndexRangeUsizeSlice.step group_cvs { start := lo, «end» := hi }
        (by rw [UScalar.le_equiv, hlo_v, hhi_v]; omega)
        (by rw [UScalar.le_equiv, hhi_v, lit]; omega))
    have hcopy : core.slice.Slice.copy_from_slice core.marker.CopyU8 elem.to_slice s1 = ok s1 :=
      OneBlock.copy elem.to_slice s1 (by simp only [Slice.length] at hs1_len; simp [hs1_len]; omega)
    obtain ⟨sp1, hsp1, hsp1_v⟩ := uAdd sp 1#usize (by rw [lit]; omega)
    rw [lit] at hsp1_v
    obtain ⟨pushed1, hp1, hp1_v⟩ := uAdd pushed 1#usize (by rw [lit]; omega)
    rw [lit] at hp1_v
    let cv_w := (node d a (base + pushed.val) 1).cv
    have hs1_val : s1.val = (pack cv_w).val := by
      rw [hs1_eq, List.slice, hlo_v, hhi_v, hnj_v,
        show (j.val + 1) * 32 - j.val * 32 = 32 by omega, Nat.mul_comm j.val 32]
      simpa [d, cv_w] using hgcvs j.val (Nat.le_refl _) hjlt
    let elem1 := (Std.Array.to_slice_mut elem).2 s1
    have helem1 : elem1 = pack cv_w := by
      apply array_ext
      simp only [elem1, Std.Array.to_slice_mut, Std.Array.from_slice]
      have hlen32 : s1.val.length = 32 := by rw [hs1_val, Std.Array.property, lit]
      simp [hs1_val]
    let stack1 := idx_back elem1
    have hstk1 : stack1.val.take sp1.val = (bitStack d a base 0 pushed.val ++ [cv_w]).map pack := by
      have hset : stack1.val = stack.val.set sp.val (pack cv_w) := by
        simp only [stack1, hidx_back, helem1, Std.Array.set_val_eq]
      apply List.ext_getElem?
      intro u
      by_cases hlt_u : u < sp1.val
      · rw [List.getElem?_take_of_lt hlt_u, hset]
        by_cases hlast : u = sp.val
        · subst hlast
          rw [List.getElem?_set_self (by rw [stack.property, lit]; omega),
            List.map_append, List.getElem?_append_right (by rw [List.length_map]; omega),
            List.length_map, hsp_d, Nat.sub_self, List.map_cons, List.getElem?_cons_zero]
        · rw [List.getElem?_set_ne (by omega)]
          have hget : (stack.val.take sp.val)[u]? = ((bitStack d a base 0 pushed.val).map pack)[u]? :=
            congrArg (·[u]?) hstk_d
          rw [List.getElem?_take_of_lt (by omega)] at hget
          rw [List.map_append, List.getElem?_append_left (by rw [List.length_map]; omega), hget]
      · rw [List.getElem?_eq_none (by rw [List.length_take]; omega),
          List.getElem?_eq_none (by rw [List.length_map, List.length_append, List.length_singleton]; omega)]
    obtain ⟨merges, htz_ok, htz_v⟩ := usize_trailing_zeros_val pushed1 (by omega) (by omega)
    have htz_le : merges.val ≤ (bitStack d a base 0 pushed.val).length := by
      rw [htz_v, hp1_v]; exact natCtz_le_bitStack d a base 0 pushed.val
    obtain ⟨sp2, stack2, hmerge_ok, hsp2_v, hstk2⟩ := merge_stack_loop_spec hc1 key flags stack1 sp1
      merges 0#u32 (bitStack d a base 0 pushed.val ++ [cv_w]) (Nat.zero_le _)
      (by rw [List.length_append, List.length_singleton]; omega) (by omega)
      (by rw [lit, Nat.sub_zero, List.length_append, List.length_singleton]; omega) hstk1
    have hmerged_eq : mergeTop d (merges.val - (0#u32 : U32).val) (bitStack d a base 0 pushed.val ++ [cv_w]) =
        bitStack d a base 0 pushed1.val := by
      rw [lit, Nat.sub_zero, htz_v, hp1_v]
      simpa [cv_w] using mergeTop_bitStack d a base 0 pushed.val
    rw [hmerged_eq] at hstk2
    have hsp2_len : sp2.val = (bitStack d a base 0 pushed1.val).length := by
      have := congrArg List.length hstk2
      rw [List.length_take, stack2.property, lit, List.length_map] at this
      have hle11 : sp2.val ≤ 11 := by
        rw [hsp2_v, List.length_append, List.length_singleton]; omega
      omega
    have hbody : sme2.push_group_cvs_loop.body group_cvs step key flags stack sp pushed j =
        ok (.cont (stack2, sp2, pushed1, next_j)) := by
      unfold sme2.push_group_cvs_loop.body
      simp only [stack1, elem1, Std.Array.to_slice_mut] at hmerge_ok
      simp only [hlt, ↓reduceIte, hnj, bind_ok, hidx, uncurry_apply_pair, Std.lift,
        Std.Array.to_slice_mut, hlo, hhi, hs1_ok, hcopy, hsp1, hp1, htz_ok, sme2.merge_stack, hmerge_ok]
    obtain ⟨stack', sp', pushed', hrec, hp'_v, hsp'_v, hstk'⟩ :=
      push_group_cvs_loop_spec hc1 group_cvs step stack2 sp2 pushed1 key flags next_j a base
        (by omega) hstep16 (by omega) hsp2_len hstk2 (fun u hu1 hu2 => by
          have := hgcvs u (by omega) hu2
          rwa [show base + pushed1.val + (u - next_j.val) = base + pushed.val + (u - j.val) by omega])
    refine ⟨stack', sp', pushed', ?_, by omega, hsp'_v, hstk'⟩
    rw [sme2.push_group_cvs_loop, loop]
    simp only [hbody, bind_ok]
    exact hrec
  · have hjeq : j.val = step.val := by have := mt (UScalar.lt_equiv ..).mpr hlt; omega
    refine ⟨stack, sp, pushed, ?_, by omega, hsp, hstk⟩
    rw [sme2.push_group_cvs_loop, loop]
    simp only [sme2.push_group_cvs_loop.body, hlt, ↓reduceIte, bind_ok]
termination_by step.val - j.val
decreasing_by exact Nat.sub_lt_sub_left hjlt (hnj_v ▸ Nat.lt_succ_self j.val)

/-- `sme2::walk_neon_slot_loop` hashes `sub - local` chunks in groups of `step` (`step ∣ sub`)
    for `first.val = []` (`is_empty first = ok true`). -/
theorem walk_neon_slot_loop_spec [leaves : Pending] {host : Runtime}
    (hc1 : OneBlock.C1 host) (hl : Leaves host leaves)
    (first chunks : Slice ChunkArr) (base_idx sub step : Usize)
    (key : CV) (counter : U64) (flags : U8)
    (group_cvs : Std.Array U8 512#usize) (stack : Std.Array Digest 11#usize)
    (sp pushed loc : Usize)
    (a : Forest) (i : Nat)
    (hfirst : first.val = [])
    (hchunks_view : ∀ j (hj : j < chunks.val.length),
      fullChunkCv key flags (chunks.val[j]'hj) (counter.val + j) =
        (node ⟨words key, flags.val.toUInt32⟩ a (i + j) 1).cv)
    (hfit : base_idx.val + sub.val ≤ chunks.val.length)
    (hsub512 : sub.val ≤ 512) (hstep_pos : 1 ≤ step.val) (hstep16 : step.val ≤ 16)
    (hdiv : (sub.val - loc.val) % step.val = 0) (hloc : loc.val ≤ sub.val)
    (hpushed : pushed.val = loc.val)
    (hctr : counter.val + base_idx.val + sub.val ≤ 2 ^ 64)
    (hsp : sp.val = (bitStack ⟨words key, flags.val.toUInt32⟩ a (i + base_idx.val) 0 pushed.val).length)
    (hstk : stack.val.take sp.val = (bitStack ⟨words key, flags.val.toUInt32⟩ a (i + base_idx.val) 0 pushed.val).map pack) :
    ∃ stack' sp', sme2.walk_neon_slot_loop first chunks base_idx sub step key counter flags
        group_cvs stack sp pushed loc = ok (stack', sp') ∧
      sp'.val = (bitStack ⟨words key, flags.val.toUInt32⟩ a (i + base_idx.val) 0 sub.val).length ∧
      stack'.val.take sp'.val = (bitStack ⟨words key, flags.val.toUInt32⟩ a (i + base_idx.val) 0 sub.val).map pack := by
  have hmax := usize_max_ge
  have h32 : OUT_LEN = 32#usize := by unfold OUT_LEN; rfl
  let d : Domain := ⟨words key, flags.val.toUInt32⟩
  by_cases hlt : loc < sub
  · have hllt : loc.val < sub.val := (UScalar.lt_equiv ..).mp hlt
    have hstep_le : step.val ≤ sub.val - loc.val :=
      Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hdiv)
    obtain ⟨start, hstart, hstart_v⟩ := uAdd base_idx loc (by have := chunks.property; omega)
    have hfirst_empty : core.slice.Slice.is_empty first = ok true := by
      simp [core.slice.Slice.is_empty, hfirst]
    obtain ⟨end_c, hend, hend_v⟩ := uAdd start step (by have := chunks.property; omega)
    obtain ⟨sub_cs, hsub_cs, hsub_cs_v, hsub_cs_len⟩ := sliceIndexRange chunks start end_c (by omega) (by omega)
    obtain ⟨ctr1, hctr1, hctr1_v⟩ := u64Add counter (UScalar.cast .U64 start)
      (by rw [castU64_val, u64Max_eq]; omega)
    obtain ⟨gbytes, hgb, hgb_v⟩ := uMul step OUT_LEN (by rw [h32, lit]; omega)
    rw [h32, lit] at hgb_v
    obtain ⟨⟨s1, back_g⟩, hidx_g, _, hs1_len, hback_g⟩ := Checked.succeeds
      (Array.index_mut_SliceIndexRangeToUsizeSlice group_cvs { «end» := gbytes }
        (by rw [UScalar.le_equiv, hgb_v, lit]; omega))
    obtain ⟨s2, hneon, hneonw⟩ := hash_many_chunks_neon_spec hl sub_cs key ctr1 flags s1
      (by rw [hctr1_v, castU64_val, hsub_cs_len]; omega)
      (by simp only [Slice.length] at hs1_len; rw [hs1_len, hgb_v, hsub_cs_len]; omega)
    let gcvs1 := back_g s2
    have hgcvs1_pre : gcvs1.val.take (32 * step.val) = fullChunksFlat key flags sub_cs.val ctr1.val := by
      have hlen_f : (fullChunksFlat key flags sub_cs.val ctr1.val).length = 32 * step.val := by
        rw [fullChunksFlat_length, hsub_cs_len]; omega
      have hset : gcvs1.val = group_cvs.val.setSlice! 0 s2.val := hback_g s2
      have hs2_len : s2.val.length = 32 * step.val := by
        rw [hneonw.1]; simp only [Slice.length] at hs1_len; rw [hs1_len, hgb_v]; omega
      have hmin : min s2.val.length (group_cvs.val.length - 0) = s2.val.length :=
        Nat.min_eq_left (by rw [group_cvs.property, lit]; omega)
      rw [hset, List.setSlice!, List.take_zero, List.nil_append, hmin, List.take_length,
        List.take_left' hs2_len]
      have ht := hneonw.2.2.1; rw [hlen_f, ← hs2_len, List.take_length] at ht; exact ht
    have hgcvs1_elem : ∀ u, 0 ≤ u → u < step.val →
        (gcvs1.val.drop (32 * u)).take 32 =
          (pack (node d a (i + base_idx.val + pushed.val + (u - 0)) 1).cv).val := by
      intro u _ hu
      have hdrop_take : (gcvs1.val.drop (32 * u)).take 32 =
          ((gcvs1.val.take (32 * step.val)).drop (32 * u)).take 32 := by
        rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
      rw [hdrop_take, hgcvs1_pre, fullChunksFlat]
      have hfl_len : (fullChunksList key flags sub_cs.val ctr1.val).length = step.val := by
        rw [fullChunksList_length, hsub_cs_len]; omega
      have hpack_drop : (packFlat (fullChunksList key flags sub_cs.val ctr1.val)).drop (32 * u) =
          (pack ((fullChunksList key flags sub_cs.val ctr1.val)[u]'(by omega))).val ++
            packFlat ((fullChunksList key flags sub_cs.val ctr1.val).drop (u + 1)) := by
        conv => lhs; rw [← List.take_append_drop u (fullChunksList key flags sub_cs.val ctr1.val),
          packFlat_append, List.drop_left' (by rw [packFlat_length, List.length_take, Nat.min_eq_left (by omega)]),
          List.drop_eq_getElem_cons (by omega), packFlat_cons]
      rw [hpack_drop, List.take_left' (by rw [Std.Array.property, lit])]
      congr 2
      rw [fullChunksList_getElem key flags sub_cs.val ctr1.val u (by omega)]
      have hsub_u : sub_cs.val[u]'(by omega) = chunks.val[start.val + u]'(by omega) := by
        simp only [hsub_cs_v, List.slice, List.getElem_take, List.getElem_drop]
      rw [hsub_u, hctr1_v, castU64_val, Nat.add_assoc counter.val start.val u,
        hchunks_view (start.val + u) (by omega),
        show i + (start.val + u) = i + base_idx.val + pushed.val + (u - 0) by omega]
    obtain ⟨stack1, sp1, pushed1, hpush_ok, hp1_v, hsp1_v, hstk1⟩ :=
      push_group_cvs_loop_spec hc1 gcvs1 step stack sp pushed key flags 0#usize a (i + base_idx.val)
        (Nat.zero_le _) hstep16 (by rw [lit, Nat.sub_zero]; omega) hsp hstk hgcvs1_elem
    rw [lit, Nat.sub_zero] at hp1_v
    obtain ⟨loc1, hloc1, hloc1_v⟩ := uAdd loc step (by have := chunks.property; omega)
    have hbody : sme2.walk_neon_slot_loop.body first chunks base_idx sub step key counter flags
        group_cvs stack sp pushed loc = ok (.cont (gcvs1, stack1, sp1, pushed1, loc1)) := by
      unfold sme2.walk_neon_slot_loop.body
      dsimp only [gcvs1] at hpush_ok ⊢
      simp only [hlt, ↓reduceIte, hstart, bind_ok, hfirst_empty, hend, hsub_cs, Std.lift,
        hctr1, hgb, hidx_g, uncurry_apply_pair, hneon, sme2.push_group_cvs, hpush_ok, hloc1]
    obtain ⟨stack', sp', hrec, hsp'_v, hstk'⟩ :=
      walk_neon_slot_loop_spec hc1 hl first chunks base_idx sub step key counter flags
        gcvs1 stack1 sp1 pushed1 loc1 a i hfirst hchunks_view hfit hsub512 hstep_pos hstep16
        (by rw [hloc1_v, show sub.val - (loc.val + step.val) = (sub.val - loc.val) - step.val by omega];
            exact Nat.sub_mod_eq_zero_of_mod_eq (by rw [hdiv, Nat.mod_self]))
        (by omega) (by omega) hctr hsp1_v hstk1
    refine ⟨stack', sp', ?_, hsp'_v, hstk'⟩
    rw [sme2.walk_neon_slot_loop, loop]
    simp only [hbody, bind_ok]
    exact hrec
  · have hleq : loc.val = sub.val := by have := mt (UScalar.lt_equiv ..).mpr hlt; omega
    refine ⟨stack, sp, ?_, by rw [hpushed, hleq] at hsp; exact hsp, by rw [hpushed, hleq] at hstk; exact hstk⟩
    rw [sme2.walk_neon_slot_loop, loop]
    simp only [sme2.walk_neon_slot_loop.body, hlt, ↓reduceIte, bind_ok]
termination_by sub.val - loc.val
decreasing_by exact Nat.sub_lt_sub_left hllt (by rw [hloc1_v]; omega)

theorem walk_neon_slot_spec [leaves : Pending] {host : Runtime}
    (hc1 : OneBlock.C1 host) (hl : Leaves host leaves)
    (first chunks : Slice ChunkArr) (base_idx sub step : Usize)
    (key : CV) (counter : U64) (flags : U8) (a : Forest) (i s : Nat)
    (hfirst : first.val = [])
    (hchunks_view : ∀ j (hj : j < chunks.val.length),
      fullChunkCv key flags (chunks.val[j]'hj) (counter.val + j) =
        (node ⟨words key, flags.val.toUInt32⟩ a (i + j) 1).cv)
    (hfit : base_idx.val + sub.val ≤ chunks.val.length)
    (hsub_pow : sub.val = 2 ^ s) (hsub512 : sub.val ≤ 512)
    (hstep_eq : step.val = min sub.val 16)
    (hctr : counter.val + base_idx.val + sub.val ≤ 2 ^ 64) :
    sme2.walk_neon_slot first chunks base_idx sub step key counter flags =
      ok (pack (node ⟨words key, flags.val.toUInt32⟩ a (i + base_idx.val) sub.val).cv) := by
  have hsub_pos : 1 ≤ sub.val := by rw [hsub_pow]; exact Nat.two_pow_pos s
  have hstep_pos : 1 ≤ step.val := by omega
  have hstep16 : step.val ≤ 16 := by omega
  have hdiv : sub.val % step.val = 0 := by
    by_cases hle16 : sub.val ≤ 16
    · have : step.val = sub.val := by omega
      rw [this, Nat.mod_self]
    · have : step.val = 16 := by omega
      rw [this, hsub_pow]
      have hs4 : 4 ≤ s := by
        by_contra hlt; have : s ≤ 3 := by omega
        have := Nat.pow_le_pow_right (by decide : 0 < 2) this; omega
      have h16_eq : 2 ^ s = 2 ^ (s - 4) * 2 ^ 4 := by
        rw [← Nat.pow_add, show s - 4 + 4 = s by omega]
      rw [h16_eq]; omega
  let gcvs0 := Std.Array.repeat 512#usize 0#u8
  let stk0 := Std.Array.repeat 11#usize (Std.Array.repeat 32#usize 0#u8)
  obtain ⟨stk1, sp1, hloop, hsp1_v, hstk1⟩ := walk_neon_slot_loop_spec hc1 hl first chunks
    base_idx sub step key counter flags gcvs0 stk0 0#usize 0#usize 0#usize a i hfirst
    hchunks_view hfit hsub512 hstep_pos hstep16 (by rw [lit, Nat.sub_zero]; exact hdiv)
    (by rw [lit]; exact Nat.zero_le _) rfl hctr (by simp [bitStack_zero])
    (by simp [bitStack_zero])
  rw [hsub_pow, bitStack_pow2, Nat.zero_add] at hsp1_v hstk1
  have hsp1_eq : sp1 = 1#usize := UScalar.eq_of_val_eq (by simpa [lit] using hsp1_v)
  obtain ⟨ans, hans_ok, hans_eq⟩ := Checked.succeeds (Std.Array.index_usize_spec stk1 0#usize (by simp))
  have hans_val : ans = pack (node ⟨words key, flags.val.toUInt32⟩ a (i + base_idx.val) sub.val).cv := by
    rw [hsp1_eq, lit] at hstk1
    have hget : (stk1.val.take 1)[(0#usize : Usize).val]? =
        ([pack (node ⟨words key, flags.val.toUInt32⟩ a (i + base_idx.val) (2 ^ s)).cv])[(0#usize : Usize).val]? :=
      congrArg (·[(0#usize : Usize).val]?) hstk1
    rw [List.getElem?_take_of_lt (by rw [lit]; decide),
      List.getElem?_eq_getElem (by rw [stk1.property, lit, lit]; decide)] at hget
    simp only [lit, List.getElem?_cons_zero] at hget
    rw [hans_eq, hsub_pow]
    exact Option.some.inj hget
  unfold sme2.walk_neon_slot
  dsimp only [gcvs0, stk0] at hloop
  simp only [hloop, bind_ok, uncurry_apply_pair, hsp1_eq, massert, ↓reduceIte, hans_ok, hans_val]

theorem walk_neon_slots_loop_spec [leaves : Pending] {host : Runtime}
    (hc1 : OneBlock.C1 host) (hl : Leaves host leaves)
    (first chunks : Slice ChunkArr) (key : CV) (counter : U64) (flags : U8)
    (keep : Usize) (old cur : Slice U8) (sub step slot : Usize)
    (a : Forest) (i s : Nat)
    (hfirst : first.val = [])
    (hchunks_view : ∀ j (hj : j < chunks.val.length),
      fullChunkCv key flags (chunks.val[j]'hj) (counter.val + j) =
        (node ⟨words key, flags.val.toUInt32⟩ a (i + j) 1).cv)
    (hkeep_sub : keep.val * sub.val = chunks.val.length)
    (hsub_pow : sub.val = 2 ^ s) (hsub512 : sub.val ≤ 512)
    (hstep_eq : step.val = min sub.val 16)
    (hslot : slot.val ≤ keep.val)
    (hctr : counter.val + chunks.val.length ≤ 2 ^ 64)
    (hout : 32 * keep.val ≤ old.val.length)
    (hcur : FlatWrites old cur (packFlat (subNodes ⟨words key, flags.val.toUInt32⟩ a i slot.val sub.val))) :
    ∃ out', sme2.walk_neon_slots_loop first chunks key counter flags keep cur sub step slot = ok out' ∧
      FlatWrites old out' (packFlat (subNodes ⟨words key, flags.val.toUInt32⟩ a i keep.val sub.val)) := by
  have hmax := usize_max_ge
  have h32 : OUT_LEN = 32#usize := by unfold OUT_LEN; rfl
  let d : Domain := ⟨words key, flags.val.toUInt32⟩
  by_cases hlt : slot < keep
  · have hslt : slot.val < keep.val := (UScalar.lt_equiv ..).mp hlt
    have hmul_le : slot.val * sub.val + sub.val ≤ chunks.val.length := by
      have : (slot.val + 1) * sub.val ≤ keep.val * sub.val := Nat.mul_le_mul_right sub.val hslt
      rw [Nat.add_mul, Nat.one_mul, hkeep_sub] at this; exact this
    obtain ⟨base_idx, hbi, hbi_v⟩ := uMul slot sub (by have := chunks.property; omega)
    have hslot_ok := walk_neon_slot_spec hc1 hl first chunks base_idx sub step key counter flags
      a i s hfirst hchunks_view (by omega) hsub_pow hsub512 hstep_eq (by omega)
    obtain ⟨nslot, hns, hns_v⟩ := uAdd slot 1#usize (by rw [lit]; have := old.property; omega)
    rw [lit] at hns_v
    obtain ⟨lo, hlo, hlo_v⟩ := uMul slot OUT_LEN (by rw [h32, lit]; have := old.property; omega)
    obtain ⟨hi, hhi, hhi_v⟩ := uMul nslot OUT_LEN (by rw [h32, lit, hns_v]; have := old.property; omega)
    rw [h32, lit] at hlo_v hhi_v
    obtain ⟨sub_out, back, hsub_out, hsub_out_v, hsub_out_len, hback⟩ :=
      sliceIndexMutRange cur lo hi (by omega) (by rw [hcur.1]; omega)
    let cv_dig := pack (node d a (i + base_idx.val) sub.val).cv
    have hcopy : core.slice.Slice.copy_from_slice core.marker.CopyU8 sub_out cv_dig.to_slice = ok cv_dig.to_slice :=
      OneBlock.copy sub_out cv_dig.to_slice (by simp [hsub_out_len]; omega)
    have hcur_next : FlatWrites old (back cv_dig.to_slice)
        (packFlat (subNodes d a i nslot.val sub.val)) := by
      rw [hns_v, subNodes_add, subNodes_one_keep, packFlat_append]
      have hcv_flat : cv_dig.to_slice.val = packFlat [(node d a (i + slot.val * sub.val) sub.val).cv] := by
        rw [Std.Array.val_to_slice, packFlat_cons, packFlat_nil, List.append_nil]; simp [cv_dig, hbi_v]
      have hsub_w : FlatWrites sub_out cv_dig.to_slice (packFlat [(node d a (i + slot.val * sub.val) sub.val).cv]) := by
        rw [← hcv_flat]
        refine ⟨by simp [hsub_out_len]; omega, by simp [hsub_out_len]; omega, by simp, ?_⟩
        rw [List.drop_eq_nil_of_le (Nat.le_of_eq rfl), List.drop_eq_nil_of_le (by simp [hsub_out_len]; omega)]
      exact flatWrites_subrange old cur sub_out cv_dig.to_slice (back cv_dig.to_slice) lo.val hi.val _ _ hcur
        (by rw [packFlat_length, subNodes_length, hlo_v]; omega) (by omega) (by rw [hcur.1]; omega) hsub_out_v
        (by simp only [packFlat_length, List.length_singleton]; omega) hsub_w (hback cv_dig.to_slice)
    have hbody : sme2.walk_neon_slots_loop.body first chunks key counter flags keep sub step cur slot =
        ok (.cont (back cv_dig.to_slice, nslot)) := by
      unfold sme2.walk_neon_slots_loop.body
      dsimp only [cv_dig, d] at hcopy ⊢
      simp only [hlt, ↓reduceIte, hbi, bind_ok, hslot_ok, hns, hlo, hhi, hsub_out,
        uncurry_apply_pair, Std.lift, hcopy]
    obtain ⟨out', hrec, hrecw⟩ := walk_neon_slots_loop_spec hc1 hl first chunks key counter flags
      keep old (back cv_dig.to_slice) sub step nslot a i s hfirst hchunks_view hkeep_sub
      hsub_pow hsub512 hstep_eq (by omega) hctr hout hcur_next
    refine ⟨out', ?_, hrecw⟩
    rw [sme2.walk_neon_slots_loop, loop]
    simp only [hbody, bind_ok]
    exact hrec
  · have hseq : slot.val = keep.val := by have := mt (UScalar.lt_equiv ..).mpr hlt; omega
    refine ⟨cur, ?_, by rw [hseq] at hcur; exact hcur⟩
    rw [sme2.walk_neon_slots_loop, loop]
    simp only [sme2.walk_neon_slots_loop.body, hlt, ↓reduceIte, bind_ok]
termination_by keep.val - slot.val
decreasing_by exact Nat.sub_lt_sub_left hslt (hns_v ▸ Nat.lt_succ_self slot.val)

theorem walk_neon_contended_spec [leaves : Pending] {host : Runtime}
    (hc1 : OneBlock.C1 host) (hl : Leaves host leaves)
    (x : Input) (key : CV) (counter : U64) (flags : U8) (keep : Usize) (out : Slice U8)
    (n : Usize) (a : Forest) (i k c : Nat)
    (hview : View ⟨words key, flags.val.toUInt32⟩ a i x counter)
    (hxlen : x.val.length = 1024 * n.val)
    (hn_pow : n.val = 2 ^ c) (hk_pow : keep.val = 2 ^ k) (hkn : k < c) (hn1024 : n.val ≤ 1024)
    (hk_pos : 2 ≤ keep.val)
    (hctr : counter.val + n.val ≤ 2 ^ 64)
    (hout : 32 * keep.val ≤ out.val.length) :
    ∃ out', sme2.walk_neon_contended none x key counter flags keep out n = ok (keep, out') ∧
      FlatWrites out out' (packFlat (subNodes ⟨words key, flags.val.toUInt32⟩ a i keep.val (n.val / keep.val))) := by
  have h16 : sme2.GROUP = 16#usize := by unfold sme2.GROUP; rfl
  obtain ⟨has, hcs_len, _⟩ := as_chunks_spec 1024#usize x (by rw [lit]; decide)
  rw [lit] at hcs_len
  set chunks := Chunks.full 1024#usize x
  have hchunks_n : chunks.val.length = n.val := by rw [hcs_len, hxlen]; omega
  obtain ⟨empty_s, hempty_ok, hempty_eq, _⟩ := sliceIndexRangeTo chunks 0#usize (by rw [lit]; exact Nat.zero_le _)
  have hempty_nil : empty_s.val = [] := by rw [hempty_eq, lit, List.take_zero]
  obtain ⟨sub, hsub_ok, hsub_v⟩ := uDiv n keep (by omega)
  have hsub_pow : sub.val = 2 ^ (c - k) := by
    rw [hsub_v, hn_pow, hk_pow, ← Nat.pow_sub_mul_pow (a := 2) (by omega : k ≤ c),
      Nat.mul_div_cancel _ (Nat.two_pow_pos k)]
  have hkeep_sub : keep.val * sub.val = chunks.val.length := by
    rw [hchunks_n, hk_pow, hsub_pow, ← Nat.pow_add, show k + (c - k) = c by omega, hn_pow]
  have hsub512 : sub.val ≤ 512 := by
    have : 2 * sub.val ≤ n.val := by
      rw [← hchunks_n, ← hkeep_sub]; exact Nat.mul_le_mul_right _ hk_pos
    omega
  set step := core.cmp.impls.OrdUsize.min sub sme2.GROUP
  have hstep_eq : step.val = min sub.val 16 := by
    rw [show step = core.cmp.impls.OrdUsize.min sub sme2.GROUP from rfl,
      core.cmp.impls.OrdUsize.min_val, h16, lit]
  have hcnt_x : count x = n.val := by
    unfold count; rw [hxlen]; have := Nat.two_pow_pos c; rw [hn_pow] at *; omega
  have hpart0 : (Chunks.tail 1024#usize x).val.length = 0 := by
    simp [Chunks.tail, hxlen, Nat.mul_comm 1024 n.val]
  have hsing_eq := (chunks1024_singles key flags x counter.val (by rw [hxlen, hn_pow]; have := Nat.two_pow_pos c; omega)).1 hpart0
  have hchunks_view : ∀ j (hj : j < chunks.val.length),
      fullChunkCv key flags (chunks.val[j]'hj) (counter.val + j) =
        (node ⟨words key, flags.val.toUInt32⟩ a (i + j) 1).cv := by
    intro j hj
    have hj_n : j < count x := by omega
    rw [← fullChunksList_getElem key flags chunks.val counter.val j hj]
    have hfl : fullChunksList key flags chunks.val counter.val =
        subNodes ⟨words key, flags.val.toUInt32⟩ a i (count x) 1 := by
      rw [hsing_eq.2, subNodes_one_eq_singles ⟨words key, flags.val.toUInt32⟩ a i x counter hview]
    have hget : (fullChunksList key flags chunks.val counter.val)[j]? =
        (subNodes ⟨words key, flags.val.toUInt32⟩ a i (count x) 1)[j]? := congrArg (·[j]?) hfl
    rw [List.getElem?_eq_getElem (by rw [fullChunksList_length]; exact hj),
      List.getElem?_eq_getElem (by rw [subNodes_length]; exact hj_n)] at hget
    rw [Option.some.inj hget]
    simp [subNodes]
  obtain ⟨out', hloop, hloopw⟩ := walk_neon_slots_loop_spec hc1 hl empty_s chunks key counter flags
    keep out out sub step 0#usize a i (c - k) hempty_nil hchunks_view hkeep_sub hsub_pow hsub512
    hstep_eq (Nat.zero_le _) (by omega) hout
    (by simpa [lit, subNodes_zero, packFlat] using flatWrites_empty out)
  refine ⟨out', ?_, by rw [← hsub_v]; exact hloopw⟩
  unfold sme2.walk_neon_contended
  dsimp only [step] at hloop
  simp only [has, uncurry_apply_pair, bind_ok, hempty_ok, sme2.walk_neon_slots, hsub_ok, Std.lift, hloop]

/-! ### Part 5: `sme2::flat_walk`, `PlatformKernels::subtree`, and `PlatformKernels::children` -/

theorem flat_walk_spec [leaves : Pending] {host : Runtime}
    (hc1 : OneBlock.C1 host) (hl : Leaves host leaves)
    (x : Input) (ahead : Usize) (key : CV) (counter : U64) (flags : U8)
    (keep : Usize) (out : Slice U8) (a : Forest) (i k c : Nat)
    (hview : View ⟨words key, flags.val.toUInt32⟩ a i x counter)
    (hpot : x.val.length.isPowerOfTwo) (hlo : 32768 ≤ x.val.length) (hhi : x.val.length ≤ 1048576)
    (hn_eq : x.val.length = 1024 * 2 ^ c)
    (hk_eq : keep = 128#usize ∨ keep = 2#usize) (hk_pow : keep.val = 2 ^ k) (hkn : k < c)
    (hctr : counter.val + 2 ^ c ≤ 2 ^ 64)
    (hout : 32 * keep.val ≤ out.val.length) :
    ∃ out', sme2.flat_walk none x ahead key counter flags keep out = ok (keep, out') ∧
      FlatWrites out out' (packFlat (subNodes ⟨words key, flags.val.toUInt32⟩ a i keep.val (2 ^ c / keep.val))) := by
  have hmax := usize_max_ge
  have h32 : OUT_LEN = 32#usize := by unfold OUT_LEN; rfl
  have h1024 : CHUNK_LEN = 1024#usize := by unfold CHUNK_LEN; rfl
  have h16 : sme2.GROUP = 16#usize := by unfold sme2.GROUP; rfl
  have h18 : sme2.HYBRID_GROUP = 18#usize := by unfold sme2.HYBRID_GROUP; rfl
  have hdeg : sme2.DEGREE = 128#usize := by unfold sme2.DEGREE; rfl
  obtain ⟨ft, hft_ok, hft_iff⟩ := flat_takes_spec x.len
  have hft_true : ft = true := hft_iff.mpr ⟨by simpa using hpot, by simpa using hlo, by simpa using hhi⟩
  subst hft_true
  obtain ⟨ob, hob, hob_v⟩ := uMul keep OUT_LEN (by rw [h32, lit]; have := out.property; omega)
  rw [h32, lit] at hob_v
  have hout_ge : out.len ≥ ob := (UScalar.le_equiv ..).mpr (by simp; omega)
  obtain ⟨n, hn_ok, hn_v⟩ := uDiv x.len CHUNK_LEN (by rw [h1024, lit]; decide)
  rw [h1024, lit] at hn_v; simp only [Slice.len_val, Slice.length] at hn_v
  have hn_2c : n.val = 2 ^ c := by omega
  have hcases : n.val = 32 ∨ n.val = 64 ∨ n.val = 128 ∨ n.val = 256 ∨ n.val = 512 ∨ n.val = 1024 := by
    have := flat_len_cases x.val.length hpot hlo hhi
    rcases this with h | h | h | h | h | h <;> omega
  have hkeep_lt : keep < n := (UScalar.lt_equiv ..).mpr (by
    rw [hk_pow, hn_2c]; exact Nat.pow_lt_pow_right (by decide) hkn)
  obtain ⟨cvs_at, half_at, hlay_ok, hl1, hl2, hl3, hl4, hl5⟩ := scratch_layout_spec n hcases
  obtain ⟨q144, hq144_ok, hq144_v⟩ := uDiv n 144#usize (by rw [lit]; decide)
  rw [lit] at hq144_v
  obtain ⟨lg, hlg, hlg_v⟩ := uMul 8#usize q144 (by rw [lit, hq144_v]; rcases hcases with h | h | h | h | h | h <;> omega)
  rw [lit, hq144_v] at hlg_v
  obtain ⟨hc_ch, hhc, hhc_v⟩ := uMul sme2.HYBRID_GROUP lg (by rw [h18, lit, hlg_v]; rcases hcases with h | h | h | h | h | h <;> omega)
  rw [h18, lit, hlg_v] at hhc_v
  obtain ⟨rem_c, hrc, hrc_v⟩ := uSub n hc_ch (by rw [hhc_v]; rcases hcases with h | h | h | h | h | h <;> omega)
  rw [hhc_v] at hrc_v
  obtain ⟨pg, hpg_ok, hpg_v⟩ := uDiv rem_c sme2.GROUP (by rw [h16, lit]; decide)
  rw [h16, lit, hrc_v] at hpg_v
  obtain ⟨pc_ch, hpc, hpc_v⟩ := uMul sme2.GROUP pg (by rw [h16, lit, hpg_v]; rcases hcases with h | h | h | h | h | h <;> omega)
  rw [h16, lit, hpg_v] at hpc_v
  obtain ⟨tot_c, htot, htot_v⟩ := uAdd hc_ch pc_ch (by rw [hhc_v, hpc_v]; rcases hcases with h | h | h | h | h | h <;> omega)
  rw [hhc_v, hpc_v] at htot_v
  have hpart_nat : 18 * lg.val + 16 * pg.val = n.val := by
    rw [hlg_v, hpg_v]; rcases hcases with h | h | h | h | h | h <;> omega
  have htot_eq : tot_c = n := UScalar.eq_of_val_eq (by
    rw [htot_v]; rcases hcases with h | h | h | h | h | h <;> omega)
  have hkeep_guard : (if keep = sme2.DEGREE then ok () else massert ((keep = 2#usize) || (keep = 1#usize))) = ok () := by
    rcases hk_eq with rfl | rfl <;> simp [hdeg, massert]
  have hkeep_ge2 : 2 ≤ keep.val := by rcases hk_eq with rfl | rfl <;> simp
  have hn1024 : n.val ≤ 1024 := by rcases hcases with h | h | h | h | h | h <;> omega
  have hws_spec := hl.sme2_flat_workspace none x ahead key counter flags keep out n (cvs_at, half_at) lg pg
  have hflat_step : ∀ r out_r,
      sme2.call_sme2_flat_workspace none x ahead key counter flags keep out n (cvs_at, half_at) lg pg = ok (r, out_r) →
      sme2.flat_walk none x ahead key counter flags keep out =
        match r with
        | none => sme2.walk_neon_contended none x key counter flags keep out_r n
        | some k => ok (k, out_r) := by
    intro r out_r hws
    unfold sme2.flat_walk
    simp only [core.option.Option.is_some, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, bind_ok]
    have hft_len : sme2.flat_takes (Slice.len x) = ok true := hft_ok
    have hn_len : Slice.len x / CHUNK_LEN = ok n := hn_ok
    have hout_ge' : Slice.len out >= ob := hout_ge
    simp only [hft_len, bind_ok]
    rw [show massert True = ok () from rfl, bind_ok, hkeep_guard, bind_ok]
    simp only [hob, hout_ge', hn_len, hkeep_lt, massert, ↓reduceIte, bind_ok,
      scratch_eq, hlay_ok, hq144_ok, hlg, hhc, hrc, hpg_ok, hpc, htot]
    simp only [htot_eq, ↓reduceIte, hws, bind_ok, uncurry_apply_pair]
    rfl
  rcases hws_spec with hdecl | ⟨ws, chunks, rem, first_s, res, out1, ws', has, hfs, hreduce, hws_eq⟩
  · -- Contended: falls back to `sme2.walk_neon_contended`
    obtain ⟨out', hneon, hneonw⟩ := walk_neon_contended_spec hc1 hl x key counter flags keep out
      n a i k c hview (by omega) hn_2c hk_pow hkn hn1024 hkeep_ge2 (by omega) hout
    refine ⟨out', ?_, by rw [← hn_2c]; exact hneonw⟩
    rw [hflat_step none out (by simpa [sme2.call_sme2_flat_workspace] using hdecl), hneon]
  · -- Acquired SME2 workspace: result equals `walk_in_reduce_slices`!
    have hchunks_eq : chunks = Chunks.full 1024#usize x := by
      have h1 := (as_chunks_spec 1024#usize x (by rw [lit]; decide)).1
      rw [h1] at has
      exact (Prod.mk.inj (by simpa using has)).1.symm
    obtain ⟨res2, out2, ws2, hred2, hpost⟩ := walk_in_reduce_slices_spec hl first_s chunks x a i k c
      key counter flags keep out n cvs_at half_at lg pg ws hfs hchunks_eq hview (by omega)
      hn_2c hk_pow (by omega) (by rw [hn_2c]; exact Nat.two_pow_pos c) hpart_nat
      hl1 hl2 hl3 hl4 hl5 (by omega) hout
    rw [hreduce] at hred2
    have hres_eq : res2 = res ∧ out2 = out1 := by
      have hp : (res2, out2, ws2) = (res, out1, ws') := by simpa using hred2.symm
      exact ⟨(Prod.mk.inj hp).1, (Prod.mk.inj (Prod.mk.inj hp).2).1⟩
    rcases hres_eq with ⟨rfl, rfl⟩
    rcases hpost with ⟨rfl, h_out_eq⟩ | ⟨rfl, hfw⟩
    · -- Inner reduction declined (`none`) -> falls back to `sme2.walk_neon_contended`
      rw [h_out_eq] at hws_eq
      obtain ⟨out', hneon, hneonw⟩ := walk_neon_contended_spec hc1 hl x key counter flags keep out
        n a i k c hview (by omega) hn_2c hk_pow hkn hn1024 hkeep_ge2 (by omega) hout
      refine ⟨out', ?_, by rw [← hn_2c]; exact hneonw⟩
      rw [hflat_step none out (by simpa [sme2.call_sme2_flat_workspace] using hws_eq), hneon]
    · -- Inner reduction succeeded (`some keep`)!
      refine ⟨out2, ?_, by rw [← hn_2c]; exact hfw⟩
      rw [hflat_step (some keep) out2 (by simpa [sme2.call_sme2_flat_workspace] using hws_eq)]

/-- **Theorem (`Walk.subtree_spec`):** Pure Lean 4 proof of `Batches.subtree` for
    `tree::PlatformKernels` on both NEON and SME2. -/
theorem subtree_spec [leaves : Pending] {host : Runtime}
    (hc1 : OneBlock.C1 host) (hl : Leaves host leaves)
    (k : tree.PlatformKernels) (stop : Nat) (x : Input) (ahead : Usize) (t : U64) (out : Row)
    (a : Forest) (i : Nat)
    (hview : View ⟨words k.key, k.flags.val.toUInt32⟩ a i x t)
    (hroom : Room x ahead t i stop)
    (_hwide : (match k.platform with | .NEON => 16#usize | .SME2 => 128#usize).val < count x)
    (hout : (match k.platform with | .NEON => 16#usize | .SME2 => 128#usize).val ≤ out.val.length)
    (hflat : Flat out) :
    (∃ buf, tree.PlatformKernels.Insts.Blake3_servil_coreTreeKernels.subtree k x ahead t out = ok (none, buf) ∧
        buf.val.length = out.val.length) ∨
      ∃ m buf vs, tree.PlatformKernels.Insts.Blake3_servil_coreTreeKernels.subtree k x ahead t out = ok (some m, buf) ∧
        Filled out buf vs ∧ Cut ⟨words k.key, k.flags.val.toUInt32⟩ a i (count x) vs ∧
        m.val = vs.length ∧ 2 ≤ m.val ∧
        m.val ≤ (match k.platform with | .NEON => 16#usize | .SME2 => 128#usize).val ∧
        (x.val.length.isPowerOfTwo → m = (match k.platform with | .NEON => 16#usize | .SME2 => 128#usize)) := by
  cases hp : k.platform with
  | NEON =>
    left
    refine ⟨out, ?_, rfl⟩
    simp only [tree.PlatformKernels.Insts.Blake3_servil_coreTreeKernels.subtree, hp]
  | SME2 =>
    obtain ⟨takes, ht_ok, ht_iff⟩ := flat_subtree_takes_spec x.len
    cases takes with
    | false =>
      left
      refine ⟨out, ?_, rfl⟩
      simp only [tree.PlatformKernels.Insts.Blake3_servil_coreTreeKernels.subtree, hp,
        ht_ok, bind_ok, Bool.false_eq_true, ↓reduceIte]
    | true =>
      right
      obtain ⟨hpot, hgt, hle⟩ := ht_iff.mp rfl
      simp only [Slice.len_val, Slice.length] at hpot hgt hle
      have hcases := flat_len_cases x.val.length hpot (by omega) hle
      have ⟨c, hc_gt, hxc⟩ : ∃ c, 7 < c ∧ x.val.length = 1024 * 2 ^ c := by
        rcases hcases with h | h | h | h | h | h
        · omega
        · omega
        · omega
        · exact ⟨8, by omega, by omega⟩
        · exact ⟨9, by omega, by omega⟩
        · exact ⟨10, by omega, by omega⟩
      have hcnt_eq : count x = 2 ^ c := by unfold count; rw [hxc]; have := Nat.two_pow_pos c; omega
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
      have hout128 : 128 ≤ out.val.length := by rw [hp] at hout; simpa [lit] using hout
      obtain ⟨s1, hfw_ok, hfw_w⟩ := flat_walk_spec hc1 hl x ahead k.key t k.flags 128#usize s_out
        a i 7 c hview hpot (by omega) hle hxc (Or.inl rfl) (by decide) hc_gt
        (by rw [← hcnt_eq]; exact hroom.numbers) (by rw [hs_out_len, lit]; omega)
      let vs := subNodes ⟨words k.key, k.flags.val.toUInt32⟩ a i (128#usize : Usize).val (2 ^ c / (128#usize : Usize).val)
      obtain ⟨hr, hfilled⟩ := flatWrites_to_filled out s_out s1 vs (by simp [s_out]) hfw_w
      have hdiv_pow : 2 ^ c / (128#usize : Usize).val = 2 ^ (c - 7) := by
        rw [lit, show (128 : Nat) = 2 ^ 7 by decide, ← Nat.pow_sub_mul_pow (a := 2) (by omega : 7 ≤ c),
          Nat.mul_div_cancel _ (by decide : 0 < 2 ^ 7)]
      have hcut : Cut ⟨words k.key, k.flags.val.toUInt32⟩ a i (count x) vs := by
        have hmul : 2 ^ 7 * 2 ^ (c - 7) = count x := by
          rw [← Nat.pow_add, show 7 + (c - 7) = c by omega, hcnt_eq]
        have hc0 := subNodes_cut ⟨words k.key, k.flags.val.toUInt32⟩ a i 7 (c - 7)
          (by rw [hmul]; exact hview.fits)
        rw [hmul] at hc0
        have hvs_eq : vs = subNodes ⟨words k.key, k.flags.val.toUInt32⟩ a i (2 ^ 7) (2 ^ (c - 7)) := by
          dsimp only [vs]; rw [hdiv_pow, lit, show (128 : Nat) = 2 ^ 7 by decide]
        rw [hvs_eq]; exact hc0
      have hdeg128 : sme2.DEGREE = 128#usize := by unfold sme2.DEGREE; rfl
      refine ⟨128#usize, Slice.from (unflattenChunks 32#usize out.val.length s1.val) hr, vs, ?_,
        hfilled, hcut, by dsimp only [vs]; rw [subNodes_length], by rw [lit]; decide,
        Nat.le_refl _, fun _ => rfl⟩
      simp only [tree.PlatformKernels.Insts.Blake3_servil_coreTreeKernels.subtree, hp,
        ht_ok, bind_ok, ↓reduceIte, hout_ok, uncurry_apply_pair, sme2.compress_subtree_flat,
        massert, hdeg128, hfw_ok, hr, ↓reduceDIte]

/-- **Theorem (`Walk.children_spec`):** Pure Lean 4 proof of `Batches.children` for
    `tree::PlatformKernels` on both NEON and SME2. -/
theorem children_spec [leaves : Pending] {host : Runtime}
    (hc1 : OneBlock.C1 host) (hl : Leaves host leaves)
    (k : tree.PlatformKernels) (stop : Nat) (x : Input) (ahead : Usize) (t : U64)
    (a : Forest) (i : Nat)
    (hview : View ⟨words k.key, k.flags.val.toUInt32⟩ a i x t)
    (hroom : Room x ahead t i stop)
    (_hge2 : 2 ≤ count x) :
    tree.PlatformKernels.Insts.Blake3_servil_coreTreeKernels.children k x ahead t = ok none ∨
      tree.PlatformKernels.Insts.Blake3_servil_coreTreeKernels.children k x ahead t =
        ok (some (answer ⟨words k.key, k.flags.val.toUInt32⟩ a i (count x))) := by
  have h32 : OUT_LEN = 32#usize := by unfold OUT_LEN; rfl
  cases hp : k.platform with
  | NEON =>
    left
    simp only [tree.PlatformKernels.Insts.Blake3_servil_coreTreeKernels.children, hp]
  | SME2 =>
    obtain ⟨takes, ht_ok, ht_iff⟩ := flat_takes_spec x.len
    cases takes with
    | false =>
      left
      simp only [tree.PlatformKernels.Insts.Blake3_servil_coreTreeKernels.children, hp,
        ht_ok, bind_ok, Bool.false_eq_true, ↓reduceIte]
    | true =>
      right
      obtain ⟨hpot, hlo, hhi⟩ := ht_iff.mp rfl
      simp only [Slice.len_val, Slice.length] at hpot hlo hhi
      have hcases := flat_len_cases x.val.length hpot hlo hhi
      have ⟨c, hc_gt, hxc⟩ : ∃ c, 1 < c ∧ x.val.length = 1024 * 2 ^ c := by
        rcases hcases with h | h | h | h | h | h
        · exact ⟨5, by omega, by omega⟩
        · exact ⟨6, by omega, by omega⟩
        · exact ⟨7, by omega, by omega⟩
        · exact ⟨8, by omega, by omega⟩
        · exact ⟨9, by omega, by omega⟩
        · exact ⟨10, by omega, by omega⟩
      have hcnt_eq : count x = 2 ^ c := by unfold count; rw [hxc]; have := Nat.two_pow_pos c; omega
      cases hto : Std.Array.to_slice_mut (Std.Array.repeat 64#usize 0#u8) with
      | mk s0 back0 =>
      have hs0_len : s0.val.length = 64 := by
        have : s0 = (Std.Array.to_slice_mut (Std.Array.repeat 64#usize 0#u8)).1 := by rw [hto]
        rw [this]; simp [Std.Array.to_slice_mut]
      obtain ⟨s1, hfw_ok, hfw_w⟩ := flat_walk_spec hc1 hl x ahead k.key t k.flags 2#usize s0
        a i 1 c hview hpot hlo hhi hxc (Or.inr rfl) (by decide) hc_gt
        (by rw [← hcnt_eq]; exact hroom.numbers) (by rw [hs0_len, lit])
      let d : Domain := ⟨words k.key, k.flags.val.toUInt32⟩
      have hdiv_pow : 2 ^ c / (2#usize : Usize).val = 2 ^ (c - 1) := by
        have h2c : 2 ^ c = 2 ^ (c - 1) * 2 := by
          conv => lhs; rw [show c = (c - 1) + 1 by omega, Nat.pow_succ]
        rw [lit, h2c, Nat.mul_div_cancel _ (by decide : 0 < 2)]
      have hpair_eq : subNodes d a i (2#usize : Usize).val (2 ^ c / (2#usize : Usize).val) =
          pair d a i (count x) := by
        rw [hdiv_pow, lit, subNodes_two_eq_pair d a i (c - 1), show c - 1 + 1 = c by omega, hcnt_eq]
      let blk := back0 s1
      have hblk_val : blk.val = (pack (node d a i (Blake3.leftCount (count x))).cv).val ++
          (pack (node d a (i + Blake3.leftCount (count x)) (count x - Blake3.leftCount (count x))).cv).val := by
        have hs1_len : s1.val.length = 64 := by rw [hfw_w.1, hs0_len]
        have hs1_eq : s1.val = packFlat (pair d a i (count x)) := by
          have h1 := hfw_w.2.2.1
          rw [hpair_eq] at h1
          have hplen : (packFlat (pair d a i (count x))).length = 64 := by
            rw [packFlat_length, pair]; rfl
          rw [hplen, ← hs1_len, List.take_length] at h1
          exact h1
        have hblk_s : blk.val = s1.val := by
          have : back0 = (Std.Array.to_slice_mut (Std.Array.repeat 64#usize 0#u8)).2 := by rw [hto]
          simp only [blk, this, Std.Array.to_slice_mut, Std.Array.from_slice]
          simp [hs1_len]
        rw [hblk_s, hs1_eq, pair, packFlat_cons, packFlat_cons, packFlat_nil, List.append_nil]
      obtain ⟨sl, hsl_ok, hsl_eq, hsl_len⟩ := sliceIndexRangeTo blk.to_slice OUT_LEN
        (by rw [h32, lit]; simp)
      obtain ⟨sr, hsr_ok, hsr_eq, hsr_len⟩ := sliceIndexRangeFrom blk.to_slice OUT_LEN
        (by rw [h32, lit]; simp)
      have hsl_val : sl.val = (pack (node d a i (Blake3.leftCount (count x))).cv).val := by
        rw [hsl_eq, Std.Array.val_to_slice, h32, lit, hblk_val,
          List.take_left' (by rw [Std.Array.property, lit])]
      have hsr_val : sr.val = (pack (node d a (i + Blake3.leftCount (count x)) (count x - Blake3.leftCount (count x))).cv).val := by
        rw [hsr_eq, Std.Array.val_to_slice, h32, lit, hblk_val,
          List.drop_left' (by rw [Std.Array.property, lit])]
      have htryl : core.array.TryFromArrayCopySlice.try_from 32#usize core.marker.CopyU8 sl =
          ok (.Ok (pack (node d a i (Blake3.leftCount (count x))).cv)) := by
        unfold core.array.TryFromArrayCopySlice.try_from
        have hlen32 : sl.length = 32#usize := by simp [Slice.length, hsl_val]
        simp only [hlen32, ↓reduceDIte]
        congr 2; apply array_ext; rw [Std.Array.from_val, hsl_val]
      have htryr : core.array.TryFromArrayCopySlice.try_from 32#usize core.marker.CopyU8 sr =
          ok (.Ok (pack (node d a (i + Blake3.leftCount (count x)) (count x - Blake3.leftCount (count x))).cv)) := by
        unfold core.array.TryFromArrayCopySlice.try_from
        have hlen32 : sr.length = 32#usize := by simp [Slice.length, hsr_val]
        simp only [hlen32, ↓reduceDIte]
        congr 2; apply array_ext; rw [Std.Array.from_val, hsr_val]
      have hsl_idx : core.slice.index.SliceIndexRangeToUsizeSlice.index { «end» := OUT_LEN } (back0 s1).to_slice = ok sl := hsl_ok
      have hsr_idx : core.slice.index.SliceIndexRangeFromUsizeSlice.index { start := OUT_LEN } (back0 s1).to_slice = ok sr := hsr_ok
      simp only [tree.PlatformKernels.Insts.Blake3_servil_coreTreeKernels.children, hp,
        ht_ok, bind_ok, ↓reduceIte, sme2.compress_subtree_flat_to_parent, Std.lift, hto,
        uncurry_apply_pair, hfw_ok, Array.index_SliceIndexRangeToUsizeSlice, hsl_idx, htryl,
        Array.index_SliceIndexRangeFromUsizeSlice, hsr_idx, htryr, core.result.Result.unwrap]
      rfl

end Walk
