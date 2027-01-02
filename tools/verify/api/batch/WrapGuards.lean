import BlockSlots

/-! Zero-runtime-axiom proofs for the 32-bit counter-wrap soundness guards and
    flag packing shared across `blake3-servil-core`'s SIMD counter-tweak kernels
    (`src/ffi_packed.rs` & `src/ffi_tweak.rs`):
    - `ffi_packed::non_wrap_u32_len`: exact maximal non-`u32`-wrapping segment length
      and proof of zero carry into `t_hi` across the entire segment.
    - `ffi_tweak::tweak_root_flags`: exact bit layout of `CHUNK_START | CHUNK_END | ROOT`
      plus `PACKED_TRUNC16_BIT` iff `OUT = 16`.
    - `ffi_tweak::merkle_batch_no_u32_wrap`: exact iff characterization and soundness
      theorem proving every lane and every Merkle level keeps `t_hi` invariant inside
      SIMD Merkle path kernels (`compress_merkle_paths_16`). -/
open Aeneas Aeneas.Std Result batch_api Checked
namespace BatchVerify

private theorem wrapSub {ty : UScalarTy} (a b c : UScalar ty) (hle : b.val ≤ a.val)
    (h : c.val = a.val - b.val) : UScalar.wrapping_sub a b = c := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.wrapping_sub_val_eq]
  have hb : b.val < UScalar.size ty := by rw [UScalar.size]; exact b.hBounds
  have hlt : a.val - b.val < UScalar.size ty := by rw [← h, UScalar.size]; exact c.hBounds
  have hrew : a.val + (UScalar.size ty - b.val) = UScalar.size ty + (a.val - b.val) := by omega
  rw [hrew, Nat.add_mod_left, Nat.mod_eq_of_lt hlt, h]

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
  exact ⟨c, ⟨hok, wrapSub a b c h hv, rfl⟩, hv⟩

private theorem sub_usize_both (a b : Usize) (h : b.val ≤ a.val) :
    ∃ c : Usize, (a - b = ok c ∧ Std.Usize.wrapping_sub a b = c ∧ Std.lift c = ok c) ∧
      c.val = a.val - b.val := by
  obtain ⟨c, hok, hv, _⟩ := Checked.succeeds (UScalar.sub_spec (x := a) (y := b) h)
  exact ⟨c, ⟨hok, wrapSub a b c h hv, rfl⟩, hv⟩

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

private theorem ord_usize_min_val (a b : Usize) :
    (core.cmp.impls.OrdUsize.min a b).val = min a.val b.val := by
  unfold core.cmp.impls.OrdUsize.min
  by_cases h : b.val < a.val
  · simp [h]; omega
  · simp [h]; omega

private theorem u32_shr1_ok (x : U32) :
    ∃ y : U32,
      (x >>> 1#u32 = ok y ∧
       Std.U32.wrapping_shr x 1#u32 = y ∧
       Std.lift y = ok y) ∧
      y.val = x.val / 2 := by
  have hy : x >>> 1#u32 = ok ⟨x.bv >>> 1⟩ := by
    change UScalar.shiftRight_UScalar x 1#u32 = ok ⟨x.bv >>> 1⟩
    unfold UScalar.shiftRight_UScalar UScalar.shiftRight
    simp only [UScalarTy.U32_numBits_eq, show (1#u32).val < 32 by decide, ↓reduceIte]; rfl
  have hw : Std.U32.wrapping_shr x 1#u32 = ⟨x.bv >>> 1⟩ := by
    apply UScalar.eq_of_val_eq
    change (Std.U32.wrapping_shr x 1#u32).bv.toNat = (x.bv >>> 1).toNat
    rw [U32.wrapping_shr_bv_eq]; rfl
  refine ⟨⟨x.bv >>> 1⟩, ⟨hy, hw, rfl⟩, ?_⟩
  change (x.bv >>> 1).toNat = x.val / 2
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]; rfl

/-! ## 1. `ffi_packed::non_wrap_u32_len` -/

/-- **Theorem (`BatchVerify.non_wrap_u32_len_exact`):** For every `cur_ctr : U64`
    and `rem : Usize` (across both 32-bit and 64-bit `usize`), `non_wrap_u32_len`
    succeeds without overflow and returns `min rem (2^32 - cur_ctr % 2^32)`. -/
theorem non_wrap_u32_len_exact (cur_ctr : U64) (rem : Usize) :
    ∃ out : Usize,
      ffi_packed.non_wrap_u32_len cur_ctr rem = ok out ∧
      out.val = min rem.val (2 ^ 32 - cur_ctr.val % 2 ^ 32) := by
  let m := core.convert.num.FromU64U32.from core.num.U32.MAX
  have hm : m.val = 2 ^ 32 - 1 := u64_from_u32_max_val
  let lo := cur_ctr &&& m
  have hlo : lo.val = cur_ctr.val % 2 ^ 32 := u64_and_u32_max_val cur_ctr
  have hlo_le : lo.val ≤ m.val := by rw [hm, hlo]; omega
  obtain ⟨d, hd, hdv⟩ := sub_u64_both m lo hlo_le
  have hdv' : d.val = 2 ^ 32 - 1 - cur_ctr.val % 2 ^ 32 := by rw [hdv, hm, hlo]
  have h1_64 : (1#u64).val = 1 := rfl
  obtain ⟨nw, hnw, hnwv⟩ := add_u64_both d 1#u64 (by rw [hdv', h1_64]; omega)
  have hnwv' : nw.val = 2 ^ 32 - cur_ctr.val % 2 ^ 32 := by rw [hnwv, hdv', h1_64]; omega
  have hrem_le : rem.val ≤ UScalar.max .Usize := by
    have := rem.hBounds; rw [UScalar.max]; omega
  dsimp only [m, lo] at hd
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
  · have hrem_lt : rem.val < nw.val := by omega
    refine ⟨core.cmp.impls.OrdUsize.min rem core.num.Usize.MAX, ?_, ?_⟩
    · unfold ffi_packed.non_wrap_u32_len
      simp only [Std.lift, hd, hnw, Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from,
                 core.num.tryFromUScalar, hfit, ↓reduceIte, core.result.Result.unwrap_or, bind_ok]
    · rw [ord_usize_min_val]
      have hmax : core.num.Usize.MAX.val = UScalar.max .Usize := by
        rw [core.num.Usize.MAX, UScalar.ofNatCore_val_eq, Usize.max, UScalar.max,
            Usize.numBits, UScalarTy.Usize_numBits_eq]
      rw [hmax, hnwv'] at *; omega

/-- **Theorem (`BatchVerify.non_wrap_u32_len_no_carry`):** Soundness and progress
    of `non_wrap_u32_len`: every index `i < out` stays in the same 32-bit high-word
    half (`(cur_ctr + i) / 2^32 = cur_ctr / 2^32`), non-empty `rem` makes strict
    progress (`0 < out ≤ rem`), and any proper split (`out < rem`) lands exactly on
    a `2^32` boundary. -/
theorem non_wrap_u32_len_no_carry (cur_ctr : U64) (rem : Usize) :
    ∃ out : Usize,
      ffi_packed.non_wrap_u32_len cur_ctr rem = ok out ∧
      out.val ≤ rem.val ∧
      (0 < rem.val → 0 < out.val) ∧
      (∀ i : Nat, i < out.val → (cur_ctr.val + i) / 2 ^ 32 = cur_ctr.val / 2 ^ 32) ∧
      (out.val < rem.val → (cur_ctr.val + out.val) % 2 ^ 32 = 0) := by
  obtain ⟨out, hok, hv⟩ := non_wrap_u32_len_exact cur_ctr rem
  refine ⟨out, hok, by omega, fun h => by omega, fun i hi => ?_, fun hlt => ?_⟩
  · have hmod : cur_ctr.val % 2 ^ 32 + i < 2 ^ 32 := by omega
    have hdiv : cur_ctr.val = 2 ^ 32 * (cur_ctr.val / 2 ^ 32) + cur_ctr.val % 2 ^ 32 :=
      (Nat.div_add_mod cur_ctr.val (2 ^ 32)).symm
    omega
  · have heq : out.val = 2 ^ 32 - cur_ctr.val % 2 ^ 32 := by omega
    rw [heq]; omega

/-! ## 2. `ffi_tweak::tweak_root_flags` -/

/-- **Theorem (`BatchVerify.tweak_root_flags_exact`):** `tweak_root_flags OUT flags`
    packs `(flags | CHUNK_START | CHUNK_END | ROOT)` in the low 8 bits and sets
    `PACKED_TRUNC16_BIT` (`256`) if and only if `OUT = 16`. -/
theorem tweak_root_flags_exact (OUT : Usize) (flags : U8) :
    ∃ out : U32,
      ffi_tweak.tweak_root_flags OUT flags = ok out ∧
      out.val = (flags.val ||| 11) + (if OUT.val = 16 then 256 else 0) := by
  have hcs : CHUNK_START = ok 1#u8 := by rw [CHUNK_START]; rfl
  have hce : CHUNK_END = ok 2#u8 := by rw [CHUNK_END]; rfl
  have hrt : ROOT = ok 8#u8 := by rw [ROOT]; rfl
  have hfl : ((flags ||| 1#u8) ||| 2#u8) ||| 8#u8 = flags ||| 11#u8 := by
    apply UScalar.eq_of_val_eq
    simp only [UScalar.val_or]
    change ((flags.val ||| 1) ||| 2) ||| 8 = flags.val ||| 11
    rw [Nat.or_assoc, Nat.or_assoc]; rfl
  have hlo_val : (core.convert.num.FromU32U8.from (flags ||| 11#u8)).val = flags.val ||| 11 := by
    change (BitVec.setWidth 32 (flags ||| 11#u8).bv).toNat = flags.val ||| 11
    have hb8 : (flags ||| 11#u8).bv.toNat < 256 := (flags ||| 11#u8).bv.isLt
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
    exact UScalar.val_or flags 11#u8
  by_cases h16 : OUT = 16#usize
  · have h16v : OUT.val = 16 := by rw [h16]; rfl
    refine ⟨core.convert.num.FromU32U8.from (flags ||| 11#u8) ||| ffi_packed.PACKED_TRUNC16_BIT, ?_, ?_⟩
    · unfold ffi_tweak.tweak_root_flags
      simp only [hcs, hce, hrt, Std.lift, bind_ok, hfl, h16, ↓reduceIte]
    · simp only [h16v, ↓reduceIte]
      have hlt256 : (flags.val ||| 11) < 256 := by
        have hb8 : (flags ||| 11#u8).bv.toNat < 256 := (flags ||| 11#u8).bv.isLt
        have hv : (flags ||| 11#u8).val = flags.val ||| 11 := UScalar.val_or flags 11#u8
        change (flags ||| 11#u8).bv.toNat = flags.val ||| 11 at hv
        omega
      have hbit : ffi_packed.PACKED_TRUNC16_BIT.val = 256 := by
        unfold ffi_packed.PACKED_TRUNC16_BIT; rfl
      rw [UScalar.val_or, hlo_val, hbit]
      apply Nat.eq_of_testBit_eq; intro i
      rw [Nat.testBit_or]
      by_cases hi8 : i < 8
      · have h256_tb : (256 : Nat).testBit i = false := by
          have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
          rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        have hsum_tb : ((flags.val ||| 11) + 256).testBit i = (flags.val ||| 11).testBit i := by
          have hdiv : 2 ^ i * 2 ^ (8 - i) = 256 := by
            rw [← Nat.pow_add, show i + (8 - i) = 8 by omega]
          have h2 : ∃ k, 2 ^ (8 - i) = 2 * k := by
            refine ⟨2 ^ (7 - i), ?_⟩
            rw [show 8 - i = (7 - i) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
          obtain ⟨k, hk⟩ := h2
          simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
          have hp : 0 < 2 ^ i := Nat.two_pow_pos i
          rw [show (flags.val ||| 11) + 256 = (flags.val ||| 11) + 2 ^ i * (2 * k) by
                rw [← hk, hdiv],
              Nat.add_mul_div_left _ _ hp, Nat.add_mul_mod_self_left]
        simp [h256_tb, hsum_tb]
      · by_cases hi8eq : i = 8
        · subst hi8eq
          have ha0 : (flags.val ||| 11).testBit 8 = false := by
            simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt256]
          have hs1 : ((flags.val ||| 11) + 256).testBit 8 = true := by
            simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
            have : ((flags.val ||| 11) + 256) / 2 ^ 8 = 1 := by omega
            rw [this]; rfl
          have h256_8 : (256 : Nat).testBit 8 = true := by decide
          simp [ha0, hs1, h256_8]
        · have hi9 : 9 ≤ i := by omega
          have h2i : 512 ≤ 2 ^ i := by
            have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hi9; simpa using this
          have ha0 : (flags.val ||| 11).testBit i = false := by
            simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (by omega : (flags.val ||| 11) < 2 ^ i)]
          have hb0 : (256 : Nat).testBit i = false := by
            simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (by omega : 256 < 2 ^ i)]
          have hs0 : ((flags.val ||| 11) + 256).testBit i = false := by
            simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (by omega : (flags.val ||| 11) + 256 < 2 ^ i)]
          simp [ha0, hb0, hs0]
  · have h16v : OUT.val ≠ 16 := fun hv => h16 (UScalar.eq_of_val_eq hv)
    refine ⟨core.convert.num.FromU32U8.from (flags ||| 11#u8) ||| 0#u32, ?_, ?_⟩
    · unfold ffi_tweak.tweak_root_flags
      simp only [hcs, hce, hrt, Std.lift, bind_ok, hfl, h16, ↓reduceIte]
    · simp only [h16v, ↓reduceIte, Nat.add_zero]
      rw [UScalar.val_or, hlo_val]; change (flags.val ||| 11) ||| 0 = _; simp

/-! ## 3. `ffi_tweak::merkle_batch_no_u32_wrap` -/

/-- Exact mathematical predicate corresponding to `merkle_batch_no_u32_wrap`. -/
def MerkleBatchNoWrap (bases : List U64) (idxs : List U32) (height : Nat) (stride : Nat) : Prop :=
  height = 0 ∨
  (stride < 2 ^ 32 ∧
   (height - 1) * stride < 2 ^ 32 ∧
   ∀ i : Nat, (hb : i < bases.length) → (hi : i < idxs.length) →
     bases[i].val % 2 ^ 32 + (height - 1) * stride + idxs[i].val / 2 < 2 ^ 32)

private theorem merkle_loop_spec (max_off : U64) (hmax : max_off.val < 2 ^ 32)
    (bases : Slice U64) (idxs : Slice U32) (k : Nat) :
    ∀ (rem : Nat), rem = min (bases.val.length - k) (idxs.val.length - k) →
    ∃ b : Bool,
      ffi_tweak.merkle_batch_no_u32_wrap_loop
        { fst := { slice := bases, i := k }, snd := { slice := idxs, i := k } } max_off = ok b ∧
      (b = true ↔
        ∀ i : Nat, k ≤ i → (hb : i < bases.val.length) → (hi : i < idxs.val.length) →
          bases.val[i].val % 2 ^ 32 + max_off.val + idxs.val[i].val / 2 < 2 ^ 32) := by
  intro rem
  induction rem generalizing k with
  | zero =>
    intro hrem
    have hstop : bases.val.length ≤ k ∨ idxs.val.length ≤ k := by omega
    refine ⟨true, ?_, ?_⟩
    · unfold ffi_tweak.merkle_batch_no_u32_wrap_loop
      rw [loop.eq_1]
      unfold ffi_tweak.merkle_batch_no_u32_wrap_loop.body
             core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
             core.iter.traits.iterator.IteratorSliceIter
             core.slice.iter.IteratorSliceIter.next
      rcases hstop with hb | hi
      · have hnb : ¬ (k < bases.val.length) := by omega
        simp [hnb, bind_ok]
      · by_cases hb : k < bases.val.length
        · have hni : ¬ (k < idxs.val.length) := by omega
          simp [hb, hni, bind_ok]
        · simp [hb, bind_ok]
    · constructor
      · intro _ i hki hb hi; omega
      · intro _; rfl
  | succ rem ih =>
    intro hrem
    have hkb : k < bases.val.length := by omega
    have hki : k < idxs.val.length := by omega
    let base := bases[k]
    let idx := idxs[k]
    let m := core.convert.num.FromU64U32.from core.num.U32.MAX
    have hm : m.val = 2 ^ 32 - 1 := u64_from_u32_max_val
    let base_lo := base &&& m
    have hblo : base_lo.val = base.val % 2 ^ 32 := u64_and_u32_max_val base
    obtain ⟨idx1, hidx1, hidx1v⟩ := u32_shr1_ok idx
    let max_idx := core.convert.num.FromU64U32.from idx1
    have hmidx : max_idx.val = idx.val / 2 := by rw [u64_from_u32_val, hidx1v]
    have hidx_lt : idx.val < 2 ^ 32 := idx.hBounds
    obtain ⟨s1, hs1, hs1v⟩ := add_u64_both base_lo max_off (by rw [hblo]; omega)
    obtain ⟨s2, hs2, hs2v⟩ := add_u64_both s1 max_idx (by rw [hs1v, hblo, hmidx]; omega)
    have hs2v' : s2.val = base.val % 2 ^ 32 + max_off.val + idx.val / 2 := by
      rw [hs2v, hs1v, hblo, hmidx]
    have hbase_eq : base = bases.val[k] := rfl
    have hidx_eq : idx = idxs.val[k] := rfl
    have hzip :
        core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
          (core.iter.traits.iterator.IteratorSliceIter Std.U64)
          (core.iter.traits.iterator.IteratorSliceIter Std.U32)
          { fst := { slice := bases, i := k }, snd := { slice := idxs, i := k } } =
        ok (some (bases[k], idxs[k]),
          { fst := { slice := bases, i := k + 1 }, snd := { slice := idxs, i := k + 1 } }) := by
      unfold core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
             core.iter.traits.iterator.IteratorSliceIter
             core.slice.iter.IteratorSliceIter.next
      simp [hkb, hki, bind_ok]; exact ⟨rfl, rfl⟩
    by_cases hgt : s2 > m
    · have hge : ¬ (bases.val[k].val % 2 ^ 32 + max_off.val + idxs.val[k].val / 2 < 2 ^ 32) := by
        have : m.val < s2.val := hgt
        rw [hm, hs2v', hbase_eq, hidx_eq] at this; omega
      dsimp only [base, idx, m, base_lo, max_idx] at hidx1 hs1 hs2 hgt
      have hstep :
          ffi_tweak.merkle_batch_no_u32_wrap_loop.body max_off
            { fst := { slice := bases, i := k }, snd := { slice := idxs, i := k } } =
          ok (ControlFlow.done false) := by
        unfold ffi_tweak.merkle_batch_no_u32_wrap_loop.body
        simp only [hzip, bind_ok, uncurry_apply_pair, Std.lift, hidx1, hs1, hs2, hgt, ↓reduceIte]
      refine ⟨false, ?_, ?_⟩
      · unfold ffi_tweak.merkle_batch_no_u32_wrap_loop
        rw [loop.eq_1, hstep, bind_ok]
      · constructor
        · intro hf; cases hf
        · intro hall; exact absurd (hall k (Nat.le_refl k) hkb hki) hge
    · have hlt_k : bases.val[k].val % 2 ^ 32 + max_off.val + idxs.val[k].val / 2 < 2 ^ 32 := by
        have : ¬ (m.val < s2.val) := hgt
        rw [hm, hs2v', hbase_eq, hidx_eq] at this; omega
      dsimp only [base, idx, m, base_lo, max_idx] at hidx1 hs1 hs2 hgt
      have hstep :
          ffi_tweak.merkle_batch_no_u32_wrap_loop.body max_off
            { fst := { slice := bases, i := k }, snd := { slice := idxs, i := k } } =
          ok (ControlFlow.cont
            { fst := { slice := bases, i := k + 1 }, snd := { slice := idxs, i := k + 1 } }) := by
        unfold ffi_tweak.merkle_batch_no_u32_wrap_loop.body
        simp only [hzip, bind_ok, uncurry_apply_pair, Std.lift, hidx1, hs1, hs2, hgt, ↓reduceIte]
      obtain ⟨b, hb_loop, hb_iff⟩ := ih (k + 1) (by omega)
      refine ⟨b, ?_, ?_⟩
      · unfold ffi_tweak.merkle_batch_no_u32_wrap_loop
        rw [loop.eq_1, hstep, bind_ok]
        simpa [ffi_tweak.merkle_batch_no_u32_wrap_loop] using hb_loop
      · rw [hb_iff]
        constructor
        · intro hall i hki'' hb' hi'
          by_cases heq : i = k
          · subst heq; exact hlt_k
          · exact hall i (by omega) hb' hi'
        · intro hall i hki'' hb' hi'
          exact hall i (by omega) hb' hi'

/-- **Theorem (`BatchVerify.merkle_batch_no_u32_wrap_iff`):** `merkle_batch_no_u32_wrap`
    always terminates cleanly (`ok b`) on both `dev` and `release` profiles, and
    returns `true` if and only if `MerkleBatchNoWrap` holds. -/
theorem merkle_batch_no_u32_wrap_iff (bases : Slice U64) (idxs : Slice U32)
    (height : Usize) (level_stride : U64) :
    ∃ b : Bool,
      ffi_tweak.merkle_batch_no_u32_wrap bases idxs height level_stride = ok b ∧
      (b = true ↔ MerkleBatchNoWrap bases.val idxs.val height.val level_stride.val) := by
  by_cases hh0 : height = 0#usize
  · have hh0v : height.val = 0 := by rw [hh0]; rfl
    refine ⟨true, ?_, ?_⟩
    · unfold ffi_tweak.merkle_batch_no_u32_wrap; simp [hh0]
    · simp [MerkleBatchNoWrap, hh0v]
  · have h0u : (0#usize).val = 0 := rfl
    have hhpos : 0 < height.val := by
      by_contra h; exact hh0 (UScalar.eq_of_val_eq (by omega))
    have h1u : (1#usize).val = 1 := rfl
    obtain ⟨hm1, hhm1, hhm1v⟩ := sub_usize_both height 1#usize (by omega)
    have hhm1v' : hm1.val = height.val - 1 := by rw [hhm1v, h1u]
    have hfit64 : hm1.val ≤ UScalar.max .U64 := by
      have hbu := hm1.hBounds
      rw [UScalar.max, UScalarTy.U64_numBits_eq]
      rcases System.Platform.numBits_eq with e | e <;> rw [UScalarTy.Usize_numBits_eq, e] at hbu <;> omega
    have hcast64 : (UScalar.cast .U64 hm1).val = height.val - 1 := by
      rw [UScalar.cast_val_eq, UScalarTy.U64_numBits_eq, hhm1v']
      have hbu := height.hBounds
      rcases System.Platform.numBits_eq with e | e <;> rw [UScalarTy.Usize_numBits_eq, e] at hbu <;>
        exact Nat.mod_eq_of_lt (by omega)
    let h64 := UScalar.cast .U64 hm1
    have htry : U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from hm1 = ok (.Ok h64) := by
      simp only [U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from,
                 core.num.tryFromUScalar, hfit64, ↓reduceIte]; rfl
    by_cases hmul_fit : (height.val - 1) * level_stride.val < 2 ^ 64
    · have hmax64 : U64.max = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits]
      have hcm_bound : h64.val * level_stride.val ≤ U64.max := by
        rw [hcast64, hmax64]; omega
      obtain ⟨moff, hmoff_eq, hmoff_val⟩ : ∃ moff : U64,
          U64.checked_mul h64 level_stride = some moff ∧
          moff.val = (height.val - 1) * level_stride.val := by
        have hspec := U64.checked_mul_bv_spec h64 level_stride
        cases hcm : U64.checked_mul h64 level_stride with
        | none =>
          rw [hcm] at hspec; omega
        | some v =>
          rw [hcm] at hspec
          exact ⟨v, rfl, by rw [hspec.2.1, hcast64]⟩
      let m := core.convert.num.FromU64U32.from core.num.U32.MAX
      have hm : m.val = 2 ^ 32 - 1 := u64_from_u32_max_val
      by_cases hstr : level_stride > m
      · have hstr_ge : ¬ (level_stride.val < 2 ^ 32) := by
          have : m.val < level_stride.val := hstr; rw [hm] at this; omega
        dsimp only [m] at hstr
        refine ⟨false, ?_, ?_⟩
        · unfold ffi_tweak.merkle_batch_no_u32_wrap
          simp only [hh0, ↓reduceIte, hhm1, bind_ok, htry, core.result.Result.ok,
                     core.option.Option.and_then,
                     ffi_tweak.merkle_batch_no_u32_wrap.closure.Insts.CoreOpsFunctionFnOnceTupleU64OptionU64.call_once,
                     hmoff_eq, Std.lift, hstr]
        · constructor
          · intro hf; cases hf
          · rintro (h | ⟨h1, _, _⟩) <;> omega
      · have hstr_lt : level_stride.val < 2 ^ 32 := by
          have : ¬ (m.val < level_stride.val) := hstr; rw [hm] at this; omega
        by_cases hoff : moff > m
        · have hoff_ge : ¬ ((height.val - 1) * level_stride.val < 2 ^ 32) := by
            have : m.val < moff.val := hoff; rw [hm, hmoff_val] at this; omega
          dsimp only [m] at hstr hoff
          refine ⟨false, ?_, ?_⟩
          · unfold ffi_tweak.merkle_batch_no_u32_wrap
            simp only [hh0, ↓reduceIte, hhm1, bind_ok, htry, core.result.Result.ok,
                       core.option.Option.and_then,
                       ffi_tweak.merkle_batch_no_u32_wrap.closure.Insts.CoreOpsFunctionFnOnceTupleU64OptionU64.call_once,
                       hmoff_eq, Std.lift, hstr, hoff]
          · constructor
            · intro hf; cases hf
            · rintro (h | ⟨_, h2, _⟩) <;> omega
        · have hoff_lt : moff.val < 2 ^ 32 := by
            have : ¬ (m.val < moff.val) := hoff; rw [hm] at this; omega
          dsimp only [m] at hstr hoff
          obtain ⟨b, hb_loop, hb_iff⟩ :=
            merkle_loop_spec moff hoff_lt bases idxs 0 (min bases.val.length idxs.val.length) (by simp)
          refine ⟨b, ?_, ?_⟩
          · unfold ffi_tweak.merkle_batch_no_u32_wrap
            simp only [hh0, ↓reduceIte, hhm1, bind_ok, htry, core.result.Result.ok,
                       core.option.Option.and_then,
                       ffi_tweak.merkle_batch_no_u32_wrap.closure.Insts.CoreOpsFunctionFnOnceTupleU64OptionU64.call_once,
                       hmoff_eq, Std.lift, hstr, hoff, core.slice.Slice.iter,
                       core.iter.traits.iterator.Iterator.zip.trait_default,
                       core.iter.traits.iterator.Iterator.zip.default,
                       core.iter.traits.collect.IntoIterator.Blanket.into_iter]
            exact hb_loop
          · rw [hb_iff]
            unfold MerkleBatchNoWrap
            have hoff_lt' : (height.val - 1) * level_stride.val < 2 ^ 32 := by omega
            simp only [show height.val ≠ 0 by omega, false_or, hstr_lt, hoff_lt', true_and,
                       Nat.zero_le, forall_true_left, hmoff_val]
    · have hcm_none : U64.checked_mul h64 level_stride = none := by
        have hspec := U64.checked_mul_bv_spec h64 level_stride
        cases hcm : U64.checked_mul h64 level_stride with
        | none => rfl
        | some v =>
          rw [hcm] at hspec
          have hv : v.val < 2 ^ 64 := by rw [← UScalarTy.U64_numBits_eq]; exact v.hBounds
          rw [hspec.2.1, hcast64] at hv; omega
      refine ⟨false, ?_, ?_⟩
      · unfold ffi_tweak.merkle_batch_no_u32_wrap
        simp only [hh0, ↓reduceIte, hhm1, bind_ok, htry, core.result.Result.ok,
                   core.option.Option.and_then,
                   ffi_tweak.merkle_batch_no_u32_wrap.closure.Insts.CoreOpsFunctionFnOnceTupleU64OptionU64.call_once,
                   hcm_none]
      · constructor
        · intro hf; cases hf
        · rintro (h | ⟨_, h2, _⟩) <;> omega

/-- **Theorem (`BatchVerify.merkle_batch_no_u32_wrap_sound`):** Whenever
    `merkle_batch_no_u32_wrap` returns `ok true`, EVERY lane `i` and EVERY
    Merkle level `h < height` keeps its 64-bit counter strictly within the
    starting 32-bit high-word half (`t_hi` invariant across the SIMD kernel). -/
theorem merkle_batch_no_u32_wrap_sound (bases : Slice U64) (idxs : Slice U32)
    (height : Usize) (level_stride : U64)
    (hok : ffi_tweak.merkle_batch_no_u32_wrap bases idxs height level_stride = ok true) :
    ∀ (i : Nat) (hb : i < bases.val.length) (hi : i < idxs.val.length) (h : Nat),
      h < height.val →
      let base := bases.val[i].val
      let idx := idxs.val[i].val
      let off := h * level_stride.val + idx / 2 ^ (h + 1)
      base % 2 ^ 32 + off < 2 ^ 32 ∧
      (base + off) / 2 ^ 32 = base / 2 ^ 32 := by
  obtain ⟨b, hb_eq, hb_iff⟩ := merkle_batch_no_u32_wrap_iff bases idxs height level_stride
  have hbt : b = true := by simpa only [Result.ok.injEq] using hb_eq.symm.trans hok
  have hnw := hb_iff.mp hbt
  intro i hb hi h hh
  rcases hnw with hh0 | ⟨_, _, hall⟩
  · omega
  · have hlane := hall i hb hi
    have hmul_le : h * level_stride.val ≤ (height.val - 1) * level_stride.val :=
      Nat.mul_le_mul_right level_stride.val (by omega)
    have hpow_ge : 2 ≤ 2 ^ (h + 1) := by
      have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 1 ≤ h + 1 by omega)
      simpa using this
    have hdiv_le : idxs.val[i].val / 2 ^ (h + 1) ≤ idxs.val[i].val / 2 :=
      Nat.div_le_div_left hpow_ge (by decide)
    have hlt : bases.val[i].val % 2 ^ 32 + (h * level_stride.val + idxs.val[i].val / 2 ^ (h + 1)) < 2 ^ 32 := by
      omega
    refine ⟨hlt, ?_⟩
    have hdiv_inv : ∀ a c : Nat, a % 2 ^ 32 + c < 2 ^ 32 → (a + c) / 2 ^ 32 = a / 2 ^ 32 := by
      intro a c hac; omega
    exact hdiv_inv bases.val[i].val (h * level_stride.val + idxs.val[i].val / 2 ^ (h + 1)) hlt

end BatchVerify
