/-
  Zero-runtime-axiom proofs (zero `Host` class, zero opaque crate functions) for:
    - `hasher::ChunkState::start_flag`
    - `hasher::subtree_len` (power-of-two subtree splitting via `leading_zeros`
      and `so_far & so_far.wrapping_neg`: panic-freedom on `remaining > 0` and
      `counter * 1024 < 2^64`, exact power of two, bounds, divisibility, and maximality)
    - `block::Blocks::{from_mut, from_zero_padded}` (trailing-zero fill,
      exact zero-padding IFF, oversized refusal, active slice value preservation,
      and `from_mut -> from_zero_padded` round-trip)
    - `block::Batch::{message_len, len, is_empty, message_blocks}` (overflow-safe
      slot bounds checking, fail-closed OOB refusal, and exact slot slice value
      for slots satisfying `TrailingZeroPadded`)

  Compiles against BOTH `dev` (checked arithmetic) and `release`
  (wrapping arithmetic) Charon + Aeneas extractions with strictly
  `[propext, Classical.choice, Quot.sound]`.
-/
import Checked
import Api.Funs

open Aeneas Aeneas.Std Result ControlFlow Error hex_api Checked

set_option linter.concreteInstances false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace HexVerify

/-! ### Common Arithmetic & Bitwise Helpers -/

private theorem usize_numBits_bounds : 32 ≤ UScalarTy.Usize.numBits ∧ UScalarTy.Usize.numBits ≤ 64 := by
  rw [UScalarTy.Usize_numBits_eq]
  rcases System.Platform.numBits_eq with h32 | h64
  · rw [h32]; omega
  · rw [h64]; omega

private theorem usize_max_ge_1024 : 1024 ≤ UScalar.max .Usize := by
  have h := (1024#usize).hBounds
  have hv : (1024#usize).val = 1024 := rfl
  rw [UScalar.max]; omega

private theorem u64_and_val (a b : U64) : (a &&& b).val = a.val &&& b.val := by
  change (a.bv &&& b.bv).toNat = a.bv.toNat &&& b.bv.toNat
  exact BitVec.toNat_and a.bv b.bv

private theorem sub_u32_both (a b : U32) (h : b.val ≤ a.val) :
    ∃ r : U32, (a - b = ok r ∧ U32.wrapping_sub a b = r) ∧ r.val = a.val - b.val := by
  obtain ⟨r, hok, hv, _⟩ := Checked.succeeds (UScalar.sub_spec (x := a) (y := b) h)
  exact ⟨r, ⟨hok, Checked.wrapSub a b r h hv⟩, hv⟩

private theorem sub_usize_both (a b : Usize) (h : b.val ≤ a.val) :
    ∃ r : Usize, (a - b = ok r ∧ Usize.wrapping_sub a b = r) ∧ r.val = a.val - b.val := by
  obtain ⟨r, hok, hv, _⟩ := Checked.succeeds (UScalar.sub_spec (x := a) (y := b) h)
  exact ⟨r, ⟨hok, Checked.wrapSub a b r h hv⟩, hv⟩

private theorem mul_u64_both (a b : U64) (h : a.val * b.val < 2 ^ 64) :
    ∃ r : U64, (a * b = ok r ∧ U64.wrapping_mul a b = r) ∧ r.val = a.val * b.val := by
  have hm : a.val * b.val ≤ UScalar.max .U64 := by rw [UScalar.max, UScalarTy.U64_numBits_eq]; omega
  obtain ⟨r, hok, hv⟩ := Checked.succeeds (UScalar.mul_spec (x := a) (y := b) hm)
  have hw : U64.wrapping_mul a b = r := by
    apply UScalar.eq_of_val_eq
    rw [U64.wrapping_mul_val_eq, ← hv, UScalar.size]
    exact Nat.mod_eq_of_lt r.hBounds
  exact ⟨r, ⟨hok, hw⟩, hv⟩

private theorem mul_usize_both (a b : Usize) (h : a.val * b.val ≤ UScalar.max .Usize) :
    ∃ r : Usize, (a * b = ok r ∧ Usize.wrapping_mul a b = r) ∧ r.val = a.val * b.val := by
  obtain ⟨r, hok, hv⟩ := Checked.succeeds (UScalar.mul_spec (x := a) (y := b) h)
  have hw : Usize.wrapping_mul a b = r := by
    apply UScalar.eq_of_val_eq
    rw [Usize.wrapping_mul_val_eq, ← hv, UScalar.size]
    exact Nat.mod_eq_of_lt r.hBounds
  exact ⟨r, ⟨hok, hw⟩, hv⟩

private theorem leading_usize (w : Usize) (h : 0 < w.val) :
    (core.num.Usize.leading_zeros w).val = UScalarTy.Usize.numBits - 1 - w.val.log2 := by
  have nz : w.bv ≠ 0 := by
    intro z; change 0 < w.bv.toNat at h; rw [z] at h; exact Nat.lt_irrefl 0 h
  obtain ⟨hnb32, hnb64⟩ := usize_numBits_bounds
  change (BitVec.ofNat 32 (Aeneas.Std.BitVec.leadingZeros w.bv)).toNat = _
  rw [BitVec.toNat_ofNat, Aeneas.Std.BitVec.leadingZeros, ite_eq_right nz, ← Nat.log2_eq_log_two]
  have hlog : w.val.log2 < UScalarTy.Usize.numBits := (Nat.log2_lt (by omega)).mpr w.hBounds
  change (UScalarTy.Usize.numBits - w.val.log2 - 1) % 2 ^ 32 = _
  rw [Nat.mod_eq_of_lt (by omega)]; omega

/-! ### `ChunkState::start_flag` -/

/-- `ChunkState::start_flag` returns `CHUNK_START` (`1#u8`) when `blocks_compressed = 0`
    and `0#u8` otherwise. -/
theorem chunk_state_start_flag_exact (self : hasher.ChunkState) :
    hasher.ChunkState.start_flag self = ok (if self.blocks_compressed = 0#u8 then 1#u8 else 0#u8) := by
  have hcs : CHUNK_START = ok 1#u8 := by rw [CHUNK_START]; rfl
  unfold hasher.ChunkState.start_flag
  by_cases h0 : self.blocks_compressed = 0#u8
  · simp [h0, hcs]
  · simp [h0]

/-! ### Exact Lowest Set Bit (`x & x.wrapping_neg()`) & `hasher::subtree_len` -/

/-- Every positive natural number factors into an odd factor times a power of 2. -/
private theorem nat_factor_two_pow : ∀ x : Nat, 0 < x →
    ∃ c q : Nat, x = (2 * q + 1) * 2 ^ c := by
  intro x
  induction x using Nat.strongRecOn with
  | ind n ih =>
    intro hpos
    by_cases heven : n % 2 = 0
    · have hhalf : 0 < n / 2 := by omega
      have hlt : n / 2 < n := by omega
      obtain ⟨c, q, hq⟩ := ih (n / 2) hlt hhalf
      refine ⟨c + 1, q, ?_⟩
      have hn : n = (n / 2) * 2 := by omega
      rw [hn, hq, Nat.pow_succ, Nat.mul_assoc]
    · exact ⟨0, n / 2, by omega⟩

/-- Bitwise identity: for `a + b = 2^m - 1`, `a` and `b` have disjoint bits (`a &&& b = 0`). -/
private theorem nat_and_zero_of_sum_pow_sub_one : ∀ (m a b : Nat), a + b = 2 ^ m - 1 → a &&& b = 0 := by
  intro m
  induction m with
  | zero =>
    intro a b h; have ha : a = 0 := by omega
    subst ha; simp
  | succ m' ih =>
    intro a b h
    have hpos : 0 < 2 ^ m' := Nat.two_pow_pos m'
    have hpow : 2 ^ (m' + 1) = 2 * 2 ^ m' := by rw [Nat.pow_succ, Nat.mul_comm]
    have hpar : a % 2 + b % 2 = 1 := by omega
    have hhalf : a / 2 + b / 2 = 2 ^ m' - 1 := by omega
    have hrec : (a / 2) &&& (b / 2) = 0 := ih (a / 2) (b / 2) hhalf
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.zero_testBit]
    cases i with
    | zero =>
      rw [Nat.testBit_zero, Nat.testBit_zero]
      by_cases ha1 : a % 2 = 1
      · have hb0 : b % 2 ≠ 1 := by omega
        simp [ha1, hb0]
      · simp [ha1]
    | succ j =>
      rw [Nat.testBit_succ, Nat.testBit_succ]
      have hj := congrArg (fun n => n.testBit j) hrec
      rwa [Nat.testBit_and, Nat.zero_testBit] at hj

/-- Exact two's-complement lowest-set-bit identity: for any nonzero `x < 2^64` with
    `x = (2 * q + 1) * 2 ^ c`, `x &&& (2 ^ 64 - x) = 2 ^ c`. -/
private theorem nat_lowbit_64 (x c q : Nat) (hxl : x < 2 ^ 64) (hfac : x = (2 * q + 1) * 2 ^ c) :
    x &&& (2 ^ 64 - x) = 2 ^ c := by
  have hc64 : c < 64 := by
    by_contra hge
    have hpow : 2 ^ 64 ≤ 2 ^ c := Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_of_not_lt hge)
    have hle : 2 ^ c ≤ (2 * q + 1) * 2 ^ c := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have h2c_pos : 0 < 2 ^ c := Nat.two_pow_pos c
  have h64_eq : 2 ^ 64 = 2 ^ (64 - c) * 2 ^ c := by
    rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
  have h64c_pos : 0 < 2 ^ (64 - c - 1) := Nat.two_pow_pos _
  have h64c_eq : 2 ^ (64 - c) = 2 * 2 ^ (64 - c - 1) := by
    calc 2 ^ (64 - c) = 2 ^ ((64 - c - 1) + 1) := by congr 1; omega
      _ = 2 * 2 ^ (64 - c - 1) := by rw [Nat.pow_succ, Nat.mul_comm]
  have hq_lt : q < 2 ^ (64 - c - 1) := by
    by_contra hge
    have : 2 ^ 64 ≤ (2 * q + 1) * 2 ^ c := by
      rw [h64_eq, h64c_eq]
      exact Nat.mul_le_mul_right _ (by omega)
    omega
  let r : Nat := 2 ^ (64 - c - 1) - 1 - q
  have hneg_fac : 2 ^ 64 - x = (2 * r + 1) * 2 ^ c := by
    have hsum : (2 * q + 1) * 2 ^ c + (2 * r + 1) * 2 ^ c = 2 ^ 64 := by
      rw [← Nat.add_mul, h64_eq, h64c_eq]
      congr 1; omega
    omega
  have hqr_sum : q + r = 2 ^ (64 - c - 1) - 1 := by omega
  have hqr_and : q &&& r = 0 := nat_and_zero_of_sum_pow_sub_one (64 - c - 1) q r hqr_sum
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, hneg_fac, hfac, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow,
      Nat.testBit_two_pow]
  by_cases hic : i < c
  · have h1 : ¬ (c ≤ i) := by omega
    have h2 : c ≠ i := by omega
    simp [h1, h2]
  · have hle : c ≤ i := by omega
    by_cases heq : c = i
    · subst heq
      simp only [Nat.le_refl, decide_true, Bool.true_and, Nat.sub_self, Nat.testBit_zero]
      have hq1 : (2 * q + 1) % 2 = 1 := by omega
      have hr1 : (2 * r + 1) % 2 = 1 := by omega
      simp [hq1, hr1]
    · have hgt : 0 < i - c := by omega
      rw [decide_eq_false heq]
      have hj : i - c = (i - c - 1) + 1 := by omega
      rw [hj]
      have htq : (2 * q + 1).testBit ((i - c - 1) + 1) = q.testBit (i - c - 1) := by
        rw [Nat.testBit_succ]; congr 1; omega
      have htr : (2 * r + 1).testBit ((i - c - 1) + 1) = r.testBit (i - c - 1) := by
        rw [Nat.testBit_succ]; congr 1; omega
      have hband : (q.testBit (i - c - 1) && r.testBit (i - c - 1)) = false := by
        have := congrArg (fun n => n.testBit (i - c - 1)) hqr_and
        rwa [Nat.testBit_and, Nat.zero_testBit] at this
      simp [hle, htq, htr, hband]

/-- **Theorem (`subtree_len_exact`):** For any `counter : U64` and `remaining : Usize` with
    `1 ≤ remaining.val` and `counter.val * 1024 < 2^64`, `hasher::subtree_len` terminates
    cleanly without panicking on `.expect("bounded by len: usize")`, returns an exact power
    of two `res.val = 2^k` with `1 ≤ res.val ≤ remaining.val`, divides `counter * 1024`
    when `counter > 0`, and is the **largest** power of two satisfying both properties. -/
theorem subtree_len_exact (counter : U64) (remaining : Usize)
    (hrem_pos : 0 < remaining.val) (hc_fit : counter.val * 1024 < 2 ^ 64) :
    ∃ (res : Usize) (k : Nat),
      hasher.subtree_len counter remaining = ok res ∧
      res.val = 2 ^ k ∧
      1 ≤ res.val ∧ res.val ≤ remaining.val ∧
      (0 < counter.val → res.val ∣ counter.val * 1024) ∧
      (∀ m : Nat, 2 ^ m ≤ remaining.val →
        (0 < counter.val → 2 ^ m ∣ counter.val * 1024) → 2 ^ m ≤ res.val) := by
  obtain ⟨hnb32, hnb64⟩ := usize_numBits_bounds
  have hbits_val : core.num.Usize.BITS.val = UScalarTy.Usize.numBits := by
    simp [core.num.Usize.BITS, UScalarTy.Usize_numBits_eq]
  have h1u32 : (1#u32).val = 1 := rfl
  obtain ⟨bm1, hbm1, hbm1v⟩ := sub_u32_both core.num.Usize.BITS 1#u32 (by omega)
  have hlz := leading_usize remaining hrem_pos
  have hlog_lt : remaining.val.log2 < UScalarTy.Usize.numBits :=
    (Nat.log2_lt (by omega)).mpr remaining.hBounds
  obtain ⟨sh, hsh, hshv⟩ := sub_u32_both bm1 (core.num.Usize.leading_zeros remaining) (by omega)
  have hsh_eq : sh.val = remaining.val.log2 := by omega
  have hsh_lt : sh.val < UScalarTy.Usize.numBits := by omega
  obtain ⟨len_u, hlen_ok, hlen_v, hlen_bv⟩ :=
    Checked.succeeds (Usize.ShiftLeft_spec 1#usize sh (by rw [UScalarTy.Usize_numBits_eq] at hsh_lt; exact hsh_lt))
  have hlen_wrap : Usize.wrapping_shl 1#usize sh = len_u := by
    apply UScalar.eq_of_val_eq
    change (Usize.wrapping_shl 1#usize sh).bv.toNat = len_u.bv.toNat
    rw [Usize.wrapping_shl_bv_eq, Nat.mod_eq_of_lt (by rw [UScalarTy.Usize_numBits_eq] at hsh_lt; exact hsh_lt), hlen_bv]; rfl
  have hlen_val : len_u.val = 2 ^ remaining.val.log2 := by
    change len_u.bv.toNat = _
    rw [hlen_bv, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have h1u : (1#usize).bv.toNat = 1 := rfl
    rw [h1u, Nat.one_mul, hsh_eq]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right Nat.one_lt_two hlog_lt)
  have hlen_le_rem : len_u.val ≤ remaining.val := by
    rw [hlen_val]; exact Nat.log2_self_le (by omega)
  have hrem_lt_2len : remaining.val < 2 ^ (remaining.val.log2 + 1) :=
    Nat.lt_log2_self
  have hchunk_u64 : (UScalar.cast .U64 CHUNK_LEN).val = 1024 := by
    rw [UScalar.cast_val_eq, CHUNK_LEN]
    have h1024 : (1024#usize).val = 1024 := rfl
    have h64 : 2 ^ UScalarTy.U64.numBits = 2 ^ 64 := rfl
    rw [h1024, h64]; decide
  obtain ⟨so_far, hsf, hsfv⟩ := mul_u64_both counter (UScalar.cast .U64 CHUNK_LEN) (by rw [hchunk_u64]; exact hc_fit)
  have hsf_val : so_far.val = counter.val * 1024 := by rw [hsfv, hchunk_u64]
  by_cases hsf0 : so_far = 0#u64
  · have hc0 : counter.val = 0 := by
      have : so_far.val = 0 := by rw [hsf0]; rfl
      omega
    refine ⟨len_u, remaining.val.log2, ?_, hlen_val, ?_, hlen_le_rem, fun h => by omega, ?_⟩
    · unfold hasher.subtree_len
      simp only [hbm1.1, hbm1.2, Std.lift, hsh.1, hsh.2, hlen_ok, hlen_wrap,
                 hsf.1, hsf.2, hsf0, ↓reduceIte, bind_ok]
    · rw [hlen_val]; exact Nat.one_le_two_pow
    · intro m hm _
      rw [hlen_val]
      have hml : m ≤ remaining.val.log2 := by
        by_contra hgt
        have h1 : remaining.val.log2 + 1 ≤ m := by omega
        have h2 : 2 ^ (remaining.val.log2 + 1) ≤ 2 ^ m := Nat.pow_le_pow_right Nat.zero_lt_two h1
        omega
      exact Nat.pow_le_pow_right Nat.zero_lt_two hml
  · have hsf_pos : 0 < so_far.val := by
      by_contra h0
      exact hsf0 (UScalar.eq_of_val_eq (by change so_far.val = 0; omega))
    have hc_pos : 0 < counter.val := by omega
    obtain ⟨c, q, hfac⟩ := nat_factor_two_pow so_far.val hsf_pos
    have hneg_val : (U64.wrapping_sub 0#u64 so_far).val = 2 ^ 64 - so_far.val := by
      change (UScalar.wrapping_sub 0#u64 so_far).val = _
      rw [UScalar.wrapping_sub_val_eq]
      have h0 : (0#u64).val = 0 := rfl
      have hsz : UScalar.size .U64 = 2 ^ 64 := by rw [UScalar.size, UScalarTy.U64_numBits_eq]
      have hlt : so_far.val < 2 ^ 64 := by rw [hsf_val]; exact hc_fit
      rw [h0, hsz, Nat.zero_add]
      exact Nat.mod_eq_of_lt (by omega)
    let lowbit : U64 := so_far &&& U64.wrapping_sub 0#u64 so_far
    have hlow_val : lowbit.val = 2 ^ c := by
      change (so_far &&& U64.wrapping_sub 0#u64 so_far).val = _
      rw [u64_and_val, hneg_val]
      exact nat_lowbit_64 so_far.val c q (by rw [hsf_val]; exact hc_fit) hfac
    have hlen64_val : (UScalar.cast .U64 len_u).val = len_u.val := by
      rw [UScalar.cast_val_eq]
      have h64 : 2 ^ UScalarTy.U64.numBits = 2 ^ 64 := rfl
      have hle : len_u.val < 2 ^ 64 := by
        have h1 := len_u.hBounds
        have h2 : 2 ^ UScalarTy.Usize.numBits ≤ 2 ^ 64 := Nat.pow_le_pow_right Nat.zero_lt_two hnb64
        omega
      rw [h64]; exact Nat.mod_eq_of_lt hle
    let min64 : U64 := core.cmp.impls.OrdU64.min (UScalar.cast .U64 len_u) lowbit
    have hmin64_val : min64.val = min len_u.val (2 ^ c) := by
      unfold min64 core.cmp.impls.OrdU64.min
      by_cases hle : (UScalar.cast .U64 len_u) ≤ lowbit
      · have hle_n : len_u.val ≤ 2 ^ c := by
          have : (UScalar.cast .U64 len_u).val ≤ lowbit.val := hle
          omega
        have hnotlt : ¬ (lowbit.val < len_u.val) := by omega
        simp [hle, hlen64_val, hnotlt, Nat.min_eq_left hle_n]
      · have hgt_n : 2 ^ c < len_u.val := by
          have : ¬ ((UScalar.cast .U64 len_u).val ≤ lowbit.val) := hle
          omega
        simp [hle, hlen64_val, hgt_n, hlow_val, Nat.min_eq_right (Nat.le_of_lt hgt_n)]
    have hmin_le_max : min64.val ≤ UScalar.max .Usize := by
      have h1 : len_u.val ≤ UScalar.max .Usize := by
        have := len_u.hBounds; rw [UScalar.max]; omega
      omega
    have htry : Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from min64 =
        ok (.Ok (UScalar.cast .Usize min64)) := by
      unfold Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from
      simp [hmin_le_max]
    let res : Usize := UScalar.cast .Usize min64
    have hres_val : res.val = min (2 ^ remaining.val.log2) (2 ^ c) := by
      change (UScalar.cast .Usize min64).val = _
      rw [UScalar.cast_val_eq]
      have hlt : min64.val < 2 ^ UScalarTy.Usize.numBits := by
        have hpos : 0 < 2 ^ UScalarTy.Usize.numBits := Nat.two_pow_pos _
        rw [UScalar.max] at hmin_le_max; omega
      rw [Nat.mod_eq_of_lt hlt, hmin64_val, hlen_val]
    let k : Nat := min remaining.val.log2 c
    have hres_pow : res.val = 2 ^ k := by
      rw [hres_val]; unfold k
      by_cases hlc : remaining.val.log2 ≤ c
      · rw [Nat.min_eq_left hlc, Nat.min_eq_left (Nat.pow_le_pow_right Nat.zero_lt_two hlc)]
      · have hcl : c ≤ remaining.val.log2 := Nat.le_of_not_le hlc
        rw [Nat.min_eq_right hcl, Nat.min_eq_right (Nat.pow_le_pow_right Nat.zero_lt_two hcl)]
    refine ⟨res, k, ?_, hres_pow, ?_, ?_, ?_, ?_⟩
    · unfold hasher.subtree_len
      have hmin_eq :
          core.cmp.impls.OrdU64.min (UScalar.cast .U64 len_u) (so_far &&& U64.wrapping_sub 0#u64 so_far) = min64 := rfl
      simp only [hbm1.1, hbm1.2, Std.lift, hsh.1, hsh.2, hlen_ok, hlen_wrap,
                 hsf.1, hsf.2, hsf0, ↓reduceIte, core.num.U64.wrapping_neg, bind_ok,
                 hmin_eq, htry, core.result.Result.expect]
      rfl
    · rw [hres_pow]; exact Nat.one_le_two_pow
    · rw [hres_val]; exact Nat.le_trans (Nat.min_le_left _ _) (by rw [← hlen_val]; exact hlen_le_rem)
    · intro _
      rw [hres_pow, ← hsf_val, hfac]
      have hkc : k ≤ c := Nat.min_le_right _ _
      have hd1 : 2 ^ k ∣ 2 ^ c := Nat.pow_dvd_pow 2 hkc
      exact Nat.dvd_trans hd1 (Nat.dvd_mul_left _ _)
    · intro m hm hdiv
      rw [hres_pow]
      have hmlog : m ≤ remaining.val.log2 := by
        by_contra hgt
        have h1 : remaining.val.log2 + 1 ≤ m := by omega
        have h2 : 2 ^ (remaining.val.log2 + 1) ≤ 2 ^ m := Nat.pow_le_pow_right Nat.zero_lt_two h1
        omega
      have hmc : m ≤ c := by
        by_contra hgt
        have h1 : c + 1 ≤ m := by omega
        have hd_m : 2 ^ m ∣ (2 * q + 1) * 2 ^ c := by rw [← hfac, hsf_val]; exact hdiv hc_pos
        have hd_c1 : 2 ^ (c + 1) ∣ (2 * q + 1) * 2 ^ c :=
          Nat.dvd_trans (Nat.pow_dvd_pow 2 h1) hd_m
        rw [Nat.pow_succ] at hd_c1
        obtain ⟨t, ht⟩ := hd_c1
        have h2c_pos : 0 < 2 ^ c := Nat.two_pow_pos c
        have ht' : (2 * q + 1) * 2 ^ c = (2 * t) * 2 ^ c := by
          calc (2 * q + 1) * 2 ^ c = 2 ^ c * 2 * t := ht
            _ = (2 * t) * 2 ^ c := by rw [Nat.mul_assoc, Nat.mul_comm (2 ^ c)]
        have heq := Nat.eq_of_mul_eq_mul_right h2c_pos ht'
        omega
      exact Nat.pow_le_pow_right Nat.zero_lt_two (Nat.le_min.mpr ⟨hmlog, hmc⟩)

/-! ### `Blocks::{from_mut, from_zero_padded}` & `Batch::{message_len, len, is_empty, message_blocks}` -/

private theorem block_len_val : BLOCK_LEN.val = 64 := by rw [BLOCK_LEN]; rfl

theorem block_val_len (b : block.Block) : b.val.length = 64 := by
  have := b.property; simp

private theorem saturating_mul_val (a b : Usize) :
    ∃ c : Usize, core.num.Usize.saturating_mul a b = ok c ∧
      c.val = min (a.val * b.val) (UScalar.max .Usize) := by
  let c : Usize := UScalar.mk (ty := .Usize) (BitVec.ofNat _ (min (a.val * b.val) (UScalar.max .Usize)))
  refine ⟨c, rfl, ?_⟩
  change (BitVec.ofNat _ (min (a.val * b.val) (UScalar.max .Usize))).toNat = _
  rw [BitVec.toNat_ofNat]
  have hlt : min (a.val * b.val) (UScalar.max .Usize) < 2 ^ UScalarTy.Usize.numBits := by
    have h1 : min (a.val * b.val) (UScalar.max .Usize) ≤ UScalar.max .Usize := Nat.min_le_right _ _
    have hmax : UScalar.max .Usize < 2 ^ UScalarTy.Usize.numBits := by
      rw [UScalar.max]; exact Nat.sub_lt (Nat.two_pow_pos _) Nat.zero_lt_one
    exact Nat.lt_of_le_of_lt h1 hmax
  exact Nat.mod_eq_of_lt hlt

private theorem div_ceil_64 (len : Usize) :
    ∃ u : Usize, core.num.Usize.div_ceil len BLOCK_LEN = ok u ∧
      u.val = (len.val + 63) / 64 := by
  have h64 : BLOCK_LEN.val ≠ 0 := by rw [block_len_val]; omega
  obtain ⟨u, hu, huv⟩ := Checked.succeeds (UScalar.div_ceil.spec (x := len) (y := BLOCK_LEN) h64)
  refine ⟨u, hu, ?_⟩
  rw [huv, block_len_val, Nat.ceilDiv_eq_add_pred_div]
  omega

private theorem rem_64 (len : Usize) :
    ∃ r : Usize, len % BLOCK_LEN = ok r ∧ r.val = len.val % 64 := by
  have h64 : BLOCK_LEN.val ≠ 0 := by rw [block_len_val]; omega
  obtain ⟨r, hr, hrv⟩ := Checked.succeeds (UScalar.rem_spec (x := len) (y := BLOCK_LEN) h64)
  exact ⟨r, hr, by rw [hrv, block_len_val]⟩

/-- Expected `NonNull<Block>` slice-value model for `Blocks` covering `len` bytes of
    `blocks`: dangling when `len == 0`, or the active prefix `&blocks[..len.div_ceil(64)]`. -/
def expectedBlocksPtr (blocks : Slice block.Block) (len : Usize) :
    core.ptr.non_null.NonNull block.Block :=
  if (len.val + 63) / 64 = 0 then
    .mkDangling
  else
    .mkPtr (Slice block.Block)
      (Slice.from (blocks.val.take ((len.val + 63) / 64)) (by
        have := blocks.property; simp))

private theorem expectedBlocksPtr_slice (blocks : Slice block.Block) (len : Usize)
    (n : Nat) (hn : (len.val + 63) / 64 ≤ n) :
    expectedBlocksPtr
      (Slice.from (blocks.val.slice 0 n) (by have := blocks.property; simp [List.slice])) len =
      expectedBlocksPtr blocks len := by
  unfold expectedBlocksPtr
  split
  · rfl
  · congr 1
    apply Slice.ext
    simp [List.slice, List.take_take, Nat.min_eq_left hn]

private theorem blocks_from_parts_ok (blocks : Slice block.Block) (len : Usize)
    (hle : (len.val + 63) / 64 ≤ blocks.val.length) :
    block.Blocks.from_parts blocks len =
      ok { ptr := expectedBlocksPtr blocks len, len := len, _borrow := () } := by
  obtain ⟨u, hu, huv⟩ := div_ceil_64 len
  have hule : u ≤ Slice.len blocks := by
    change u.val ≤ blocks.val.length; omega
  have hule_n : u.val ≤ blocks.val.length := by omega
  unfold block.Blocks.from_parts expectedBlocksPtr
  by_cases hu0 : u = 0#usize
  · have hzero : (len.val + 63) / 64 = 0 := by
      have := congrArg UScalar.val hu0; simp at this; omega
    simp [hu, massert, hule, hule_n, hu0, hzero,
          core.ptr.non_null.NonNull.dangling, bind_ok]
  · have hnz : (len.val + 63) / 64 ≠ 0 := by
      intro h; apply hu0; apply UScalar.eq_of_val_eq; simp; omega
    simp [hu, massert, hule, hule_n, hu0, hnz,
          core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index,
          core.ptr.non_null.NonNull.Insts.CoreConvertFromShared0T.from,
          core.ptr.non_null.NonNull.cast, List.slice, bind_ok]
    apply Slice.ext; simp [huv]

private theorem panic_fmt_display_h {T α : Type _} {I : core.fmt.Display T} (x : T)
    (k : core.fmt.rt.Argument → Result α) :
    (do let a ← core.fmt.rt.Argument.new_display I x; k a) = k () := by
  simp only [core.fmt.rt.Argument.new_display]; exact bind_ok _ _

private theorem panic_fmt_new_h {N M : Usize} {α : Type _}
    (a : Array U8 N) (b : Array core.fmt.rt.Argument M) :
    (do let _ ← core.fmt.Arguments.new a b; fail Error.panic : Result α) = fail Error.panic := by
  simp only [core.fmt.Arguments.new]; exact bind_ok _ _

private theorem sliceIterAny_nz_aux (s : Slice U8) :
    ∀ (fuel idx : Nat), fuel = s.val.length - idx → idx ≤ s.val.length →
      ∃ it', sliceIterAnyAux
        block.Blocks.from_zero_padded.closure.Insts.CoreOpsFunctionFnMutTupleShared0U8Bool
        s fuel () idx = ok (decide (∃ j, ∃ hj : j < s.val.length, idx ≤ j ∧ s.val[j]'hj ≠ 0#u8), it') := by
  intro fuel
  induction fuel with
  | zero =>
    intro idx hfuel hle
    refine ⟨⟨s, idx⟩, ?_⟩
    simp only [sliceIterAnyAux]
    have hnone : ¬ ∃ j, ∃ hj : j < s.val.length, idx ≤ j ∧ s.val[j]'hj ≠ 0#u8 := by
      rintro ⟨j, hj, hge, _⟩; omega
    rw [decide_eq_false hnone]
  | succ fuel' ih =>
    intro idx hfuel hle
    have hlt : idx < s.val.length := by omega
    simp only [sliceIterAnyAux, hlt, ↓reduceDIte,
               block.Blocks.from_zero_padded.closure.Insts.CoreOpsFunctionFnMutTupleShared0U8Bool.call_mut,
               bind_ok]
    by_cases hnz : s.val[idx]'hlt ≠ 0#u8
    · have hne_b : (s.val[idx]'hlt != 0#u8) = true := by simp [hnz]
      have hex : ∃ j, ∃ hj : j < s.val.length, idx ≤ j ∧ s.val[j]'hj ≠ 0#u8 := ⟨idx, hlt, Nat.le_refl _, hnz⟩
      refine ⟨⟨s, idx + 1⟩, ?_⟩
      rw [hne_b, decide_eq_true hex]; rfl
    · have hz : s.val[idx]'hlt = 0#u8 := by
        by_contra h; exact hnz h
      have hne_b : (s.val[idx]'hlt != 0#u8) = false := by simp [hz]
      obtain ⟨it', hit'⟩ := ih (idx + 1) (by omega) (by omega)
      refine ⟨it', ?_⟩
      simp only [hne_b, Bool.false_eq_true, ↓reduceIte, hit']
      have hiff : (∃ j, ∃ hj : j < s.val.length, idx + 1 ≤ j ∧ s.val[j]'hj ≠ 0#u8) ↔
                  (∃ j, ∃ hj : j < s.val.length, idx ≤ j ∧ s.val[j]'hj ≠ 0#u8) := by
        constructor
        · rintro ⟨j, hj, hge, hne⟩; exact ⟨j, hj, by omega, hne⟩
        · rintro ⟨j, hj, hge, hne⟩
          by_cases hje : j = idx
          · subst hje; exact absurd hz hne
          · exact ⟨j, hj, by omega, hne⟩
      simp only [hiff]; rfl

private theorem sliceIterAll_zero_aux (s : Slice U8) :
    ∀ (fuel idx : Nat), fuel = s.val.length - idx → idx ≤ s.val.length →
      ∃ it', sliceIterAllAux
        block.Blocks.from_trusted_slot.closure.Insts.CoreOpsFunctionFnMutTupleShared0U8Bool
        s fuel () idx = ok (decide (∀ j (hj : j < s.val.length), idx ≤ j → s.val[j]'hj = 0#u8), it') := by
  intro fuel
  induction fuel with
  | zero =>
    intro idx hfuel hle
    refine ⟨⟨s, idx⟩, ?_⟩
    simp only [sliceIterAllAux]
    have hall : ∀ j (hj : j < s.val.length), idx ≤ j → s.val[j]'hj = 0#u8 := fun j hj hge => by omega
    rw [decide_eq_true hall]
  | succ fuel' ih =>
    intro idx hfuel hle
    have hlt : idx < s.val.length := by omega
    simp only [sliceIterAllAux, hlt, ↓reduceDIte,
               block.Blocks.from_trusted_slot.closure.Insts.CoreOpsFunctionFnMutTupleShared0U8Bool.call_mut,
               bind_ok]
    by_cases hz : s.val[idx]'hlt = 0#u8
    · obtain ⟨it', hit'⟩ := ih (idx + 1) (by omega) (by omega)
      refine ⟨it', ?_⟩
      simp only [hz, decide_true, ↓reduceIte, hit']
      have hiff : (∀ j (hj : j < s.val.length), idx + 1 ≤ j → s.val[j]'hj = 0#u8) ↔
                  (∀ j (hj : j < s.val.length), idx ≤ j → s.val[j]'hj = 0#u8) := by
        constructor
        · intro h j hj hge
          by_cases hje : j = idx
          · subst hje; exact hz
          · exact h j hj (by omega)
        · intro h j hj hge; exact h j hj (by omega)
      simp only [hiff]; rfl
    · have hnotall : ¬ ∀ j (hj : j < s.val.length), idx ≤ j → s.val[j]'hj = 0#u8 := fun h =>
        hz (h idx hlt (Nat.le_refl _))
      refine ⟨⟨s, idx + 1⟩, ?_⟩
      simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [decide_eq_false hnotall]; rfl

/-- Trailing-zero predicate for `len`-byte message inside `blocks`. -/
def TrailingZeroPadded (blocks : Slice block.Block) (len : Nat) : Prop :=
  len ≤ blocks.val.length * 64 ∧
  (len % 64 ≠ 0 →
    ∀ (hidx : (len + 63) / 64 - 1 < blocks.val.length) (k : Nat) (hk : k < 64),
      len % 64 ≤ k → (blocks.val[(len + 63) / 64 - 1]'hidx).val[k]'(by
        have := block_val_len (blocks.val[(len + 63) / 64 - 1]'hidx); omega) = 0#u8)

/-- `Blocks::from_mut` refuses `len > blocks.len() * 64` (saturating). -/
theorem blocks_from_mut_refuses_oversized (blocks : Slice block.Block) (len : Usize)
    (hover : blocks.val.length * 64 < len.val) :
    block.Blocks.from_mut blocks len = fail .panic := by
  have hlen_max : len.val ≤ UScalar.max .Usize := by
    have := len.hBounds; rw [UScalar.max]; omega
  obtain ⟨cap, hcap, hcapv⟩ := saturating_mul_val (Slice.len blocks) BLOCK_LEN
  have hcapv' : cap.val = min (blocks.val.length * 64) (UScalar.max .Usize) := by
    rw [hcapv, block_len_val]; simp [Slice.len]
  have hnotle : ¬ (len.val ≤ cap.val) := by omega
  unfold block.Blocks.from_mut
  simp [hcap, hnotle, panic_fmt_display_h, panic_fmt_new_h]

/-- `Blocks::from_mut` succeeds for every `len ≤ blocks.len() * 64`, returns the
    exact modeled active-prefix slice value `expectedBlocksPtr blocks' len`,
    preserves all message bytes `< len`, and leaves the returned buffer
    `TrailingZeroPadded`. -/
theorem blocks_from_mut_exact (blocks : Slice block.Block) (len : Usize)
    (hfit : len.val ≤ blocks.val.length * 64) :
    ∃ (b : block.Blocks) (blocks' : Slice block.Block),
      block.Blocks.from_mut blocks len = ok (b, blocks') ∧
      b.len = len ∧
      b.ptr = expectedBlocksPtr blocks' len ∧
      ∃ (hlen' : blocks'.val.length = blocks.val.length),
        TrailingZeroPadded blocks' len.val ∧
        ∀ (bi : Nat) (hbi : bi < blocks.val.length) (k : Nat) (hk : k < 64),
          bi * 64 + k < len.val →
          (blocks'.val[bi]'(by omega)).val[k]'(by have := block_val_len (blocks'.val[bi]'(by omega)); omega) =
            (blocks.val[bi]'hbi).val[k]'(by have := block_val_len (blocks.val[bi]'hbi); omega) := by
  have hlen_max : len.val ≤ UScalar.max .Usize := by
    have := len.hBounds; rw [UScalar.max]; omega
  obtain ⟨cap, hcap, hcapv⟩ := saturating_mul_val (Slice.len blocks) BLOCK_LEN
  have hcapv' : cap.val = min (blocks.val.length * 64) (UScalar.max .Usize) := by
    rw [hcapv, block_len_val]; simp [Slice.len]
  have hle_cap : len ≤ cap := by change len.val ≤ cap.val; omega
  obtain ⟨used, hused, husedv⟩ := div_ceil_64 len
  obtain ⟨rem, hrem, hremv⟩ := rem_64 len
  have hused_le : used.val ≤ blocks.val.length := by omega
  by_cases hrem0 : rem.val = 0
  · have hrem_eq0 : rem = 0#usize := UScalar.eq_of_val_eq (by change rem.val = 0; exact hrem0)
    have hfp := blocks_from_parts_ok (Slice.from (blocks.val.slice 0 used.val) (by
      have := blocks.property; simp [List.slice])) len (by
      simp [List.slice]; omega)
    rw [expectedBlocksPtr_slice blocks len used.val (by omega)] at hfp
    refine ⟨{ ptr := expectedBlocksPtr blocks len, len := len, _borrow := () }, blocks, ?_, rfl, rfl, rfl,
            ⟨hfit, fun h => absurd (by omega) h⟩, fun _ _ _ _ _ => rfl⟩
    unfold block.Blocks.from_mut
    have hused_le' : used.val ≤ blocks.length := hused_le
    simp only [hcap, hle_cap, ↓reduceIte, hused, hrem, hrem_eq0, bne_self_eq_false,
               Bool.false_eq_true, bind_ok,
               core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index,
               hused_le', hfp]
  · have hrem_ne : (rem != 0#usize) = true := by
      have : rem ≠ 0#usize := fun h => hrem0 (by have := congrArg UScalar.val h; simpa using this)
      simp [this]
    have hused_pos : 1 ≤ used.val := by omega
    have h1u : (1#usize).val = 1 := rfl
    obtain ⟨um1, hum1, hum1v⟩ := sub_usize_both used 1#usize (by omega)
    have hum1_eq : um1.val = used.val - 1 := by omega
    have hum1_lt : um1.val < blocks.val.length := by omega
    let origBlk : block.Block := blocks.val[um1.val]'hum1_lt
    have horig_len : origBlk.val.length = 64 := block_val_len origBlk
    let tailSlice : Slice U8 := Slice.from (origBlk.val.drop rem.val) (by
      have : (origBlk.val.drop rem.val).length ≤ 64 := by simp [horig_len]
      scalar_tac)
    have hfill : ∃ s1 : Slice U8,
        core.slice.Slice.fill core.clone.CloneU8 tailSlice 0#u8 = ok s1 ∧
        s1.val = List.replicate (64 - rem.val) 0#u8 := by
      obtain ⟨s1, hs1, hlen1, hval1⟩ := Checked.succeeds
        (core.slice.Slice.fill.spec core.clone.CloneU8 tailSlice 0#u8 (by simp [core.clone.CloneU8]))
      refine ⟨s1, hs1, ?_⟩
      rw [hval1]; simp [tailSlice, horig_len]
    obtain ⟨s1, hs1, hs1_val⟩ := hfill
    have hs1_len : s1.val.length = 64 - rem.val := by rw [hs1_val, List.length_replicate]
    let newBlkSlice : Slice U8 := Slice.from (List.setSlice! origBlk.val rem.val s1.val) (by
      have : (List.setSlice! origBlk.val rem.val s1.val).length = 64 := by
        simp [List.length_setSlice!, horig_len]
      scalar_tac)
    let newBlk : block.Block := Array.from_slice origBlk newBlkSlice
    have hnewBlk_val : newBlk.val = List.setSlice! origBlk.val rem.val s1.val := by
      simp [newBlk, newBlkSlice]
    let blocks1 : Slice block.Block := blocks.set um1 newBlk
    have hblocks1_len : blocks1.val.length = blocks.val.length := by simp [blocks1]
    have hblocks1_get : ∀ j (hj : j < blocks.val.length),
        blocks1.val[j]'(by omega) = if j = um1.val then newBlk else blocks.val[j]'hj := by
      intro j hj
      by_cases hje : j = um1.val
      · subst hje; simp [blocks1, List.getElem_set_self]
      · simp [blocks1, hje, List.getElem_set_ne (Ne.symm hje)]
    have hnewBlk_get : ∀ k (hk : k < 64),
        newBlk.val[k]'(by have := block_val_len newBlk; omega) =
          if k < rem.val then origBlk.val[k]'(by omega) else 0#u8 := by
      intro k hk
      have hopt : newBlk.val[k]? = some (if k < rem.val then origBlk.val[k]'(by omega) else 0#u8) := by
        rw [hnewBlk_val]
        by_cases hkr : k < rem.val
        · simp only [hkr, ↓reduceIte]
          rw [List.setSlice!_getElem?_prefix origBlk.val s1.val rem.val k hkr]
          exact List.getElem?_eq_getElem (by omega)
        · simp only [hkr, ↓reduceIte]
          rw [List.setSlice!_getElem?_middle origBlk.val s1.val rem.val k ⟨by omega, by omega, by omega⟩]
          rw [List.getElem?_eq_getElem (by omega)]
          simp [hs1_val]
      have h1 := List.getElem?_eq_getElem (l := newBlk.val) (i := k) (by have := block_val_len newBlk; omega)
      exact Option.some.inj (h1.symm.trans hopt)
    have hidx_mut_blk : Slice.index_mut_usize blocks um1 =
        ok (origBlk, fun a => blocks.set um1 a) := by
      unfold Slice.index_mut_usize
      simp [Slice.index_usize, hum1_lt, origBlk]
    have hidx_mut_arr : core.array.Array.index_mut
        (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeFromUsizeSlice U8))
        origBlk { start := rem } =
        ok (tailSlice, fun s' => Array.from_slice origBlk
          (Slice.from (List.setSlice! origBlk.val rem.val s'.val) (by
            have : (List.setSlice! origBlk.val rem.val s'.val).length = 64 := by
              simp [List.length_setSlice!, horig_len]
            scalar_tac))) := by
      have hrem64 : rem.val ≤ 64 := by omega
      simp [core.array.Array.index_mut, core.ops.index.IndexMutSlice,
            core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut,
            hrem64, Array.to_slice, tailSlice, Slice.length, Slice.drop, bind_ok]
    have hfp := blocks_from_parts_ok (Slice.from (blocks1.val.slice 0 used.val) (by
      have := blocks1.property; simp [List.slice])) len (by
      simp [List.slice, hblocks1_len]; omega)
    rw [expectedBlocksPtr_slice blocks1 len used.val (by omega)] at hfp
    refine ⟨{ ptr := expectedBlocksPtr blocks1 len, len := len, _borrow := () }, blocks1, ?_, rfl, rfl, hblocks1_len, ?_, ?_⟩
    · unfold block.Blocks.from_mut
      have hused_le1 : used.val ≤ blocks1.length := by rw [Slice.length, hblocks1_len]; exact hused_le
      simp only [hcap, hle_cap, ↓reduceIte, hused, hrem, hrem_ne, Std.lift,
                 hum1.1, hum1.2, hidx_mut_blk, bind_ok, uncurry_apply_pair,
                 hidx_mut_arr, hs1, newBlk, newBlkSlice, blocks1,
                 core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index,
                 hused_le1, hfp]
    · refine ⟨by omega, fun _ hidx k hk hge => ?_⟩
      have hbi : (len.val + 63) / 64 - 1 = um1.val := by omega
      have h1 : blocks1.val[(len.val + 63) / 64 - 1]'hidx = newBlk := by
        simpa [hbi] using hblocks1_get um1.val hum1_lt
      simp only [h1, hnewBlk_get k hk]
      have : ¬ (k < rem.val) := by omega
      simp [this]
    · intro bi hbi k hk hlt
      have hblk_at := hblocks1_get bi hbi
      by_cases hje : bi = um1.val
      · subst hje
        simp only [↓reduceIte] at hblk_at
        simp only [hblk_at, hnewBlk_get k hk]
        have hkr : k < rem.val := by omega
        simp [hkr, origBlk]
      · simp only [hje, ↓reduceIte] at hblk_at
        simp only [hblk_at]

/-- **Theorem (`blocks_from_zero_padded_iff`):** `Blocks::from_zero_padded` returns
    `ok (some b)` (with exact modeled active-prefix slice value `expectedBlocksPtr blocks len`
    and `b.len = len`) if and only if `TrailingZeroPadded blocks len.val` holds, and returns
    `ok none` otherwise. -/
theorem blocks_from_zero_padded_iff (blocks : Slice block.Block) (len : Usize) :
    (TrailingZeroPadded blocks len.val →
      block.Blocks.from_zero_padded blocks len =
        ok (some { ptr := expectedBlocksPtr blocks len, len := len, _borrow := () })) ∧
    (¬ TrailingZeroPadded blocks len.val →
      block.Blocks.from_zero_padded blocks len = ok none) := by
  have hlen_max : len.val ≤ UScalar.max .Usize := by
    have := len.hBounds; rw [UScalar.max]; omega
  obtain ⟨cap, hcap, hcapv⟩ := saturating_mul_val (Slice.len blocks) BLOCK_LEN
  have hcapv' : cap.val = min (blocks.val.length * 64) (UScalar.max .Usize) := by
    rw [hcapv, block_len_val]; simp [Slice.len]
  by_cases hfit : len.val ≤ blocks.val.length * 64
  · have hnotgt : ¬ (len > cap) := by change ¬ (cap.val < len.val); omega
    obtain ⟨used, hused, husedv⟩ := div_ceil_64 len
    obtain ⟨rem, hrem, hremv⟩ := rem_64 len
    have hused_le : used.val ≤ blocks.val.length := by omega
    by_cases hrem0 : rem.val = 0
    · have hrem_eq0 : rem = 0#usize := UScalar.eq_of_val_eq (by change rem.val = 0; exact hrem0)
      have htzp : TrailingZeroPadded blocks len.val := ⟨hfit, fun h => absurd (by omega) h⟩
      have hfp := blocks_from_parts_ok (Slice.from (blocks.val.slice 0 used.val) (by
        have := blocks.property; simp [List.slice])) len (by
        simp [List.slice]; omega)
      rw [expectedBlocksPtr_slice blocks len used.val (by omega)] at hfp
      refine ⟨fun _ => ?_, fun h => absurd htzp h⟩
      unfold block.Blocks.from_zero_padded
      have hused_le' : used.val ≤ blocks.length := hused_le
      simp only [hcap, hnotgt, ↓reduceIte, hused, hrem, hrem_eq0, bne_self_eq_false,
                 Bool.false_eq_true, bind_ok,
                 core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index,
                 hused_le', hfp]
    · have hrem_ne : (rem != 0#usize) = true := by
        have : rem ≠ 0#usize := fun h => hrem0 (by have := congrArg UScalar.val h; simpa using this)
        simp [this]
      have h1u : (1#usize).val = 1 := rfl
      obtain ⟨um1, hum1, hum1v⟩ := sub_usize_both used 1#usize (by omega)
      have hum1_eq : um1.val = used.val - 1 := by omega
      have hum1_lt : um1.val < blocks.val.length := by omega
      let blk : block.Block := blocks.val[um1.val]'hum1_lt
      have hblk_len : blk.val.length = 64 := block_val_len blk
      let tailS : Slice U8 := Slice.from (blk.val.drop rem.val) (by
        have : (blk.val.drop rem.val).length ≤ 64 := by simp [hblk_len]
        scalar_tac)
      have hidx_blk : Slice.index_usize blocks um1 = ok blk := by
        simp [Slice.index_usize, hum1_lt, blk]
      have hidx_tail : core.array.Array.index
          (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFromUsizeSlice U8))
          blk { start := rem } = ok tailS := by
        have hrem64 : rem.val ≤ 64 := by omega
        simp [core.array.Array.index, core.ops.index.IndexSlice,
              core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index,
              hrem64, Array.to_slice, tailS, Slice.length, Slice.drop]
      obtain ⟨it', hany⟩ := sliceIterAny_nz_aux tailS tailS.val.length 0 (by omega) (Nat.zero_le _)
      have htail_len : tailS.val.length = 64 - rem.val := by simp [tailS, hblk_len]
      have heq_pred :
          (∃ j, ∃ hj : j < tailS.val.length, 0 ≤ j ∧ tailS.val[j]'hj ≠ 0#u8) ↔
          ¬ TrailingZeroPadded blocks len.val := by
        constructor
        · rintro ⟨j, hj, _, hnz⟩ ⟨_, hall⟩
          have hk : rem.val + j < 64 := by omega
          have hget : tailS.val[j]'hj = blk.val[rem.val + j]'(by omega) := by
            simp [tailS]
          have hz := hall (by omega) (by omega) (rem.val + j) hk (by omega)
          have hbi : (len.val + 63) / 64 - 1 = um1.val := by omega
          have hblk_eq : blocks.val[(len.val + 63) / 64 - 1]'(by omega) = blk := by
            simp [blk, hbi]
          simp only [hblk_eq] at hz
          exact hnz (hget.trans hz)
        · intro hnot
          have hex : ∃ k, ∃ hk : k < 64, rem.val ≤ k ∧ blk.val[k]'(by omega) ≠ 0#u8 := by
            by_contra hnone; push Not at hnone
            apply hnot
            refine ⟨hfit, fun _ hidx k hk hge => ?_⟩
            have hbi : (len.val + 63) / 64 - 1 = um1.val := by omega
            have hblk_eq : blocks.val[(len.val + 63) / 64 - 1]'hidx = blk := by simp [blk, hbi]
            simpa [hblk_eq] using hnone k hk (by omega)
          obtain ⟨k, hk, hge, hnz⟩ := hex
          refine ⟨k - rem.val, by omega, Nat.zero_le _, ?_⟩
          have hget : tailS.val[k - rem.val]'(by omega) = blk.val[k]'(by omega) := by
            simp [tailS, show rem.val + (k - rem.val) = k by omega]
          rw [hget]; exact hnz
      have hfp := blocks_from_parts_ok (Slice.from (blocks.val.slice 0 used.val) (by
        have := blocks.property; simp [List.slice])) len (by
        simp [List.slice]; omega)
      rw [expectedBlocksPtr_slice blocks len used.val (by omega)] at hfp
      have hused_le' : used.val ≤ blocks.length := hused_le
      constructor
      · intro htzp
        have hfalse : ¬ (∃ j, ∃ hj : j < tailS.val.length, 0 ≤ j ∧ tailS.val[j]'hj ≠ 0#u8) :=
          fun h => heq_pred.mp h htzp
        unfold block.Blocks.from_zero_padded
        simp only [hcap, hnotgt, ↓reduceIte, hused, hrem, hrem_ne, Std.lift, hum1.1, hum1.2,
                   hidx_blk, hidx_tail, core.slice.Slice.iter,
                   core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any,
                   Nat.sub_zero, hany, decide_eq_false hfalse, Bool.false_eq_true, bind_ok,
                   uncurry_apply_pair,
                   core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index,
                   hused_le', hfp]
      · intro hnot
        have htrue : ∃ j, ∃ hj : j < tailS.val.length, 0 ≤ j ∧ tailS.val[j]'hj ≠ 0#u8 :=
          heq_pred.mpr hnot
        unfold block.Blocks.from_zero_padded
        simp only [hcap, hnotgt, ↓reduceIte, hused, hrem, hrem_ne, Std.lift, hum1.1, hum1.2,
                   hidx_blk, hidx_tail, core.slice.Slice.iter,
                   core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any,
                   Nat.sub_zero, hany, decide_eq_true htrue, bind_ok, uncurry_apply_pair]
  · have hgt : cap.val < len.val := by omega
    have hnot : ¬ TrailingZeroPadded blocks len.val := fun ⟨h, _⟩ => hfit h
    refine ⟨fun h => absurd h hnot, fun _ => ?_⟩
    unfold block.Blocks.from_zero_padded
    simp [hcap, hgt]

/-- **Round-trip theorem (`blocks_from_mut_then_from_zero_padded`):** Every buffer prepared
    by `Blocks::from_mut` is unconditionally accepted by `Blocks::from_zero_padded`. -/
theorem blocks_from_mut_then_from_zero_padded (blocks : Slice block.Block) (len : Usize)
    (hfit : len.val ≤ blocks.val.length * 64) :
    ∃ (b : block.Blocks) (blocks' : Slice block.Block),
      block.Blocks.from_mut blocks len = ok (b, blocks') ∧
      block.Blocks.from_zero_padded blocks' len = ok (some b) := by
  obtain ⟨b, blocks', hmut, hlen, hptr, _, htzp, _⟩ := blocks_from_mut_exact blocks len hfit
  have hzp := (blocks_from_zero_padded_iff blocks' len).1 htzp
  have hb_eq : b = { ptr := expectedBlocksPtr blocks' len, len := len, _borrow := () } := by
    cases b; simp at hlen hptr; subst hlen; subst hptr; rfl
  rw [← hb_eq] at hzp
  exact ⟨b, blocks', hmut, hzp⟩

/-- Exact pure specification of `block::blocks_per`. -/
def blocksPerSpec (len : Nat) : Nat := max ((len + 63) / 64) 1

private theorem blocks_per_eval (len : Usize) :
    ∃ p : Usize, block.blocks_per len = ok p ∧ p.val = blocksPerSpec len.val := by
  obtain ⟨u, hu, huv⟩ := div_ceil_64 len
  refine ⟨core.cmp.impls.OrdUsize.max u 1#usize, ?_, ?_⟩
  · unfold block.blocks_per; simp [hu]
  · unfold core.cmp.impls.OrdUsize.max blocksPerSpec
    have h1u : (1#usize).val = 1 := rfl
    by_cases h : 1 < u.val
    · have hlt : 1#usize < u := by change (1#usize).val < u.val; omega
      simp only [hlt, ↓reduceIte]; omega
    · have hnotlt : ¬ (1#usize < u) := by change ¬ ((1#usize).val < u.val); omega
      simp only [hnotlt, ↓reduceIte, h1u]; omega

theorem batch_message_len_exact (self : block.Batch) :
    block.Batch.impl.message_len self = ok self.message_len := by
  unfold block.Batch.impl.message_len; rfl

theorem batch_is_empty_exact (self : block.Batch) :
    block.Batch.is_empty self = ok (decide (self.blocks.val.length = 0)) := by
  unfold block.Batch.is_empty core.slice.Slice.is_empty
  simp [Slice.len]

theorem batch_len_exact (self : block.Batch) :
    ∃ n : Usize, block.Batch.len self = ok n ∧
      n.val = self.blocks.val.length / blocksPerSpec self.message_len.val := by
  obtain ⟨p, hp, hpv⟩ := blocks_per_eval self.message_len
  have hp_pos : p.val ≠ 0 := by rw [hpv]; unfold blocksPerSpec; omega
  obtain ⟨q, hq, hqv⟩ := UScalar.div_spec (x := Slice.len self.blocks) (y := p) hp_pos
  refine ⟨q, ?_, ?_⟩
  · unfold block.Batch.len; simp [hp, hq]
  · rw [hqv, hpv]; simp [Slice.len]

private theorem checked_add_usize_eq (a b r : Usize) (h : a + b = ok r) :
    Usize.checked_add a b = some r := by
  simp [Usize.checked_add, core.num.checked_add_UScalar, h, Option.ofResult]

private theorem checked_mul_usize_eq (a b r : Usize) (h : a * b = ok r) :
    Usize.checked_mul a b = some r := by
  change UScalar.mul a b = ok r at h
  simp [Usize.checked_mul, core.num.checked_mul_UScalar, h, Option.ofResult]

private theorem checked_add_usize_none (a b : Usize) (h : UScalar.max .Usize < a.val + b.val) :
    Usize.checked_add a b = none := by
  have hm : UScalar.max .Usize = 2 ^ System.Platform.numBits - 1 := by
    simp [UScalar.max, UScalarTy.numBits]
  have hp : 1 ≤ 2 ^ System.Platform.numBits := Nat.one_le_two_pow
  have hnotlt : ¬ (a.val + b.val < 2 ^ System.Platform.numBits) := by omega
  have hfail : a + b = fail .integerOverflow := by
    change UScalar.add a b = fail .integerOverflow
    unfold UScalar.add UScalar.tryMk UScalar.tryMkOpt
    simp [hnotlt]
  simp [Usize.checked_add, core.num.checked_add_UScalar, hfail, Option.ofResult]

private theorem checked_mul_usize_none (a b : Usize) (h : UScalar.max .Usize < a.val * b.val) :
    Usize.checked_mul a b = none := by
  have hm : UScalar.max .Usize = 2 ^ System.Platform.numBits - 1 := by
    simp [UScalar.max, UScalarTy.numBits]
  have hp : 1 ≤ 2 ^ System.Platform.numBits := Nat.one_le_two_pow
  have hnotlt : ¬ (a.val * b.val < 2 ^ System.Platform.numBits) := by omega
  have hfail : UScalar.mul a b = fail .integerOverflow := by
    unfold UScalar.mul UScalar.tryMk UScalar.tryMkOpt
    simp [hnotlt]
  simp [Usize.checked_mul, core.num.checked_mul_UScalar, hfail, Option.ofResult]

/-- `Batch::message_blocks` refuses any out-of-bounds or overflowing message index `i`. -/
theorem batch_message_blocks_refuses_oob (self : block.Batch) (i : Usize)
    (hoob : self.blocks.val.length < (i.val + 1) * blocksPerSpec self.message_len.val) :
    block.Batch.message_blocks self i = fail .panic := by
  obtain ⟨p, hp, hpv⟩ := blocks_per_eval self.message_len
  obtain ⟨blen, hblen, _⟩ := batch_len_exact self
  have h1u : (1#usize).val = 1 := rfl
  have hcheck_false : ∀ (k : Bool → Result block.Blocks),
      (do
        let o ← Std.lift (Usize.checked_add i 1#usize)
        let e ← core.option.Option.and_then
          block.Batch.message_blocks.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionUsize o p
        let b ← core.option.Option.is_some_and
          block.Batch.message_blocks.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeBool e self.blocks
        k b) = k false := by
    intro k
    by_cases ha : i.val + 1 ≤ UScalar.max .Usize
    · obtain ⟨ip1, hip1_ok, hip1_v⟩ := Checked.succeeds (UScalar.add_spec (x := i) (y := 1#usize) (by omega))
      have hip1_eq : ip1.val = i.val + 1 := by omega
      have hca := checked_add_usize_eq i 1#usize ip1 hip1_ok
      by_cases hm : ip1.val * p.val ≤ UScalar.max .Usize
      · obtain ⟨e, he_ok, he_v⟩ := Checked.succeeds (UScalar.mul_spec (x := ip1) (y := p) hm)
        have hcm := checked_mul_usize_eq ip1 p e he_ok
        have hnotle : ¬ (e ≤ Slice.len self.blocks) := by
          change ¬ (e.val ≤ self.blocks.val.length); rw [he_v, hip1_eq, hpv]; omega
        simp [Std.lift, hca, core.option.Option.and_then,
              block.Batch.message_blocks.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionUsize.call_once,
              hcm, block.Batch.message_blocks.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeBool.call_once,
              hnotle, bind_ok]
      · have hcm := checked_mul_usize_none ip1 p (by omega)
        simp [Std.lift, hca, core.option.Option.and_then,
              block.Batch.message_blocks.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionUsize.call_once,
              hcm, bind_ok]
    · have hca := checked_add_usize_none i 1#usize (by omega)
      simp [Std.lift, hca, core.option.Option.and_then, bind_ok]
  unfold block.Batch.message_blocks
  rw [hp, bind_ok, hcheck_false]
  simp [hblen, panic_fmt_display_h, panic_fmt_new_h]

/-- `Batch::message_blocks` succeeds for every in-bounds zero-padded slot `i`
    (`(i + 1) * blocksPer(message_len) ≤ blocks.len`), returning `Blocks` of length `message_len`. -/
theorem batch_message_blocks_exact (self : block.Batch) (i : Usize)
    (hin : (i.val + 1) * blocksPerSpec self.message_len.val ≤ self.blocks.val.length)
    (hpad : TrailingZeroPadded
      (Slice.from ((self.blocks.val.drop (i.val * blocksPerSpec self.message_len.val)).take (blocksPerSpec self.message_len.val)) (by
        have := self.blocks.property; simp; omega))
      self.message_len.val) :
    block.Batch.message_blocks self i =
      ok { ptr := expectedBlocksPtr
             (Slice.from (self.blocks.val.drop (i.val * blocksPerSpec self.message_len.val)) (by
               have := self.blocks.property; simp; omega))
             self.message_len,
           len := self.message_len,
           _borrow := () } := by
  have hbl_max : self.blocks.val.length ≤ UScalar.max .Usize := by
    have := self.blocks.property; scalar_tac
  obtain ⟨p, hp, hpv⟩ := blocks_per_eval self.message_len
  have hp_pos : 1 ≤ p.val := by rw [hpv]; unfold blocksPerSpec; omega
  have h1u : (1#usize).val = 1 := rfl
  have hi1_fit : i.val + 1 ≤ UScalar.max .Usize := by
    have h1 : (i.val + 1) * 1 ≤ (i.val + 1) * p.val := Nat.mul_le_mul_left _ hp_pos
    rw [hpv] at h1; omega
  obtain ⟨ip1, hip1_ok, hip1_v⟩ := Checked.succeeds (UScalar.add_spec (x := i) (y := 1#usize) (by omega))
  have hip1_eq : ip1.val = i.val + 1 := by omega
  obtain ⟨end_u, hend_ok, hend_v⟩ := Checked.succeeds (UScalar.mul_spec (x := ip1) (y := p) (by rw [hip1_eq, hpv]; omega))
  have hend_le : end_u ≤ Slice.len self.blocks := by
    change end_u.val ≤ self.blocks.val.length; rw [hend_v, hip1_eq, hpv]; exact hin
  have hip_le_end : i.val * p.val ≤ (i.val + 1) * blocksPerSpec self.message_len.val := by
    rw [hpv]; exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨start_u, hstart, hstart_v⟩ := mul_usize_both i p (by omega)
  have hstart_le : start_u.val ≤ self.blocks.val.length := by rw [hstart_v]; omega
  let s_drop : Slice block.Block := Slice.from (self.blocks.val.drop start_u.val) (by
    have := self.blocks.property; simp; omega)
  have hmul_split : i.val * blocksPerSpec self.message_len.val + blocksPerSpec self.message_len.val =
      (i.val + 1) * blocksPerSpec self.message_len.val := by rw [Nat.add_mul, Nat.one_mul]
  have hp_le_drop : p.val ≤ s_drop.val.length := by
    simp [s_drop, hstart_v, hpv]; omega
  let s_slot : Slice block.Block := Slice.from (s_drop.val.slice 0 p.val) (by
    have := s_drop.property; simp [List.slice])
  have hslot_eq : s_slot.val = (self.blocks.val.drop (i.val * blocksPerSpec self.message_len.val)).take (blocksPerSpec self.message_len.val) := by
    simp [s_slot, s_drop, List.slice, hstart_v, hpv]
  have hpad_slot : TrailingZeroPadded s_slot self.message_len.val := by
    have heq : Slice.from ((self.blocks.val.drop (i.val * blocksPerSpec self.message_len.val)).take (blocksPerSpec self.message_len.val)) (by
      have := self.blocks.property; simp; omega) = s_slot := Slice.ext _ _ (by simpa using hslot_eq.symm)
    rwa [heq] at hpad
  have htrust : block.Blocks.from_trusted_slot s_slot self.message_len =
      ok { ptr := expectedBlocksPtr
             (Slice.from (self.blocks.val.drop (i.val * blocksPerSpec self.message_len.val)) (by
               have := self.blocks.property; simp; omega))
             self.message_len,
           len := self.message_len,
           _borrow := () } := by
    obtain ⟨used, hused, husedv⟩ := div_ceil_64 self.message_len
    have hslot_len : s_slot.val.length = blocksPerSpec self.message_len.val := by
      rw [hslot_eq]; simp; omega
    have hused_le : used ≤ Slice.len s_slot := by
      change used.val ≤ s_slot.val.length
      rw [hslot_len, husedv]; unfold blocksPerSpec; omega
    have hused_le' : used.val ≤ s_slot.length := hused_le
    have hfp := blocks_from_parts_ok (Slice.from (s_slot.val.slice 0 used.val) (by
      have := s_slot.property; simp [List.slice])) self.message_len (by
      simp [List.slice, hslot_len]; unfold blocksPerSpec; omega)
    have hptr_eq : expectedBlocksPtr
        (Slice.from (s_slot.val.slice 0 used.val) (by have := s_slot.property; simp [List.slice]))
        self.message_len =
        expectedBlocksPtr
          (Slice.from (self.blocks.val.drop (i.val * blocksPerSpec self.message_len.val)) (by
            have := self.blocks.property; simp; omega))
          self.message_len := by
      rw [expectedBlocksPtr_slice s_slot self.message_len used.val (by omega)]
      have hsdrop_eq0 : s_drop = Slice.from (self.blocks.val.drop (i.val * blocksPerSpec self.message_len.val)) (by
          have := self.blocks.property; simp; omega) := by
        apply Slice.ext; simp [s_drop, hstart_v, hpv]
      have hslot_from : s_slot = Slice.from (s_drop.val.slice 0 p.val) (by
          have := s_drop.property; simp [List.slice]) := rfl
      rw [hslot_from, expectedBlocksPtr_slice s_drop self.message_len p.val (by
          rw [hpv]; unfold blocksPerSpec; omega), hsdrop_eq0]
    rw [hptr_eq] at hfp
    unfold block.Blocks.from_trusted_slot
    first
    | (let _ := hpad_slot
       simp only [hused, massert, hused_le, ↓reduceIte, bind_ok,
                  core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index,
                  hused_le', hfp]; done)
    | (obtain ⟨rem, hrem, hremv⟩ := rem_64 self.message_len
       by_cases hrem0 : rem.val = 0
       · have hrem_eq0 : rem = 0#usize := UScalar.eq_of_val_eq (by change rem.val = 0; exact hrem0)
         simp only [hused, massert, hused_le, ↓reduceIte, hrem, hrem_eq0, bind_ok,
                    core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index,
                    hused_le', hfp]
       · have hrem_ne : rem ≠ 0#usize := fun h => hrem0 (by have := congrArg UScalar.val h; simpa using this)
         obtain ⟨um1, hum1, hum1v⟩ := sub_usize_both used 1#usize (by omega)
         have hum1_eq : um1.val = used.val - 1 := by omega
         have hum1_lt : um1.val < s_slot.val.length := by
           rw [hslot_len, hum1_eq, husedv]; unfold blocksPerSpec; omega
         let blk : block.Block := s_slot.val[um1.val]'hum1_lt
         have hblk_len : blk.val.length = 64 := block_val_len blk
         let tailS : Slice U8 := Slice.from (blk.val.drop rem.val) (by
           have : (blk.val.drop rem.val).length ≤ 64 := by simp [hblk_len]
           scalar_tac)
         have hidx_blk : Slice.index_usize s_slot um1 = ok blk := by
           simp [Slice.index_usize, hum1_lt, blk]
         have hidx_tail : core.array.Array.index
             (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFromUsizeSlice U8))
             blk { start := rem } = ok tailS := by
           have hrem64 : rem.val ≤ 64 := by omega
           simp [core.array.Array.index, core.ops.index.IndexSlice,
                 core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index,
                 hrem64, Array.to_slice, tailS, Slice.length, Slice.drop]
         obtain ⟨it', hall_ev⟩ := sliceIterAll_zero_aux tailS tailS.val.length 0 (by omega) (Nat.zero_le _)
         have hall_true : ∀ j (hj : j < tailS.val.length), 0 ≤ j → tailS.val[j]'hj = 0#u8 := by
           intro j hj _
           have htail_l : tailS.val.length = 64 - rem.val := by simp [tailS, hblk_len]
           have hget : tailS.val[j]'hj = blk.val[rem.val + j]'(by omega) := by simp [tailS]
           rw [hget]
           have hbi : (self.message_len.val + 63) / 64 - 1 = um1.val := by omega
           have hz := hpad_slot.2 (by omega) (by rw [hbi]; exact hum1_lt) (rem.val + j) (by omega) (by omega)
           have hblk_eq : s_slot.val[(self.message_len.val + 63) / 64 - 1]'(by rw [hbi]; exact hum1_lt) = blk := by
             simp [blk, hbi]
           simpa [hblk_eq] using hz
         have hdec : decide (∀ j (hj : j < tailS.val.length), 0 ≤ j → tailS.val[j]'hj = 0#u8) = true :=
           decide_eq_true hall_true
         simp only [hused, massert, hused_le, ↓reduceIte, hrem, hrem_ne, Std.lift, hum1.1, hum1.2,
                    hidx_blk, hidx_tail, core.slice.Slice.iter,
                    core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all,
                    Nat.sub_zero, hall_ev, hdec, bind_ok, uncurry_apply_pair,
                    core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index,
                    hused_le', hfp])
  unfold block.Batch.message_blocks
  have hstart_le' : start_u.val ≤ self.blocks.length := hstart_le
  have hp_le_drop' : p.val ≤ s_drop.length := hp_le_drop
  have hsdrop_eq : self.blocks.drop start_u = s_drop := by
    apply Slice.ext; simp [Slice.drop, s_drop]
  simp only [hp, Std.lift, checked_add_usize_eq i 1#usize ip1 hip1_ok,
             core.option.Option.and_then,
             block.Batch.message_blocks.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionUsize.call_once,
             checked_mul_usize_eq ip1 p end_u hend_ok,
             core.option.Option.is_some_and_some,
             block.Batch.message_blocks.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeBool.call_once,
             hend_le, decide_true, ↓reduceIte, hstart.1, hstart.2,
             core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index,
             core.slice.index.SliceIndexRangeToUsizeSlice.index,
             hstart_le', hsdrop_eq, hp_le_drop',
             bind_ok, s_slot, htrust]

end HexVerify
