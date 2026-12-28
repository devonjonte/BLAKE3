/-
  Zero-runtime-axiom functional proofs for `src/lib.rs` arithmetic hex encoding
  and `Hash` / `HexHash` / `ContextKey` conversions (functional/UTF-8/injectivity
  properties only; hardware timing is outside these proofs):
    - `Hash::to_hex` (exact lowercase ASCII hex, ASCII `< 128` UTF-8 safety
      discharging `HexHash::as_str`'s safety invariant, and injectivity)
    - `Hash::from_slice` (exact 32-byte acceptance, round-trip with `as_slice`,
      and fail-closed `Err` refusal for every length `≠ 32`)
    - `Hash::{from_bytes, as_bytes, as_slice}`, `HexHash::as_bytes`,
      and `ContextKey::as_bytes`

  Compiles against BOTH `dev` (checked arithmetic) and `release`
  (wrapping arithmetic) Charon + Aeneas extractions with ZERO `Host` class,
  zero opaque crate functions, and strictly `[propext, Classical.choice, Quot.sound]`.
-/
import Checked
import Api.Funs

open Aeneas Aeneas.Std Result ControlFlow Error hex_api Checked

set_option linter.concreteInstances false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false

namespace HexVerify

/-! ### Canonical Lowercase ASCII Hex Specification -/

/-- Exact canonical lowercase ASCII hex character for a 4-bit nibble `n < 16`. -/
def hexNibble (n : Nat) : U8 :=
  if n < 10 then
    UScalar.mk (ty := .U8) (BitVec.ofNat 8 (48 + n))
  else
    UScalar.mk (ty := .U8) (BitVec.ofNat 8 (87 + n))

/-- Predicate asserting a byte is lowercase ASCII hex (`'0'..'9'` or `'a'..'f'`). -/
def isLowerHexByte (b : U8) : Prop :=
  (48 ≤ b.val ∧ b.val ≤ 57) ∨ (97 ≤ b.val ∧ b.val ≤ 102)

theorem hexNibble_isLowerHex (n : Nat) (hn : n < 16) : isLowerHexByte (hexNibble n) := by
  unfold hexNibble isLowerHexByte
  by_cases h10 : n < 10
  · left
    simp only [h10, ↓reduceIte]
    have hv : (UScalar.mk (ty := .U8) (BitVec.ofNat 8 (48 + n))).val = 48 + n := by
      change (BitVec.ofNat 8 (48 + n)).toNat = 48 + n
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    omega
  · right
    simp only [h10, ↓reduceIte]
    have hv : (UScalar.mk (ty := .U8) (BitVec.ofNat 8 (87 + n))).val = 87 + n := by
      change (BitVec.ofNat 8 (87 + n)).toNat = 87 + n
      rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
    omega

theorem isLowerHexByte_ascii (b : U8) (hb : isLowerHexByte b) : b.val < 128 := by
  rcases hb with ⟨_, h⟩ | ⟨_, h⟩ <;> omega

theorem hexNibble_inj {a b : Nat} (ha : a < 16) (hb : b < 16)
    (heq : hexNibble a = hexNibble b) : a = b := by
  have hv := congrArg UScalar.val heq
  unfold hexNibble at hv
  by_cases ha10 : a < 10 <;> by_cases hb10 : b < 10 <;> simp only [ha10, hb10, ↓reduceIte] at hv
  all_goals
    change (BitVec.ofNat 8 _).toNat = (BitVec.ofNat 8 _).toNat at hv
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
    omega

/-! ### Dual-Profile U8 / Usize Arithmetic Helpers -/

private theorem wrapAdd {ty : UScalarTy} (a b c : UScalar ty) (h : c.val = a.val + b.val) :
    UScalar.wrapping_add a b = c := by
  apply UScalar.eq_of_val_eq
  rw [UScalar.wrapping_add_val_eq, ← h, UScalar.size, Nat.mod_eq_of_lt c.hBounds]

private theorem add_u8_both (a b : U8) (h : a.val + b.val ≤ 255) :
    ∃ r : U8, (a + b = ok r ∧ U8.wrapping_add a b = r) ∧ r.val = a.val + b.val := by
  have hm : a.val + b.val ≤ UScalar.max .U8 := by rw [UScalar.max, UScalarTy.U8_numBits_eq]; omega
  obtain ⟨r, hok, hv⟩ := Checked.succeeds (UScalar.add_spec (x := a) (y := b) hm)
  exact ⟨r, ⟨hok, wrapAdd a b r hv⟩, hv⟩

private theorem mul_u8_both (a b : U8) (h : a.val * b.val ≤ 255) :
    ∃ r : U8, (a * b = ok r ∧ U8.wrapping_mul a b = r) ∧ r.val = a.val * b.val := by
  have hm : a.val * b.val ≤ UScalar.max .U8 := by rw [UScalar.max, UScalarTy.U8_numBits_eq]; omega
  obtain ⟨r, hok, hv⟩ := Checked.succeeds (UScalar.mul_spec (x := a) (y := b) hm)
  have hw : U8.wrapping_mul a b = r := by
    apply UScalar.eq_of_val_eq
    rw [U8.wrapping_mul_val_eq, ← hv, UScalar.size]
    exact Nat.mod_eq_of_lt r.hBounds
  exact ⟨r, ⟨hok, hw⟩, hv⟩

private theorem shr4_u8_both (x : U8) :
    ∃ y : U8,
      (x >>> 4#i32 = ok y ∧
       Std.U8.wrapping_shr x (IScalar.hcast .U32 4#i32) = y) ∧
      y.val = x.val / 16 := by
  have h4i : (4#i32).val = 4 := rfl
  have h4n : (4#i32).toNat = 4 := rfl
  have h4c : (IScalar.hcast .U32 4#i32).val = 4 := by decide
  obtain ⟨y, hy, hyv, hbv⟩ := Checked.succeeds (U8.ShiftRight_IScalar_spec x 4#i32 (by omega) (by omega))
  have hw : Std.U8.wrapping_shr x (IScalar.hcast .U32 4#i32) = y := by
    apply UScalar.eq_of_val_eq
    change (Std.U8.wrapping_shr x (IScalar.hcast .U32 4#i32)).bv.toNat = y.bv.toNat
    rw [U8.wrapping_shr_bv_eq, h4c, hbv, h4n]; rfl
  exact ⟨y, ⟨hy, hw⟩, by rw [hyv, h4n, Nat.shiftRight_eq_div_pow]⟩

private theorem add_usize_both (a b : Usize) (h : a.val + b.val ≤ UScalar.max .Usize) :
    ∃ r : Usize, (a + b = ok r ∧ Usize.wrapping_add a b = r) ∧ r.val = a.val + b.val := by
  obtain ⟨r, hok, hv⟩ := Checked.succeeds (UScalar.add_spec (x := a) (y := b) h)
  exact ⟨r, ⟨hok, wrapAdd a b r hv⟩, hv⟩

private theorem mul_usize_both (a b : Usize) (h : a.val * b.val ≤ UScalar.max .Usize) :
    ∃ r : Usize, (a * b = ok r ∧ Usize.wrapping_mul a b = r) ∧ r.val = a.val * b.val := by
  obtain ⟨r, hok, hv⟩ := Checked.succeeds (UScalar.mul_spec (x := a) (y := b) h)
  have hw : Usize.wrapping_mul a b = r := by
    apply UScalar.eq_of_val_eq
    rw [Usize.wrapping_mul_val_eq, ← hv, UScalar.size]; exact Nat.mod_eq_of_lt r.hBounds
  exact ⟨r, ⟨hok, hw⟩, hv⟩

private theorem u8_and_val (a b : U8) : (a &&& b).val = a.val &&& b.val := by
  change (a.bv &&& b.bv).toNat = a.bv.toNat &&& b.bv.toNat
  exact BitVec.toNat_and a.bv b.bv

private theorem u8_and_15_val (b : U8) : (b &&& 15#u8).val = b.val % 16 := by
  rw [u8_and_val]
  have h15 : (15#u8).val = 2 ^ 4 - 1 := rfl
  rw [h15, Nat.and_two_pow_sub_one_eq_mod]

private theorem usize_max_ge_64 : 64 ≤ UScalar.max .Usize := by
  have h := (64#usize).hBounds
  have hv : (64#usize).val = 64 := rfl
  rw [UScalar.max]; omega

private theorem u8_lt_256 (b : U8) : b.val < 256 := by
  have := b.hBounds; rw [UScalarTy.U8_numBits_eq] at this; exact this

theorem hash_len (h : Hash) : h.val.length = 32 := by
  have := h.property; simp

theorem hex_len (hex : Array U8 64#usize) : hex.val.length = 64 := by
  have := hex.property; simp

/-! ### Branchless Nibble Encoding Theorem (`b'0' + n + ((n + 6) >> 4) * 39`) -/

/-- The branchless arithmetic nibble closure in `Hash::to_hex` equals `hexNibble n.val`
    for every 4-bit nibble `n < 16`, in both `dev` (checked) and `release` (wrapping). -/
theorem to_hex_nibble_exact (n : U8) (hn : n.val < 16) :
    Hash.to_hex.closure.Insts.CoreOpsFunctionFnTupleU8U8.call () n = ok (hexNibble n.val) := by
  have h48 : (48#u8).val = 48 := rfl
  have h6 : (6#u8).val = 6 := rfl
  have h39 : (39#u8).val = 39 := rfl
  obtain ⟨i, hi, hiv⟩ := add_u8_both 48#u8 n (by omega)
  obtain ⟨i1, hi1, hi1v⟩ := add_u8_both n 6#u8 (by omega)
  obtain ⟨i2, hi2, hi2v⟩ := shr4_u8_both i1
  have hi2_val : i2.val = if n.val < 10 then 0 else 1 := by
    rw [hi2v, hi1v, h6]; split <;> omega
  have hi2_le1 : i2.val ≤ 1 := by split at hi2_val <;> omega
  obtain ⟨i3, hi3, hi3v⟩ := mul_u8_both i2 39#u8 (by rw [h39]; omega)
  have hi3_le : i3.val ≤ 39 := by rw [hi3v, h39]; omega
  obtain ⟨res, hres, hresv⟩ := add_u8_both i i3 (by omega)
  have hres_eq : res = hexNibble n.val := by
    apply UScalar.eq_of_val_eq
    unfold hexNibble
    by_cases h10 : n.val < 10
    · simp only [h10, ↓reduceIte] at hi2_val ⊢
      change res.val = (BitVec.ofNat 8 (48 + n.val)).toNat
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [hresv, hiv, h48, hi3v, hi2_val, h39]; omega
    · simp only [h10, ↓reduceIte] at hi2_val ⊢
      change res.val = (BitVec.ofNat 8 (87 + n.val)).toNat
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [hresv, hiv, h48, hi3v, hi2_val, h39]; omega
  unfold Hash.to_hex.closure.Insts.CoreOpsFunctionFnTupleU8U8.call
  simp only [hi.1, hi.2, hi1.1, hi1.2, hi2.1, hi2.2, hi3.1, hi3.2,
             hres.1, hres.2, Std.lift, bind_ok, hres_eq]

/-! ### `Hash::to_hex` Loop Invariant & Top-Level Theorems -/

private theorem to_hex_loop_exact (h : Hash) :
    ∀ (rem : Nat) (k : Nat) (hk : k ≤ 32) (bytes : Array U8 64#usize),
      rem = 32 - k →
      (∀ i (hi : i < k),
        bytes.val[2 * i]'(by have := hex_len bytes; omega) =
          hexNibble ((h.val[i]'(by have := hash_len h; omega)).val / 16) ∧
        bytes.val[2 * i + 1]'(by have := hex_len bytes; omega) =
          hexNibble ((h.val[i]'(by have := hash_len h; omega)).val % 16)) →
      ∃ out : Array U8 64#usize,
        Hash.to_hex_loop
          { iter := { slice := Array.to_slice h, i := k }, count := UScalar.ofNatCore k (by scalar_tac) } bytes = ok out ∧
        ∀ i (hi : i < 32),
          out.val[2 * i]'(by have := hex_len out; omega) =
            hexNibble ((h.val[i]'(by have := hash_len h; omega)).val / 16) ∧
          out.val[2 * i + 1]'(by have := hex_len out; omega) =
            hexNibble ((h.val[i]'(by have := hash_len h; omega)).val % 16) := by
  intro rem
  induction rem with
  | zero =>
    intro k hk bytes hrem hinv
    have hk32 : k = 32 := by omega
    subst hk32
    refine ⟨bytes, ?_, hinv⟩
    unfold Hash.to_hex_loop
    rw [loop.eq_1]; dsimp only
    unfold Hash.to_hex_loop.body
    have hlen : (Array.to_slice h).val.length = 32 := by simp [Array.to_slice, hash_len h]
    have hnext : core.iter.adapters.enumerate.IteratorEnumerate.next
        (core.iter.traits.iterator.IteratorSliceIter U8)
        { iter := { slice := Array.to_slice h, i := 32 }, count := UScalar.ofNatCore 32 (by scalar_tac) } =
        ok (none, { iter := { slice := Array.to_slice h, i := 32 }, count := UScalar.ofNatCore 32 (by scalar_tac) }) := by
      simp [core.iter.adapters.enumerate.IteratorEnumerate.next,
            core.iter.traits.iterator.IteratorSliceIter,
            core.slice.iter.IteratorSliceIter.next, Slice.len, hlen]
    simp only [hnext, bind_ok, uncurry_apply_pair]
  | succ rem' ih =>
    intro k hk bytes hrem hinv
    have hklt : k < 32 := by omega
    have hlen : (Array.to_slice h).val.length = 32 := by simp [Array.to_slice, hash_len h]
    have hmax : 64 ≤ UScalar.max .Usize := usize_max_ge_64
    let ku : Usize := UScalar.ofNatCore k (by scalar_tac)
    let ku1 : Usize := UScalar.ofNatCore (k + 1) (by scalar_tac)
    have hku_val : ku.val = k := rfl
    have hku1_val : ku1.val = k + 1 := rfl
    have hadd_k : ku + 1#usize = ok ku1 := by
      have h1u : (1#usize).val = 1 := rfl
      obtain ⟨r, hr, hrv⟩ := Checked.succeeds (UScalar.add_spec (x := ku) (y := 1#usize) (by omega))
      have heq : r = ku1 := UScalar.eq_of_val_eq (by omega)
      rw [← heq]; exact hr
    let b : U8 := h.val[k]'(by have := hash_len h; omega)
    have hnext : core.iter.adapters.enumerate.IteratorEnumerate.next
        (core.iter.traits.iterator.IteratorSliceIter U8)
        { iter := { slice := Array.to_slice h, i := k }, count := ku } =
        ok (some (ku, b), { iter := { slice := Array.to_slice h, i := k + 1 }, count := ku1 }) := by
      simp [core.iter.adapters.enumerate.IteratorEnumerate.next,
            core.iter.traits.iterator.IteratorSliceIter,
            core.slice.iter.IteratorSliceIter.next, Slice.len, hlen, hklt, hadd_k, b, Array.to_slice]
    obtain ⟨hi_n, hhi_n, hhi_nv⟩ := shr4_u8_both b
    have hhi_lt : hi_n.val < 16 := by have := u8_lt_256 b; rw [hhi_nv]; omega
    have hlo_lt : (b &&& 15#u8).val < 16 := by rw [u8_and_15_val]; omega
    have hnib_hi := to_hex_nibble_exact hi_n hhi_lt
    have hnib_lo := to_hex_nibble_exact (b &&& 15#u8) hlo_lt
    have h2u : (2#usize).val = 2 := rfl
    have h1u : (1#usize).val = 1 := rfl
    obtain ⟨idx0, hidx0, hidx0v⟩ := mul_usize_both 2#usize ku (by rw [h2u, hku_val]; omega)
    have hidx0_eq : idx0.val = 2 * k := by rw [hidx0v, h2u, hku_val]
    obtain ⟨idx1, hidx1, hidx1v⟩ := add_usize_both idx0 1#usize (by omega)
    have hidx1_eq : idx1.val = 2 * k + 1 := by omega
    obtain ⟨bytes1, hupd1, hbytes1_eq⟩ := Checked.succeeds
      (Array.update_spec bytes idx0 (hexNibble hi_n.val) (by
        change idx0.val < bytes.val.length; have := hex_len bytes; omega))
    obtain ⟨bytes2, hupd2, hbytes2_eq⟩ := Checked.succeeds
      (Array.update_spec bytes1 idx1 (hexNibble (b &&& 15#u8).val) (by
        change idx1.val < bytes1.val.length; have := hex_len bytes1; omega))
    have hinv2 : ∀ i (hi : i < k + 1),
        bytes2.val[2 * i]'(by have := hex_len bytes2; omega) =
          hexNibble ((h.val[i]'(by have := hash_len h; omega)).val / 16) ∧
        bytes2.val[2 * i + 1]'(by have := hex_len bytes2; omega) =
          hexNibble ((h.val[i]'(by have := hash_len h; omega)).val % 16) := by
      intro i hi
      by_cases heq : i = k
      · subst heq
        constructor
        · have h1 : bytes2.val[2 * i]'(by have := hex_len bytes2; omega) =
              bytes1.val[2 * i]'(by have := hex_len bytes1; omega) := by
            simp [hbytes2_eq, hidx1_eq, List.getElem_set_ne (by omega : idx1.val ≠ 2 * i)]
          have h2 : bytes1.val[2 * i]'(by have := hex_len bytes1; omega) = hexNibble hi_n.val := by
            simp [hbytes1_eq, hidx0_eq]
          rw [h1, h2, hhi_nv]
        · have h1 : bytes2.val[2 * i + 1]'(by have := hex_len bytes2; omega) =
              hexNibble (b &&& 15#u8).val := by
            simp [hbytes2_eq, hidx1_eq]
          rw [h1, u8_and_15_val]
      · have hilt : i < k := by omega
        obtain ⟨hp0, hp1⟩ := hinv i hilt
        constructor
        · have h1 : bytes2.val[2 * i]'(by have := hex_len bytes2; omega) =
              bytes1.val[2 * i]'(by have := hex_len bytes1; omega) := by
            simp [hbytes2_eq, List.getElem_set_ne (by omega : idx1.val ≠ 2 * i)]
          have h2 : bytes1.val[2 * i]'(by have := hex_len bytes1; omega) =
              bytes.val[2 * i]'(by have := hex_len bytes; omega) := by
            simp [hbytes1_eq, List.getElem_set_ne (by omega : idx0.val ≠ 2 * i)]
          rw [h1, h2, hp0]
        · have h1 : bytes2.val[2 * i + 1]'(by have := hex_len bytes2; omega) =
              bytes1.val[2 * i + 1]'(by have := hex_len bytes1; omega) := by
            simp [hbytes2_eq, List.getElem_set_ne (by omega : idx1.val ≠ 2 * i + 1)]
          have h2 : bytes1.val[2 * i + 1]'(by have := hex_len bytes1; omega) =
              bytes.val[2 * i + 1]'(by have := hex_len bytes; omega) := by
            simp [hbytes1_eq, List.getElem_set_ne (by omega : idx0.val ≠ 2 * i + 1)]
          rw [h1, h2, hp1]
    obtain ⟨out, hloop, hout⟩ := ih (k + 1) (by omega) bytes2 (by omega) hinv2
    refine ⟨out, ?_, hout⟩
    unfold Hash.to_hex_loop
    rw [loop.eq_1]; dsimp only
    have hbody : Hash.to_hex_loop.body
        { iter := { slice := Array.to_slice h, i := k }, count := ku } bytes =
        ok (cont ({ iter := { slice := Array.to_slice h, i := k + 1 }, count := ku1 }, bytes2)) := by
      unfold Hash.to_hex_loop.body
      simp only [hnext, bind_ok, uncurry_apply_pair, hhi_n.1, hhi_n.2, Std.lift,
                 hnib_hi, hidx0.1, hidx0.2, hupd1, hnib_lo, hidx1.1, hidx1.2, hupd2]
    rw [hbody, bind_ok]
    exact hloop

/-- **Theorem (`hash_to_hex_exact`):** For every `h : Hash` (all `2^256` possible hashes),
    `Hash::to_hex` terminates cleanly without overflow and produces the exact 64-byte
    canonical lowercase ASCII hexadecimal encoding of `h`. -/
theorem hash_to_hex_exact (h : Hash) :
    ∃ hex : HexHash,
      Hash.to_hex h = ok hex ∧
      ∀ i (hi : i < 32),
        hex.val[2 * i]'(by have := hex_len hex; omega) =
          hexNibble ((h.val[i]'(by have := hash_len h; omega)).val / 16) ∧
        hex.val[2 * i + 1]'(by have := hex_len hex; omega) =
          hexNibble ((h.val[i]'(by have := hash_len h; omega)).val % 16) := by
  obtain ⟨out, hloop, hout⟩ := to_hex_loop_exact h 32 0 (by omega) (Array.repeat 64#usize 0#u8)
    rfl (fun i hi => by omega)
  refine ⟨out, ?_, hout⟩
  unfold Hash.to_hex
  have hzero : (UScalar.ofNatCore 0 (by scalar_tac) : Usize) = 0#usize := rfl
  simp only [Std.lift, core.slice.Slice.iter,
             core.iter.traits.iterator.Iterator.enumerate.trait_default,
             core.iter.traits.iterator.Iterator.enumerate.default, bind_ok, ← hzero, hloop]

/-- **Theorem (`hash_to_hex_ascii_utf8_safe`):** Every byte produced by `Hash::to_hex` is
    lowercase ASCII hex (`'0'..'9'` or `'a'..'f'`), strictly `< 128`, discharging the
    UTF-8 soundness invariant of `HexHash::as_str`. -/
theorem hash_to_hex_ascii_utf8_safe (h : Hash) :
    ∃ hex : HexHash,
      Hash.to_hex h = ok hex ∧
      ∀ j (hj : j < 64),
        isLowerHexByte (hex.val[j]'(by have := hex_len hex; omega)) ∧
        (hex.val[j]'(by have := hex_len hex; omega)).val < 128 := by
  obtain ⟨hex, heval, hbytes⟩ := hash_to_hex_exact h
  refine ⟨hex, heval, fun j hj => ?_⟩
  have hi : j / 2 < 32 := by omega
  obtain ⟨h0, h1⟩ := hbytes (j / 2) hi
  have hb_lt : (h.val[j / 2]'(by have := hash_len h; omega)).val < 256 :=
    u8_lt_256 (h.val[j / 2]'(by have := hash_len h; omega))
  by_cases heven : j % 2 = 0
  · have hjeq : hex.val[j]'(by have := hex_len hex; omega) =
        hex.val[2 * (j / 2)]'(by have := hex_len hex; omega) := by congr 1; omega
    have hlow : isLowerHexByte (hex.val[j]'(by have := hex_len hex; omega)) := by
      rw [hjeq, h0]; exact hexNibble_isLowerHex _ (by omega)
    exact ⟨hlow, isLowerHexByte_ascii _ hlow⟩
  · have hjeq : hex.val[j]'(by have := hex_len hex; omega) =
        hex.val[2 * (j / 2) + 1]'(by have := hex_len hex; omega) := by congr 1; omega
    have hlow : isLowerHexByte (hex.val[j]'(by have := hex_len hex; omega)) := by
      rw [hjeq, h1]; exact hexNibble_isLowerHex _ (by omega)
    exact ⟨hlow, isLowerHexByte_ascii _ hlow⟩

/-- **Theorem (`hash_to_hex_injective`):** `Hash::to_hex` is injective over all `2^256` hashes. -/
theorem hash_to_hex_injective (h1 h2 : Hash) (hex : HexHash)
    (he1 : Hash.to_hex h1 = ok hex) (he2 : Hash.to_hex h2 = ok hex) : h1 = h2 := by
  obtain ⟨x1, hx1, hb1⟩ := hash_to_hex_exact h1
  obtain ⟨x2, hx2, hb2⟩ := hash_to_hex_exact h2
  have hxeq1 : x1 = hex := Result.ok_injective (hx1.symm.trans he1)
  have hxeq2 : x2 = hex := Result.ok_injective (hx2.symm.trans he2)
  subst hxeq1; subst hxeq2
  apply Aeneas.Std.Array.ext
  apply List.ext_getElem (by rw [hash_len h1, hash_len h2])
  intro i hi1 hi2
  have hi32 : i < 32 := by have := hash_len h1; omega
  obtain ⟨h1a, h1b⟩ := hb1 i hi32
  obtain ⟨h2a, h2b⟩ := hb2 i hi32
  have hdiv : (h1.val[i]'hi1).val / 16 = (h2.val[i]'hi2).val / 16 :=
    hexNibble_inj (by have := u8_lt_256 (h1.val[i]'hi1); omega)
                  (by have := u8_lt_256 (h2.val[i]'hi2); omega) (h1a.symm.trans h2a)
  have hmod : (h1.val[i]'hi1).val % 16 = (h2.val[i]'hi2).val % 16 :=
    hexNibble_inj (by omega) (by omega) (h1b.symm.trans h2b)
  exact UScalar.eq_of_val_eq (by omega)

/-! ### `Hash::from_slice`, `Hash::{from_bytes, as_bytes, as_slice}`, `HexHash::as_bytes`, `ContextKey::as_bytes` -/

/-- `Hash::from_slice` accepts every 32-byte slice with exact byte preservation. -/
theorem hash_from_slice_exact (bytes : Slice U8) (hlen : bytes.val.length = 32) :
    ∃ h : Hash, Hash.from_slice bytes = ok (.Ok h) ∧ h.val = bytes.val := by
  refine ⟨Array.from bytes.val (by simp [hlen]), ?_, Array.from_val _ _⟩
  unfold Hash.from_slice Hash.from_bytes
  simp [core.array.TryFromArrayCopySlice.try_from, hlen,
        core.result.Result.Insts.CoreOpsTry.branch, bind_ok]

/-- `Hash::from_slice` refuses every slice whose length is not 32 bytes. -/
theorem hash_from_slice_refuses_bad_len (bytes : Slice U8) (hne : bytes.val.length ≠ 32) :
    Hash.from_slice bytes = ok (.Err ()) := by
  unfold Hash.from_slice
  simp [core.array.TryFromArrayCopySlice.try_from, hne,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame, bind_ok]

/-- Exact round-trip: `Hash::from_slice (h.as_slice()) = Ok(h)` for every `h : Hash`. -/
theorem hash_from_slice_as_slice_roundtrip (h : Hash) :
    (do let s ← Hash.as_slice h; Hash.from_slice s) = ok (.Ok h) := by
  unfold Hash.as_slice
  rw [bind_ok]
  have hlen : (Array.to_slice h).val.length = 32 := by simp [Array.to_slice, hash_len h]
  obtain ⟨h', heval, hval⟩ := hash_from_slice_exact (Array.to_slice h) hlen
  have heq : h' = h := Aeneas.Std.Array.ext h' h (by simpa [Array.to_slice] using hval)
  rw [heval, heq]

/-- Exact byte-array round-trip: `Hash::from_bytes` and `Hash::as_bytes`. -/
theorem hash_bytes_roundtrip (bytes : Array U8 32#usize) :
    (do let h ← Hash.from_bytes bytes; Hash.as_bytes h) = ok bytes := by
  simp [Hash.from_bytes, Hash.as_bytes, bind_ok]

/-- `HexHash::as_bytes` returns the underlying 64-byte array unchanged. -/
theorem hex_hash_as_bytes_exact (hex : HexHash) :
    HexHash.as_bytes hex = ok hex := by
  unfold HexHash.as_bytes; rfl

/-- `ContextKey::as_bytes` returns the underlying 32-byte array unchanged. -/
theorem context_key_as_bytes_exact (k : ContextKey) :
    ContextKey.as_bytes k = ok k := by
  unfold ContextKey.as_bytes; rfl

end HexVerify
