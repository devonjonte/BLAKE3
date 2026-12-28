"""Lean 4 concrete refutation witnesses for tools/verify/api/hex_controls.py.

For each planted semantic fault control, `hex_controls.py` requires BOTH:
1. Lean rejects the positive proof module (`HexAndHash` or `SubtreeAndBlocks`), AND
2. Lean compiles the case-specific witness below (with `-DwarningAsError=true`
   and strictly `[propext, Classical.choice, Quot.sound]` axioms) proving that
   the mutated extracted Rust function violates the exported specification on a
   concrete input.

By soundness of Lean 4, no behavior-preserving Rust refactor (e.g., double XOR,
compensating fill, equivalent guard expansion, or equivalent slicing) can ever
satisfy a refutation witness.
"""

WITNESS_PRELUDE = """import Checked
import Api.Funs

open Aeneas Aeneas.Std Result ControlFlow Error hex_api Checked
set_option linter.concreteInstances false

namespace HexWitness

def mkArr32 (b0 rest : U8) : Array U8 32#usize :=
  Array.from (b0 :: List.replicate 31 rest) (by simp)

def mkArr64 (v : U8) : Array U8 64#usize :=
  Array.repeat 64#usize v

def zeroBlock : block.Block := Array.repeat 64#usize 0#u8
def onesBlock : block.Block := Array.repeat 64#usize 1#u8

def mkSliceBlocks (l : List block.Block) (h : l.length ≤ Usize.max) : Slice block.Block :=
  Slice.from l h

private theorem leading_usize_w (w : Usize) (h : 0 < w.val) :
    (core.num.Usize.leading_zeros w).val = UScalarTy.Usize.numBits - 1 - w.val.log2 := by
  have nz : w.bv ≠ 0 := by
    intro z; change 0 < w.bv.toNat at h; rw [z] at h; exact Nat.lt_irrefl 0 h
  have hnb : 32 ≤ UScalarTy.Usize.numBits ∧ UScalarTy.Usize.numBits ≤ 64 := by
    rw [UScalarTy.Usize_numBits_eq]; cases System.Platform.numBits_eq <;> omega
  change (BitVec.ofNat 32 (Aeneas.Std.BitVec.leadingZeros w.bv)).toNat = _
  rw [BitVec.toNat_ofNat, Aeneas.Std.BitVec.leadingZeros, ite_eq_right nz, ← Nat.log2_eq_log_two]
  have hlog : w.val.log2 < UScalarTy.Usize.numBits := (Nat.log2_lt (by omega)).mpr w.hBounds
  rw [UScalarTy.Usize_numBits_eq] at hnb hlog ⊢
  rw [Nat.mod_eq_of_lt (by change System.Platform.numBits - w.val.log2 - 1 < 2 ^ 32; omega)]
  change System.Platform.numBits - w.val.log2 - 1 = System.Platform.numBits - 1 - w.val.log2
  omega

private theorem u8_add_ok (a b : U8) (h : a.val + b.val ≤ 255) :
    ∃ r : U8, a + b = ok r ∧ U8.wrapping_add a b = r ∧ r.val = a.val + b.val := by
  obtain ⟨r, hr, hrv⟩ := Checked.succeeds (UScalar.add_spec (x := a) (y := b) (by scalar_tac))
  have hw : U8.wrapping_add a b = r := by
    apply UScalar.eq_of_val_eq
    change (a.val + b.val) % 256 = r.val
    rw [hrv, Nat.mod_eq_of_lt (by omega)]
  exact ⟨r, hr, hw, hrv⟩

private theorem u8_mul_ok (a b : U8) (h : a.val * b.val ≤ 255) :
    ∃ r : U8, a * b = ok r ∧ U8.wrapping_mul a b = r ∧ r.val = a.val * b.val := by
  obtain ⟨r, hr, hrv⟩ := Checked.succeeds (UScalar.mul_spec (x := a) (y := b) (by scalar_tac))
  have hw : U8.wrapping_mul a b = r := by
    apply UScalar.eq_of_val_eq
    change (a.val * b.val) % 256 = r.val
    rw [hrv, Nat.mod_eq_of_lt (by omega)]
  exact ⟨r, hr, hw, hrv⟩

private theorem u8_shr4_ok (a : U8) :
    ∃ r : U8, (a >>> 4#i32) = ok r ∧ U8.wrapping_shr a (IScalar.hcast .U32 4#i32) = r ∧ r.val = a.val / 16 := by
  obtain ⟨r, hr, hrv, _⟩ := Checked.succeeds (U8.ShiftRight_IScalar_spec a 4#i32 (by decide) (by decide))
  have hrv' : r.val = a.val / 16 := by
    rw [hrv]; change a.val >>> 4 = a.val / 16; simp [Nat.shiftRight_eq_div_pow]
  have hw : U8.wrapping_shr a (IScalar.hcast .U32 4#i32) = r := by
    apply UScalar.eq_of_val_eq
    change (a.bv >>> (4 % 8)).toNat = r.val
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, hrv']; rfl
  exact ⟨r, hr, hw, hrv'⟩

private theorem div_ceil_64_w (len : Usize) :
    ∃ u : Usize, core.num.Usize.div_ceil len BLOCK_LEN = ok u ∧ u.val = (len.val + 63) / 64 := by
  have hb : BLOCK_LEN.val = 64 := by rw [BLOCK_LEN]; rfl
  obtain ⟨u, hu, huv⟩ := Checked.succeeds (UScalar.div_ceil.spec (x := len) (y := BLOCK_LEN) (by omega))
  refine ⟨u, hu, ?_⟩
  rw [huv, hb, Nat.ceilDiv_eq_add_pred_div]; omega

private theorem rem_64_w (len : Usize) :
    ∃ r : Usize, len % BLOCK_LEN = ok r ∧ r.val = len.val % 64 := by
  have hb : BLOCK_LEN.val = 64 := by rw [BLOCK_LEN]; rfl
  obtain ⟨r, hr, hrv⟩ := Checked.succeeds (UScalar.rem_spec (x := len) (y := BLOCK_LEN) (by omega))
  exact ⟨r, hr, by rw [hrv, hb]⟩

private theorem panic_fmt_display_w {T α : Type _} {I : core.fmt.Display T} (x : T)
    (k : core.fmt.rt.Argument → Result α) :
    (do let a ← core.fmt.rt.Argument.new_display I x; k a) = k () := by
  simp only [core.fmt.rt.Argument.new_display]; exact bind_ok _ _

private theorem panic_fmt_new_w {N M : Usize} {α : Type _}
    (a : Array U8 N) (b : Array core.fmt.rt.Argument M) :
    (do let _ ← core.fmt.Arguments.new a b; fail Error.panic : Result α) = fail Error.panic := by
  simp only [core.fmt.Arguments.new]; exact bind_ok _ _

private theorem sat_mul_64_w (n : Usize) :
    ∃ cap : Usize, core.num.Usize.saturating_mul n BLOCK_LEN = ok cap ∧
      cap.val = min (n.val * 64) (UScalar.max .Usize) := by
  refine ⟨UScalar.mk (ty := .Usize) (BitVec.ofNat _ (min (n.val * BLOCK_LEN.val) (UScalar.max .Usize))), rfl, ?_⟩
  have hb : BLOCK_LEN.val = 64 := by rw [BLOCK_LEN]; rfl
  have hm : min (n.val * BLOCK_LEN.val) (UScalar.max .Usize) < 2 ^ System.Platform.numBits := by
    have hle := Nat.min_le_right (n.val * BLOCK_LEN.val) (UScalar.max .Usize)
    have hmax : UScalar.max .Usize = 2 ^ System.Platform.numBits - 1 := by simp [UScalar.max, UScalarTy.numBits]
    have hpos : 1 ≤ 2 ^ System.Platform.numBits := Nat.one_le_two_pow
    omega
  change (BitVec.ofNat System.Platform.numBits (min (n.val * BLOCK_LEN.val) (UScalar.max .Usize))).toNat = _
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm, hb]
"""

WITNESS_TRAILER = """
end HexWitness

#print axioms HexWitness.refutes
"""

WITNESSES: dict[str, str] = {
    'to_hex_wrong_letter_offset': """
theorem refutes :
    Hash.to_hex.closure.Insts.CoreOpsFunctionFnTupleU8U8.call () 10#u8 = ok 96#u8 ∧
    (96#u8 : U8) ≠ 97#u8 := by
  refine ⟨?_, by decide⟩
  obtain ⟨i, hi, _, hiv⟩ := u8_add_ok 48#u8 10#u8 (by decide)
  obtain ⟨i1, hi1, _, hi1v⟩ := u8_add_ok 10#u8 6#u8 (by decide)
  obtain ⟨i2, hi2, _, hi2v⟩ := u8_shr4_ok i1
  have hi2_1 : i2.val = 1 := by have : (10#u8).val = 10 := rfl; have : (6#u8).val = 6 := rfl; omega
  obtain ⟨i3, hi3, _, hi3v⟩ := u8_mul_ok i2 38#u8 (by rw [hi2_1]; decide)
  have hi3_38 : i3.val = 38 := by rw [hi3v, hi2_1]; rfl
  have hi_58 : i.val = 58 := by rw [hiv]; rfl
  obtain ⟨r, hr, _, hrv⟩ := u8_add_ok i i3 (by omega)
  have hr96 : r = 96#u8 := UScalar.eq_of_val_eq (by change r.val = 96; omega)
  unfold Hash.to_hex.closure.Insts.CoreOpsFunctionFnTupleU8U8.call
  simp only [hi, hi1, hi2, hi3, hr, hr96, bind_ok]
""",
    'to_hex_wrong_shift_threshold': """
theorem refutes :
    Hash.to_hex.closure.Insts.CoreOpsFunctionFnTupleU8U8.call () 10#u8 = ok 58#u8 ∧
    (58#u8 : U8) ≠ 97#u8 := by
  refine ⟨?_, by decide⟩
  obtain ⟨i, _, hiw, hiv⟩ := u8_add_ok 48#u8 10#u8 (by decide)
  obtain ⟨i1, _, hi1w, hi1v⟩ := u8_add_ok 10#u8 5#u8 (by decide)
  obtain ⟨i2, _, hi2w, hi2v⟩ := u8_shr4_ok i1
  have hi2_0 : i2.val = 0 := by have : (10#u8).val = 10 := rfl; have : (5#u8).val = 5 := rfl; omega
  obtain ⟨i3, _, hi3w, hi3v⟩ := u8_mul_ok i2 39#u8 (by rw [hi2_0]; decide)
  have hi3_0 : i3.val = 0 := by rw [hi3v, hi2_0]; rfl
  have hi_58 : i.val = 58 := by rw [hiv]; rfl
  obtain ⟨r, _, hrw, hrv⟩ := u8_add_ok i i3 (by omega)
  have hr58 : r = 58#u8 := UScalar.eq_of_val_eq (by change r.val = 58; omega)
  unfold Hash.to_hex.closure.Insts.CoreOpsFunctionFnTupleU8U8.call
  simp only [Std.lift, hiw, hi1w, hi2w, hi3w, hrw, hr58, bind_ok]
""",
    'to_hex_swap_nibble_order': """
private theorem loop_preserves_idx0 (h : Hash) :
    ∀ (rem k : Nat) (hk : k ≤ 32) (bytes : Array U8 64#usize),
      rem = 32 - k → 1 ≤ k → bytes.val[0]'(by have := bytes.property; simp) = 50#u8 →
      ∃ out : HexHash,
        Hash.to_hex_loop { iter := { slice := Array.to_slice h, i := k }, count := UScalar.ofNatCore k (by scalar_tac) } bytes = ok out ∧
        out.val[0]'(by have := out.property; simp) = 50#u8 := by
  intro rem
  induction rem with
  | zero =>
    intro k hk bytes hrem _ hb0
    have hk32 : k = 32 := by omega
    subst hk32
    refine ⟨bytes, ?_, hb0⟩
    unfold Hash.to_hex_loop
    rw [loop.eq_1]; dsimp only
    simp [Hash.to_hex_loop.body, core.iter.adapters.enumerate.IteratorEnumerate.next,
          core.slice.iter.IteratorSliceIter.next, Array.to_slice, h.property, bind_ok]
  | succ rem' ih =>
    intro k hk bytes hrem hk1 hb0
    have hk_lt : k < 32 := by omega
    have hlen : (Array.to_slice h).val.length = 32 := by simp [Array.to_slice, h.property]
    let b : U8 := h.val[k]'(by have := h.property; simp; omega)
    obtain ⟨hi_n, hshr, _, hhi_v⟩ := u8_shr4_ok b
    have hhi_lt : hi_n.val < 16 := by have := b.hBounds; rw [UScalarTy.U8_numBits_eq] at this; omega
    have hlo_lt : (b &&& 15#u8).val < 16 := by
      have hand : (b &&& 15#u8).val = b.val &&& 15 := rfl
      rw [hand]; have := @Nat.and_le_right b.val 15; omega
    have hnib : ∀ (n : U8), n.val < 16 → ∃ r : U8, Hash.to_hex.closure.Insts.CoreOpsFunctionFnTupleU8U8.call () n = ok r := by
      intro n hn
      have h48 : (48#u8).val = 48 := rfl
      have h6 : (6#u8).val = 6 := rfl
      have h39 : (39#u8).val = 39 := rfl
      obtain ⟨i, hi, _, hiv⟩ := u8_add_ok 48#u8 n (by omega)
      obtain ⟨i1, hi1, _, hi1v⟩ := u8_add_ok n 6#u8 (by omega)
      obtain ⟨i2, hi2, _, hi2v⟩ := u8_shr4_ok i1
      have hi2_le : i2.val ≤ 1 := by omega
      obtain ⟨i3, hi3, _, hi3v⟩ := u8_mul_ok i2 39#u8 (by rw [h39]; omega)
      have hi3_le : i3.val ≤ 39 := by rw [hi3v, h39]; omega
      obtain ⟨r, hr, _, _⟩ := u8_add_ok i i3 (by omega)
      exact ⟨r, by unfold Hash.to_hex.closure.Insts.CoreOpsFunctionFnTupleU8U8.call; simp only [hi, hi1, hi2, hi3, hr, bind_ok]⟩
    obtain ⟨c_hi, hc_hi⟩ := hnib hi_n hhi_lt
    obtain ⟨c_lo, hc_lo⟩ := hnib (b &&& 15#u8) hlo_lt
    let ku : Usize := UScalar.ofNatCore k (by scalar_tac)
    have hku : ku.val = k := by simp [ku]
    obtain ⟨idx0, hidx0, hidx0v⟩ := Checked.succeeds (UScalar.mul_spec (x := 2#usize) (y := ku) (by have : (2#usize).val = 2 := rfl; scalar_tac))
    have hidx0_eq : idx0.val = 2 * k := by have h2 : (2#usize).val = 2 := rfl; rw [hidx0v, h2, hku]
    obtain ⟨idx1, hidx1, hidx1v⟩ := Checked.succeeds (UScalar.add_spec (x := idx0) (y := 1#usize) (by have : (1#usize).val = 1 := rfl; scalar_tac))
    have hidx1_eq : idx1.val = 2 * k + 1 := by have h1 : (1#usize).val = 1 := rfl; rw [hidx1v, hidx0_eq, h1]
    obtain ⟨ku1, hku1, hku1v⟩ := Checked.succeeds (UScalar.add_spec (x := ku) (y := 1#usize) (by have : (1#usize).val = 1 := rfl; scalar_tac))
    have hku1_eq : ku1 = UScalar.ofNatCore (k + 1) (by scalar_tac) := UScalar.eq_of_val_eq (by have h1 : (1#usize).val = 1 := rfl; simp [hku1v, hku, h1])
    have hbl : bytes.val.length = 64 := by have := bytes.property; simp
    obtain ⟨bytes1, hupd1, hbytes1_eq⟩ := Checked.succeeds
      (Array.update_spec bytes idx1 c_hi (by change idx1.val < bytes.val.length; omega))
    have hbl1 : bytes1.val.length = 64 := by have := bytes1.property; simp
    obtain ⟨bytes2, hupd2, hbytes2_eq⟩ := Checked.succeeds
      (Array.update_spec bytes1 idx0 c_lo (by change idx0.val < bytes1.val.length; omega))
    have hb2_0 : bytes2.val[0]'(by have := bytes2.property; simp) = 50#u8 := by
      have h1 : bytes2.val[0]'(by have := bytes2.property; simp) = bytes1.val[0]'(by have := bytes1.property; simp) := by
        simp [hbytes2_eq, List.getElem_set_ne (by omega : idx0.val ≠ 0)]
      have h2 : bytes1.val[0]'(by have := bytes1.property; simp) = bytes.val[0]'(by have := bytes.property; simp) := by
        simp [hbytes1_eq, List.getElem_set_ne (by omega : idx1.val ≠ 0)]
      rw [h1, h2, hb0]
    obtain ⟨out, hout, hout0⟩ := ih (k + 1) (by omega) bytes2 (by omega) (by omega) hb2_0
    refine ⟨out, ?_, hout0⟩
    unfold Hash.to_hex_loop
    rw [loop.eq_1]; dsimp only
    have hnext : core.iter.adapters.enumerate.IteratorEnumerate.next
        (core.iter.traits.iterator.IteratorSliceIter U8)
        { iter := { slice := Array.to_slice h, i := k }, count := ku } =
        ok (some (ku, b), { iter := { slice := Array.to_slice h, i := k + 1 }, count := UScalar.ofNatCore (k + 1) (by scalar_tac) }) := by
      simp [core.iter.adapters.enumerate.IteratorEnumerate.next,
            core.slice.iter.IteratorSliceIter.next, hk_lt, hku1, hku1_eq, bind_ok, Array.to_slice, b]
    have hbody : Hash.to_hex_loop.body { iter := { slice := Array.to_slice h, i := k }, count := ku } bytes =
        ok (cont ({ iter := { slice := Array.to_slice h, i := k + 1 }, count := UScalar.ofNatCore (k + 1) (by scalar_tac) }, bytes2)) := by
      unfold Hash.to_hex_loop.body
      simp only [hnext, bind_ok, uncurry_apply_pair, hshr, hc_hi, hidx0, hidx1, hupd1, Std.lift, hc_lo, hupd2]
    rw [hbody, bind_ok]
    exact hout

theorem refutes :
    ∃ out : HexHash,
      Hash.to_hex (mkArr32 0x12#u8 0#u8) = ok out ∧
      out.val[0]'(by have := out.property; simp) = 50#u8 ∧
      (50#u8 : U8) ≠ 49#u8 := by
  let h : Hash := mkArr32 0x12#u8 0#u8
  have hb0_eq : h.val[0]'(by have := h.property; simp) = 0x12#u8 := by simp [h, mkArr32]
  obtain ⟨hi_n, hshr, _, hhi_v⟩ := u8_shr4_ok 0x12#u8
  have hhi_1 : hi_n = 1#u8 := UScalar.eq_of_val_eq (by have : (0x12#u8).val = 18 := rfl; have : (1#u8).val = 1 := rfl; omega)
  have hlo_2 : (0x12#u8 &&& 15#u8) = 2#u8 := by decide
  have hnib_eval : ∀ (n : U8) (exp : U8), n.val < 10 → exp.val = 48 + n.val →
      Hash.to_hex.closure.Insts.CoreOpsFunctionFnTupleU8U8.call () n = ok exp := by
    intro n exp hn hexp
    have h48 : (48#u8).val = 48 := rfl
    have h6 : (6#u8).val = 6 := rfl
    obtain ⟨i, hi, _, hiv⟩ := u8_add_ok 48#u8 n (by omega)
    obtain ⟨i1, hi1, _, hi1v⟩ := u8_add_ok n 6#u8 (by omega)
    obtain ⟨i2, hi2, _, hi2v⟩ := u8_shr4_ok i1
    have hi2_0 : i2.val = 0 := by omega
    obtain ⟨i3, hi3, _, hi3v⟩ := u8_mul_ok i2 39#u8 (by rw [hi2_0]; decide)
    have hi3_0 : i3.val = 0 := by rw [hi3v, hi2_0]; rfl
    obtain ⟨r, hr, _, hrv⟩ := u8_add_ok i i3 (by omega)
    have hr_eq : r = exp := UScalar.eq_of_val_eq (by omega)
    unfold Hash.to_hex.closure.Insts.CoreOpsFunctionFnTupleU8U8.call
    simp only [hi, hi1, hi2, hi3, hr, hr_eq, bind_ok]
  have hc1 := hnib_eval 1#u8 49#u8 (by decide) (by decide)
  have hc2 := hnib_eval 2#u8 50#u8 (by decide) (by decide)
  let b0 := Array.repeat 64#usize 0#u8
  let b1 := b0.set 1#usize 49#u8
  let b2 := b1.set 0#usize 50#u8
  have hb2_0 : b2.val[0]'(by have := b2.property; simp) = 50#u8 := by simp [b2]
  obtain ⟨out, hout, hout0⟩ := loop_preserves_idx0 h 31 1 (by omega) b2 rfl (by omega) hb2_0
  refine ⟨out, ?_, hout0, by decide⟩
  change Hash.to_hex h = ok out
  unfold Hash.to_hex
  simp only [Std.lift, core.slice.Slice.iter, core.iter.traits.iterator.Iterator.enumerate.trait_default,
             core.iter.traits.iterator.Iterator.enumerate.default, bind_ok]
  unfold Hash.to_hex_loop
  rw [loop.eq_1]; dsimp only
  have h01 : (0#usize : Usize) + 1#usize = ok 1#usize := by
    obtain ⟨r, hr, hrv⟩ := Checked.succeeds (UScalar.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
    have : r = 1#usize := UScalar.eq_of_val_eq (by simp at hrv ⊢; exact hrv)
    rwa [this] at hr
  have h20 : (2#usize : Usize) * 0#usize = ok 0#usize := by
    obtain ⟨r, hr, hrv⟩ := Checked.succeeds (UScalar.mul_spec (x := 2#usize) (y := 0#usize) (by scalar_tac))
    have : r = 0#usize := UScalar.eq_of_val_eq (by simp at hrv ⊢; exact hrv)
    rwa [this] at hr
  have hu1 : Array.update b0 1#usize 49#u8 = ok b1 := by
    simp [Array.update, b1]; apply Aeneas.Std.Array.ext; simp
  have hu2 : Array.update b1 0#usize 50#u8 = ok b2 := by
    simp [Array.update, b2]; apply Aeneas.Std.Array.ext; simp
  have h1c : (1#usize : Usize) = UScalar.ofNatCore 1 (by scalar_tac) := rfl
  have hnext0 : core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.iter.traits.iterator.IteratorSliceIter U8)
      { iter := { slice := Array.to_slice h, i := 0 }, count := 0#usize } =
      ok (some (0#usize, 0x12#u8), { iter := { slice := Array.to_slice h, i := 1 }, count := UScalar.ofNatCore 1 (by scalar_tac) }) := by
    simp [core.iter.adapters.enumerate.IteratorEnumerate.next,
          core.slice.iter.IteratorSliceIter.next, h01, bind_ok, Array.to_slice, hb0_eq, ← h1c]
  have hbody0 : Hash.to_hex_loop.body { iter := { slice := Array.to_slice h, i := 0 }, count := 0#usize } b0 =
      ok (cont ({ iter := { slice := Array.to_slice h, i := 1 }, count := UScalar.ofNatCore 1 (by scalar_tac) }, b2)) := by
    unfold Hash.to_hex_loop.body
    simp only [hnext0, bind_ok, uncurry_apply_pair, hshr, hhi_1, hc1, h20, h01, hu1, Std.lift, hlo_2, hc2, hu2]
  rw [hbody0, bind_ok]; dsimp only
  change (do let bytes1 ← Hash.to_hex_loop { iter := { slice := Array.to_slice h, i := 1 }, count := UScalar.ofNatCore 1 (by scalar_tac) } b2; ok bytes1) = ok out
  rw [hout, bind_ok]
""",
}

WITNESSES.update({
    'to_hex_wrong_low_mask': """
private theorem loop_preserves_idx1 (h : Hash) :
    ∀ (rem k : Nat) (hk : k ≤ 32) (bytes : Array U8 64#usize),
      rem = 32 - k → 1 ≤ k → bytes.val[1]'(by have := bytes.property; simp) = 55#u8 →
      ∃ out : HexHash,
        Hash.to_hex_loop { iter := { slice := Array.to_slice h, i := k }, count := UScalar.ofNatCore k (by scalar_tac) } bytes = ok out ∧
        out.val[1]'(by have := out.property; simp) = 55#u8 := by
  intro rem
  induction rem with
  | zero =>
    intro k hk bytes hrem _ hb1
    have hk32 : k = 32 := by omega
    subst hk32
    refine ⟨bytes, ?_, hb1⟩
    unfold Hash.to_hex_loop
    rw [loop.eq_1]; dsimp only
    simp [Hash.to_hex_loop.body, core.iter.adapters.enumerate.IteratorEnumerate.next,
          core.slice.iter.IteratorSliceIter.next, Array.to_slice, h.property, bind_ok]
  | succ rem' ih =>
    intro k hk bytes hrem hk1 hb1
    have hk_lt : k < 32 := by omega
    have hlen : (Array.to_slice h).val.length = 32 := by simp [Array.to_slice, h.property]
    let b : U8 := h.val[k]'(by have := h.property; simp; omega)
    obtain ⟨hi_n, _, hshrw, _⟩ := u8_shr4_ok b
    have hnib : ∀ (n : U8), ∃ r : U8, Hash.to_hex.closure.Insts.CoreOpsFunctionFnTupleU8U8.call () n = ok r := by
      intro n
      refine ⟨U8.wrapping_add (U8.wrapping_add 48#u8 n)
        (U8.wrapping_mul (U8.wrapping_shr (U8.wrapping_add n 6#u8) (IScalar.hcast .U32 4#i32)) 39#u8), ?_⟩
      unfold Hash.to_hex.closure.Insts.CoreOpsFunctionFnTupleU8U8.call
      simp only [Std.lift, bind_ok]
    obtain ⟨c_hi, hc_hi⟩ := hnib hi_n
    obtain ⟨c_lo, hc_lo⟩ := hnib (b &&& 7#u8)
    let ku : Usize := UScalar.ofNatCore k (by scalar_tac)
    have hku : ku.val = k := by simp [ku]
    have hidx0v : (Usize.wrapping_mul 2#usize ku).val = 2 * k := by
      have hlt : 2 * k < 2 ^ System.Platform.numBits := by
        cases System.Platform.numBits_eq with | inl h => rw [h]; omega | inr h => rw [h]; omega
      change ((2#usize).val * ku.val) % 2 ^ System.Platform.numBits = 2 * k
      have h2 : (2#usize).val = 2 := rfl
      rw [h2, hku, Nat.mod_eq_of_lt hlt]
    let idx0 := Usize.wrapping_mul 2#usize ku
    have hidx1v : (Usize.wrapping_add idx0 1#usize).val = 2 * k + 1 := by
      have hlt : idx0.val + 1 < 2 ^ System.Platform.numBits := by
        have h0 : idx0.val = 2 * k := hidx0v
        cases System.Platform.numBits_eq with | inl h => rw [h]; omega | inr h => rw [h]; omega
      change (idx0.val + (1#usize).val) % 2 ^ System.Platform.numBits = 2 * k + 1
      have h1 : (1#usize).val = 1 := rfl
      rw [h1, Nat.mod_eq_of_lt hlt, hidx0v]
    let idx1 := Usize.wrapping_add idx0 1#usize
    obtain ⟨ku1, hku1, hku1v⟩ := Checked.succeeds (UScalar.add_spec (x := ku) (y := 1#usize) (by have : (1#usize).val = 1 := rfl; scalar_tac))
    have hku1_eq : ku1 = UScalar.ofNatCore (k + 1) (by scalar_tac) := UScalar.eq_of_val_eq (by have h1 : (1#usize).val = 1 := rfl; simp [hku1v, hku, h1])
    have hbl : bytes.val.length = 64 := by have := bytes.property; simp
    have hidx0_eq : idx0.val = 2 * k := hidx0v
    have hidx1_eq : idx1.val = 2 * k + 1 := hidx1v
    obtain ⟨bytes1, hupd1, hbytes1_eq⟩ := Checked.succeeds
      (Array.update_spec bytes idx0 c_hi (by change idx0.val < bytes.val.length; omega))
    have hbl1 : bytes1.val.length = 64 := by have := bytes1.property; simp
    obtain ⟨bytes2, hupd2, hbytes2_eq⟩ := Checked.succeeds
      (Array.update_spec bytes1 idx1 c_lo (by change idx1.val < bytes1.val.length; omega))
    have hb2_1 : bytes2.val[1]'(by have := bytes2.property; simp) = 55#u8 := by
      have h1 : bytes2.val[1]'(by have := bytes2.property; simp) = bytes1.val[1]'(by have := bytes1.property; simp) := by
        simp [hbytes2_eq, List.getElem_set_ne (by omega : idx1.val ≠ 1)]
      have h2 : bytes1.val[1]'(by have := bytes1.property; simp) = bytes.val[1]'(by have := bytes.property; simp) := by
        simp [hbytes1_eq, List.getElem_set_ne (by omega : idx0.val ≠ 1)]
      rw [h1, h2, hb1]
    obtain ⟨out, hout, hout1⟩ := ih (k + 1) (by omega) bytes2 (by omega) (by omega) hb2_1
    refine ⟨out, ?_, hout1⟩
    unfold Hash.to_hex_loop
    rw [loop.eq_1]; dsimp only
    have hnext : core.iter.adapters.enumerate.IteratorEnumerate.next
        (core.iter.traits.iterator.IteratorSliceIter U8)
        { iter := { slice := Array.to_slice h, i := k }, count := ku } =
        ok (some (ku, b), { iter := { slice := Array.to_slice h, i := k + 1 }, count := UScalar.ofNatCore (k + 1) (by scalar_tac) }) := by
      simp [core.iter.adapters.enumerate.IteratorEnumerate.next,
            core.slice.iter.IteratorSliceIter.next, hk_lt, hku1, hku1_eq, bind_ok, Array.to_slice, b]
    have hbody : Hash.to_hex_loop.body { iter := { slice := Array.to_slice h, i := k }, count := ku } bytes =
        ok (cont ({ iter := { slice := Array.to_slice h, i := k + 1 }, count := UScalar.ofNatCore (k + 1) (by scalar_tac) }, bytes2)) := by
      unfold Hash.to_hex_loop.body
      have hupd1' : Array.update bytes (Usize.wrapping_mul 2#usize ku) c_hi = ok bytes1 := hupd1
      have hupd2' : Array.update bytes1 (Usize.wrapping_add (Usize.wrapping_mul 2#usize ku) 1#usize) c_lo = ok bytes2 := hupd2
      simp only [hnext, bind_ok, uncurry_apply_pair, Std.lift, hshrw, hc_hi, hupd1', hc_lo, hupd2']
    rw [hbody, bind_ok]
    exact hout

theorem refutes :
    ∃ out : HexHash,
      Hash.to_hex (mkArr32 0x0f#u8 0#u8) = ok out ∧
      out.val[1]'(by have := out.property; simp) = 55#u8 ∧
      (55#u8 : U8) ≠ 102#u8 := by
  let h : Hash := mkArr32 0x0f#u8 0#u8
  have hb0_eq : h.val[0]'(by have := h.property; simp) = 0x0f#u8 := by simp [h, mkArr32]
  obtain ⟨hi_n, _, hshrw, hhi_v⟩ := u8_shr4_ok 0x0f#u8
  have hhi_0 : hi_n = 0#u8 := UScalar.eq_of_val_eq (by have : (0x0f#u8).val = 15 := rfl; have : (0#u8).val = 0 := rfl; omega)
  have hlo_7 : (0x0f#u8 &&& 7#u8) = 7#u8 := by decide
  have hnib_eval : ∀ (n exp : U8), n.val < 10 → exp.val = 48 + n.val →
      Hash.to_hex.closure.Insts.CoreOpsFunctionFnTupleU8U8.call () n = ok exp := by
    intro n exp hn hexp
    have h48 : (48#u8).val = 48 := rfl
    have h6 : (6#u8).val = 6 := rfl
    obtain ⟨i, _, hiw, hiv⟩ := u8_add_ok 48#u8 n (by omega)
    obtain ⟨i1, _, hi1w, hi1v⟩ := u8_add_ok n 6#u8 (by omega)
    obtain ⟨i2, _, hi2w, hi2v⟩ := u8_shr4_ok i1
    have hi2_0 : i2.val = 0 := by omega
    obtain ⟨i3, _, hi3w, hi3v⟩ := u8_mul_ok i2 39#u8 (by rw [hi2_0]; decide)
    have hi3_0 : i3.val = 0 := by rw [hi3v, hi2_0]; rfl
    obtain ⟨r, _, hrw, hrv⟩ := u8_add_ok i i3 (by omega)
    have hr_eq : r = exp := UScalar.eq_of_val_eq (by omega)
    unfold Hash.to_hex.closure.Insts.CoreOpsFunctionFnTupleU8U8.call
    simp only [Std.lift, hiw, hi1w, hi2w, hi3w, hrw, hr_eq, bind_ok]
  have hc0 := hnib_eval 0#u8 48#u8 (by decide) (by decide)
  have hc7 := hnib_eval 7#u8 55#u8 (by decide) (by decide)
  let b0 := Array.repeat 64#usize 0#u8
  let b1 := b0.set 0#usize 48#u8
  let b2 := b1.set 1#usize 55#u8
  have hb2_1 : b2.val[1]'(by have := b2.property; simp) = 55#u8 := by simp [b2]
  obtain ⟨out, hout, hout1⟩ := loop_preserves_idx1 h 31 1 (by omega) b2 rfl (by omega) hb2_1
  refine ⟨out, ?_, hout1, by decide⟩
  change Hash.to_hex h = ok out
  unfold Hash.to_hex
  simp only [Std.lift, core.slice.Slice.iter, core.iter.traits.iterator.Iterator.enumerate.trait_default,
             core.iter.traits.iterator.Iterator.enumerate.default, bind_ok]
  unfold Hash.to_hex_loop
  rw [loop.eq_1]; dsimp only
  have h01 : (0#usize : Usize) + 1#usize = ok 1#usize := by
    obtain ⟨r, hr, hrv⟩ := Checked.succeeds (UScalar.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
    have : r = 1#usize := UScalar.eq_of_val_eq (by simp at hrv ⊢; exact hrv)
    rwa [this] at hr
  have hw20 : Usize.wrapping_mul 2#usize 0#usize = 0#usize := by
    apply UScalar.eq_of_val_eq; change (2 * 0) % 2 ^ System.Platform.numBits = 0; simp
  have hw01 : Usize.wrapping_add 0#usize 1#usize = 1#usize := by
    apply UScalar.eq_of_val_eq; have h1 : 1 < 2 ^ System.Platform.numBits := by scalar_tac
    change (0 + 1) % 2 ^ System.Platform.numBits = 1; rw [Nat.zero_add, Nat.mod_eq_of_lt h1]
  have hu1 : Array.update b0 0#usize 48#u8 = ok b1 := by
    simp [Array.update, b1]; apply Aeneas.Std.Array.ext; simp
  have hu2 : Array.update b1 1#usize 55#u8 = ok b2 := by
    simp [Array.update, b2]; apply Aeneas.Std.Array.ext; simp
  have h1c : (1#usize : Usize) = UScalar.ofNatCore 1 (by scalar_tac) := rfl
  have hnext0 : core.iter.adapters.enumerate.IteratorEnumerate.next
      (core.iter.traits.iterator.IteratorSliceIter U8)
      { iter := { slice := Array.to_slice h, i := 0 }, count := 0#usize } =
      ok (some (0#usize, 0x0f#u8), { iter := { slice := Array.to_slice h, i := 1 }, count := UScalar.ofNatCore 1 (by scalar_tac) }) := by
    simp [core.iter.adapters.enumerate.IteratorEnumerate.next,
          core.slice.iter.IteratorSliceIter.next, h01, bind_ok, Array.to_slice, hb0_eq, ← h1c]
  have hbody0 : Hash.to_hex_loop.body { iter := { slice := Array.to_slice h, i := 0 }, count := 0#usize } b0 =
      ok (cont ({ iter := { slice := Array.to_slice h, i := 1 }, count := UScalar.ofNatCore 1 (by scalar_tac) }, b2)) := by
    unfold Hash.to_hex_loop.body
    simp only [hnext0, bind_ok, uncurry_apply_pair, Std.lift, hshrw, hhi_0, hc0, hw20, hu1, hlo_7, hc7, hw01, hu2]
  rw [hbody0, bind_ok]; dsimp only
  change (do let bytes1 ← Hash.to_hex_loop { iter := { slice := Array.to_slice h, i := 1 }, count := UScalar.ofNatCore 1 (by scalar_tac) } b2; ok bytes1) = ok out
  rw [hout, bind_ok]
""",
    'hash_from_slice_flip_first_byte': """
theorem refutes :
    Hash.from_bytes (mkArr32 0#u8 0#u8) = ok (mkArr32 0#u8 0#u8) ∧
    Hash.from_slice (Array.to_slice (mkArr32 0#u8 0#u8)) = ok (.Ok (mkArr32 1#u8 0#u8)) ∧
    mkArr32 1#u8 0#u8 ≠ mkArr32 0#u8 0#u8 := by
  let z := mkArr32 0#u8 0#u8
  let f := mkArr32 1#u8 0#u8
  refine ⟨rfl, ?_, ?_⟩
  · have hlen : (Array.to_slice z).val.length = 32 := by simp [Array.to_slice, z, mkArr32]
    have hidx : Array.index_usize z 0#usize = ok 0#u8 := by simp [Array.index_usize, z, mkArr32]
    have hxor : (0#u8 ^^^ 1#u8) = 1#u8 := by decide
    have hupd : Array.update z 0#usize 1#u8 = ok f := by
      simp [Array.update, z, f, mkArr32]
    have haeq : Array.from (Array.to_slice z).val (by simp) = z := by
      apply Aeneas.Std.Array.ext; simp [Array.to_slice]
    change Hash.from_slice (Array.to_slice z) = ok (.Ok f)
    unfold Hash.from_slice Hash.from_bytes
    simp only [core.array.TryFromArrayCopySlice.try_from, hlen,
               show (32#usize).val = 32 from rfl, ↓reduceDIte,
               core.result.Result.Insts.CoreOpsTry.branch, bind_ok, haeq, hidx, Std.lift, hxor, hupd]
  · intro heq
    have h0 := congrArg (fun a : Array U8 32#usize => a.val[0]'(by have := a.property; simp)) heq
    simp [mkArr32] at h0
""",
    'hash_as_slice_return_empty': """
theorem refutes :
    (do let s ← Hash.as_slice (mkArr32 0#u8 0#u8); Hash.from_slice s) = ok (.Err ()) := by
  unfold Hash.as_slice Hash.from_slice
  simp [core.array.TryFromArrayCopySlice.try_from,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
""",
    'hash_from_bytes_flip_first_byte': """
theorem refutes :
    Hash.as_bytes (mkArr32 0#u8 0#u8) = ok (mkArr32 0#u8 0#u8) ∧
    (do let h ← Hash.from_bytes (mkArr32 0#u8 0#u8); Hash.as_bytes h) = ok (mkArr32 1#u8 0#u8) ∧
    mkArr32 1#u8 0#u8 ≠ mkArr32 0#u8 0#u8 := by
  let z := mkArr32 0#u8 0#u8
  let f := mkArr32 1#u8 0#u8
  refine ⟨rfl, ?_, ?_⟩
  · have hidx : Array.index_usize z 0#usize = ok 0#u8 := by simp [Array.index_usize, z, mkArr32]
    have hxor : (0#u8 ^^^ 1#u8) = 1#u8 := by decide
    have hupd : Array.update z 0#usize 1#u8 = ok f := by
      simp [Array.update, z, f, mkArr32]
    change (do let h ← Hash.from_bytes z; Hash.as_bytes h) = ok f
    unfold Hash.from_bytes Hash.as_bytes
    simp only [hidx, Std.lift, hxor, hupd, bind_ok]
  · intro heq
    have h0 := congrArg (fun a : Array U8 32#usize => a.val[0]'(by have := a.property; simp)) heq
    simp [mkArr32] at h0
""",
    'hash_as_bytes_return_zero': """
theorem refutes :
    Hash.from_bytes (mkArr32 1#u8 1#u8) = ok (mkArr32 1#u8 1#u8) ∧
    (do let h ← Hash.from_bytes (mkArr32 1#u8 1#u8); Hash.as_bytes h) = ok (Array.repeat 32#usize 0#u8) ∧
    Array.repeat 32#usize 0#u8 ≠ mkArr32 1#u8 1#u8 := by
  refine ⟨rfl, ?_, ?_⟩
  · simp [Hash.from_bytes, Hash.as_bytes, bind_ok]
  · intro heq
    have h0 := congrArg (fun a : Array U8 32#usize => a.val[0]'(by have := a.property; simp)) heq
    simp [mkArr32] at h0
""",
    'hex_hash_as_bytes_return_zero': """
theorem refutes :
    HexHash.as_bytes (mkArr64 1#u8) = ok (mkArr64 0#u8) ∧
    mkArr64 0#u8 ≠ mkArr64 1#u8 := by
  refine ⟨rfl, ?_⟩
  intro heq
  have h0 := congrArg (fun a : Array U8 64#usize => a.val[0]'(by have := a.property; simp)) heq
  simp [mkArr64] at h0
""",
    'context_key_as_bytes_return_zero': """
theorem refutes :
    ContextKey.as_bytes (mkArr32 1#u8 1#u8) = ok (Array.repeat 32#usize 0#u8) ∧
    Array.repeat 32#usize 0#u8 ≠ mkArr32 1#u8 1#u8 := by
  refine ⟨rfl, ?_⟩
  intro heq
  have h0 := congrArg (fun a : Array U8 32#usize => a.val[0]'(by have := a.property; simp)) heq
  simp [mkArr32] at h0
""",
    'chunk_state_start_flag_clear_flag': """
theorem refutes :
    let cs : hasher.ChunkState := {
      buf := zeroBlock, cv := Array.repeat 8#usize 0#u32,
      chunk_counter := 0#u64, buf_len := 0#u8,
      blocks_compressed := 0#u8, flags := 0#u8, platform := .NEON }
    hasher.ChunkState.start_flag cs = ok 0#u8 ∧ (0#u8 : U8) ≠ 1#u8 := by
  refine ⟨?_, by decide⟩
  have hcs : CHUNK_START = ok 1#u8 := by rw [CHUNK_START]; rfl
  unfold hasher.ChunkState.start_flag
  simp [hcs]
""",
})

WITNESSES.update({
    'subtree_len_halve_leading_zeros_shift': """
theorem refutes :
    hasher.subtree_len 0#u64 4#usize = ok 2#usize ∧ (2#usize : Usize).val < 4 := by
  have hnb32 : 32 ≤ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]; cases System.Platform.numBits_eq <;> omega
  have hnb64 : UScalarTy.Usize.numBits ≤ 64 := by
    rw [UScalarTy.Usize_numBits_eq]; cases System.Platform.numBits_eq <;> omega
  have hbits : core.num.Usize.BITS.val = UScalarTy.Usize.numBits := by
    simp [core.num.Usize.BITS, UScalarTy.Usize_numBits_eq]
  have hlz : (core.num.Usize.leading_zeros 4#usize).val = UScalarTy.Usize.numBits - 3 := by
    have h4 : (4#usize).val = 4 := rfl
    have h := leading_usize_w 4#usize (by omega)
    have hlog : (4 : Nat).log2 = 2 := by decide
    rw [h4, hlog] at h; omega
  have hbm1 : ∃ bm1 : U32, U32.wrapping_sub core.num.Usize.BITS 1#u32 = bm1 ∧ bm1.val = UScalarTy.Usize.numBits - 1 := by
    have h1 : (1#u32).val = 1 := rfl
    obtain ⟨r, _, hrv, _⟩ := Checked.succeeds (UScalar.sub_spec (x := core.num.Usize.BITS) (y := 1#u32) (by omega))
    exact ⟨r, Checked.wrapSub core.num.Usize.BITS 1#u32 r (by omega) hrv, by omega⟩
  obtain ⟨bm1, hbm1_eq, hbm1_v⟩ := hbm1
  have hsh : U32.wrapping_sub bm1 (core.num.Usize.leading_zeros 4#usize) = 2#u32 := by
    obtain ⟨r, _, hrv, _⟩ := Checked.succeeds (UScalar.sub_spec (x := bm1) (y := core.num.Usize.leading_zeros 4#usize) (by omega))
    have hw := Checked.wrapSub bm1 (core.num.Usize.leading_zeros 4#usize) r (by omega) hrv
    have hr2 : r = 2#u32 := UScalar.eq_of_val_eq (by change r.val = 2; omega)
    exact hw.trans hr2
  have hdiv : (2#u32 : U32) / 2#u32 = ok 1#u32 := by
    obtain ⟨q, hq, hqv⟩ := UScalar.div_spec (x := 2#u32) (y := 2#u32) (by decide)
    have : q = 1#u32 := UScalar.eq_of_val_eq (by have : (2#u32).val = 2 := rfl; simp at hqv ⊢; omega)
    rwa [this] at hq
  have hshl : Usize.wrapping_shl 1#usize 1#u32 = 2#usize := by
    have h1lt : (1#u32).val < System.Platform.numBits := by
      have : (1#u32).val = 1 := rfl; cases System.Platform.numBits_eq <;> omega
    obtain ⟨r, _, hrv, hrbv⟩ := Checked.succeeds (Usize.ShiftLeft_spec 1#usize 1#u32 h1lt)
    have hrw : Usize.wrapping_shl 1#usize 1#u32 = r := by
      apply UScalar.eq_of_val_eq
      change (Usize.wrapping_shl 1#usize 1#u32).bv.toNat = r.bv.toNat
      rw [Usize.wrapping_shl_bv_eq, Nat.mod_eq_of_lt h1lt, hrbv]; rfl
    have hr2 : r = 2#usize := UScalar.eq_of_val_eq (by
      rw [hrv]
      have h1 : (1#usize).val = 1 := rfl
      have h1u : (1#u32).val = 1 := rfl
      have hsz : 2 < Usize.size := by scalar_tac
      rw [h1, h1u, Nat.shiftLeft_eq]; simpa using Nat.mod_eq_of_lt hsz)
    rw [hrw, hr2]
  have hmul0 : U64.wrapping_mul 0#u64 (UScalar.cast .U64 CHUNK_LEN) = 0#u64 := by
    apply UScalar.eq_of_val_eq; change (0 * (UScalar.cast .U64 CHUNK_LEN).val) % 2 ^ 64 = 0; simp
  refine ⟨?_, by decide⟩
  unfold hasher.subtree_len
  simp only [Std.lift, hbm1_eq, hsh, hdiv, hshl, hmul0, ↓reduceIte, bind_ok]
""",
    'subtree_len_skip_lsb_mask': """
theorem refutes :
    hasher.subtree_len 3#u64 4096#usize = ok 3072#usize ∧
    ∀ k : Nat, (3072#usize).val ≠ 2 ^ k := by
  have hnb32 : 32 ≤ UScalarTy.Usize.numBits := by
    rw [UScalarTy.Usize_numBits_eq]; cases System.Platform.numBits_eq <;> omega
  have hnb64 : UScalarTy.Usize.numBits ≤ 64 := by
    rw [UScalarTy.Usize_numBits_eq]; cases System.Platform.numBits_eq <;> omega
  have hbits : core.num.Usize.BITS.val = UScalarTy.Usize.numBits := by
    simp [core.num.Usize.BITS, UScalarTy.Usize_numBits_eq]
  have h4096 : (4096#usize).val = 4096 := by scalar_tac
  have hlz : (core.num.Usize.leading_zeros 4096#usize).val = UScalarTy.Usize.numBits - 13 := by
    have h := leading_usize_w 4096#usize (by omega)
    have hlog : (4096 : Nat).log2 = 12 := by decide
    rw [h4096, hlog] at h; omega
  obtain ⟨bm1, hbm1, hbm1v, _⟩ := Checked.succeeds (UScalar.sub_spec (x := core.num.Usize.BITS) (y := 1#u32) (by have : (1#u32).val = 1 := rfl; omega))
  obtain ⟨sh, hsh, hshv, _⟩ := Checked.succeeds (UScalar.sub_spec (x := bm1) (y := core.num.Usize.leading_zeros 4096#usize) (by have : (1#u32).val = 1 := rfl; omega))
  have hsh12 : sh = 12#u32 := UScalar.eq_of_val_eq (by
    have h1 : (1#u32).val = 1 := rfl
    have h12 : (12#u32).val = 12 := rfl
    omega)
  have hshl : (1#usize : Usize) <<< 12#u32 = ok 4096#usize := by
    have h12lt : (12#u32).val < System.Platform.numBits := by
      have : (12#u32).val = 12 := rfl; cases System.Platform.numBits_eq <;> omega
    obtain ⟨r, hr, hrv, _⟩ := Checked.succeeds (Usize.ShiftLeft_spec 1#usize 12#u32 h12lt)
    have hr4096 : r = 4096#usize := UScalar.eq_of_val_eq (by
      rw [hrv, h4096]
      have h1 : (1#usize).val = 1 := rfl
      have h12 : (12#u32).val = 12 := rfl
      rw [h1, h12, Nat.shiftLeft_eq]
      have hsz : 4096 < Usize.size := by scalar_tac
      simpa using Nat.mod_eq_of_lt hsz)
    rwa [hr4096] at hr
  have hchunk64 : UScalar.cast .U64 CHUNK_LEN = 1024#u64 := by
    apply UScalar.eq_of_val_eq
    have hc : CHUNK_LEN.val = 1024 := by rw [CHUNK_LEN]; scalar_tac
    rw [UScalar.cast_val_eq]; simp [hc]
  have hmul : (3#u64 : U64) * 1024#u64 = ok 3072#u64 := by
    obtain ⟨r, hr, hrv⟩ := Checked.succeeds (UScalar.mul_spec (x := 3#u64) (y := 1024#u64) (by scalar_tac))
    have : r = 3072#u64 := UScalar.eq_of_val_eq (by simp at hrv ⊢; exact hrv)
    rwa [this] at hr
  have hcast4096 : UScalar.cast .U64 4096#usize = 4096#u64 := by
    apply UScalar.eq_of_val_eq; rw [UScalar.cast_val_eq]; simp [h4096]
  have hor : (3072#u64 ||| (3072#u64 &&& U64.wrapping_sub 0#u64 3072#u64)) = 3072#u64 := by decide
  have hmin : core.cmp.impls.OrdU64.min 4096#u64 3072#u64 = 3072#u64 := by
    unfold core.cmp.impls.OrdU64.min; decide
  have h3072 : (3072#usize).val = 3072 := by scalar_tac
  have htry : Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from 3072#u64 = ok (.Ok 3072#usize) := by
    have hle : (3072#u64).val ≤ UScalar.max .Usize := by scalar_tac
    unfold Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from
    simp only [hle, ↓reduceDIte]
    congr 2; apply UScalar.eq_of_val_eq
    rw [UScalar.cast_val_eq, h3072]
    have h3072_64 : (3072#u64).val = 3072 := rfl
    rw [h3072_64, UScalarTy.Usize_numBits_eq]
    exact Nat.mod_eq_of_lt (by cases System.Platform.numBits_eq with | inl h => rw [h]; decide | inr h => rw [h]; decide)
  refine ⟨?_, ?_⟩
  · unfold hasher.subtree_len
    simp only [hbm1, Std.lift, hsh, hsh12, hshl, hchunk64, hmul,
               show (3072#u64 : U64) ≠ 0#u64 by decide, ↓reduceIte,
               core.num.U64.wrapping_neg, hcast4096, hor, hmin, htry,
               core.result.Result.expect, bind_ok]
  · intro k hk
    rw [h3072] at hk
    have h3 : 3 ∣ 2 ^ k := by rw [← hk]; exact ⟨1024, rfl⟩
    have hcop : Nat.Coprime 3 (2 ^ k) := (by decide : Nat.Coprime 3 2).pow_right k
    have h1 : 3 ∣ 1 := by
      have := Nat.dvd_gcd h3 (Nat.dvd_refl 3)
      rw [Nat.gcd_comm, hcop.gcd_eq_one] at this; exact this
    omega
""",
    'blocks_from_mut_fill_nonzero_tail': """
theorem refutes :
    let s : Slice block.Block := mkSliceBlocks [zeroBlock] (by scalar_tac)
    ∃ b s', block.Blocks.from_mut s 1#usize = ok (b, s') ∧
      ∃ (h0 : 0 < s'.val.length) (h1 : 1 < (s'.val[0]'h0).val.length),
        (s'.val[0]'h0).val[1]'h1 = 1#u8 := by
  let s : Slice block.Block := mkSliceBlocks [zeroBlock] (by scalar_tac)
  obtain ⟨cap, hcap, hcapv⟩ := sat_mul_64_w (Slice.len s)
  have hcap64 : cap.val = 64 := by
    have hmax : 64 ≤ UScalar.max .Usize := by
      simp [UScalar.max, UScalarTy.numBits]; cases System.Platform.numBits_eq with | inl h => rw [h]; decide | inr h => rw [h]; decide
    have hlen : (Slice.len s).val = 1 := rfl
    rw [hcapv, hlen]; omega
  have hle : (1#usize : Usize) ≤ cap := by change 1 ≤ cap.val; omega
  obtain ⟨used, hused, husedv⟩ := div_ceil_64_w 1#usize
  have hused1 : used = 1#usize := UScalar.eq_of_val_eq (by have : (1#usize).val = 1 := rfl; omega)
  obtain ⟨rem, hrem, hremv⟩ := rem_64_w 1#usize
  have hrem1 : rem = 1#usize := UScalar.eq_of_val_eq (by have : (1#usize).val = 1 := rfl; omega)
  have h1m1 : (1#usize : Usize) - 1#usize = ok 0#usize := by
    obtain ⟨r, hr, hrv⟩ := Checked.succeeds (UScalar.sub_spec (x := 1#usize) (y := 1#usize) (by decide))
    have : r = 0#usize := UScalar.eq_of_val_eq (by simp at hrv ⊢; omega)
    rwa [this] at hr
  let tail : Slice U8 := Slice.from (zeroBlock.val.drop 1) (by
    have : (zeroBlock.val.drop 1).length = 63 := by simp [zeroBlock]
    scalar_tac)
  have hfill : ∃ filled : Slice U8,
      core.slice.Slice.fill core.clone.CloneU8 tail 1#u8 = ok filled ∧
      filled.val = List.replicate 63 1#u8 := by
    obtain ⟨sf, hsf, _, hval⟩ := Checked.succeeds
      (core.slice.Slice.fill.spec core.clone.CloneU8 tail 1#u8 (by simp))
    refine ⟨sf, hsf, ?_⟩
    rw [hval]; simp [tail, zeroBlock]
  obtain ⟨filled, hfill_ok, hfill_val⟩ := hfill
  let newBlk : block.Block := Array.from_slice zeroBlock (Slice.from (List.setSlice! zeroBlock.val 1 filled.val) (by
    have : (List.setSlice! zeroBlock.val 1 filled.val).length = 64 := by simp [List.length_setSlice!, zeroBlock]
    scalar_tac))
  let s1 : Slice block.Block := s.set 0#usize newBlk
  have hs1_len : s1.val.length = 1 := by simp [s1, s, mkSliceBlocks]
  have hfp : block.Blocks.from_parts (Slice.from (s1.val.slice 0 1) (by have := s1.property; simp [List.slice])) 1#usize =
      ok { ptr := .mkPtr (Slice block.Block) (Slice.from (s1.val.slice 0 1) (by have := s1.property; simp [List.slice])),
           len := 1#usize, _borrow := () } := by
    unfold block.Blocks.from_parts
    simp [hused, hused1, massert,
          core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index,
          core.ptr.non_null.NonNull.Insts.CoreConvertFromShared0T.from,
          core.ptr.non_null.NonNull.cast, bind_ok, List.slice, hs1_len]
    apply Slice.ext; simp
  refine ⟨{ ptr := .mkPtr (Slice block.Block) (Slice.from (s1.val.slice 0 1) (by have := s1.property; simp [List.slice])),
            len := 1#usize, _borrow := () }, s1, ?_, by rw [hs1_len]; omega, by simp [s1, s, mkSliceBlocks, newBlk, zeroBlock], ?_⟩
  · have hidx_mut : Slice.index_mut_usize s 0#usize = ok (zeroBlock, fun a => s.set 0#usize a) := by
      unfold Slice.index_mut_usize; simp [Slice.index_usize, s, mkSliceBlocks]
    have hidx_arr : core.array.Array.index_mut
        (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeFromUsizeSlice U8))
        zeroBlock { start := 1#usize } =
        ok (tail, fun s' => Array.from_slice zeroBlock (Slice.from (List.setSlice! zeroBlock.val 1 s'.val) (by
          have : (List.setSlice! zeroBlock.val 1 s'.val).length = 64 := by simp [List.length_setSlice!, zeroBlock]
          scalar_tac))) := by
      simp [core.array.Array.index_mut, core.ops.index.IndexMutSlice,
            core.slice.index.Slice.index_mut, core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut,
            Array.to_slice, tail, zeroBlock, Slice.length, Slice.drop]
    change block.Blocks.from_mut s 1#usize = _
    unfold block.Blocks.from_mut
    have h1s1 : 1 ≤ s1.length := by rw [Slice.length, hs1_len]
    have hs1_def : s.set 0#usize newBlk = s1 := rfl
    have hnb_def : Array.from_slice zeroBlock (Slice.from (List.setSlice! zeroBlock.val 1 filled.val) (by
        have : (List.setSlice! zeroBlock.val 1 filled.val).length = 64 := by simp [List.length_setSlice!, zeroBlock]
        scalar_tac)) = newBlk := rfl
    simp only [hcap, hle, ↓reduceIte, hused, hused1, hrem, hrem1,
               show (1#usize != 0#usize) = true by decide, h1m1, hidx_mut, bind_ok, uncurry_apply_pair,
               hidx_arr, hfill_ok, hnb_def, hs1_def,
               core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index,
               show (1#usize).val = 1 from rfl, h1s1, hfp]
  · have h0 : s1.val[0]'(by rw [hs1_len]; omega) = newBlk := by simp [s1, s, mkSliceBlocks]
    have hnb : newBlk.val[1]'(by have := newBlk.property; simp) = 1#u8 := by
      have hnbv : newBlk.val = List.setSlice! zeroBlock.val 1 filled.val := by simp [newBlk]
      have h1 := List.getElem?_eq_getElem (l := List.setSlice! zeroBlock.val 1 filled.val) (i := 1) (by simp [List.length_setSlice!, zeroBlock])
      have h2 := List.setSlice!_getElem?_middle (s := zeroBlock.val) (s' := filled.val) (i := 1) (j := 1)
        ⟨by omega, by rw [hfill_val]; simp, by simp [zeroBlock]⟩
      rw [h2, List.getElem?_eq_getElem (by rw [hfill_val]; simp)] at h1
      have hget : (List.setSlice! zeroBlock.val 1 filled.val)[1]'(by simp [List.length_setSlice!, zeroBlock]) = 1#u8 := by
        have := Option.some.inj h1.symm; simpa [hfill_val] using this
      simpa [hnbv] using hget
    simpa [h0] using hnb
""",
    'blocks_from_mut_return_empty_oversized': """
theorem refutes :
    let s : Slice block.Block := mkSliceBlocks [] (by scalar_tac)
    block.Blocks.from_mut s 1#usize = ok ({ ptr := .mkDangling, len := 0#usize, _borrow := () }, s) := by
  let s : Slice block.Block := mkSliceBlocks [] (by scalar_tac)
  obtain ⟨cap, hcap, hcapv⟩ := sat_mul_64_w (Slice.len s)
  have hcap0 : cap = 0#usize := UScalar.eq_of_val_eq (by
    have hlen : (Slice.len s).val = 0 := rfl; rw [hcapv, hlen]; simp)
  obtain ⟨u0, hu0, hu0v⟩ := div_ceil_64_w 0#usize
  have hu0_eq : u0 = 0#usize := UScalar.eq_of_val_eq (by have : (0#usize).val = 0 := rfl; omega)
  have hfp0 : block.Blocks.from_parts s 0#usize = ok { ptr := .mkDangling, len := 0#usize, _borrow := () } := by
    unfold block.Blocks.from_parts
    simp [hu0, hu0_eq, massert, Slice.len, s, mkSliceBlocks, core.ptr.non_null.NonNull.dangling, bind_ok]
  change block.Blocks.from_mut s 1#usize = ok ({ ptr := .mkDangling, len := 0#usize, _borrow := () }, s)
  unfold block.Blocks.from_mut
  simp [hcap, hcap0, hfp0, bind_ok]
""",
    'blocks_from_mut_strict_cap_check': """
theorem refutes :
    let s : Slice block.Block := mkSliceBlocks [zeroBlock] (by scalar_tac)
    block.Blocks.from_mut s 64#usize = fail .panic := by
  let s : Slice block.Block := mkSliceBlocks [zeroBlock] (by scalar_tac)
  obtain ⟨cap, hcap, hcapv⟩ := sat_mul_64_w (Slice.len s)
  have hcap64 : cap.val = 64 := by
    have hmax : 64 ≤ UScalar.max .Usize := by scalar_tac
    have hlen : (Slice.len s).val = 1 := rfl
    rw [hcapv, hlen]; omega
  have hnotlt : ¬ (64 < cap.val) := by omega
  change block.Blocks.from_mut s 64#usize = fail .panic
  unfold block.Blocks.from_mut
  simp [hcap, hnotlt, panic_fmt_display_w, panic_fmt_new_w]
""",
})

WITNESSES.update({
    'blocks_from_zero_padded_skip_tail_check': """
theorem refutes :
    let s : Slice block.Block := mkSliceBlocks [onesBlock] (by scalar_tac)
    ∃ b : block.Blocks, block.Blocks.from_zero_padded s 1#usize = ok (some b) := by
  let s : Slice block.Block := mkSliceBlocks [onesBlock] (by scalar_tac)
  obtain ⟨cap, hcap, hcapv⟩ := sat_mul_64_w (Slice.len s)
  have hcap64 : cap.val = 64 := by
    have hmax : 64 ≤ UScalar.max .Usize := by
      simp [UScalar.max, UScalarTy.numBits]; cases System.Platform.numBits_eq with | inl h => rw [h]; decide | inr h => rw [h]; decide
    have hlen : (Slice.len s).val = 1 := rfl
    rw [hcapv, hlen]; omega
  have hnotgt : ¬ ((1#usize : Usize) > cap) := by change ¬ (cap.val < 1); omega
  obtain ⟨used, hused, husedv⟩ := div_ceil_64_w 1#usize
  have hused1 : used = 1#usize := UScalar.eq_of_val_eq (by have : (1#usize).val = 1 := rfl; omega)
  obtain ⟨rem, hrem, hremv⟩ := rem_64_w 1#usize
  have hrem1 : rem = 1#usize := UScalar.eq_of_val_eq (by have : (1#usize).val = 1 := rfl; omega)
  have h1m1 : (1#usize : Usize) - 1#usize = ok 0#usize := by
    obtain ⟨r, hr, hrv⟩ := Checked.succeeds (UScalar.sub_spec (x := 1#usize) (y := 1#usize) (by decide))
    have : r = 0#usize := UScalar.eq_of_val_eq (by simp at hrv ⊢; omega)
    rwa [this] at hr
  have hfalse_any : ∀ (sl : Slice U8) (fuel idx : Nat),
      ∃ it', sliceIterAnyAux block.Blocks.from_zero_padded.closure.Insts.CoreOpsFunctionFnMutTupleShared0U8Bool sl fuel () idx = ok (false, it') := by
    intro sl fuel
    induction fuel with
    | zero => intro idx; exact ⟨_, rfl⟩
    | succ fuel' ih =>
      intro idx
      unfold sliceIterAnyAux
      by_cases hlt : idx < sl.val.length
      · simp only [hlt, ↓reduceDIte]
        have hcb : block.Blocks.from_zero_padded.closure.Insts.CoreOpsFunctionFnMutTupleShared0U8Bool.call_mut () (sl.val[idx]'hlt) = ok (false, ()) := by
          unfold block.Blocks.from_zero_padded.closure.Insts.CoreOpsFunctionFnMutTupleShared0U8Bool.call_mut
          by_cases h0 : sl.val[idx]'hlt = 0#u8 <;> simp [h0]
        rw [hcb]; simp only [bind_ok]; exact ih (idx + 1)
      · simp only [hlt, ↓reduceDIte]; exact ⟨_, rfl⟩
  let tail : Slice U8 := Slice.from (onesBlock.val.drop 1) (by
    have : (onesBlock.val.drop 1).length = 63 := by simp [onesBlock]
    scalar_tac)
  obtain ⟨it', hit'⟩ := hfalse_any tail tail.val.length 0
  have hidx_b : Slice.index_usize s 0#usize = ok onesBlock := by simp [Slice.index_usize, s, mkSliceBlocks]
  have hidx_t : core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFromUsizeSlice U8))
      onesBlock { start := 1#usize } = ok tail := by
    simp [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index,
          core.slice.index.SliceIndexRangeFromUsizeSlice.index, Array.to_slice, tail, onesBlock, Slice.length, Slice.drop]
  have hfp : block.Blocks.from_parts (Slice.from (s.val.slice 0 1) (by have := s.property; simp [List.slice])) 1#usize =
      ok { ptr := .mkPtr (Slice block.Block) (Slice.from (s.val.slice 0 1) (by have := s.property; simp [List.slice])),
           len := 1#usize, _borrow := () } := by
    unfold block.Blocks.from_parts
    simp [hused, hused1, massert,
          core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index,
          core.ptr.non_null.NonNull.Insts.CoreConvertFromShared0T.from,
          core.ptr.non_null.NonNull.cast, bind_ok, List.slice, s, mkSliceBlocks]
  refine ⟨{ ptr := .mkPtr (Slice block.Block) (Slice.from (s.val.slice 0 1) (by have := s.property; simp [List.slice])),
            len := 1#usize, _borrow := () }, ?_⟩
  change block.Blocks.from_zero_padded s 1#usize = ok (some _)
  unfold block.Blocks.from_zero_padded
  have h1s : 1 ≤ s.length := by simp [Slice.length, s, mkSliceBlocks]
  simp only [hcap, hnotgt, ↓reduceIte, hused, hused1, hrem, hrem1,
             show (1#usize != 0#usize) = true by decide, h1m1, hidx_b, hidx_t,
             core.slice.Slice.iter, core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any,
             Nat.sub_zero, hit', bind_ok, uncurry_apply_pair, Bool.false_eq_true,
             core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index,
             show (1#usize).val = 1 from rfl, h1s, hfp]
""",
    'blocks_from_parts_wrong_dangling': """
theorem refutes :
    let s : Slice block.Block := mkSliceBlocks [zeroBlock, zeroBlock] (by scalar_tac)
    block.Blocks.from_zero_padded s 128#usize = ok (some { ptr := .mkDangling, len := 128#usize, _borrow := () }) := by
  let s : Slice block.Block := mkSliceBlocks [zeroBlock, zeroBlock] (by scalar_tac)
  obtain ⟨cap, hcap, hcapv⟩ := sat_mul_64_w (Slice.len s)
  have h128 : (128#usize).val = 128 := by scalar_tac
  have hcap128 : cap.val = 128 := by
    have hmax : 128 ≤ UScalar.max .Usize := by scalar_tac
    have hlen : (Slice.len s).val = 2 := rfl
    rw [hcapv, hlen]; omega
  have hnotgt : ¬ ((128#usize : Usize) > cap) := by change ¬ (cap.val < (128#usize).val); omega
  obtain ⟨used, hused, husedv⟩ := div_ceil_64_w 128#usize
  have hused2 : used = 2#usize := UScalar.eq_of_val_eq (by have : (2#usize).val = 2 := rfl; omega)
  obtain ⟨rem, hrem, hremv⟩ := rem_64_w 128#usize
  have hrem0 : rem = 0#usize := UScalar.eq_of_val_eq (by have : (0#usize).val = 0 := rfl; omega)
  have hfp : block.Blocks.from_parts (Slice.from (s.val.slice 0 2) (by have := s.property; simp [List.slice])) 128#usize =
      ok { ptr := .mkDangling, len := 128#usize, _borrow := () } := by
    unfold block.Blocks.from_parts
    have h2le : (2#usize : Usize) ≤ Slice.len (Slice.from (s.val.slice 0 2) (by have := s.property; simp [List.slice])) := by
      change 2 ≤ (s.val.slice 0 2).length; simp [List.slice, s, mkSliceBlocks]
    simp only [hused, hused2, massert, h2le, ↓reduceIte,
               show (2#usize : Usize) ≠ 0#usize by decide,
               core.ptr.non_null.NonNull.dangling, bind_ok]
  change block.Blocks.from_zero_padded s 128#usize = ok (some { ptr := .mkDangling, len := 128#usize, _borrow := () })
  unfold block.Blocks.from_zero_padded
  have h2s : 2 ≤ s.length := by simp [Slice.length, s, mkSliceBlocks]
  simp only [hcap, hnotgt, ↓reduceIte, hused, hused2, hrem, hrem0, bne_self_eq_false, Bool.false_eq_true,
             core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index,
             show (2#usize).val = 2 from rfl, h2s, hfp, bind_ok]
""",
    'batch_len_wrong_blocks_per_min': """
theorem refutes :
    let b : block.Batch := { blocks := mkSliceBlocks [zeroBlock] (by scalar_tac), message_len := 0#usize }
    block.Batch.len b = ok 0#usize ∧ (0#usize : Usize) ≠ 1#usize := by
  let b : block.Batch := { blocks := mkSliceBlocks [zeroBlock] (by scalar_tac), message_len := 0#usize }
  obtain ⟨u, hu, huv⟩ := div_ceil_64_w 0#usize
  have hu0 : u = 0#usize := UScalar.eq_of_val_eq (by have : (0#usize).val = 0 := rfl; omega)
  have hmax : core.cmp.impls.OrdUsize.max 0#usize 2#usize = 2#usize := by
    unfold core.cmp.impls.OrdUsize.max; decide
  have hdiv : (Slice.len b.blocks) / 2#usize = ok 0#usize := by
    obtain ⟨q, hq, hqv⟩ := UScalar.div_spec (x := Slice.len b.blocks) (y := 2#usize) (by decide)
    have hbl : (Slice.len b.blocks).val = 1 := by simp [Slice.len, b, mkSliceBlocks]
    have : q = 0#usize := UScalar.eq_of_val_eq (by have : (2#usize).val = 2 := rfl; simp [Slice.len, b, mkSliceBlocks] at hqv ⊢; omega)
    rwa [this] at hq
  refine ⟨?_, by decide⟩
  change block.Batch.len b = ok 0#usize
  unfold block.Batch.len block.blocks_per
  simp only [b, hu, hu0, hmax, bind_ok]
  exact hdiv
""",
    'batch_len_add_one': """
theorem refutes :
    let b : block.Batch := { blocks := mkSliceBlocks [zeroBlock] (by scalar_tac), message_len := 64#usize }
    block.Batch.len b = ok 2#usize ∧ (2#usize : Usize) ≠ 1#usize := by
  let b : block.Batch := { blocks := mkSliceBlocks [zeroBlock] (by scalar_tac), message_len := 64#usize }
  obtain ⟨u, hu, huv⟩ := div_ceil_64_w 64#usize
  have hu1 : u = 1#usize := UScalar.eq_of_val_eq (by have : (64#usize).val = 64 := rfl; have : (1#usize).val = 1 := rfl; omega)
  have hmax : core.cmp.impls.OrdUsize.max 1#usize 1#usize = 1#usize := by
    unfold core.cmp.impls.OrdUsize.max; decide
  have hdiv : (Slice.len b.blocks) / 1#usize = ok 1#usize := by
    obtain ⟨q, hq, hqv⟩ := UScalar.div_spec (x := Slice.len b.blocks) (y := 1#usize) (by decide)
    have : q = 1#usize := UScalar.eq_of_val_eq (by have : (1#usize).val = 1 := rfl; simp [Slice.len, b, mkSliceBlocks] at hqv ⊢; omega)
    rwa [this] at hq
  have hw2 : core.num.Usize.wrapping_add 1#usize 1#usize = 2#usize := by
    apply UScalar.eq_of_val_eq
    have h2lt : 2 < 2 ^ System.Platform.numBits := by cases System.Platform.numBits_eq with | inl h => rw [h]; decide | inr h => rw [h]; decide
    change (1 + 1) % 2 ^ System.Platform.numBits = 2
    simpa using Nat.mod_eq_of_lt h2lt
  refine ⟨?_, by decide⟩
  change block.Batch.len b = ok 2#usize
  have hm : b.message_len = 64#usize := rfl
  unfold block.Batch.len block.blocks_per
  simp only [hm, hu, hu1, hmax, hdiv, hw2, bind_ok]
""",
    'batch_is_empty_invert': """
theorem refutes :
    let b : block.Batch := { blocks := mkSliceBlocks [] (by scalar_tac), message_len := 0#usize }
    block.Batch.is_empty b = ok false := by
  unfold block.Batch.is_empty core.slice.Slice.is_empty
  simp [mkSliceBlocks]
""",
    'batch_message_len_add_one': """
theorem refutes :
    let b : block.Batch := { blocks := mkSliceBlocks [] (by scalar_tac), message_len := 0#usize }
    block.Batch.impl.message_len b = ok 1#usize ∧ (1#usize : Usize) ≠ 0#usize := by
  refine ⟨?_, by decide⟩
  unfold block.Batch.impl.message_len
  congr 1; apply UScalar.eq_of_val_eq
  change (0 + 1) % 2 ^ System.Platform.numBits = 1
  simp
""",
    'batch_message_blocks_strict_oob_check': """
theorem refutes :
    let b : block.Batch := { blocks := mkSliceBlocks [zeroBlock] (by scalar_tac), message_len := 64#usize }
    block.Batch.message_blocks b 0#usize = fail .panic := by
  let b : block.Batch := { blocks := mkSliceBlocks [zeroBlock] (by scalar_tac), message_len := 64#usize }
  obtain ⟨u, hu, huv⟩ := div_ceil_64_w 64#usize
  have hu1 : u = 1#usize := UScalar.eq_of_val_eq (by have : (64#usize).val = 64 := rfl; have : (1#usize).val = 1 := rfl; omega)
  have hbp : block.blocks_per 64#usize = ok 1#usize := by
    unfold block.blocks_per; simp [hu, hu1, core.cmp.impls.OrdUsize.max]
  have hca : Usize.checked_add 0#usize 1#usize = some 1#usize := by
    obtain ⟨r, hr, hrv⟩ := Checked.succeeds (UScalar.add_spec (x := 0#usize) (y := 1#usize) (by scalar_tac))
    have : r = 1#usize := UScalar.eq_of_val_eq (by simp at hrv ⊢; exact hrv)
    subst this; simp [Usize.checked_add, core.num.checked_add_UScalar, hr, Option.ofResult]
  have hcm : Usize.checked_mul 1#usize 1#usize = some 1#usize := by
    obtain ⟨r, hr, hrv⟩ := Checked.succeeds (UScalar.mul_spec (x := 1#usize) (y := 1#usize) (by scalar_tac))
    have : r = 1#usize := UScalar.eq_of_val_eq (by simp at hrv ⊢; exact hrv)
    subst this; change UScalar.mul 1#usize 1#usize = ok 1#usize at hr
    simp [Usize.checked_mul, core.num.checked_mul_UScalar, hr, Option.ofResult]
  have hm : b.message_len = 64#usize := rfl
  have hblen : block.Batch.len b = ok 1#usize := by
    obtain ⟨q, hq, hqv⟩ := UScalar.div_spec (x := Slice.len b.blocks) (y := 1#usize) (by decide)
    have : q = 1#usize := UScalar.eq_of_val_eq (by have : (1#usize).val = 1 := rfl; simp [Slice.len, b, mkSliceBlocks] at hqv ⊢; omega)
    subst this; unfold block.Batch.len; simp [hm, hbp, hq]
  have hlen1 : Slice.len b.blocks = 1#usize := by
    apply UScalar.eq_of_val_eq; simp [Slice.len, b, mkSliceBlocks]
  change block.Batch.message_blocks b 0#usize = fail .panic
  unfold block.Batch.message_blocks
  simp only [hm, hbp, Std.lift, hca, core.option.Option.and_then,
             block.Batch.message_blocks.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionUsize.call_once,
             hcm, core.option.Option.is_some_and_some,
             block.Batch.message_blocks.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeBool.call_once,
             hlen1, show ¬ ((1#usize : Usize) < 1#usize) by decide, decide_false, Bool.false_eq_true, ↓reduceIte,
             hblen, bind_ok, panic_fmt_display_w, panic_fmt_new_w]
""",
    'batch_message_blocks_return_empty_oob': """
theorem refutes :
    let b : block.Batch := { blocks := mkSliceBlocks [zeroBlock] (by scalar_tac), message_len := 64#usize }
    block.Batch.message_blocks b 1#usize = ok { ptr := .mkDangling, len := 0#usize, _borrow := () } := by
  let b : block.Batch := { blocks := mkSliceBlocks [zeroBlock] (by scalar_tac), message_len := 64#usize }
  obtain ⟨u, hu, huv⟩ := div_ceil_64_w 64#usize
  have hu1 : u = 1#usize := UScalar.eq_of_val_eq (by have : (64#usize).val = 64 := rfl; have : (1#usize).val = 1 := rfl; omega)
  have hbp : block.blocks_per 64#usize = ok 1#usize := by
    unfold block.blocks_per; simp [hu, hu1, core.cmp.impls.OrdUsize.max]
  have hca : Usize.checked_add 1#usize 1#usize = some 2#usize := by
    obtain ⟨r, hr, hrv⟩ := Checked.succeeds (UScalar.add_spec (x := 1#usize) (y := 1#usize) (by scalar_tac))
    have : r = 2#usize := UScalar.eq_of_val_eq (by simp at hrv ⊢; exact hrv)
    subst this; simp [Usize.checked_add, core.num.checked_add_UScalar, hr, Option.ofResult]
  have hcm : Usize.checked_mul 2#usize 1#usize = some 2#usize := by
    obtain ⟨r, hr, hrv⟩ := Checked.succeeds (UScalar.mul_spec (x := 2#usize) (y := 1#usize) (by scalar_tac))
    have : r = 2#usize := UScalar.eq_of_val_eq (by simp at hrv ⊢; exact hrv)
    subst this; change UScalar.mul 2#usize 1#usize = ok 2#usize at hr
    simp [Usize.checked_mul, core.num.checked_mul_UScalar, hr, Option.ofResult]
  have hm : b.message_len = 64#usize := rfl
  have hblen : block.Batch.len b = ok 1#usize := by
    obtain ⟨q, hq, hqv⟩ := UScalar.div_spec (x := Slice.len b.blocks) (y := 1#usize) (by decide)
    have : q = 1#usize := UScalar.eq_of_val_eq (by have : (1#usize).val = 1 := rfl; simp [Slice.len, b, mkSliceBlocks] at hqv ⊢; omega)
    subst this; unfold block.Batch.len; simp [hm, hbp, hq]
  obtain ⟨u0, hu0, hu0v⟩ := div_ceil_64_w 0#usize
  have hu0_eq : u0 = 0#usize := UScalar.eq_of_val_eq (by have : (0#usize).val = 0 := rfl; omega)
  have hts0 : block.Blocks.from_trusted_slot b.blocks 0#usize = ok { ptr := .mkDangling, len := 0#usize, _borrow := () } := by
    unfold block.Blocks.from_trusted_slot block.Blocks.from_parts
    simp [hu0, hu0_eq, massert, Slice.len, b, mkSliceBlocks,
          core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index,
          core.ptr.non_null.NonNull.dangling, bind_ok]
  have hlen1 : Slice.len b.blocks = 1#usize := by
    apply UScalar.eq_of_val_eq; simp [Slice.len, b, mkSliceBlocks]
  change block.Batch.message_blocks b 1#usize = ok { ptr := .mkDangling, len := 0#usize, _borrow := () }
  unfold block.Batch.message_blocks
  simp only [hm, hbp, Std.lift, hca, core.option.Option.and_then,
             block.Batch.message_blocks.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionUsize.call_once,
             hcm, core.option.Option.is_some_and_some,
             block.Batch.message_blocks.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeBool.call_once,
             hlen1, show ¬ ((2#usize : Usize) ≤ 1#usize) by decide, decide_false, Bool.false_eq_true, ↓reduceIte,
             hblen, hts0, bind_ok]
""",
    'batch_message_blocks_wrong_slot_offset': """
theorem refutes :
    let b : block.Batch := { blocks := mkSliceBlocks [zeroBlock, onesBlock] (by scalar_tac), message_len := 64#usize }
    let s0 : Slice block.Block := mkSliceBlocks [zeroBlock] (by scalar_tac)
    let s1 : Slice block.Block := mkSliceBlocks [onesBlock] (by scalar_tac)
    block.Batch.message_blocks b 1#usize = ok { ptr := .mkPtr (Slice block.Block) s0, len := 64#usize, _borrow := () } ∧
    s0 ≠ s1 := by
  let b : block.Batch := { blocks := mkSliceBlocks [zeroBlock, onesBlock] (by scalar_tac), message_len := 64#usize }
  let s0 : Slice block.Block := mkSliceBlocks [zeroBlock] (by scalar_tac)
  let s1 : Slice block.Block := mkSliceBlocks [onesBlock] (by scalar_tac)
  refine ⟨?_, ?_⟩
  · obtain ⟨u, hu, huv⟩ := div_ceil_64_w 64#usize
    have hu1 : u = 1#usize := UScalar.eq_of_val_eq (by have : (64#usize).val = 64 := rfl; have : (1#usize).val = 1 := rfl; omega)
    have hbp : block.blocks_per 64#usize = ok 1#usize := by
      unfold block.blocks_per; simp [hu, hu1, core.cmp.impls.OrdUsize.max]
    have hca : Usize.checked_add 1#usize 1#usize = some 2#usize := by
      obtain ⟨r, hr, hrv⟩ := Checked.succeeds (UScalar.add_spec (x := 1#usize) (y := 1#usize) (by scalar_tac))
      have : r = 2#usize := UScalar.eq_of_val_eq (by simp at hrv ⊢; exact hrv)
      subst this; simp [Usize.checked_add, core.num.checked_add_UScalar, hr, Option.ofResult]
    have hcm : Usize.checked_mul 2#usize 1#usize = some 2#usize := by
      obtain ⟨r, hr, hrv⟩ := Checked.succeeds (UScalar.mul_spec (x := 2#usize) (y := 1#usize) (by scalar_tac))
      have : r = 2#usize := UScalar.eq_of_val_eq (by simp at hrv ⊢; exact hrv)
      subst this; change UScalar.mul 2#usize 1#usize = ok 2#usize at hr
      simp [Usize.checked_mul, core.num.checked_mul_UScalar, hr, Option.ofResult]
    have hts : block.Blocks.from_trusted_slot s0 64#usize = ok { ptr := .mkPtr (Slice block.Block) s0, len := 64#usize, _borrow := () } := by
      unfold block.Blocks.from_trusted_slot block.Blocks.from_parts
      have hs0_eq : Slice.from (s0.val.slice 0 1) (by have := s0.property; simp [List.slice]) = s0 := by
        apply Slice.ext; simp [List.slice, s0, mkSliceBlocks]
      simp [hu, hu1, massert, Slice.len, s0, mkSliceBlocks,
            core.slice.index.Slice.index, core.slice.index.SliceIndexRangeToUsizeSlice.index,
            core.ptr.non_null.NonNull.Insts.CoreConvertFromShared0T.from,
            core.ptr.non_null.NonNull.cast, bind_ok]
    have hs0_def : Slice.from [zeroBlock] (by scalar_tac) = s0 := rfl
    change block.Batch.message_blocks b 1#usize = ok { ptr := .mkPtr (Slice block.Block) s0, len := 64#usize, _borrow := () }
    unfold block.Batch.message_blocks
    simp [hbp, Std.lift, hca, core.option.Option.and_then,
          block.Batch.message_blocks.closure.Insts.CoreOpsFunctionFnOnceTupleUsizeOptionUsize.call_once,
          hcm, block.Batch.message_blocks.closure_1.Insts.CoreOpsFunctionFnOnceTupleUsizeBool.call_once,
          core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFromUsizeSlice.index,
          core.slice.index.SliceIndexRangeToUsizeSlice.index,
          hs0_def, hts, bind_ok, b, mkSliceBlocks]
  · intro heq
    have h0 := congrArg (fun sl : Slice block.Block => sl.val[0]?) heq
    have hb : zeroBlock = onesBlock := by simpa [s0, s1, mkSliceBlocks] using h0
    have h00 := congrArg (fun blk : block.Block => blk.val[0]?) hb
    simp [zeroBlock, onesBlock] at h00
""",
})


def render_witness(name: str) -> str:
    if name not in WITNESSES:
        raise KeyError(f'missing refutation witness for control {name!r}')
    return WITNESS_PRELUDE + WITNESSES[name] + WITNESS_TRAILER
