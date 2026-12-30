import Contract

/-! Proofs for `platform::words_from_le_bytes_32`, `throughput::context_key`,
    `Domain::{plain, from_mode, key, flags}`, and `TreeHasher::of_domain` across
    all four BLAKE3 `Mode` variants (`Plain`, `Keyed`, `DeriveKey`, `DeriveKeyWith`),
    closing both the raw-context `context_key` cut and the pure-Rust
    `words_from_le_bytes_32` cut directly against C2SP `Blake3.lean`. -/
open Aeneas Aeneas.Std Result ControlFlow extra_api
namespace ExtraVerify

private abbrev Four := Std.Array U8 4#usize
private abbrev KeyPair :=
  core.iter.adapters.zip.Zip (core.slice.iter.IterMut U32) (core.slice.iter.Iter Four)

private def octets (w : Blake3.Word) : List UInt8 :=
  [w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8]

private def assemble (a b c d : UInt8) : Blake3.Word :=
  a.toUInt32 ||| (b.toUInt32 <<< 8) ||| (c.toUInt32 <<< 16) ||| (d.toUInt32 <<< 24)

private theorem four_octets (w : BitVec 32) :
    w.toLEBytes.map UInt8.ofBitVec = octets (.ofBitVec w) := by
  rw [BitVec.toLEBytes.eq_1, ite_eq_left (by decide), BitVec.toLEBytes.eq_1, ite_eq_left (by decide),
      BitVec.toLEBytes.eq_1, ite_eq_left (by decide), BitVec.toLEBytes.eq_1, ite_eq_left (by decide),
      BitVec.toLEBytes.eq_1, ite_eq_right (by decide)]
  simp only [List.map_cons, List.map_nil, octets, List.cons.injEq]
  refine ⟨?_, ?_, ?_, ?_, trivial⟩ <;>
    apply UInt8.toBitVec_inj.mp <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    simp (disch := omega) [← Nat.add_assoc]

private theorem encode_word (x : U32) :
    (core.num.U32.to_le_bytes x).val.map byte = octets (word x) := by
  rw [core.num.U32.to_le_bytes, Std.Array.from_val, List.map_map]
  exact four_octets x.bv

private theorem le_roundtrip (x : U32) :
    core.num.U32.from_le_bytes (core.num.U32.to_le_bytes x) = x := by
  apply UScalar.eq_of_val_eq
  unfold core.num.U32.from_le_bytes UScalar.val
  rw [BitVec.toNat_cast]
  have e : (core.num.U32.to_le_bytes x).val.map U8.bv = x.bv.toLEBytes := by
    simp [core.num.U32.to_le_bytes, Function.comp_def]
  rw [e, BitVec.fromLEBytes_toLEBytes (by decide), BitVec.toNat_cast]

private theorem unpack_assemble (a b c d : UInt8) :
    octets (assemble a b c d) = [a, b, c, d] := by
  simp only [octets, List.cons.injEq]
  refine ⟨?_, ?_, ?_, ?_, trivial⟩ <;>
    apply UInt8.toBitVec_inj.mp <;> apply BitVec.eq_of_getLsbD_eq <;> intro i hi <;>
    simp (disch := omega) [assemble, decide_eq_true, decide_eq_false]

private theorem bytes_get! (xs : List U8) (i : Nat) :
    (bytes xs).get! i = ((xs.map byte)[i]?).getD 0 := by
  rw [bytes, ByteArray.get!, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, List.getElem?_toArray]
  rfl

private theorem four_bytes_of_key (k : CvBytes) (i : Fin 8) :
    octets (Blake3.wordsLE (bytes k.val) 0 8)[i.val] = ((k.val.map byte).drop (i.val * 4)).take 4 := by
  have val : (Blake3.wordsLE (bytes k.val) 0 8)[i.val] =
      assemble ((bytes k.val).get! (i.val * 4)) ((bytes k.val).get! (i.val * 4 + 1))
        ((bytes k.val).get! (i.val * 4 + 2)) ((bytes k.val).get! (i.val * 4 + 3)) := by
    simp only [Blake3.wordsLE, Vector.getElem_ofFn, Nat.zero_add, Nat.add_zero,
               Nat.mul_zero, Nat.mul_comm 4, show (0 : Nat).toUInt32 = 0 by rfl, UInt32.shiftLeft_zero]
    rfl
  rw [val, unpack_assemble]
  symm
  have atByte (l : Nat) (hl : l < 4) : (bytes k.val).get! (i.val * 4 + l) =
      (k.val.map byte)[i.val * 4 + l]'(by rw [List.length_map, k.property]; change _ < 32; omega) := by
    rw [bytes_get!, List.getElem?_eq_getElem (by rw [List.length_map, k.property]; change _ < 32; omega)]
    rfl
  have h0 := atByte 0 (by decide)
  simp only [Nat.add_zero] at h0
  rw [h0, atByte 1 (by decide), atByte 2 (by decide), atByte 3 (by decide)]
  apply List.ext_getElem (by simp; omega)
  intro j _ hj
  rw [List.getElem_take, List.getElem_drop]
  change j < 4 at hj
  have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hcases with rfl | rfl | rfl | rfl <;> rfl

private theorem decode_four (x : Four) (k : CvBytes) (i : Fin 8)
    (view : x.val = (k.val.drop (i.val * 4)).take 4) :
    word (core.num.U32.from_le_bytes x) = (Blake3.wordsLE (bytes k.val) 0 8)[i.val] := by
  let w := (Blake3.wordsLE (bytes k.val) 0 8)[i.val]
  let y : U32 := ⟨w.toBitVec⟩
  have eq : x = core.num.U32.to_le_bytes y := by
    apply Std.Array.ext
    apply (List.map_injective_iff.mpr (show Function.Injective byte from
      fun _ _ e => congrArg (fun u : UInt8 => (⟨u.toBitVec⟩ : U8)) e))
    rw [encode_word, view, List.map_take, List.map_drop]
    exact (four_bytes_of_key k i).symm
  rw [eq, le_roundtrip]; rfl

private def keySplit (p : CvBytes) : Slice Four := Chunks.full 4#usize p.to_slice

private theorem keySplit_len (p : CvBytes) : (keySplit p).val.length = 8 := by
  simp [keySplit, Chunks.full]

private def keyCv (p : CvBytes) : CV :=
  .from ((keySplit p).val.map core.num.U32.from_le_bytes) (by rw [List.length_map, keySplit_len]; rfl)

private def keyElt (a : CV) (i : Fin 8) : U32 :=
  a.val[i.val]'(by rw [a.property]; exact i.isLt)

private def keyIt (s : Slice U32) (p : CvBytes) (k : Nat) : KeyPair := ⟨⟨s, k⟩, ⟨keySplit p, k⟩⟩

private def keyStore (k : Nat) (x : U32) (e : KeyPair) : KeyPair :=
  { e with fst := { e.fst with slice := e.fst.slice.setAtNat k x } }

private theorem words_loop_body [ExtraRuntime] (s : Slice U32) (p : CvBytes) (l : s.val.length = 8)
    (k : Nat) (h : k < 8) (back : KeyPair → KeyPair) :
    platform.words_from_le_bytes_32_loop.body (keyIt s p k) back =
      ok (cont (keyIt s p (k + 1), fun e => back (keyStore k (keyElt (keyCv p) ⟨k, h⟩) e))) := by
  have h0 : k < s.len.val := by simp [l, h]
  have h1 : k < (keySplit p).len.val := by simp [keySplit_len, h]
  simp only [platform.words_from_le_bytes_32_loop.body, keyIt,
    extra_api.core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
    core.slice.iter.IteratorIterMut.next, core.slice.iter.IteratorSliceIter.next, h0, h1, ↓reduceDIte,
    uncurry_apply_pair, bind_ok, Std.lift, Option.map_some, keyStore, keyElt, keyCv,
    Std.Array.from_val, List.getElem_map]
  rfl

private theorem words_loop_last [ExtraRuntime] (s : Slice U32) (p : CvBytes) (l : s.val.length = 8)
    (back : KeyPair → KeyPair) :
    platform.words_from_le_bytes_32_loop.body (keyIt s p 8) back = ok (done (back (keyIt s p 8))) := by
  have h0 : ¬ 8 < s.len.val := by simp [l]
  simp only [platform.words_from_le_bytes_32_loop.body, keyIt,
    extra_api.core.iter.adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next,
    core.slice.iter.IteratorIterMut.next, h0, ↓reduceDIte, uncurry_apply_pair, bind_ok]

private theorem words_loop_done [ExtraRuntime] (s : Slice U32) (p : CvBytes) (l : s.val.length = 8)
    (rem k : Nat) (h : k + rem = 8) (back : KeyPair → KeyPair) :
    ∃ e, platform.words_from_le_bytes_32_loop (keyIt s p k) back = ok (back e) ∧
      e.fst.slice.val.length = 8 ∧
      ∀ i : Fin 8, k ≤ i.val → e.fst.slice.val[i.val]? = some (keyElt (keyCv p) i) := by
  induction rem generalizing k back with
  | zero =>
    have : k = 8 := by omega
    subst k
    refine ⟨keyIt s p 8, ?_, l, by intro i; omega⟩
    unfold platform.words_from_le_bytes_32_loop
    rw [loop.eq_1]; simp only [words_loop_last _ _ l, bind_ok]
  | succ rem ih =>
    let x := keyElt (keyCv p) ⟨k, by omega⟩
    obtain ⟨e, he, le, post⟩ := ih (k + 1) (by omega) (fun e => back (keyStore k x e))
    refine ⟨keyStore k x e, ?_, ?_, ?_⟩
    · unfold platform.words_from_le_bytes_32_loop
      rw [loop.eq_1]; simp only [words_loop_body s p l k (by omega), bind_ok]; exact he
    · simp [keyStore, Slice.setAtNat, le]
    · intro i hi
      by_cases eq : k = i.val
      · subst k; simp [keyStore, Slice.setAtNat, le, x, i.isLt]
      · simpa [keyStore, Slice.setAtNat, List.getElem?_set, eq, Ne.symm eq] using post i (by omega)

/-- **Theorem (`ExtraVerify.words_from_le_bytes_32_c2sp`):** Pure-Rust
    `platform::words_from_le_bytes_32` decodes all 8 little-endian words matching
    C2SP `Blake3.wordsLE` with ZERO runtime assumptions. -/
theorem words_from_le_bytes_32_c2sp [ExtraRuntime] (k : CvBytes) :
    ∃ out : CV,
      platform.words_from_le_bytes_32 k = ok out ∧
      cvWords out = Blake3.wordsLE (bytes k.val) 0 8 := by
  let init := Std.Array.repeat 8#usize 0#u32
  have read : core.slice.Slice.as_chunks 4#usize k.to_slice = ok (keySplit k, Chunks.tail 4#usize k.to_slice) := by
    simp [core.slice.Slice.as_chunks, keySplit]
  obtain ⟨e, he, l, post⟩ := words_loop_done init.to_slice k (by simp [init]) 8 0 rfl id
  have hw : init.from_slice e.fst.slice = keyCv k := by
    apply Std.Array.ext
    rw [Std.Array.from_slice_val _ _ l]
    apply List.ext_getElem (by simp [l])
    intro i hi _
    exact Option.some.inj ((List.getElem?_eq_getElem hi).symm.trans (post ⟨i, by omega⟩ (Nat.zero_le _)))
  have hload : platform.words_from_le_bytes_32 k = ok (keyCv k) := by
    change platform.words_from_le_bytes_32_loop ⟨⟨init.to_slice, 0⟩, ⟨keySplit k, 0⟩⟩ (fun z => z) = ok e at he
    simp only [platform.words_from_le_bytes_32, Std.lift, Std.Array.to_slice_mut, bind_ok,
      uncurry_apply_pair, core.slice.Slice.iter_mut, read,
      extra_api.core.iter.traits.iterator.Iterator.zip.trait_default,
      SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter]
    rw [he, bind_ok]
    exact congrArg ok hw
  refine ⟨keyCv k, hload, ?_⟩
  apply Vector.ext; intro i hi
  simp only [cvWords, keyCv, Std.Array.from_val, Vector.getElem_mk, List.getElem_toArray,
             List.getElem_map]
  apply decode_four _ k ⟨i, hi⟩
  simp only [keySplit, Chunks.full, Slice.from_val, List.getElem_ofFn, Chunks.item,
             Std.Array.from_val, Std.Array.val_to_slice]; rfl

private theorem keyed_hash_flag : KEYED_HASH = ok 16#u8 := by
  unfold KEYED_HASH
  obtain ⟨r, hr, hv, _⟩ := Checked.succeeds (U8.ShiftLeft_IScalar_spec 1#u8 4#i32 (by decide) (by decide))
  rw [hr]; congr 1; apply UScalar.eq_of_val_eq; simpa [U8.size, U8.numBits] using hv

private theorem derive_key_context_flag : DERIVE_KEY_CONTEXT = ok 32#u8 := by
  unfold DERIVE_KEY_CONTEXT
  obtain ⟨r, hr, hv, _⟩ := Checked.succeeds (U8.ShiftLeft_IScalar_spec 1#u8 5#i32 (by decide) (by decide))
  rw [hr]; congr 1; apply UScalar.eq_of_val_eq; simpa [U8.size, U8.numBits] using hv

private theorem derive_key_material_flag : DERIVE_KEY_MATERIAL = ok 64#u8 := by
  unfold DERIVE_KEY_MATERIAL
  obtain ⟨r, hr, hv, _⟩ := Checked.succeeds (U8.ShiftLeft_IScalar_spec 1#u8 6#i32 (by decide) (by decide))
  rw [hr]; congr 1; apply UScalar.eq_of_val_eq; simpa [U8.size, U8.numBits] using hv

private theorem flag16_eq_c2sp : UInt32.ofBitVec ((16#u8).bv.zeroExtend 32) = Blake3.KEYED_HASH := by
  decide

private theorem flag32_eq_c2sp : UInt32.ofBitVec ((32#u8).bv.zeroExtend 32) = Blake3.DERIVE_KEY_CONTEXT := by
  decide

private theorem flag64_eq_c2sp : UInt32.ofBitVec ((64#u8).bv.zeroExtend 32) = Blake3.DERIVE_KEY_MATERIAL := by
  decide

/-- **Theorem (`ExtraVerify.context_key_c2sp`):** `throughput::context_key`
    hashes the UTF-8 bytes of `context` with `Blake3.IV` and
    `Blake3.DERIVE_KEY_CONTEXT = 32` — exact C2SP `Blake3.derive_key` stage 1. -/
theorem context_key_c2sp [rt : ExtraRuntime] (hc : ExtraContract rt) (context : Str) :
    ∃ ck : ContextKey,
      throughput.context_key context = ok ck ∧
      bytes ck.val = Blake3.blake3 Blake3.IV Blake3.DERIVE_KEY_CONTEXT (bytes context.val) 32 := by
  let s : Slice U8 := context
  obtain ⟨out, hout, hbytes⟩ := hc.hash_serial_exact s IV 32#u8
  have hstr : core.str.Str.as_bytes context = ok s := rfl
  refine ⟨out, ?_, ?_⟩
  · simp only [throughput.context_key, hstr, derive_key_context_flag, hash_serial, hout,
               ContextKey.from_bytes, bind_ok]
  · rw [hbytes, iv_words_eq, flag32_eq_c2sp]

/-- **Theorem (`ExtraVerify.domain_plain_c2sp`):** `Domain::plain` produces
    `Blake3.IV` and `flags = 0`. -/
theorem domain_plain_c2sp [ExtraRuntime] :
    ∃ d : domain.Domain,
      domain.Domain.plain = ok d ∧
      cvWords d.key = Blake3.IV ∧
      d.flags = 0#u8 :=
  ⟨⟨IV, 0#u8⟩, rfl, iv_words_eq, rfl⟩

/-- **Theorem (`ExtraVerify.domain_from_mode_plain`):** `Domain::from_mode Mode::Plain`
    returns `(Blake3.IV, 0)`. -/
theorem domain_from_mode_plain [ExtraRuntime] :
    ∃ d : domain.Domain,
      domain.Domain.from_mode .Plain = ok d ∧
      cvWords d.key = Blake3.IV ∧
      d.flags = 0#u8 :=
  ⟨⟨IV, 0#u8⟩, rfl, iv_words_eq, rfl⟩

/-- **Theorem (`ExtraVerify.domain_from_mode_keyed`):** `Domain::from_mode (Mode::Keyed k)`
    loads little-endian key words `Blake3.wordsLE k 0 8` with `flags = Blake3.KEYED_HASH`
    with ZERO runtime assumptions. -/
theorem domain_from_mode_keyed [ExtraRuntime] (k : CvBytes) :
    ∃ d : domain.Domain,
      domain.Domain.from_mode (.Keyed k) = ok d ∧
      cvWords d.key = Blake3.wordsLE (bytes k.val) 0 8 ∧
      UInt32.ofBitVec (d.flags.bv.zeroExtend 32) = Blake3.KEYED_HASH := by
  obtain ⟨out, hout, hwords⟩ := words_from_le_bytes_32_c2sp k
  refine ⟨⟨out, 16#u8⟩, ?_, hwords, flag16_eq_c2sp⟩
  simp only [domain.Domain.from_mode, hout, keyed_hash_flag, bind_ok]

/-- **Theorem (`ExtraVerify.domain_from_mode_derive_key`):**
    `Domain::from_mode (Mode::DeriveKey ctx)` runs exact two-stage C2SP key
    derivation: `wordsLE (blake3 IV DERIVE_KEY_CONTEXT ctx 32) 0 8` with
    `flags = Blake3.DERIVE_KEY_MATERIAL`. -/
theorem domain_from_mode_derive_key [rt : ExtraRuntime] (hc : ExtraContract rt) (ctx : Str) :
    ∃ d : domain.Domain,
      domain.Domain.from_mode (.DeriveKey ctx) = ok d ∧
      cvWords d.key = Blake3.wordsLE (Blake3.blake3 Blake3.IV Blake3.DERIVE_KEY_CONTEXT (bytes ctx.val) 32) 0 8 ∧
      UInt32.ofBitVec (d.flags.bv.zeroExtend 32) = Blake3.DERIVE_KEY_MATERIAL := by
  obtain ⟨ck, hck, hck_bytes⟩ := context_key_c2sp hc ctx
  obtain ⟨out, hout, hwords⟩ := words_from_le_bytes_32_c2sp ck
  refine ⟨⟨out, 64#u8⟩, ?_, ?_, flag64_eq_c2sp⟩
  · simp only [domain.Domain.from_mode, hck, ContextKey.as_bytes,
               hout, derive_key_material_flag, bind_ok]
  · rw [hwords, hck_bytes]

/-- **Theorem (`ExtraVerify.domain_from_mode_derive_key_with`):**
    `Domain::from_mode (Mode::DeriveKeyWith ck)` loads `wordsLE ck 0 8` with
    `flags = Blake3.DERIVE_KEY_MATERIAL` with ZERO runtime assumptions. -/
theorem domain_from_mode_derive_key_with [ExtraRuntime] (ck : ContextKey) :
    ∃ d : domain.Domain,
      domain.Domain.from_mode (.DeriveKeyWith ck) = ok d ∧
      cvWords d.key = Blake3.wordsLE (bytes ck.val) 0 8 ∧
      UInt32.ofBitVec (d.flags.bv.zeroExtend 32) = Blake3.DERIVE_KEY_MATERIAL := by
  obtain ⟨out, hout, hwords⟩ := words_from_le_bytes_32_c2sp ck
  refine ⟨⟨out, 64#u8⟩, ?_, hwords, flag64_eq_c2sp⟩
  simp only [domain.Domain.from_mode, ContextKey.as_bytes,
             hout, derive_key_material_flag, bind_ok]

/-- **Theorem (`ExtraVerify.tree_hasher_of_domain_exact`):** `TreeHasher::of_domain`
    and `Domain::{key, flags}` preserve domain key, flags, and platform verbatim. -/
theorem tree_hasher_of_domain_exact [ExtraRuntime] (d : domain.Domain) (p : platform.Platform) :
    throughput.TreeHasher.of_domain d p = ok ⟨d, p⟩ ∧
    domain.Domain.impl.key d = ok d.key ∧
    domain.Domain.impl.flags d = ok d.flags :=
  ⟨rfl, rfl, rfl⟩

end ExtraVerify
