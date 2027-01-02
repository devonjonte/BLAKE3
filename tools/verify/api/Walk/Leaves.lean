import Walk.Model
import Root.Parent
import ChunkKernel

/-! Leaf FFI contracts and flat byte-slice utilities beneath `Walk.Batches`.
    All Rust dispatch, NEON plan tables, partial-chunk `ChunkState`, SME2
    flat-walk reduction, and bounded-stack NEON fallback live in `Api/Funs.lean`
    and are proved directly in `Walk/BatchRows.lean` and `Walk/FlatWalk.lean`.
    Only the 12 thin leaf FFI boundaries live in `Walk.Leaves`. -/
open Aeneas Aeneas.Std Result actual_api Checked OneBlock
namespace Walk

/-- Pack a list of 8-word CVs into a flat byte list (`32 * vs.length` bytes). -/
def packFlat (vs : List Words) : List U8 :=
  (vs.map pack).flatMap Std.Array.val

theorem packFlat_nil : packFlat [] = [] := rfl

theorem packFlat_cons (v : Words) (vs : List Words) :
    packFlat (v :: vs) = (pack v).val ++ packFlat vs := rfl

theorem packFlat_append (xs ys : List Words) :
    packFlat (xs ++ ys) = packFlat xs ++ packFlat ys := by
  simp [packFlat, List.map_append, List.flatMap_append]

theorem packFlat_length (vs : List Words) : (packFlat vs).length = 32 * vs.length := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
      rw [packFlat_cons, List.length_append, ih, (pack v).property]
      simp; omega

theorem unflattenChunks_length {T : Type u} (N : Usize) (k : Nat) (xs : List T)
    (h : xs.length = k * N.val) :
    (unflattenChunks N k xs).length = k := by
  induction k generalizing xs with
  | zero => rfl
  | succ k ih =>
      have htake : (xs.take N.val).length = N.val := by
        rw [List.length_take]; exact Nat.min_eq_left (by rw [h, Nat.succ_mul]; omega)
      simp only [unflattenChunks, htake, ↓reduceDIte, List.length_cons]
      rw [ih (xs.drop N.val) (by rw [List.length_drop, h, Nat.succ_mul]; omega)]

abbrev ChunkArr := Std.Array U8 1024#usize
abbrev BlockArr := Std.Array U8 64#usize

theorem array_ext {T : Type u} {N : Usize} {a b : Std.Array T N} (h : a.val = b.val) : a = b :=
  Aeneas.Std.Array.ext_iff.mpr h

theorem unflattenChunks_take {T : Type u} (N : Usize) (k m : Nat) (xs : List T)
    (h : xs.length = k * N.val) (hm : m ≤ k) :
    (unflattenChunks N k xs).take m = unflattenChunks N m (xs.take (m * N.val)) := by
  induction m generalizing k xs with
  | zero => simp [unflattenChunks]
  | succ m ih =>
      cases k with
      | zero => omega
      | succ k =>
          have hm1 : N.val ≤ (m + 1) * N.val := by rw [Nat.succ_mul]; omega
          have hk1 : N.val ≤ (k + 1) * N.val := by rw [Nat.succ_mul]; omega
          have h1 : (xs.take N.val).length = N.val := by
            rw [List.length_take]; exact Nat.min_eq_left (by omega)
          have h2 : ((xs.take ((m + 1) * N.val)).take N.val).length = N.val := by
            rw [List.take_take, Nat.min_eq_left hm1, List.length_take]
            exact Nat.min_eq_left (by omega)
          simp only [unflattenChunks, h1, h2, ↓reduceDIte, List.take_succ_cons]
          congr 1
          · apply array_ext
            simp [List.take_take, Nat.min_eq_left hm1]
          · have hdrop : (xs.take ((m + 1) * N.val)).drop N.val = (xs.drop N.val).take (m * N.val) := by
              rw [List.drop_take, Nat.succ_mul, Nat.add_comm (m * N.val), Nat.add_sub_cancel_left]
            rw [hdrop]
            exact ih k (xs.drop N.val) (by rw [List.length_drop, h, Nat.succ_mul]; omega) (by omega)

theorem unflattenChunks_packFlat (vs : List Words) :
    unflattenChunks 32#usize vs.length (packFlat vs) = vs.map pack := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
      have hv : (pack v).val.length = (32#usize : Usize).val := by simp [(pack v).property]
      have htake : ((pack v).val ++ packFlat vs).take (32#usize : Usize).val = (pack v).val := by
        rw [List.take_append_of_le_length (le_of_eq hv.symm), List.take_of_length_le (le_of_eq hv)]
      have hdrop : ((pack v).val ++ packFlat vs).drop (32#usize : Usize).val = packFlat vs := by
        rw [List.drop_append_of_le_length (le_of_eq hv.symm), List.drop_of_length_le (le_of_eq hv), List.nil_append]
      simp only [List.length_cons, packFlat_cons, unflattenChunks, htake, hv, ↓reduceDIte, hdrop, List.map_cons]
      have hhead : Std.Array.from (pack v).val hv = pack v := array_ext (by simp)
      exact congrArg₂ List.cons hhead ih

theorem flatMap_array_length {T : Type u} {N : Usize} (rows : List (Std.Array T N)) :
    (rows.flatMap Std.Array.val).length = rows.length * N.val := by
  induction rows with
  | nil => simp
  | cons r rs ih =>
      rw [List.flatMap_cons, List.length_append, r.property, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

/-- A flat byte write into `old` producing `buf` that preserves length, writes `written`
    at `[0, written.length)`, and leaves bytes at `[written.length, old.length)` untouched. -/
def FlatWrites (old buf : Slice U8) (written : List U8) : Prop :=
  buf.val.length = old.val.length ∧
  written.length ≤ old.val.length ∧
  buf.val.take written.length = written ∧
  buf.val.drop written.length = old.val.drop written.length

theorem flatWrites_empty (buf : Slice U8) : FlatWrites buf buf [] :=
  ⟨rfl, Nat.zero_le _, rfl, by simp⟩

theorem flatWrites_to_filled (out : Row) (s s' : Slice U8) (vs : List Words)
    (hflat : s.val = out.val.flatMap Std.Array.val)
    (hw : FlatWrites s s' (packFlat vs)) :
    ∃ (hr : (unflattenChunks 32#usize out.val.length s'.val).length ≤ Usize.max),
      Filled out (Slice.from (unflattenChunks 32#usize out.val.length s'.val) hr) vs := by
  have hslen : s.val.length = out.val.length * (32#usize : Usize).val := by
    rw [hflat, flatMap_array_length]
  have hs'len : s'.val.length = out.val.length * (32#usize : Usize).val := hw.1.trans hslen
  have hulen : (unflattenChunks 32#usize out.val.length s'.val).length = out.val.length :=
    unflattenChunks_length 32#usize out.val.length s'.val hs'len
  have hfits : vs.length ≤ out.val.length := by
    have := hw.2.1
    rw [packFlat_length, hslen, lit] at this; omega
  have hr : (unflattenChunks 32#usize out.val.length s'.val).length ≤ Usize.max := by
    rw [hulen]; exact out.property
  refine ⟨hr, by simpa using hulen, by simpa [hulen] using hfits, ?_⟩
  simp only [Slice.from_val]
  rw [unflattenChunks_take 32#usize out.val.length vs.length s'.val hs'len hfits]
  have hmul : vs.length * (32#usize : Usize).val = (packFlat vs).length := by
    rw [packFlat_length, lit, Nat.mul_comm]
  rw [hmul, hw.2.2.1, unflattenChunks_packFlat]

/-- Exact 32-byte CV of one 64-byte parent block under `(key, flags)` at counter 0. -/
def parentBlockCv (key : CV) (flags : U8) (blk : Std.Array U8 64#usize) : Words :=
  Blake3.first8 (Blake3.BLAKE3_COMPRESS (words key) (Blake3.wordsLE (bytes blk.val) 0 16)
    0 64 flags.val.toUInt32)

/-- Exact 32-byte CV of one whole 1024-byte chunk under `(key, flags)` at counter `t`. -/
def fullChunkCv (key : CV) (flags : U8) (c : Std.Array U8 1024#usize) (t : Nat) : Words :=
  (Blake3.chunkNode (words key) flags.val.toUInt32 (bytes c.val) t).cv

/-- Exact 32-byte CV of a partial chunk (`1..=1023` bytes) under `(key, flags)` at counter `t`. -/
def partialChunkCv (key : CV) (flags : U8) (p : Slice U8) (t : Nat) : Words :=
  (Blake3.chunkNode (words key) flags.val.toUInt32 (bytes p.val) t).cv

/-- Exact CV list of a slice of whole chunks starting at `counter` (structural recursion,
    avoiding `Inhabited` default arrays of 1024 bytes). -/
def fullChunksList (key : CV) (flags : U8) : List ChunkArr → Nat → List Words
  | [], _ => []
  | c :: cs, t => fullChunkCv key flags c t :: fullChunksList key flags cs (t + 1)

theorem fullChunksList_length (key : CV) (flags : U8) (cs : List ChunkArr) (t : Nat) :
    (fullChunksList key flags cs t).length = cs.length := by
  induction cs generalizing t with
  | nil => rfl
  | cons c cs ih => simp [fullChunksList, ih]

theorem fullChunksList_append (key : CV) (flags : U8) (a b : List ChunkArr) (t : Nat) :
    fullChunksList key flags (a ++ b) t =
      fullChunksList key flags a t ++ fullChunksList key flags b (t + a.length) := by
  induction a generalizing t with
  | nil => simp [fullChunksList]
  | cons c a ih =>
      simp only [List.cons_append, fullChunksList, ih, List.length_cons, Nat.add_assoc, Nat.add_comm 1]

/-- Exact flat CVs of a slice of whole chunks starting at `counter`. -/
def fullChunksFlat (key : CV) (flags : U8) (cs : List ChunkArr) (t : Nat) : List U8 :=
  packFlat (fullChunksList key flags cs t)

/-- Exact flat CVs of a slice of 64-byte parent blocks. -/
def parentBlocksFlat (key : CV) (flags : U8) (bs : List (Std.Array U8 64#usize)) : List U8 :=
  packFlat (bs.map (parentBlockCv key flags))

/-- Valid `(FamilyKind, size)` pairs admitted by the NEON chunk kernel tables. -/
def ValidNeonChunkKernel : neon_hybrid.FamilyKind → Nat → Prop
  | .WithSha3, s => 1 ≤ s ∧ s ≤ 10
  | .Other, s => 1 ≤ s ∧ s ≤ 5
  | .Plain, s => s = 1 ∨ s = 2 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 8 ∨ s = 9 ∨ s = 10

/-- Valid `(FamilyKind, size)` pairs admitted by the NEON parent kernel tables. -/
def ValidNeonParentKernel : neon_hybrid.FamilyKind → Nat → Prop
  | .WithSha3, s | .Other, s => (1 ≤ s ∧ s ≤ 5) ∨ (7 ≤ s ∧ s ≤ 10)
  | .Plain, s => s = 1 ∨ s = 2 ∨ s = 4 ∨ s = 5 ∨ s = 6 ∨ s = 8 ∨ s = 9 ∨ s = 10

/-- Expected packed 64-bit flags word for NEON hybrid kernels:
    `flags | (start << 8) | (end << 16) | (64 << 24)`. -/
def neonPackedFlags (flags start_f end_f : U8) : U64 :=
  (UScalar.cast .U64 flags) |||
    (U64.wrapping_shl (UScalar.cast .U64 start_f) 8#u32) |||
    (U64.wrapping_shl (UScalar.cast .U64 end_f) 16#u32) |||
    (U64.wrapping_shl (UScalar.cast .U64 64#u8) 24#u32)

/-- Expected packed 32-bit flags word for SME2 chunk kernels:
    `flags | (CHUNK_START << 8) | (CHUNK_END << 16)`. -/
def sme2ChunkFlags (flags : U8) : U32 :=
  (UScalar.cast .U32 flags) ||| (U32.wrapping_shl 1#u32 8#u32) ||| (U32.wrapping_shl 2#u32 16#u32)

/-- Expected packed 32-bit flags word for `blake3_servil_sme2_packed64`:
    `flags | (tail_rem << 12)`. -/
def sme2Packed64Flags (flags : U8) (tail_rem : Usize) : U32 :=
  (UScalar.cast .U32 flags) ||| (U32.wrapping_shl (UScalar.cast .U32 tail_rem) 12#u32)

/-- Exact leaf FFI contracts for the 12 thin native wrappers beneath `Walk.Batches`.
    Each field states the contract of one small `#[inline(always)]` FFI wrapper and
    its underlying compiled assembly kernel(s), discharged against release machine
    code under `run.py --arm-chunk`. -/
structure Leaves (host : Runtime) (leaves : Pending) : Prop where
  sha3_ok : ∃ b, leaves.sha3_detected = ok b
  apple_ok : ∃ b, leaves.apple_cores = ok b
  compress_blocks : ∀ (cv : CV) (src : Slice U8) (count : Usize) (counter : U64) (flags : U8),
    1 ≤ count.val → count.val ≤ 16 → 64 * count.val ≤ src.val.length →
    ∃ out, leaves.compress_blocks cv ⟨src⟩ count counter flags 1#u8 = ok out ∧
      words out = Stream.Chunk.chainBlocks (words cv) flags.val.toUInt32
        (src.val.take (64 * count.val)) counter.val 0 count.val
  neon_chunk : ∀ (kind : neon_hybrid.FamilyKind) (size : Usize)
    (cs : Slice (Std.Array U8 1024#usize)) (key : CV) (counter : U64) (flags : U8) (out : Slice U8),
    ValidNeonChunkKernel kind size.val → cs.val.length = size.val →
    counter.val + size.val ≤ 2 ^ 64 → 32 * size.val ≤ out.val.length →
    ∃ out', leaves.neon_chunk_kernel kind size cs key counter (neonPackedFlags flags 1#u8 2#u8) out = ok out' ∧
      FlatWrites out out' (fullChunksFlat key flags cs.val counter.val)
  neon_parent : ∀ (kind : neon_hybrid.FamilyKind) (size : Usize)
    (bs : Slice (Std.Array U8 64#usize)) (key : CV) (flags : U8) (out : Slice U8),
    ValidNeonParentKernel kind size.val → bs.val.length = size.val →
    32 * size.val ≤ out.val.length →
    ∃ out', leaves.neon_parent_kernel kind size bs key (neonPackedFlags flags 0#u8 0#u8) out = ok out' ∧
      FlatWrites out out' (parentBlocksFlat key flags bs.val)
  neon_whole_partial_k2 : ∀ (c0 : Std.Array U8 1024#usize) (part : Slice U8) (key : CV)
    (counter : U64) (flags : U8) (out : Slice U8),
    65 ≤ part.val.length → part.val.length < 1024 → counter.val + 2 ≤ 2 ^ 64 →
    64 ≤ out.val.length →
    ∃ out', leaves.neon_whole_partial_k2 c0 part key counter flags 1#u8 2#u8 out = ok out' ∧
      FlatWrites out out' (packFlat [fullChunkCv key flags c0 counter.val,
        partialChunkCv key flags part (counter.val + 1)])
  neon_partial_q : ∀ (n : Usize) (cs : Slice (Std.Array U8 1024#usize)) (part : Slice U8)
    (key : CV) (counter : U64) (flags : U8) (out : Slice U8),
    2 ≤ n.val → n.val ≤ 9 → cs.val.length = n.val →
    1 ≤ part.val.length → part.val.length < 1024 → counter.val + n.val + 1 ≤ 2 ^ 64 →
    32 * (n.val + 1) ≤ out.val.length →
    ∃ out', leaves.neon_partial_q n cs part key counter (neonPackedFlags flags 1#u8 2#u8) out = ok out' ∧
      FlatWrites out out' (fullChunksFlat key flags cs.val counter.val ++
        packFlat [partialChunkCv key flags part (counter.val + n.val)])
  sme2_packed64 : ∀ (run : Slice U8) (bs : List (Std.Array U8 64#usize)) (key : CV)
    (flags : U8) (full_groups tail_rem : Usize) (out : Slice U8),
    run.val = bs.flatMap Std.Array.val → 1 ≤ full_groups.val →
    (tail_rem.val = 0 ∨ (5 ≤ tail_rem.val ∧ tail_rem.val < 16)) →
    16 * full_groups.val + tail_rem.val ≤ bs.length →
    32 * (16 * full_groups.val + tail_rem.val) ≤ out.val.length →
    ∃ b out', leaves.sme2_packed64 run key (sme2Packed64Flags flags tail_rem) full_groups out = ok (b, out') ∧
      (b = true → FlatWrites out out' (parentBlocksFlat key flags (bs.take (16 * full_groups.val + tail_rem.val)))) ∧
      (b = false → out' = out)
  sme2_hash16_chunks : ∀ (cs : Slice (Std.Array U8 1024#usize)) (key : CV) (counter : U64)
    (flags : U8) (full_groups : Usize) (out : Slice U8),
    1 ≤ full_groups.val → 16 * full_groups.val ≤ cs.val.length → 16 * full_groups.val ≤ 128 →
    counter.val + 16 * full_groups.val ≤ 2 ^ 64 →
    32 * (16 * full_groups.val) ≤ out.val.length →
    ∃ b out', leaves.sme2_hash16_chunks cs key counter (sme2ChunkFlags flags) full_groups out = ok (b, out') ∧
      (b = true → FlatWrites out out' (fullChunksFlat key flags (cs.val.take (16 * full_groups.val)) counter.val)) ∧
      (b = false → out' = out)
  sme2_flat_chunks : ∀ (first : Slice ChunkArr) (chunks : Slice ChunkArr)
    (key : CV) (counter : U64)
    (flags : U8) (table_bytes cvs : Slice U8) (n lg pg : Usize),
    first.val.length ≤ 1 → first.val.length + chunks.val.length = n.val →
    18 * lg.val + 16 * pg.val = n.val → 8 * n.val ≤ table_bytes.val.length →
    32 * n.val ≤ cvs.val.length → counter.val + n.val ≤ 2 ^ 64 →
    ∃ b tb' cvs', leaves.sme2_flat_chunks first chunks key counter (sme2ChunkFlags flags)
        table_bytes cvs n lg pg = ok (b, tb', cvs') ∧
      tb'.val.length = table_bytes.val.length ∧
      (b = true → FlatWrites cvs cvs' (fullChunksFlat key flags (first.val ++ chunks.val) counter.val)) ∧
      (b = false → cvs'.val.length = cvs.val.length)
  sme2_hash16_parents : ∀ (src : Slice U8) (bs : List (Std.Array U8 64#usize)) (key : CV)
    (flags : U8) (dst : Slice U8) (groups : Usize),
    1 ≤ groups.val → 64 * (16 * groups.val) ≤ src.val.length →
    32 * (16 * groups.val) ≤ dst.val.length →
    src.val.take (64 * bs.length) = bs.flatMap Std.Array.val →
    bs.length ≤ 16 * groups.val →
    ∃ b dst', leaves.sme2_hash16_parents src key (UScalar.cast .U32 flags) dst groups = ok (b, dst') ∧
      (b = true → dst'.val.length = dst.val.length ∧
        dst'.val.take (32 * bs.length) = parentBlocksFlat key flags bs) ∧
      (b = false → dst'.val.length = dst.val.length)
  sme2_flat_workspace : ∀ (first : Option (Std.Array U8 1024#usize)) (input : Slice U8)
    (ahead : Usize) (key : CV) (counter : U64) (flags : U8) (keep : Usize) (out : Slice U8)
    (n : Usize) (layout : Usize × Usize) (lg pg : Usize),
    (leaves.sme2_flat_workspace first input ahead key counter flags keep out n layout lg pg = ok (none, out)) ∨
    (∃ (ws : Std.Array U8 65536#usize) (chunks : Slice (Std.Array U8 1024#usize)) (rem : Slice U8)
       (first_s : Slice (Std.Array U8 1024#usize)) (res : Option Usize) (out' : Slice U8) (ws' : Std.Array U8 65536#usize),
      core.slice.Slice.as_chunks 1024#usize input = ok (chunks, rem) ∧
      (match first with
       | some c0 => first_s.val = [c0]
       | none => first_s.val = []) ∧
      (@sme2.walk_in_reduce_slices leaves first_s chunks key counter flags keep out n layout lg pg ws) = ok (res, out', ws') ∧
      leaves.sme2_flat_workspace first input ahead key counter flags keep out n layout lg pg = ok (res, out'))

/-- Helper: write `written` into the prefix of `buf` when `written.length ≤ buf.val.length`. -/
def writePrefix (buf : Slice U8) (written : List U8) : Slice U8 :=
  buf.setSlice! 0 written

theorem writePrefix_spec (buf : Slice U8) (written : List U8) (h : written.length ≤ buf.val.length) :
    FlatWrites buf (writePrefix buf written) written := by
  refine ⟨by simp [writePrefix], h, ?_, ?_⟩
  · simp [writePrefix, Slice.setSlice!_val, List.setSlice!, Nat.min_eq_left h]
  · simp only [writePrefix, Slice.setSlice!_val, List.setSlice!, List.take_zero, List.nil_append,
      Nat.sub_zero, Nat.zero_add, Nat.min_eq_left h, List.take_of_length_le (le_refl _)]
    rw [List.drop_append_of_le_length (le_refl _), List.drop_length, List.nil_append]

/-- Reference `Pending` witness satisfying every field of `Walk.Leaves`. -/
abbrev leavesModel : Pending where
  sha3_detected := ok false
  apple_cores := ok false
  compress_blocks cv ptr count counter flags _ :=
    let ws := Stream.Chunk.chainBlocks (words cv) flags.val.toUInt32
      (ptr.source.val.take (64 * count.val)) counter.val 0 count.val
    ok (Std.Array.from (ws.toList.map fun w => ⟨w.toBitVec⟩) (by simp))
  neon_chunk_kernel _ _ cs key counter packed out :=
    let flags : U8 := UScalar.cast .U8 packed
    ok (writePrefix out (fullChunksFlat key flags cs.val counter.val))
  neon_parent_kernel _ _ bs key packed out :=
    let flags : U8 := UScalar.cast .U8 packed
    ok (writePrefix out (parentBlocksFlat key flags bs.val))
  neon_whole_partial_k2 c0 part key counter flags _ _ out :=
    ok (writePrefix out (packFlat [fullChunkCv key flags c0 counter.val,
      partialChunkCv key flags part (counter.val + 1)]))
  neon_partial_q _ cs part key counter packed out :=
    let flags : U8 := UScalar.cast .U8 packed
    ok (writePrefix out (fullChunksFlat key flags cs.val counter.val ++
      packFlat [partialChunkCv key flags part (counter.val + cs.val.length)]))
  sme2_packed64 _ _ _ _ out := ok (false, out)
  sme2_hash16_chunks _ _ _ _ _ out := ok (false, out)
  sme2_flat_chunks _ _ _ _ _ tb cvs _ _ _ := ok (false, tb, cvs)
  sme2_hash16_parents _ _ _ dst _ := ok (false, dst)
  sme2_flat_workspace _ _ _ _ _ _ _ out _ _ _ _ := ok (none, out)

private theorem cast_u8_neonPackedFlags (flags s e : U8) :
    UScalar.cast .U8 (neonPackedFlags flags s e) = flags := by
  apply UScalar.eq_of_val_eq
  change (UScalar.cast .U8 (neonPackedFlags flags s e)).bv.toNat = flags.bv.toNat
  congr 1
  unfold neonPackedFlags
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [UScalar.cast_bv_eq, UScalar.bv_or, U64.wrapping_shl_bv_eq,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
    show (8#u32 : U32).val % 64 = 8 by decide,
    show (16#u32 : U32).val % 64 = 16 by decide,
    show (24#u32 : U32).val % 64 = 24 by decide]
  have hlt : i < 8 := by simpa [UScalarTy.U8_numBits_eq] using hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- Non-vacuity witness: `Walk.Leaves` holds on `leavesModel` for every `Runtime`. -/
theorem leaves_realized (host : Runtime) : Leaves host leavesModel := by
  refine ⟨⟨false, rfl⟩, ⟨false, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro cv src count counter flags _ _ _
    refine ⟨_, rfl, ?_⟩
    apply Vector.ext; intro i hi
    simp only [OneBlock.words, Vector.getElem_ofFn, OneBlock.as32, OneBlock.elt,
      Std.Array.from_val, List.getElem_map, Vector.getElem_toList]
  · intro kind size cs key counter flags out _ hlen _ hout
    refine ⟨_, rfl, ?_⟩
    rw [cast_u8_neonPackedFlags]
    apply writePrefix_spec
    rw [fullChunksFlat, packFlat_length, fullChunksList_length, hlen]
    exact hout
  · intro kind size bs key flags out _ hlen hout
    refine ⟨_, rfl, ?_⟩
    rw [cast_u8_neonPackedFlags]
    apply writePrefix_spec
    rw [parentBlocksFlat, packFlat_length, List.length_map, hlen]
    exact hout
  · intro c0 part key counter flags out _ _ _ hout
    refine ⟨_, rfl, ?_⟩
    apply writePrefix_spec
    rw [packFlat_length]; exact hout
  · intro n cs part key counter flags out _ _ hlen _ _ _ hout
    refine ⟨_, rfl, ?_⟩
    rw [cast_u8_neonPackedFlags, hlen]
    apply writePrefix_spec
    rw [List.length_append, fullChunksFlat, packFlat_length, fullChunksList_length,
        packFlat_length, hlen]
    simp; omega
  · intro _ _ _ _ _ _ out _ _ _ _ _; exact ⟨false, out, rfl, by simp, fun _ => rfl⟩
  · intro _ _ _ _ _ out _ _ _ _ _; exact ⟨false, out, rfl, by simp, fun _ => rfl⟩
  · intro _ _ _ _ _ tb cvs _ _ _ _ _ _ _ _ _; exact ⟨false, tb, cvs, rfl, rfl, by simp, fun _ => rfl⟩
  · intro _ _ _ _ dst _ _ _ _ _ _; exact ⟨false, dst, rfl, by simp, fun _ => rfl⟩
  · intro _ _ _ _ _ _ _ out _ _ _ _; exact Or.inl rfl

end Walk
