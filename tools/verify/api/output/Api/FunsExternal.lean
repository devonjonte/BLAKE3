-- Zero-axiom Rust `core::` models and `OutputHost` boundary for the `output` suite.
module
public import Aeneas
public import Api.Types
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false
set_option linter.style.whitespace false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.internalConstructors false
set_option linter.concreteInstances false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000

namespace output_api

/-- Host boundary for the 8 opaque native/runtime dependencies of the `output` suite.
    (`Mode::key`, `Mode::key_and_flags`, `Domain::from_mode`, and
    `platform::words_from_le_bytes_32` are extracted and proved directly.) -/
class OutputHost where
  detect : Result platform.Platform
  take : platform.Platform → Bool → Result platform.Sme2Turn
  compress_in_place :
    platform.Platform → Array Std.U32 8#usize → Array Std.U8 64#usize →
    Std.U8 → Std.U64 → Std.U8 → Result (Array Std.U32 8#usize)
  compress_one_at :
    (OUT : Std.Usize) → Slice Std.U8 → Std.U64 → Array Std.U32 8#usize →
    Std.U8 → platform.Platform → Result (Array Std.U8 OUT)
  hash_many_keyed_one_block :
    Slice (Array Std.U8 32#usize) → Array Std.U8 64#usize → Std.U8 →
    Slice (Array Std.U8 32#usize) → platform.Platform →
    Result (Std.Usize × Slice (Array Std.U8 32#usize))
  context_key : Str → Result ContextKey
  hash_serial_blocks_on :
    platform.Platform → block.Blocks → Array Std.U32 8#usize → Std.U8 → Result Hash
  hash_serial_on :
    Slice Std.U8 → Array Std.U32 8#usize → Std.U8 → platform.Platform → Result Hash

variable [host : OutputHost]

abbrev platform.Platform.detect := host.detect
abbrev platform.Sme2Turn.take := host.take
abbrev platform.Platform.compress_in_place := host.compress_in_place
abbrev ffi_packed.compress_one_at := host.compress_one_at
abbrev output_common.hash_many_keyed_one_block := host.hash_many_keyed_one_block
abbrev throughput.context_key := host.context_key
abbrev hash_serial_blocks_on := host.hash_serial_blocks_on
abbrev hash_serial_on := host.hash_serial_on

/-- Standard Rust `u8::try_from(x: usize)`. -/
def U8.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from (x : Std.Usize) :=
  core.num.tryFromUScalar .U8 x

/-- Unreachable formatter for `TryFromIntError` (only invoked on panic). -/
def core.num.error.TryFromIntError.Insts.CoreFmtDebug.fmt
    (_ : core.num.error.TryFromIntError) (_ : core.fmt.Formatter) :
    Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter) :=
  fail .panic

/-- Standard Rust `MaybeUninit::{uninit, write, assume_init}`. -/
def core.mem.maybe_uninit.MaybeUninit.uninit (T : Type u) : Result (Option T) := ok none

def core.mem.maybe_uninit.MaybeUninit.write {T : Type u} (_ : Option T) (x : T) :
    Result (T × (T → Option T)) := ok (x, some)

def core.mem.maybe_uninit.MaybeUninit.assume_init {T : Type u} : Option T → Result T
  | some x => ok x
  | none => fail .undef

/-- Pure popcount model of `u64::count_ones`. -/
def popcountAux (x : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => (x % 2) + popcountAux (x / 2) n

def core.num.U64.count_ones (x : Std.U64) : Result Std.U32 :=
  ok (UScalar.ofNatCore (popcountAux x.val 64) (by
    have hle : ∀ (v m : Nat), popcountAux v m ≤ m := by
      intro v m; induction m generalizing v with
      | zero => simp [popcountAux]
      | succ m ih => simp only [popcountAux]; have := ih (v / 2); omega
    have := hle x.val 64
    scalar_tac))

/- Standard Rust `[T]::as_chunks::<N>` (matching `tools/verify/api/Api/Block.lean`). -/
namespace Chunks
def item {T : Type u} (n : Usize) (s : Slice T) (i : Fin (s.val.length / n.val)) : Std.Array T n :=
  .from ((s.val.drop (i.val * n.val)).take n.val) (by
    have h := Nat.mul_le_mul_right n.val i.isLt
    have h' := Nat.div_mul_le_self s.val.length n.val
    rw [Nat.succ_mul] at h
    simp only [List.length_take, List.length_drop]; omega)

def full {T : Type u} (n : Usize) (s : Slice T) : Slice (Std.Array T n) :=
  .from (List.ofFn (item n s)) (by
    rw [List.length_ofFn]; exact Nat.le_trans (Nat.div_le_self ..) s.property)

def tail {T : Type u} (n : Usize) (s : Slice T) : Slice T :=
  .from (s.val.drop (s.val.length / n.val * n.val)) (by
    rw [List.length_drop]; exact Nat.le_trans (Nat.sub_le ..) s.property)

def view {T : Type} (s : Slice T) (i w : Nat) : Slice T :=
  .from ((s.val.drop i).take w) (by
    rw [List.length_take, List.length_drop]
    exact le_trans (Nat.min_le_right ..) (le_trans (Nat.sub_le ..) s.property))
end Chunks

def core.slice.Slice.as_chunks {T : Type u} (n : Usize) (s : Slice T) :
    Result (Slice (Std.Array T n) × Slice T) :=
  if n.val = 0 then fail .panic else ok (Chunks.full n s, Chunks.tail n s)

def core.slice.Slice.chunks_exact_mut {T : Type} (s : Slice T) (w : Usize) :
    Result (core.slice.iter.ChunksExactMut T × (core.slice.iter.ChunksExactMut T → Slice T)) :=
  if w.val = 0 then fail .panic else ok (⟨s, w.val, 0⟩, fun it => it.buf)

def core.slice.iter.ChunksExactMut.Insts.CoreIterTraitsIteratorIteratorMutASlice.next
    {T : Type} (it : core.slice.iter.ChunksExactMut T) :
    Result (Option (Slice T) × core.slice.iter.ChunksExactMut T ×
      (core.slice.iter.ChunksExactMut T → Option (Slice T) → core.slice.iter.ChunksExactMut T)) :=
  if it.offset + it.width ≤ it.buf.val.length then
    let back (rest : core.slice.iter.ChunksExactMut T) (value : Option (Slice T)) :=
      match value with
      | none => rest
      | some chunk => { rest with buf := rest.buf.setSlice! it.offset chunk.val }
    ok (some (Chunks.view it.buf it.offset it.width), { it with offset := it.offset + it.width }, back)
  else ok (none, it, fun rest _ => rest)

/-! ### Bidirectional mixed `Zip` supporting both `(MutIter, SharedIter)` and `(SharedIter, MutIter)`. -/
namespace core.iter
open Aeneas.Std.core.iter

structure traits.iterator.Iterator (I : Type u) (T : Type v) where
  next : I → Result (Option T × I × (I → Option T → I))

structure traits.collect.IntoIterator (X : Type u) (T : Type v) (I : Type w) where
  into_iter : X → Result I

def traits.collect.IntoIterator.Blanket {I T : Type _}
    (_ : traits.iterator.Iterator I T) : traits.collect.IntoIterator I T I :=
  { into_iter := ok }

class ZipConstruct (L : Type _) (D : Type _)
    (I : outParam (Type _)) (J : outParam (Type _)) (X : outParam (Type _)) (Out : outParam (Type _)) where
  build : L → D → I → X → Result (adapters.zip.Zip I J × (adapters.zip.Zip I J → Out))

instance {I T J U X : Type _} :
    ZipConstruct
      (traits.iterator.Iterator I T)
      (Aeneas.Std.core.iter.traits.collect.IntoIterator X U J)
      I J X I where
  build _ d it s := do
    let jt ← d.into_iter s
    ok (⟨it, jt⟩, fun z => z.fst)

instance {I T J U X : Type _} :
    ZipConstruct
      (Aeneas.Std.core.iter.traits.iterator.Iterator I T)
      (traits.collect.IntoIterator X U J)
      I J X J where
  build _ d it s := do
    let jt ← d.into_iter s
    ok (⟨it, jt⟩, fun z => z.snd)

@[trait_default]
def traits.iterator.Iterator.zip.trait_default
    {L D I J X Out : Type _} [zc : ZipConstruct L D I J X Out]
    (l : L) (d : D) (it : I) (s : X) :
    Result (adapters.zip.Zip I J × (adapters.zip.Zip I J → Out)) :=
  zc.build l d it s

class ZipStep (L : Type _) (R : Type _)
    (I : outParam (Type _)) (T : outParam (Type _))
    (J : outParam (Type _)) (U : outParam (Type _)) where
  step : L → R → adapters.zip.Zip I J →
    Result (Option (T × U) × adapters.zip.Zip I J ×
      (adapters.zip.Zip I J → Option (T × U) → adapters.zip.Zip I J))

instance {I T J U : Type _} :
    ZipStep
      (traits.iterator.Iterator I T)
      (Aeneas.Std.core.iter.traits.iterator.Iterator J U)
      I T J U where
  step l r s := do
    let (a, i, f) ← l.next s.fst
    let back := fun (z : adapters.zip.Zip I J) (v : Option (T × U)) =>
      { z with fst := f z.fst (v.map Prod.fst) }
    match a with
    | none => ok (none, ⟨i, s.snd⟩, back)
    | some x =>
      let (b, j) ← r.next s.snd
      match b with
      | none => ok (none, ⟨i, j⟩, back)
      | some y => ok (some (x, y), ⟨i, j⟩, back)

instance {I T J U : Type _} :
    ZipStep
      (Aeneas.Std.core.iter.traits.iterator.Iterator I T)
      (traits.iterator.Iterator J U)
      I T J U where
  step l r s := do
    let (a, i) ← l.next s.fst
    match a with
    | none => ok (none, ⟨i, s.snd⟩, fun z _ => z)
    | some x =>
      let (b, j, g) ← r.next s.snd
      let back := fun (z : adapters.zip.Zip I J) (v : Option (T × U)) =>
        { z with snd := g z.snd (v.map Prod.snd) }
      match b with
      | none => ok (none, ⟨i, j⟩, back)
      | some y => ok (some (x, y), ⟨i, j⟩, back)

def adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next
    {L R I T J U : Type _} [zs : ZipStep L R I T J U]
    (l : L) (r : R) (s : adapters.zip.Zip I J) :
    Result (Option (T × U) × adapters.zip.Zip I J ×
      (adapters.zip.Zip I J → Option (T × U) → adapters.zip.Zip I J)) :=
  zs.step l r s

end core.iter
end output_api
