module
public import Aeneas
public import Api.Types
@[expose] public section
open Aeneas Aeneas.Std Result
set_option linter.dupNamespace false
set_option linter.concreteInstances false

namespace extra_api

/-- Abstract runtime boundary for opaque constant-time assembly (`ct::eq_32`),
    one-shot `hash_serial`, and `TreeHasher::bare_parent_cv`.
    (`platform::words_from_le_bytes_32` is extracted and proved directly in
    `DomainMode.lean` with zero runtime assumptions.) -/
class ExtraRuntime where
  ct_eq_32 : Std.Array U8 32#usize → Std.Array U8 32#usize → Result Bool
  hash_serial : Slice U8 → Std.Array U32 8#usize → U8 → Result Hash
  bare_parent_cv :
    throughput.TreeHasher → Std.Array U8 32#usize → Std.Array U8 32#usize →
      Result (Std.Array U8 32#usize)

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

end Chunks

def core.slice.Slice.as_chunks {T : Type u} (n : Usize) (s : Slice T) :
    Result (Slice (Std.Array T n) × Slice T) :=
  if n.val = 0 then fail .panic else ok (Chunks.full n s, Chunks.tail n s)

namespace core.iter
open Aeneas.Std.core.iter

structure traits.iterator.Iterator (I : Type u) (T : Type v) where
  next : I → Result (Option T × I × (I → Option T → I))

@[trait_default] def traits.iterator.Iterator.zip.trait_default {I T J U X : Type _}
    (_ : traits.iterator.Iterator I T) (d : Aeneas.Std.core.iter.traits.collect.IntoIterator X U J)
    (it : I) (s : X) : Result (adapters.zip.Zip I J × (adapters.zip.Zip I J → I)) := do
  let jt ← d.into_iter s
  ok (⟨it, jt⟩, fun z => z.fst)

def adapters.zip.Zip.Insts.CoreIterTraitsIteratorIteratorPair.next {I T J U : Type _}
    (l : traits.iterator.Iterator I T) (r : Aeneas.Std.core.iter.traits.iterator.Iterator J U)
    (s : adapters.zip.Zip I J) : Result (Option (T × U) × adapters.zip.Zip I J ×
      (adapters.zip.Zip I J → Option (T × U) → adapters.zip.Zip I J)) := do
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

end core.iter

/-- UTF-8 byte-slice conversion for string literals inside `extra_api`, avoiding `by decide`
    string-literal reduction proofs in Lean 4.36 `leanchecker --from-export`. -/
def toStr (s : String) : Str :=
  let bs := s.toUTF8.data.toList.map fun b => (⟨b.toBitVec⟩ : U8)
  if h : bs.length ≤ Usize.max then Slice.from bs h else Slice.from [] (Nat.zero_le _)

def U64.Insts.CoreConvertTryFromUsizeTryFromIntError.try_from (x : Usize) :=
  core.num.tryFromUScalar .U64 x

def core.num.U64.trailing_zeros (n : U64) : Result U32 :=
  ok ⟨.ofNat _ n.bv.ctz.toNat⟩

def core.num.niche_types.NonZeroU64Inner.Insts.CoreCloneClone.clone
    (x : core.num.niche_types.NonZeroU64Inner) : Result core.num.niche_types.NonZeroU64Inner := ok x

def core.num.nonzero.NonZero.new
    {T : Type _} {Clause0_NonZeroInner : Type _}
    (_ : core.num.nonzero.ZeroablePrimitive T Clause0_NonZeroInner) (x : T) :
    Result (Option (core.num.nonzero.NonZero T Clause0_NonZeroInner)) := ok (some x)

def core.num.nonzero.NonZero.get
    {T : Type _} {Clause0_NonZeroInner : Type _}
    (_ : core.num.nonzero.ZeroablePrimitive T Clause0_NonZeroInner)
    (x : core.num.nonzero.NonZero T Clause0_NonZeroInner) : Result T := ok x

def core.num.nonzero.NonZero.Insts.CoreCmpPartialEqNonZero.eq
    {T : Type _} {Clause0_NonZeroInner : Type _}
    (_ : core.num.nonzero.ZeroablePrimitive T Clause0_NonZeroInner)
    (cmpPartialEqInst : core.cmp.PartialEq T T)
    (a b : core.num.nonzero.NonZero T Clause0_NonZeroInner) : Result Bool :=
  cmpPartialEqInst.eq a b

def core.result.Result.ok {T E : Type _} (r : core.result.Result T E) : Aeneas.Std.Result (Option T) :=
  match r with
  | .Ok x => Aeneas.Std.Result.ok (some x)
  | .Err _ => Aeneas.Std.Result.ok none

def core.option.Option.and_then {T U F : Type _}
    (inst : core.ops.function.FnOnce F T (Option U))
    (o : Option T) (f : F) : Result (Option U) :=
  match o with
  | none => ok none
  | some x => inst.call_once f x

def core.str.Str.as_bytes (s : Str) : Result (Slice U8) :=
  ok s

def core.fmt.num.imp.DisplayUsize.fmt (_ : Usize) (f : core.fmt.Formatter) :
    Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) := ok (.Ok (), f)

def core.fmt.num.imp.DisplayU32.fmt (_ : U32) (f : core.fmt.Formatter) :
    Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) := ok (.Ok (), f)

def core.fmt.num.imp.DisplayU64.fmt (_ : U64) (f : core.fmt.Formatter) :
    Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) := ok (.Ok (), f)

def dummyFmtArg : core.fmt.rt.Argument := ()
def dummyFmtArgs : core.fmt.Arguments := ()

def core.fmt.rt.Argument.new_display {T : Type _} (_ : core.fmt.Display T) (_ : T) :
    Result core.fmt.rt.Argument := ok dummyFmtArg

def core.fmt.rt.Argument.new_debug {T : Type _} (_ : core.fmt.Debug T) (_ : T) :
    Result core.fmt.rt.Argument := ok dummyFmtArg

def core.fmt.Arguments.new {n m : Usize}
    (_ : Std.Array U8 n) (_ : Std.Array core.fmt.rt.Argument m) :
    Result core.fmt.Arguments := ok dummyFmtArgs

def core.fmt.Arguments.from_str (_ : Str) : Result core.fmt.Arguments :=
  ok dummyFmtArgs

def core.fmt.Formatter.write_fmt (f : core.fmt.Formatter) (_ : core.fmt.Arguments) :
    Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) := ok (.Ok (), f)

def ct.eq_32 [rt : ExtraRuntime] := rt.ct_eq_32
def hash_serial [rt : ExtraRuntime] := rt.hash_serial
def throughput.TreeHasher.bare_parent_cv [rt : ExtraRuntime] := rt.bare_parent_cv

end extra_api
