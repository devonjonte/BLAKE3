-- Zero-axiom Rust `core::` standard library models for the `hex` verification suite.
-- Zero runtime hooks, zero `Host` class, zero custom axioms.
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
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000

open hex_api

/-- Standard Rust `usize::try_from(x: u64)` modeled via checked `UScalar.cast`. -/
def Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from
    (x : Std.U64) : Result (core.result.Result Std.Usize core.num.error.TryFromIntError) :=
  if _h : x.val ≤ UScalar.max .Usize then
    ok (.Ok (UScalar.cast .Usize x))
  else
    ok (.Err ())

/-- Unreachable formatter for `TryFromIntError` (only invoked on panic). -/
def core.num.error.TryFromIntError.Insts.CoreFmtDebug.fmt
    (_ : core.num.error.TryFromIntError) (_ : core.fmt.Formatter) :
    Result ((core.result.Result Unit core.fmt.Error) × core.fmt.Formatter) :=
  fail .panic

/-- Standard Rust `u64::wrapping_neg(x)` (`0u64.wrapping_sub(x)`). -/
def core.num.U64.wrapping_neg (x : Std.U64) : Result Std.U64 :=
  ok (Std.U64.wrapping_sub 0#u64 x)

/-- Standard Rust `usize::saturating_mul(a, b)` (clamped at `usize::MAX`). -/
def core.num.Usize.saturating_mul (a b : Std.Usize) : Result Std.Usize :=
  ok (UScalar.mk (ty := .Usize) (BitVec.ofNat _ (min (a.val * b.val) (UScalar.max .Usize))))

/-- Standard Rust `Option::and_then`. -/
def core.option.Option.and_then
    {T : Type _} {U : Type _} {F : Type _}
    (inst : core.ops.function.FnOnce F T (Option U))
    (opt : Option T) (f : F) : Result (Option U) :=
  match opt with
  | none => ok none
  | some x => inst.call_once f x

/-- Standard Rust `NonNull::dangling`, `NonNull::cast`, and `NonNull::from`. -/
def core.ptr.non_null.NonNull.dangling (T : Type) :
    Result (core.ptr.non_null.NonNull T) :=
  ok .mkDangling

def core.ptr.non_null.NonNull.cast {T : Type} (U : Type)
    (p : core.ptr.non_null.NonNull T) : Result (core.ptr.non_null.NonNull U) :=
  match p with
  | .mkDangling => ok .mkDangling
  | .mkPtr A v => ok (.mkPtr A v)

def core.ptr.non_null.NonNull.Insts.CoreConvertFromShared0T.from {T : Type}
    (x : T) : Result (core.ptr.non_null.NonNull T) :=
  ok (.mkPtr T x)

/-- Short-circuiting recursive model of `core::slice::iter::Iter::any`. -/
def sliceIterAnyAux {T F : Type _}
    (fnm : core.ops.function.FnMut F T Bool)
    (s : Slice T) : Nat → F → Nat → Result (Bool × core.slice.iter.Iter T)
  | 0, _, idx => ok (false, ⟨s, idx⟩)
  | fuel + 1, f, idx =>
    if h : idx < s.val.length then do
      let (b, f') ← fnm.call_mut f (s.val[idx]'h)
      if b then ok (true, ⟨s, idx + 1⟩)
      else sliceIterAnyAux fnm s fuel f' (idx + 1)
    else ok (false, ⟨s, idx⟩)

/-- Short-circuiting recursive model of `core::slice::iter::Iter::all`. -/
def sliceIterAllAux {T F : Type _}
    (fnm : core.ops.function.FnMut F T Bool)
    (s : Slice T) : Nat → F → Nat → Result (Bool × core.slice.iter.Iter T)
  | 0, _, idx => ok (true, ⟨s, idx⟩)
  | fuel + 1, f, idx =>
    if h : idx < s.val.length then do
      let (b, f') ← fnm.call_mut f (s.val[idx]'h)
      if b then sliceIterAllAux fnm s fuel f' (idx + 1)
      else ok (false, ⟨s, idx + 1⟩)
    else ok (true, ⟨s, idx⟩)

def core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any
    {T F : Type _} (fnm : core.ops.function.FnMut F T Bool)
    (it : core.slice.iter.Iter T) (f : F) :
    Result (Bool × core.slice.iter.Iter T) :=
  sliceIterAnyAux fnm it.slice (it.slice.val.length - it.i) f it.i

def core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.all
    {T F : Type _} (fnm : core.ops.function.FnMut F T Bool)
    (it : core.slice.iter.Iter T) (f : F) :
    Result (Bool × core.slice.iter.Iter T) :=
  sliceIterAllAux fnm it.slice (it.slice.val.length - it.i) f it.i

/-- Default `Iterator::any` / `Iterator::all` loops (faithful to `core::iter::Iterator`). -/
def core.iter.traits.iterator.Iterator.any.default
    {Self F Item : Type _}
    (itInst : core.iter.traits.iterator.Iterator Self Item)
    (fnm : core.ops.function.FnMut F Item Bool)
    (it : Self) (f : F) : Result (Bool × Self) :=
  loop (fun (cur, st) => do
    let (opt, cur') ← itInst.next cur
    match opt with
    | none => ok (done (false, cur'))
    | some x => do
      let (b, st') ← fnm.call_mut st x
      if b then ok (done (true, cur')) else ok (cont (cur', st'))) (it, f)

def core.iter.traits.iterator.Iterator.all.default
    {Self F Item : Type _}
    (itInst : core.iter.traits.iterator.Iterator Self Item)
    (fnm : core.ops.function.FnMut F Item Bool)
    (it : Self) (f : F) : Result (Bool × Self) :=
  loop (fun (cur, st) => do
    let (opt, cur') ← itInst.next cur
    match opt with
    | none => ok (done (true, cur'))
    | some x => do
      let (b, st') ← fnm.call_mut st x
      if b then ok (cont (cur', st')) else ok (done (false, cur'))) (it, f)
