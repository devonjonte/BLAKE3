-- Zero-axiom external type models for the `output` verification suite.
module
public import Aeneas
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

/-- Model of `core::mem::MaybeUninit<T>` (`none` = uninitialized, `some v` = initialized). -/
abbrev core.mem.maybe_uninit.MaybeUninit (T : Type u) : Type u := Option T

/-- Value-preserving model of `core::ptr::NonNull<T>` (captures source slice
    content and extent; raw addresses and allocation identity are not modeled). -/
inductive core.ptr.non_null.NonNull (_ : Type) : Type 1 where
  | mkDangling
  | mkPtr (A : Type) (val : A)

/-- Model of `core::slice::iter::ChunksExactMut<'a, T>`. -/
structure core.slice.iter.ChunksExactMut (T : Type) where
  buf : Slice T
  width : Nat
  offset : Nat
