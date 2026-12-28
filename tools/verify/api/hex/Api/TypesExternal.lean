-- Zero-axiom external type model for the `hex` verification suite.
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

/-- Value-preserving model of `core::ptr::NonNull<T>`: distinguishes
    `NonNull::dangling()` from a non-null pointer derived via `NonNull::from`
    and preserves the source slice value and extent across `NonNull::cast`.
    Raw pointer addresses, allocation identity, alignment, and memory aliasing
    are not modeled (distinct equal-valued slices are indistinguishable). -/
inductive core.ptr.non_null.NonNull (_ : Type) : Type 1 where
  | mkDangling
  | mkPtr (A : Type) (val : A)
