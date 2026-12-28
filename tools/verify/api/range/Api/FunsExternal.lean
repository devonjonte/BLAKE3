module
public import Aeneas
public import Api.Types
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.concreteInstances false

def _root_.Aeneas.Std.Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from (x : U64) :=
  core.num.tryFromUScalar .Usize x

namespace range_api

/-- Closure-returning-row trait model matching `block.py:bind_dispatch`. -/
structure FnMutWithRow (OUT : Usize) (F : Type u) (Args : Type v) (B : Type w) where
  call_mut : F → Args → Result (B × F × Slice (Std.Array U8 OUT))

def core.iter.traits.iterator.Iterator.enumerate.default {Self : Type _} (self : Self) :
    Result (core.iter.adapters.enumerate.Enumerate Self ×
            (core.iter.adapters.enumerate.Enumerate Self → Self)) :=
  ok ({ iter := self, count := 0#usize }, fun e => e.iter)

/-- Mutable-iterator trait used by Aeneas for `IterMut<'a, T>::enumerate()`. -/
structure core.iter.traits.iterator.Iterator (Self : Type _) (Item : Type _) where
  next : Self → Result ((Option Item) × Self × (Self → Option Item → Self))
  enumerate : Self → Result (core.iter.adapters.enumerate.Enumerate Self ×
                             (core.iter.adapters.enumerate.Enumerate Self → Self)) :=
    core.iter.traits.iterator.Iterator.enumerate.default

@[trait_default]
def core.iter.traits.iterator.Iterator.enumerate.trait_default {Self Item : Type _}
    (_ : core.iter.traits.iterator.Iterator Self Item) (self : Self) :
    Result (core.iter.adapters.enumerate.Enumerate Self ×
            (core.iter.adapters.enumerate.Enumerate Self → Self)) :=
  core.iter.traits.iterator.Iterator.enumerate.default self

def core.iter.adapters.enumerate.IteratorEnumerate.next {I Item : Type _}
    (inst : core.iter.traits.iterator.Iterator I Item)
    (self : core.iter.adapters.enumerate.Enumerate I) :
    Result ((Option (Std.Usize × Item)) × core.iter.adapters.enumerate.Enumerate I ×
            (core.iter.adapters.enumerate.Enumerate I → Option (Std.Usize × Item) →
             core.iter.adapters.enumerate.Enumerate I)) := do
  let (opt, iter', back) ← inst.next self.iter
  match opt with
  | none => ok (none, { iter := iter', count := self.count },
                fun e _ => { e with iter := back e.iter none })
  | some a =>
    let count' ← self.count + 1#usize
    ok (some (self.count, a), { iter := iter', count := count' }, fun e r =>
      match r with
      | none => { e with iter := back e.iter none }
      | some (_, a') => { e with iter := back e.iter (some a') })

/-- Universally quantified backend hooks for `compress_tiled_range`,
    `compress_counter_range_on`, and `Compressor::compress_counter_range{,_trunc16}`
    (zero custom axioms). -/
class CounterRangeHost where
  compress_one_at : (OUT : Std.Usize) → Slice Std.U8 → Std.U64 → Array Std.U32 8#usize →
    Std.U8 → platform.Platform → Result (Array Std.U8 OUT)
  compress_many_at_on : {N OUT : Std.Usize} → Slice (Array Std.U8 N) → Slice Std.U64 →
    Array Std.U32 8#usize → Std.U8 → Slice (Array Std.U8 OUT) → platform.Platform →
    Result (Slice (Array Std.U8 OUT))
  compress_range0_on : {OUT : Std.Usize} → Std.U64 → Array Std.U32 8#usize → Std.U8 →
    Slice (Array Std.U8 OUT) → platform.Platform → Result (Slice (Array Std.U8 OUT))
  compress_range16_on : {OUT : Std.Usize} → Slice Std.U8 → Std.U64 → Array Std.U32 8#usize →
    Std.U8 → Slice (Array Std.U8 OUT) → platform.Platform → Result (Slice (Array Std.U8 OUT))
  turn_if : throughput.Compressor → Bool → Result platform.Sme2Turn

variable [host : CounterRangeHost]

abbrev ffi_packed.compress_one_at := host.compress_one_at
abbrev ffi_packed.compress_many_at_on := @host.compress_many_at_on
abbrev ffi_tweak.compress_range0_on := @host.compress_range0_on
abbrev ffi_tweak.compress_range16_on := @host.compress_range16_on
abbrev throughput.Compressor.turn_if := host.turn_if
def platform.Sme2Turn.Insts.CoreOpsDropDrop.drop (t : platform.Sme2Turn) :
    Result platform.Sme2Turn := ok t

end range_api
