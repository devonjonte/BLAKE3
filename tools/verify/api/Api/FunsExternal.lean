module
public import Api.Scratch
@[expose] public section
open Aeneas Aeneas.Std Result
namespace actual_api

/-- Aeneas knows the generic checked conversion, not this specialization. -/
def Usize.Insts.CoreConvertTryFromU64TryFromIntError.try_from (x : U64) :=
  core.num.tryFromUScalar .Usize x

/-- Unreachable: Split.walk proves the checked conversion succeeds. Do
    not give the unavailable formatter a successful result. -/
def core.num.error.TryFromIntError.Insts.CoreFmtDebug.fmt
    (_ : core.num.error.TryFromIntError) (_ : core.fmt.Formatter) :
    Result (core.result.Result Unit core.fmt.Error × core.fmt.Formatter) := fail .panic

/-- The walk calls contains on a fresh inclusive range of usize. -/
def core.ops.range.RangeInclusive.contains {I T : Type _}
    (_ : core.cmp.PartialOrd I I) (lo : core.cmp.PartialOrd I T) (hi : core.cmp.PartialOrd T I)
    (r : core.ops.range.RangeInclusive I) (x : T) : Result Bool := do
  if r.exhausted then ok false else
    let first ← lo.le r.start x
    if first then hi.le x r.«end» else ok false

/-- The cold-call guard is a fresh half-open range. -/
def core.ops.range.Range.contains {I T : Type _} (_ : core.cmp.PartialOrd I I)
    (lo : core.cmp.PartialOrd I T) (hi : core.cmp.PartialOrd T I)
    (r : core.ops.range.Range I) (x : T) : Result Bool := do
  let first ← lo.le r.start x
  if first then hi.lt x r.«end» else ok false

/-- Rust's u64::trailing_zeros returns a u32, including 64 on zero. -/
def core.num.U64.trailing_zeros (n : U64) : Result U32 :=
  ok ⟨.ofNat _ n.bv.ctz.toNat⟩

/-- Rust's usize::trailing_zeros returns a u32, including `Usize.numBits` on zero. -/
def core.num.Usize.trailing_zeros (n : Usize) : Result U32 :=
  ok ⟨.ofNat _ n.bv.ctz.toNat⟩

/-- Rust's `usize::next_multiple_of`: smallest multiple of `rhs` at least `n`, panicking on 0 or overflow. -/
def core.num.Usize.next_multiple_of (n rhs : Usize) : Result Usize :=
  if rhs.val = 0 then fail .panic
  else
    let rem := n.val % rhs.val
    let res := if rem = 0 then n.val else n.val + (rhs.val - rem)
    if res ≤ Usize.max then ok ⟨.ofNat _ res⟩ else fail .panic

/-- Single-element slice view of a reference (`core::slice::from_ref`). -/
def core.slice.raw.from_ref {T : Type u} (x : T) : Result (Slice T) :=
  ok (.from [x] (by simp [Usize.max]; scalar_tac))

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

/-- Flatten a shared slice of fixed-size arrays in order. The parent call
    uses exactly two 32-byte arrays. -/
def core.slice.SliceArray.as_flattened {T : Type u} {N : Usize} (s : Slice (Std.Array T N)) :
    Result (Slice T) :=
  let flat := s.val.flatMap Std.Array.val
  if h : flat.length ≤ Usize.max then ok (.from flat h) else fail .panic

/-- Partition a flattened byte list back into `k` fixed-size arrays of length `N`. -/
def unflattenChunks {T : Type u} (N : Usize) : Nat → List T → List (Std.Array T N)
  | 0, _ => []
  | k + 1, xs =>
      if h : (xs.take N.val).length = N.val then
        Std.Array.from (xs.take N.val) h :: unflattenChunks N k (xs.drop N.val)
      else []

/-- Flatten a mutable slice of fixed-size arrays in order and write updates back
    into `N`-element rows. -/
def core.slice.SliceArray.as_flattened_mut {T : Type u} {N : Usize} (s : Slice (Std.Array T N)) :
    Result (Slice T × (Slice T → Slice (Std.Array T N))) :=
  let flat := s.val.flatMap Std.Array.val
  if h : flat.length ≤ Usize.max then
    ok (.from flat h, fun flat' =>
      let rows := unflattenChunks N s.val.length flat'.val
      if hr : rows.length ≤ Usize.max then .from rows hr else s)
  else fail .panic

/-- Value view of the slice backing `input`. Unlike an address token this
    records the available prefix, including the empty case. The separate
    `last` argument supplies the full last block even at count one. No
    pointer arithmetic, lifetime, allocation or memory claim. -/
structure PrefixPtr (T : Type u) where
  source : Slice T

def core.slice.Slice.as_ptr {T : Type u} (s : Slice T) : Result (PrefixPtr T) := ok ⟨s⟩

/-- Both chunk shims hand off at `hash_chunk_with`, keeping all ten
    arguments and the compile-time kernel choice. Two-chunk child CVs
    and the two atomic operations are separate lower services. -/
class RootCalls where
  chunk : Bool → PrefixPtr U8 → Usize → Block → U8 → CV → U64 → U8 → U8 → U8 → Key → Result Key
  pair : Slice U8 → CV → U64 → U8 → Result (Std.Array Key 2#usize)
  load : platform.Busy → core.sync.atomic.Ordering → Result Bool
  store : platform.Busy → Bool → core.sync.atomic.Ordering → Result Unit

abbrev neon_hybrid.hash_chunk_with [hot : RootCalls] := hot.chunk
abbrev neon_hybrid.hash_two_chunks_unrolled [hot : RootCalls] := hot.pair
def core.sync.atomic.AtomicBoolAlign1U8.new (x : Bool) : Result platform.Busy := ok ⟨x⟩
abbrev core.sync.atomic.AtomicBoolAlign1U8.load [hot : RootCalls] := hot.load
abbrev core.sync.atomic.AtomicBoolAlign1U8.store [hot : RootCalls] := hot.store

def core.sync.atomic.AtomicU16Align2U16.new (x : U16) : Result Detected := ok ⟨x⟩
def core.mem.forget {T : Type u} (_ : T) : Result Unit := ok ()

/-- The `repr(u8)` discriminants of the two Arm64 variants. -/
def platform.Platform.tag : platform.Platform → U8
  | .NEON => 6#u8
  | .SME2 => 7#u8

section
variable [host : Runtime]
abbrev core.sync.atomic.AtomicU16Align2U16.load := host.startup.read
abbrev core.sync.atomic.AtomicU16Align2U16.compare_exchange_weak := host.startup.record
abbrev self_test.run_checks := host.startup.checks
abbrev self_test.fail_stop := host.startup.stop
end

/-- The pinned prelude's `FnMut` has no writeback for a mutable argument.
    Here each of the three callbacks takes one mutable output slice. Aeneas
    returns that slice after the result and the updated closure state. -/
structure FnMutWithRow (OUT : Usize) (F : Type u) (Args : Type v) (B : Type w) where
  call_mut : F → Args → Result (B × F × Slice (Std.Array U8 OUT))

/-- Companion `FnOnce` records matching Aeneas's concrete closure writeback types
    for the three callbacks passed from `hash_packed_tweak_after` to
    `run_packed_aarch64`. -/
structure FnOnceWithRow (OUT : Usize) (F : Type u) (Args : Type v) (B : Type w) where
  call_once : F → Args → Result (B × Slice (Std.Array U8 OUT))

structure FnOnceWithRowUnit (OUT : Usize) (F : Type u) (Args : Type v) where
  call_once : F → Args → Result (Slice (Std.Array U8 OUT))

/-- The four leaf FFI wrappers beneath `hash_packed_tweak_groups`. The entire
    AArch64 packed-tweak dispatch ladder (`hash_packed_tweak_groups`,
    `hash_packed_tweak_neon`, `hash_packed_tweak_after`, and `run_packed_aarch64`)
    is translated and proved directly in Lean. -/
class TweakGroups where
  sme2_19 : {N OUT : Usize} → Slice (Std.Array U8 N) → Slice U64 → CV → U32 →
    Slice (Std.Array U8 OUT) → Usize → Result (Bool × Slice (Std.Array U8 OUT))
  sme2_16 : {N OUT : Usize} → Slice (Std.Array U8 N) → Slice U64 → CV → U32 →
    Slice (Std.Array U8 OUT) → Usize → Usize → Result (Bool × Slice (Std.Array U8 OUT))
  neon : {N OUT : Usize} → Usize → Slice (Std.Array U8 N) → Slice U64 → CV → U32 →
    Slice (Std.Array U8 OUT) → Usize → Usize → Result (Slice (Std.Array U8 OUT))
  neon_tail : {N OUT : Usize} → Usize → Slice (Std.Array U8 N) → Slice U64 → CV → U32 →
    Slice (Std.Array U8 OUT) → Result (Slice (Std.Array U8 OUT))

abbrev ffi_packed.call_sme2_tweak19 [groups : TweakGroups] {N OUT : Usize} :=
  @TweakGroups.sme2_19 groups N OUT
abbrev ffi_packed.call_sme2_tweak [groups : TweakGroups] {N OUT : Usize} :=
  @TweakGroups.sme2_16 groups N OUT
abbrev ffi_packed.call_neon_tweak [groups : TweakGroups] {N OUT : Usize} (W : Usize) :=
  @TweakGroups.neon groups N OUT W
abbrev ffi_packed.call_neon_tweak_tail [groups : TweakGroups] {N OUT : Usize} (W : Usize) :=
  @TweakGroups.neon_tail groups N OUT W

/-- The thin leaf FFI boundaries beneath the four `tree::PlatformKernels` batch
    methods (`chunks`, `parents`, `subtree`, `children`). All Rust dispatch,
    plan-table scheduling (`CHUNK_PLAN_TABLE`, `PARENT_PLAN_TABLE`,
    `PLAIN_PLAN_TABLE`, `OTHER_PLAN_TABLE`), partial-chunk `ChunkState`,
    SME2 flat-walk parent reduction (`walk_in_reduce_slices`), and bounded-stack
    NEON fallback (`walk_neon_contended`) are translated and proved directly
    inside Lean (`WalkDispatch.lean`). -/
class Pending where
  sha3_detected : Result Bool
  apple_cores : Result Bool
  compress_blocks : CV → PrefixPtr U8 → Usize → U64 → U8 → U8 → Result CV
  neon_chunk_kernel : neon_hybrid.FamilyKind → Usize → Slice (Std.Array U8 1024#usize) →
    CV → U64 → U64 → Slice U8 → Result (Slice U8)
  neon_parent_kernel : neon_hybrid.FamilyKind → Usize → Slice (Std.Array U8 64#usize) →
    CV → U64 → Slice U8 → Result (Slice U8)
  neon_whole_partial_k2 : Std.Array U8 1024#usize → Slice U8 → CV → U64 →
    U8 → U8 → U8 → Slice U8 → Result (Slice U8)
  neon_partial_q : Usize → Slice (Std.Array U8 1024#usize) → Slice U8 →
    CV → U64 → U64 → Slice U8 → Result (Slice U8)
  sme2_packed64 : Slice U8 → CV → U32 → Usize → Slice U8 → Result (Bool × Slice U8)
  sme2_hash16_chunks : Slice (Std.Array U8 1024#usize) → CV → U64 → U32 →
    Usize → Slice U8 → Result (Bool × Slice U8)
  sme2_flat_chunks : Slice (Std.Array U8 1024#usize) → Slice (Std.Array U8 1024#usize) →
    CV → U64 → U32 → Slice U8 → Slice U8 → Usize → Usize → Usize →
    Result (Bool × Slice U8 × Slice U8)
  sme2_hash16_parents : Slice U8 → CV → U32 → Slice U8 → Usize → Result (Bool × Slice U8)
  sme2_flat_workspace : Option (Std.Array U8 1024#usize) → Slice U8 → Usize → CV →
    U64 → U8 → Usize → Slice U8 → Usize → (Usize × Usize) → Usize → Usize →
    Result (Option Usize × Slice U8)

section
variable [pending : Pending]
abbrev neon_hybrid.sha3_detected := pending.sha3_detected
abbrev neon_hybrid.apple_cores := pending.apple_cores
abbrev neon_hybrid.compress_blocks := pending.compress_blocks
abbrev neon_hybrid.call_neon_chunk_kernel := pending.neon_chunk_kernel
abbrev neon_hybrid.call_neon_parent_kernel := pending.neon_parent_kernel
abbrev neon_hybrid.call_whole_and_partial_k2_leaf := pending.neon_whole_partial_k2
abbrev neon_hybrid.call_neon_partial_q := pending.neon_partial_q
abbrev sme2.call_sme2_packed64 := pending.sme2_packed64
abbrev sme2.call_sme2_hash16_chunks := pending.sme2_hash16_chunks
abbrev sme2.call_sme2_flat_chunks := pending.sme2_flat_chunks
abbrev sme2.call_sme2_hash16_parents := pending.sme2_hash16_parents
abbrev sme2.call_sme2_flat_workspace := pending.sme2_flat_workspace
end
end actual_api
