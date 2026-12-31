import Initialize

/-! The first public calls after the observed startup, on Arm64. -/
open Aeneas Aeneas.Std Result ControlFlow actual_api OneBlock Checked
namespace Launch
open Walk
variable [pending : Pending] [hot : RootCalls]

/-- Before publication (either `0` uninit or `1` initializing), even a
    nonzero high byte cannot license hashing. No assumption on any native worker. -/
theorem too_early (r : Runtime) (hi lo : U8) (x : Input)
    (unpub : lo = 0#u8 ∨ lo = 1#u8)
    (read : r.startup.read ⟨0#u16⟩ .Relaxed = ok (slot hi lo)) :
    @convenience.hash r pending hot x = fail .panic := by
  rw [convenience.hash,hash_serial_cold,premature r hi lo unpub read,bind_fail]

/-- The first call after initialization, without a Ready premise.
    Applies to all three `Mode` variants unconditionally for any `x` up to one chunk. -/
theorem short (r : Runtime) (before now : U8) (checks : Result (Platform × Usize))
    (seen : U16) (native : ChunkKernel.Calls hot false) (x : Input) (small : x.val.length ≤ 1024) :
    invoke r before now checks seen (fun h => @convenience.hash h pending hot x) =
      expected now checks seen (Blake3.hash (bytes x.val) 32).data.toList ∧
    ∀ m : Mode,
      invoke r before now checks seen (fun h => @convenience.hash_with h pending hot m x) =
        expected now checks seen (Entry.output m x) := by
  constructor
  · apply deliver; intro h ready
    let _ : Runtime := h
    obtain ⟨d,call,_,value⟩ := Serial.plain_short ready native x small
    exact ⟨d,call,value⟩
  · intro m
    apply deliver; intro h ready
    let _ : Runtime := h
    cases m with
    | Plain =>
      obtain ⟨d,_,call,value⟩ := Serial.plain_short ready native x small
      exact ⟨d,call,value⟩
    | Keyed k => exact Serial.keyed_short ready native k x small
    | DeriveKey ck => exact Entry.with_from (.DeriveKey ck) x (.derive ck) (Serial.cold ready native x small)

end Launch
