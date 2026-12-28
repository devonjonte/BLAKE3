import Api.Funs

/-! Zero-`Host`, zero-opaque-crate-function Lean 4.36.0 proofs for pure-Rust
    `src/lib.rs` hash and key conversions:
    - `Hash::from_slice` exact length-32 acceptance and non-32 refusal
    - `Hash::from_slice (h.as_slice()) = Ok(h)` exact round-trip
    - `Hash::from_bytes` / `Hash::as_bytes` exact round-trip
    - `ContextKey::as_bytes` exact byte-array preservation -/
open Aeneas Aeneas.Std Result hex_api
namespace HexVerify

private theorem hash_len (h : Hash) : h.val.length = 32 := by
  have := h.property; simp [this]

/-- `Hash::from_slice` accepts every 32-byte slice with exact byte preservation. -/
theorem hash_from_slice_exact (bytes : Slice U8) (hlen : bytes.val.length = 32) :
    ∃ h : Hash, Hash.from_slice bytes = ok (.Ok h) ∧ h.val = bytes.val := by
  refine ⟨Array.from bytes.val (by simp [hlen]), ?_, Array.from_val _ _⟩
  unfold Hash.from_slice Hash.from_bytes
  simp [core.array.TryFromArrayCopySlice.try_from, hlen,
        core.result.Result.Insts.CoreOpsTry.branch, bind_ok]

/-- `Hash::from_slice` refuses every slice whose length is not 32 bytes. -/
theorem hash_from_slice_refuses_bad_len (bytes : Slice U8) (hne : bytes.val.length ≠ 32) :
    Hash.from_slice bytes = ok (.Err ()) := by
  unfold Hash.from_slice
  simp [core.array.TryFromArrayCopySlice.try_from, hne,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, bind_ok]

/-- Exact round-trip: `Hash::from_slice (h.as_slice()) = Ok(h)` for every `h : Hash`. -/
theorem hash_from_slice_as_slice_roundtrip (h : Hash) :
    (do let s ← Hash.as_slice h; Hash.from_slice s) = ok (.Ok h) := by
  unfold Hash.as_slice
  rw [bind_ok]
  have hlen : (Array.to_slice h).val.length = 32 := by simp [Array.to_slice, hash_len h]
  obtain ⟨h', heval, hval⟩ := hash_from_slice_exact (Array.to_slice h) hlen
  have heq : h' = h := Aeneas.Std.Array.ext h' h (by simpa [Array.to_slice] using hval)
  rw [heval, heq]

/-- Exact byte-array round-trip: `Hash::from_bytes` and `Hash::as_bytes`. -/
theorem hash_bytes_roundtrip (bytes : Array U8 32#usize) :
    (do let h ← Hash.from_bytes bytes; Hash.as_bytes h) = ok bytes := by
  simp [Hash.from_bytes, Hash.as_bytes]

/-- `ContextKey::as_bytes` returns the underlying 32-byte array unchanged. -/
theorem context_key_as_bytes_exact (k : ContextKey) :
    ContextKey.as_bytes k = ok k := by
  unfold ContextKey.as_bytes; rfl

end HexVerify
