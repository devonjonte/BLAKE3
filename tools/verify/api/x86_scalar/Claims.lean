import ScalarCompress

/-! Top-level claims manifest for `tools/verify/api/x86_scalar/` (2 zero-opaque,
    zero-assembly-hypothesis cryptographic proofs covering the shipped pure-Rust
    x86-64 scalar compression core `compress_x86_scalar_le32_state` and
    `compress_in_place_x86_scalar_le32` against C2SP `Blake3.BLAKE3_COMPRESS`). -/
open X86Scalar

#print axioms X86Scalar.state_eq
#print axioms X86Scalar.compress_eq
