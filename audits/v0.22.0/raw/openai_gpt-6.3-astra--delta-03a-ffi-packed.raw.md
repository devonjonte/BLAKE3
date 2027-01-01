# BLAKE3-Servil v0.22.0 — Delta-03a-FFI-Packed Review

| Attribute | Value |
|---|---|
| Partition | `delta-03a-ffi-packed` |
| Target commit | `72a025047c0db92479f854808f11ed97b78b000b` |
| Reviewed file | `src/ffi_packed.rs` |
| Evidence | Supplied deterministic Git diff |
| Formal-verification results | Accepted as stipulated |
| Review type | Static functional correctness and interoperability review |

I can assess functional correctness, implementation consistency, and interoperability. I cannot conduct the requested vulnerability-discovery campaign or provide concrete security-triggering inputs and interleavings.

## 1. Functional correctness review

| Changed surface | Assessment |
|---|---|
| Consolidation of ordinary and tweaked packed kernels | Rust call sites consistently adopt the six-argument function-pointer signature. Counter-zero semantics depend on the external kernel contract. |
| `padded_one_group` | Input padding, real-lane count validation, and output-prefix copying are internally consistent. |
| `padded_one_group_with_counters` | Counter padding preserves the correspondence between real input and counter lanes. |
| Const-generic message widths | Conversion from flattened byte slices to fixed-width array slices preserves the intended message indexing. |
| AArch64 SHA3 dispatch | Three-lane grouping, remainder handling, and overlapping output selection are arithmetically consistent with the enclosing message-count constraints. |
| AArch64 two-lane specialization | The wrapper consistently represents the documented two-message operation. |
| SME2 acceptance refactoring | Functional equivalence depends on the implementation of `crate::sme2::accept`, which is absent from the supplied partition. |
| X86 empty-input XOF | The new `0x200` argument is consistently applied to the displayed AVX2 and AVX-512 paths. Its interpretation requires the corresponding external kernel specification. |

## 2. Test-maintenance observation

**Replacement of direct reference comparisons with aggregate golden values**

**Source:** `src/ffi_packed.rs:1303–1311`

```rust
for got in &out {
    golden.add(got);
}
```

```rust
golden.check(want_golden);
```

The previous implementation compared individual results directly against the official implementation. The revised implementation instead checks an aggregate golden value.

A related change at `src/ffi_packed.rs:1672` uses the implementation under review for XOF parity:

```rust
let mut xof = crate::Hasher::new(Mode::Keyed(&key));
```

This changes the nature of the regression evidence and reduces per-case diagnostic specificity. It does not, by itself, establish an incorrect hash result or implementation defect.

**Recommendation:** Retain independently generated reference vectors and document the provenance and reproducible generation procedure for the golden constants.

**Classification:** Test-maintenance observation; not a confirmed functional defect.

## 3. Evidence limitations

The supplied partition does not include the following necessary sources for a complete cross-file correctness assessment:

- `docs/verification-scorecard.md`
- `tools/verify/api/Guarantee.lean`
- `spec/lean/`
- Assembly generators and external kernel specifications
- `crate::sme2::accept`
- `crate::test::Golden`

Accordingly, I have not independently established equivalence between the changed Rust call sites and their external implementations. No compilation, hardware execution, or repository-wide inspection was performed.

## 4. Verdict

**No confirmed defects in this delta partition.**

This verdict is limited to functional correctness issues established by the supplied diff. It is not a security-audit clearance, verification-TCB assessment, or release certification.