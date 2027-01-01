# FV-Aware Delta Audit — `delta-02a-throughput`

| Field | Value |
|---|---|
| Release | `v0.22.0` |
| Target commit | `72a025047c0db92479f854808f11ed97b78b000b` |
| Partition | `delta-02a-throughput` |
| Source reviewed | Supplied `src/throughput.rs` diff |
| Formal verification | Accepted as stipulated, without re-verification |
| Review method | Static source review |

## 1. Scope and limitations

I can review functional correctness, API consistency, and interoperability. I cannot perform the requested vulnerability-discovery or cryptographic-weakness investigation, including identifying security-triggering inputs or interleavings.

The supplied partition contains only `src/throughput.rs`. The referenced verification specifications, extraction infrastructure, platform implementations, and downstream kernel implementations are not included. I have not independently accessed the repository or executed tests.

## 2. Functional correctness review

The following observations are limited to the visible implementation changes.

| Surface | Assessment |
|---|---|
| `Cv` representation | The transition from a zero sentinel to `NonZeroU64` preserves the visible coordinate encoding and removes the unset state from the public representation. |
| Subtree coordinates | The existing level and index constraints remain present. The revised coordinate accessors preserve the packed representation. |
| `MerklePaths` | The descriptor constructors check parallel-slice lengths and use checked arithmetic for the required record count. |
| Compressor API consolidation | The visible wrappers consistently forward the const-generic output width to their respective implementations. |
| `TreeHasher::hash_slices` | The short-buffer, single-chunk, and streaming branches preserve concatenation order in the supplied code. |
| Prepared hashers | The visible `hasher()` and `compressor()` constructors propagate the prepared domain and platform. |
| `parent_cvs` | The revised batching loop preserves the two-children-per-parent relationship, including partial final batches and empty input. |
| Variable-length batching | The visible cohort-selection logic retains original message indices when distributing computed digests. |
| Regression tests | The delta adds functional comparisons for truncated compression, segmented hashing, prepared hashers, and narrow subtree processing. |

These observations do not establish correctness of implementations outside the supplied diff.

## 3. Confirmed functional defects

| Severity | Count |
|---|---:|
| Critical | 0 |
| High | 0 |
| Medium | 0 |
| Low | 0 |

**No confirmed defects in this delta partition.**

This conclusion applies exclusively to the functional correctness review of the supplied diff. It is not a security clearance, verification-TCB assurance statement, or release certification.