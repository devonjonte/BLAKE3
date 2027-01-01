# FV-Aware Delta Correctness Review — `delta-08-ci-supply-chain-docs`

| Field | Value |
|---|---|
| Project | BLAKE3-Servil |
| Target release | `v0.22.0` |
| Partition | `delta-08-ci-supply-chain-docs` |
| Base | `v0.21.0+b3-dg304fyxd2cy674sqs220z42ga22cmmm6j7gcz2tp0hqtzrppdp1` |
| Target commit | `72a025047c0db92479f854808f11ed97b78b000b` |
| Review method | Static inspection of the supplied diff |
| Formal verification results | Accepted as stipulated |

**Scope limitation:** I can review ordinary functional correctness, documentation consistency, and API documentation tooling. I cannot conduct the requested vulnerability-discovery or cryptanalytic audit. Consequently, this report is not a security clearance or a complete assessment of the verification TCB.

## Executive summary

Two non-security correctness defects are identifiable from the supplied delta.

| ID | Severity | Location | Finding |
|---|---|---|---|
| DOC-08-01 | Low | `tools/api.py:330–335` | Duplicate Markdown crate-root headings are not consistently detected |
| DOC-08-02 | Low | `README.md:25–28` | Public contract incorrectly characterizes every API operation as a BLAKE3 hash/XOF computation |

## DOC-08-01 — Duplicate Markdown crate-root headings are not consistently detected

**Severity:** Low  
**Category:** Documentation validation correctness  
**Status:** Confirmed by static inspection

### Primary-source evidence

`tools/api.py:326–335`:

```python
def check_page(page_path, page, listed):
    """Verify the markdown API overview has one clean preamble, one `## Crate root`,
    and exact parity with rustdoc's generated listing."""
    import difflib

    matches = list(re.finditer(r"(?m)^## Crate root\n\n", page))
    if len(matches) != 1:
        raise ValueError(f'{page_path}: expected one "## Crate root" heading, found {len(matches)}')
    preamble = page[: matches[0].start()]
    shown = page[matches[0].end() :]
    if re.search(r"(?m)^(### |```rust$)", preamble):
```

### Concrete trigger

Consider an API overview containing the following Markdown, followed by the exact generated listing:

```markdown
## Crate root
Overview of the public interface.

## Crate root

```

Both headings are valid Markdown ATX headings. Markdown does not require a blank line between a heading and the following paragraph.

For this input:

- The first heading is not matched because it is followed by only one newline.
- The second heading is matched.
- `len(matches)` equals one.
- The preamble does not contain a `### ` heading or a Rust code fence.
- The generated listing comparison succeeds when the remainder matches `listed`.

The function therefore accepts a page containing two crate-root headings despite explicitly promising to enforce exactly one.

### Impact

A duplicated section heading can survive the documentation consistency check, producing an incorrectly structured API overview and potentially confusing generated heading anchors.

### Recommended minimal fix

Count headings independently of the required formatting of the generated-listing separator.

```python
headings = list(
    re.finditer(r"(?m)^## Crate root[ \t]*$", page)
)
if len(headings) != 1:
    raise ValueError(
        f'{page_path}: expected one "## Crate root" heading, '
        f'found {len(headings)}'
    )

heading = headings[0]
if not page[heading.end():].startswith("\n\n"):
    raise ValueError(
        f'{page_path}: expected a blank line after "## Crate root"'
    )

preamble = page[:heading.start()]
shown = page[heading.end() + 2:]
```

Retain the existing generated-listing comparison and add a regression test for a duplicate heading followed immediately by prose.

---

## DOC-08-02 — Public contract overstates the semantics of every API operation

**Severity:** Low  
**Category:** Public-contract accuracy  
**Status:** Confirmed documentation inconsistency

### Primary-source evidence

`README.md:25–28`:

> **BLAKE3 specification:** every call computes the BLAKE3 hash and XOF function as defined mathematically in the [C2SP BLAKE3 specification](https://c2sp.org/BLAKE3) (formalized in Lean 4 in [`c2sp/BLAKE3/`](c2sp/BLAKE3/)), with zero third-party runtime or C-compiler build dependencies.

The same delta documents operations with substantially different semantics.

`docs/core-api.md:260–265`:

```rust
fn subtree_cv(&self, level: u32, index: u64, input: &[u8]) -> Cv
fn last_cv(&self, first_chunk: u64, input: &[u8]) -> LastCv
fn parent_cv(&self, left: &Cv, right: &Cv) -> Cv
fn last_parent_cv(&self, left: &Cv, right: &LastCv) -> LastCv
fn parent_cvs<'a>(&self, children: &[Cv], out: &'a mut [MaybeUninit<Cv>]) -> &'a mut [Cv]
fn root_hash(&self, left: &Cv, right: &LastCv, len: u64) -> Hash
```

`docs/core-api.md:288`:

> A prepared single-block (`<= 64 B`) 64-bit counter-tweak BLAKE3 compressor, separated cleanly from `TreeHasher`'s multi-chunk Merkle-tree API (useful for hash-based signatures, PRFs, hash chains, and Merkle-path constructions).

### Concrete trigger

A caller reads the README contract and then uses `TreeHasher::subtree_cv` to obtain the chaining value of a complete 1,024-byte subtree.

The documented operation returns a `Cv`, not the finalized hash or an XOF reader. The API explicitly distinguishes intermediate tree values from finalized root hashes.

The contract's universal statement is therefore inaccurate even when considering only computational APIs, rather than constructors, initialization, or accessors.

### Impact

The introductory public contract obscures the distinction between:

- Complete-message hashing.
- Extended output.
- Intermediate tree operations.
- Single-block counter-tweaked compression.
- Other specialized constructions.

This is a documentation defect, not evidence that any implementation computes an incorrect result.

### Recommended minimal fix

Replace the universal statement with a contract scoped to the appropriate API families:

> **BLAKE3 specification:** The whole-message hashing and XOF APIs compute the functions defined by the C2SP BLAKE3 specification, formalized in Lean 4 in `c2sp/BLAKE3/`. Tree operations, intermediate chaining values, counter-tweaked compression, and specialized constructions follow their respective documented contracts.

Keep the dependency claim as a separate sentence.

---

## Review limitations

The supplied partition contains workflow and documentation changes rather than the complete implementations referenced by them. In particular, the following files are referenced but their contents are not supplied:

- `tools/verify/api/Guarantee.lean`
- `docs/verification-scorecard.md`
- `spec/lean/` specification sources
- `tools/verify/check_mir_drops.py`
- `tools/crates-release.sh`
- `tools/release_artifacts.py`
- The core and multithreaded Rust implementations

I have not fetched the repository, executed CI, or run the documentation checker. The findings above are derived from the supplied source text, and their line references use the target-side diff coordinates.

## Final disposition

**Two confirmed Low-severity, non-security correctness defects in the supplied delta partition.**

Both are localized documentation or documentation-tooling issues. Neither finding establishes incorrect hash computation or invalidates the stipulated formal-verification results.

No conclusion about the security of the release, supply chain, cryptographic implementation, or verification TCB is made by this limited review.