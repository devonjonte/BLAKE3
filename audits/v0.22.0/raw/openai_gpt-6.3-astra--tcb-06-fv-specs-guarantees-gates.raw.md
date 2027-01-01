# Independent FV-Aware TCB Audit — BLAKE3-Servil v0.22.0

| Audit attribute | Value |
|---|---|
| Partition | `tcb-06-fv-specs-guarantees-gates` |
| Candidate commit | `72a025047c0db92479f854808f11ed97b78b000b` |
| Candidate identifier | `b3:99dnncrnhyesq9sbqcevfryvmkq5fkk0y56z2x6ns3kxnha10jj1` |
| Review method | Static inspection of supplied primary-source material |
| Verification results | Accepted as true, as stipulated |
| Disposition | **Findings — assurance qualifications required** |

## 1. Executive summary

I identified **eight confirmed specification, assurance-reporting, or verification-gate deficiencies** in the supplied partition.

| Severity | Count |
|---|---:|
| Critical | 0 |
| High | 0 |
| Medium | 5 |
| Low | 3 |
| **Total** | **8** |

The principal findings concern:

- The standalone consumer contract claiming an exact Rust input domain while admitting inputs that cannot be represented by the corresponding Rust API.
- A purportedly exhaustive assumption ledger whose documented scope exceeds what the displayed Lean structures establish.
- Scorecard metrics that establish syntactic inventory rather than the semantic coverage their labels suggest.
- MIR Drop coverage assertions that are stronger than the invariants actually enforced by the supplied checker.

**I found no demonstrated contradiction in the displayed Lean theorem conclusions, no incorrect BLAKE3 numerical constant, and no explicit `sorry` or custom axiom declaration in the supplied Lean files.** The findings do not establish incorrect cryptographic outputs or invalidate the stipulated successful verification runs.

### Evidence limitations

The following in-scope file was named but not included in the supplied material:

- `tools/verify/api/check_public_coverage.py`

Additionally, the Rust public API declarations, `guarantee.py`, individual proof-driver claim inventories, and imported Lean definitions are not included.

Consequently, findings below distinguish defects demonstrable from the supplied sources from questions requiring additional evidence. This is not an independent repository checkout or an attestation of the omitted files.

---

## 2. Confirmed findings

### TCB-06-001 — Standalone validity predicate admits non-UTF-8 derivation contexts

**Severity: Medium**  
**Classification:** Specification/public-contract drift

#### Primary-source evidence

`spec/lean/Blake3ServilCore.lean:38–43`:

```lean
/-- Exact model of `blake3_servil_core::Mode<'a>`. -/
inductive Mode where
  | plain
  | keyed (key : ByteArray)
  | deriveKey (context : ByteArray)
  | deriveKeyWith (contextKey : ByteArray)
```

`spec/lean/Blake3ServilCore.lean:283–290`:

```lean
/-- Rust input-domain validity predicate for `Mode`:
    `Mode.keyed` and `Mode.deriveKeyWith` require a 32-byte (`KEY_LEN`) key/context key;
    `Mode.plain` and `Mode.deriveKey` accept any byte string. -/
def Mode.valid : Mode → Prop
  | .plain => True
  | .keyed k => k.size = KEY_LEN
  | .deriveKey _ => True
  | .deriveKeyWith ck => ck.size = KEY_LEN
```

`spec/lean/Blake3ServilCore.lean:292–293`:

> Soundness contract tying any `CoreApiImpl` to the normative C2SP BLAKE3 specification in `Blake3ServilCore` across Rust's exact input domain:

In contrast, `tools/verify/api/Guarantee.lean:250–252` states:

```lean
-- 3. `throughput::context_key` (all UTF-8 context strings, all lengths)
(∀ ctx : Str, ∃ ck, context_key ctx = ok ck ∧
```

#### Defect

The standalone contract explicitly accepts arbitrary byte arrays as valid derivation contexts, whereas the implementation-facing guarantee quantifies over UTF-8 strings.

These domains are not identical. The mathematical BLAKE3 context-derivation operation can be defined over arbitrary bytes without making those bytes valid Rust string arguments.

#### Concrete gap scenario

A downstream consumer instantiates the standalone contract with a byte sequence that is not valid UTF-8.

`Mode.valid` holds by definition, and the corresponding standalone contract clauses apply. The consumer nevertheless lacks a corresponding valid Rust string argument to which the implementation-facing theorem can be applied.

This is a genuine mismatch in the advertised refinement domain, not a discrepancy in the BLAKE3 compression function.

#### Recommended fix

Either:

- Represent derivation contexts with a UTF-8-valid string type and convert to bytes inside the model; or
- Require an explicit UTF-8 validity predicate in `Mode.valid`.

If arbitrary bytes are intentionally supported by a mathematical extension, distinguish that extension from the exact Rust API contract.

Add a machine-checked correspondence between the implementation-facing context representation and the standalone context representation.

---

### TCB-06-002 — Batched compression contract admits heterogeneous input widths

**Severity: Medium**  
**Classification:** Specification/public-contract drift

#### Primary-source evidence

`spec/lean/Blake3ServilCore.lean:98–104`:

```lean
/-- `Compressor::compress_many_at<N, 32>(&self, inputs, counters, out)`. -/
def Compressor.compressManyAt (c : Compressor) (inputs : List ByteArray) (counters : List UInt64) : List ByteArray :=
  (inputs.zip counters).map fun (inp, ctr) => c.compressAt inp ctr
```

`spec/lean/Blake3ServilCore.lean:305–310`:

```lean
compressManyAt_spec : ∀ m own inps ctrs, m.valid →
  inps.length = ctrs.length → (∀ x ∈ inps, x.size ≤ BLOCK_LEN) →
  impl.compressManyAt m own inps ctrs = (Compressor.new m).compressManyAt inps ctrs
compressManyAtTrunc16_spec : ∀ m own inps ctrs, m.valid →
  inps.length = ctrs.length → (∀ x ∈ inps, x.size ≤ BLOCK_LEN) →
  impl.compressManyAtTrunc16 m own inps ctrs = (Compressor.new m).compressManyAtTrunc16 inps ctrs
```

The corresponding implementation-facing guarantee, `tools/verify/api/Guarantee.lean:268–272`, states:

```lean
(∀ {n : Usize} (s : Compressor) (xs : Tweak.Inputs n) (ts : S U64) (ys : Tweak.Outputs),
  Tweak.Width n → xs.val.length = ys.val.length → ts.val.length = ys.val.length →
```

The 32-byte guarantee uses the same width-indexed structure at `tools/verify/api/Guarantee.lean:276–282`.

#### Defect

The standalone specification imposes an upper bound independently on each input. It does not require one common input width across the batch.

The implementation-facing contract instead uses a single width parameter `n` for the entire batch and explicitly requires `Tweak.Width n`.

The standalone contract therefore admits a strictly broader batch shape than the displayed fixed-width API guarantee.

#### Concrete gap scenario

Consider a batch containing:

- One 16-byte input.
- One 32-byte input.
- Two corresponding counters.

Both standalone premises hold:

- Input and counter list lengths agree.
- Every input is at most 64 bytes.

There is nevertheless no single common `N` representing both entries in a fixed-width `compress_many_at<N, ...>` call.

The downstream contract demands behavior for an invocation shape not represented by the corresponding implementation guarantee.

#### Recommended fix

Introduce a common-width validity predicate, conceptually:

```lean
∃ n, ValidBatchWidth n ∧ ∀ x ∈ inps, x.size = n
```

Use it in both batched compression contract fields.

Preferably, represent the common width directly in the type of the batch and establish a correspondence between `ValidBatchWidth` and the implementation-facing `Tweak.Width`.

The exact set of supported widths should be taken from the actual Rust contract rather than inferred from the standalone 64-byte upper bound.

---

### TCB-06-003 — The typed assumption-ledger exhaustiveness claim exceeds the demonstrated scope

**Severity: Medium**  
**Classification:** Assumption accounting / misleading assurance claim

#### Primary-source evidence

`tools/verify/api/Guarantee.lean:14–17`:

> Every assumption required across all public-API proofs lives explicitly in one of the four typed `Prop` structures below, checked directly by Lean's kernel

`tools/verify/api/Guarantee.lean:26–27`:

> Any new assumption introduced anywhere in the sub-theorems fails to typecheck here unless explicitly declared in one of these four structures.

The actual open-assumption record at `tools/verify/api/Guarantee.lean:53–61` contains:

```lean
structure OpenAssumptions (host : Runtime) (pending : Pending) (hot : RootCalls) (tweak : TweakGroups) : Prop where
  pairs : HashAll.Pairs hot
  batches : ∀ (k : Backend.K) (stop : Nat),
    Batches (@Blake3_servil_coreTreeKernels host pending hot) k (Backend.width k.platform) (Backend.domain k) stop
  tweak_groups : Tweak.Groups tweak
  prefetch : Serial.Prefetch host
```

Meanwhile, `docs/verification-scorecard.md:53–58` identifies seven open premise labels:

> `Dispatch.Laws`, `HashAll.Pairs`, `Serial.Prefetch`, `Tweak.Groups`, `Walk.Batches`, `Walk.Laws`, `pair result`

The scorecard obtains that inventory through `tools/verify/scorecard.py:531–548`, including:

```python
all_declared = [p for ps in getattr(dmod, 'CLAIMS').values() for p in ps]
```

#### Defect

The supplied material contains two distinct assumption inventories:

1. The four open fields of the Lean guarantee record.
2. The seven open labels obtained from the active driver's claim metadata.

Three Python-side labels are not individually represented by name in `OpenAssumptions`:

- `Dispatch.Laws`
- `Walk.Laws`
- `pair result`

This does **not** demonstrate that all three are additional independent assumptions of `full_public_api`. They may be derivable, subsumed, or associated with other driver claims.

It does demonstrate that the claim of exhaustive, explicit accounting across **all public-API proofs** is stronger than the supplied reconciliation evidence.

Lean typechecking of selected aggregate theorems establishes that those theorems follow from their declared premises. It does not, by itself, establish that every claim exported by a Python proof suite is covered by those aggregate theorems.

#### Concrete gap scenario

A release reviewer treats `OpenAssumptions` as the complete checklist of all remaining AArch64 API verification obligations.

That reviewer sees four fields. Another reviewer using the generated premise ledger sees seven open labels.

Nothing in the supplied partition mechanically establishes the correspondence, equivalence, or scope difference between those inventories. The reviewers therefore cannot determine solely from this TCB which obligations are independently outstanding.

#### Recommended fix

- Restrict the introductory claim to the specific exported aggregate theorems it actually describes.
- Publish a machine-checked reconciliation between driver premise labels and Lean record fields.
- Classify each extra label as independently assumed, derived, equivalent, subsumed, or outside the aggregate theorem's scope.
- Require every relevant public-API theorem to have an explicit ledger membership classification.

An exhaustive assumption ledger should establish a coverage relationship, not merely provide two separately checked inventories.

---

### TCB-06-004 — Assembly completeness statements are unconditional reporting literals

**Severity: Medium**  
**Classification:** Scorecard truthfulness / coverage accounting

#### Primary-source evidence

`tools/verify/scorecard.py:4–6`:

> Reads every count, pinned toolchain version, suite inventory, premise classification, and MIR/unsafe invariant directly from the repository's proof drivers and harnesses

The relevant generated scope strings include:

`tools/verify/scorecard.py:625`:

```python
'scope': 'Complete for all crate calls (Linux ELF harness)',
```

`tools/verify/scorecard.py:634`:

```python
'scope': 'Complete at 512-bit SVL for all crate calls (plain SME2 + SME2/integer hybrid)',
```

`tools/verify/scorecard.py:650`:

```python
'scope': 'Complete for all crate calls',
```

`tools/verify/scorecard.py:656`:

```python
'scope': f'Complete for all crate calls (`wide` requires Linux + >={x86_wide_gb} GiB RAM)',
```

These claims appear in `docs/verification-scorecard.md:68–72`.

The explicit completeness comparison at `tools/verify/scorecard.py:700–708` is:

```python
listed_drivers = {d for row in kernel_rows for d in row['drivers']}
actual_drivers = {p.name for p in VERIFY_DIR.glob('prove_*.py')}
missing = sorted(actual_drivers - listed_drivers)
extra = sorted(listed_drivers - actual_drivers)
```

#### Defect

The generator establishes a driver-file inventory comparison. It also obtains several case counts from the corresponding proof drivers.

It does not establish, in the supplied code, a set equality between:

- All required crate call shapes; and
- All call shapes covered by each proof driver.

The assertions of completeness are rendered independently of any such comparison.

This is particularly important because the scorecard presents itself as a quantitative, source-derived coverage artifact.

#### Concrete gap scenario

A maintainer reviews a revised kernel proof inventory containing a different number of cases.

The report can accurately reflect the new count while continuing to describe the family as complete, because the completeness description is not calculated from a call-domain coverage result.

The stipulated successful proofs establish the cases actually checked. They do not turn a static descriptive string into an independently established completeness result.

#### Recommended fix

For each family, maintain independently derived inventories of:

- Required crate call shapes.
- Proved call shapes.
- Explicitly excluded or unsupported shapes.

Compute coverage classifications from those inventories.

Until that correspondence is available, replace unconditional completeness wording with a qualified description such as:

> Proof-driver inventory: 579 cases. Crate-call completeness is a separately maintained scope assertion.

This finding does not establish that any currently required assembly call is actually unproved.

---

### TCB-06-005 — Cortex-M “proved entry point” accounting establishes textual association, not proof correspondence

**Severity: Medium**  
**Classification:** Scorecard evidence quality

#### Primary-source evidence

`tools/verify/scorecard.py:341–345` describes the operation as:

> Derive exported Cortex-M `.global`/`.globl` entry symbols from `c/*thumbv8m.S` and compare them against symbols actually proved by `prove_thumb.main()`

However, `tools/verify/scorecard.py:361–365` implements symbol collection as:

```python
def _collect_from_nodes(nodes: list[ast.AST]) -> None:
    for nd in nodes:
        for sub in ast.walk(nd):
            if isinstance(sub, ast.Constant) and isinstance(sub.value, str) and sub.value in exported:
                proved.add(sub.value)
```

`tools/verify/scorecard.py:376–379` additionally collects constants from entire prover bodies:

```python
_collect_from_nodes([*node.args, *(kw.value for kw in node.keywords)])
callee = fns.get(node.func.id)
if callee is not None:
    _collect_from_nodes(callee.body)
```

The resulting scorecard claims at `docs/verification-scorecard.md:77`:

> 9/9 exported `.global` entries proved + planted fault control

#### Defect

A symbol's presence as a string constant inside an associated AST subtree is not equivalent to a proof establishing the correctness of that symbol's entry-point semantics.

The collector does not establish a typed or semantic relationship between a symbol and the proof obligation discharged for that symbol.

The distinction exists independently of whether the underlying proof driver is correct.

#### Concrete gap scenario

Consider a proof routine that handles several named assembly entry points and contains descriptive references to those names for reporting or diagnostics.

The scorecard cannot distinguish such textual references from the symbol identifiers actually consumed by the semantic proof operation.

Consequently, the generated numerator represents syntactically associated exported names, not independently authenticated per-entry proof results.

The supplied material does not establish that the current nine-entry count is numerically incorrect. The confirmed defect is the stronger evidentiary meaning assigned to that count.

#### Recommended fix

Have the proof driver expose a structured per-entry obligation inventory, with a stable relationship between:

- Exported symbol.
- Entry address or equivalent resolved identity.
- Proof case identifier.
- Proved semantic contract.
- Positive verification result classification.

Generate the scorecard from that inventory and compare it with the independently collected exported-symbol set.

---

### TCB-06-006 — “Called prover” metrics count name references rather than actual calls

**Severity: Low**  
**Classification:** Metric definition / misleading terminology

#### Primary-source evidence

`tools/verify/scorecard.py:150–152`:

> Count distinct `prove` / `prove_*` routines (excluding `prove_case` and `*_control*` fault tests) actually invoked or dispatched by `main()` or top-level code.

The implementation at `tools/verify/scorecard.py:172–180` is:

```python
while stack:
    cur = stack.pop()
    for sub in ast.walk(cur):
        if isinstance(sub, ast.Name) and isinstance(sub.ctx, ast.Load):
            if sub.id in defined:
                called.add(sub.id)
            if sub.id in fns and sub.id not in seen_fns:
                seen_fns.add(sub.id)
                stack.append(fns[sub.id])
```

The resulting descriptions include:

- `docs/verification-scorecard.md:69` — “6 called block-loop induction routines”
- `docs/verification-scorecard.md:70` — “18 called `prove_*` kernel/tweak/Merkle routines”
- `docs/verification-scorecard.md:74` — “1 + 1 called output provers”
- `docs/verification-scorecard.md:75` — “10 called `prove_*` kernel/tweak/Merkle/`xof_many` routines”

#### Defect

The algorithm treats a loaded reference to a locally defined function as sufficient evidence that the function is called.

In Python's AST, a function-name reference is not necessarily a function invocation. Moreover, recursive traversal of referenced function bodies is not equivalent to execution reachability.

The implemented metric is therefore a static referenced-routine inventory, not the actual-call inventory described by its documentation.

#### Concrete gap scenario

A proof-driver maintainer uses prover function objects in a registry or reporting structure.

The static reference count may include routines described by that structure without establishing which routines contribute to the selected proof obligations.

A reviewer interpreting the count as the number of semantically dispatched prover routines receives stronger assurance than the metric supplies.

#### Recommended fix

Either:

- Rename the metric to **statically referenced prover routines**; or
- Obtain a structured inventory from the driver's actual proof-dispatch mechanism.

If retaining AST analysis, document it explicitly as an approximation and distinguish direct calls, indirect dispatch, and unresolved references.

---

### TCB-06-007 — MIR configuration coverage metadata is not checked against its asserted target domain

**Severity: Low**  
**Classification:** Verification-gate maintenance / coverage accounting

#### Primary-source evidence

`tools/verify/check_mir_drops.py:4–8`:

> Enforces the crash-only policy across every supported `(target_arch, target_os, MVE)` configuration accepted by `build/target.rs`

`tools/verify/check_mir_drops.py:32–34`:

> Each entry: `(rust_target, extra_rustflags, (arch, os, cortex_m_mve))`.  
> Together `STANDARD_SPECS + BUILD_STD_SPECS` cover all 18 `(arch, os, MVE)` combinations accepted by `build/target.rs`.

The audit loop at `tools/verify/check_mir_drops.py:118` is:

```python
for idx, (target, extra_flags, _) in enumerate(specs):
```

The scorecard at `tools/verify/scorecard.py:489–490` obtains the configuration counts through:

```python
mir_standard = len(check_mir_drops.STANDARD_SPECS)
mir_build_std = len(check_mir_drops.BUILD_STD_SPECS)
```

#### Defect

The configuration-domain metadata is present in the specification tuples, but the audit loop discards it.

The supplied checker does not compare the declared configuration identities against the accepted configuration domain of `build/target.rs`.

The scorecard counts entries rather than distinct, independently validated configuration identities.

#### Concrete gap scenario

During release maintenance, the supported target matrix changes.

The supplied gate can continue reporting a fully successful audit of its configured target list without establishing that this list remains coextensive with the current supported configuration matrix.

The distinction is between:

- **Every listed configuration passed**, and
- **Every supported configuration was represented and passed**.

Only the former is directly established by the displayed implementation.

For this candidate, the supplied lists do contain 14 standard and four build-std entries with distinct declared architecture/OS/MVE triples. I found no demonstrated duplicate or omitted currently supported configuration.

#### Recommended fix

Establish a common authoritative configuration-domain representation shared by the target-selection logic and the MIR audit.

Check:

- Set equality of supported and audited configuration identities.
- Uniqueness of configuration identities.
- Correspondence between declared identities and resolved target configuration.
- Explicit treatment of exclusions.

Report both the configured count and independently established supported-domain denominator.

---

### TCB-06-008 — MIR Drop audit checks implementation identity, not the claimed non-recovery behavior

**Severity: Low**  
**Classification:** Gate scope / assurance wording

#### Primary-source evidence

`tools/verify/check_mir_drops.py:4–8`:

> Enforces the crash-only policy across every supported `(target_arch, target_os, MVE)` configuration ... and verifies ... that the emitted MIR contains only the two reviewed non-recovery `Drop` implementations (`Sme2Turn` and `Failed`).

`tools/verify/check_mir_drops.py:27–30`:

```python
ALLOWED_MIR_DROPS: tuple[tuple[str, str], ...] = (
    ("src/platform.rs", "Sme2Turn"),
    ("src/self_test.rs", "Failed"),
)
```

`tools/verify/check_mir_drops.py:74–85`:

```python
raw_headers = _RAW_DROP_HEADER_RE.findall(mir)
parsed: list[tuple[str, str]] = []
for hdr in raw_headers:
    m = _EXACT_DROP_HEADER_RE.match(hdr)
    if m is None:
        raise RuntimeError(...)
    parsed.append((m.group(1), m.group(2)))
parsed.sort()
expected = list(ALLOWED_MIR_DROPS)
if parsed != expected:
    raise RuntimeError(...)
return parsed
```

#### Defect

The enforced invariant is equality of a list of recognized implementation-header identities.

The gate does not establish the behavior of the two allowlisted implementation bodies. In particular, non-recovery behavior is a trusted review property, not a property established by the displayed MIR comparison.

The description of the implementations as “reviewed” partially acknowledges this distinction. The broader claim that the checker enforces the crash-only policy should nevertheless be qualified.

#### Concrete gap scenario

A maintenance change revises the behavior of one of the two already reviewed implementations.

The implementation's identity alone cannot establish that the prior behavioral review remains applicable. A release auditor therefore needs an independent assurance mechanism for changes to the reviewed bodies.

This finding does not assert that either current Drop implementation performs recovery.

#### Recommended fix

Separate the stated guarantees:

1. **Mechanically checked:** Recognized MIR Drop implementation identities equal the approved inventory.
2. **Trusted review obligation:** The approved implementations retain their reviewed, non-recovery behavior.

Bind the second obligation to an explicit review artifact or a semantic contract for the allowlisted implementations.

---

## 3. Formal-specification and theorem review — additional conclusions

The following observations are important to interpretation but do not independently establish further defects.

### 3.1 Numerical constants

| Constant | Source | Value | Assessment |
|---|---|---:|---|
| `OUT_LEN` | `Blake3ServilCore.lean:23` | 32 | Correct |
| `KEY_LEN` | `Blake3ServilCore.lean:24` | 32 | Correct |
| `BLOCK_LEN` | `Blake3ServilCore.lean:25` | 64 | Correct |
| `CHUNK_LEN` | `Blake3ServilCore.lean:26` | 1024 | Correct |
| `MAX_MESSAGE_LEN` | `Blake3ServilCore.lean:29` | \(2^{64}-1\) | Consistent with stated contract |
| `XOF_COUNTER_LIMIT` | `Blake3ServilCore.lean:34` | \(2^{58}\) | Correct for the stated byte-offset domain |

The XOF restriction correctly follows from:

\[
64t < 2^{64}
\quad\Longleftrightarrow\quad
t < 2^{58}.
\]

For the final admitted counter, \(t=2^{58}-1\), the exclusive end of the 32-byte extraction is:

\[
64t+32=2^{64}-32,
\]

which remains within the specified bound.

I found no off-by-one error in that restriction.

### 3.2 Joint assumption consistency

`tools/verify/api/Guarantee.lean:116–124` contains a substantive non-vacuity statement:

```lean
theorem assumptions_consistent (p : platform.Platform) :
    ∃ host pending hot tweak,
      @platform.Platform.detect host = ok p ∧
      CallerObligation host ∧
      StdAxioms hot ∧
      MachineChecked host hot ∧
      OpenAssumptions host pending hot tweak := by
```

This is materially stronger than proving each record independently consistent.

It establishes joint satisfiability of the displayed records for each platform in an existentially chosen model.

However, it should not be interpreted as establishing that:

- The concrete production implementation instantiates every record.
- All arbitrary runtime instances satisfy those records.
- The stronger platform-indexed premises of `full_launch` are jointly witnessed for every supplied runtime.

In particular, `Guarantee.lean:303–307` requires:

```lean
(hs : StdAxioms hot)
(hm : ∀ p, MachineChecked (Launch.after r now p) hot)
(ho : ∀ p, OpenAssumptions (Launch.after r now p) pending hot g)
```

The quantifier structure differs from the existential consistency theorem.

**Assessment:** No confirmed vacuity. The distinction is a proof-scope boundary, not evidence of inconsistency.

### 3.3 Machine-checked guarantees remain conditional on typed premises

`tools/verify/api/Guarantee.lean:177–178`:

```lean
theorem machine_checked_api [host : Runtime] [pending : Pending] [hot : RootCalls]
    (hm : MachineChecked host hot) :
```

And `tools/verify/api/Guarantee.lean:208–209`:

```lean
theorem machine_checked_api_after_init [host : Runtime] [pending : Pending] [hot : RootCalls]
    (hc : CallerObligation host) (hm : MachineChecked host hot) :
```

These theorem statements explicitly distinguish the machine-code premise record from caller obligations.

The descriptions of zero open assumptions and zero standard-library premises are consistent with the displayed theorem binders. They should not be conflated with a theorem requiring no premises whatsoever.

**Assessment:** No confirmed defect.

### 3.4 Explicit panic and assertion-failure behavior

The aggregate guarantees include meaningful negative behavior:

| Behavior | Source |
|---|---|
| Hashing under specified unpublished startup states | `Guarantee.lean:152–155` |
| Invalid `left_len` domain | `Guarantee.lean:156–157` |
| Oversized single-block input | `Guarantee.lean:158–161` |
| Unsupported packed width | `Guarantee.lean:162–164` |
| Mismatched batch lengths, 16-byte outputs | `Guarantee.lean:273–275` |
| Mismatched batch lengths, 32-byte outputs | `Guarantee.lean:283–285` |

These are stronger than merely proving successful output equality under valid-input assumptions.

The standalone specification's total mathematical functions do not reproduce every panic behavior, but totality outside a restricted contract domain is not itself a specification defect.

### 3.5 Axiom inventory

`spec/lean/AxiomCheck.lean:5–29` contains 25 explicit `#print axioms` requests, including:

```lean
#print axioms Blake3ServilCore.spec_satisfies_contract
```

The declared scorecard count of 25 is accurate for the supplied file.

I found:

- No explicit `sorry`.
- No explicit `admit`.
- No explicit custom `axiom` declaration.
- No visible use of an unrestricted inconsistency principle in the supplied definitions or ultimate theorem statements.

The file is an explicit declaration inventory rather than a kernel-enforced global whitelist in its own right. Enforcement of the printed results belongs to the surrounding checker, whose successful operation is stipulated and whose source is not supplied here.

**Assessment:** No confirmed axiom-discipline defect in the displayed material.

### 3.6 Standalone model satisfaction is not implementation refinement

`spec/lean/Blake3ServilCore.lean:269–281` defines an abstract `CoreApiImpl` with twelve operations.

`spec/lean/Blake3ServilCore.lean:300–332` defines the corresponding propositional contract.

The audited claim named `spec_satisfies_contract` should be distinguished from a theorem stating that a translated Rust implementation satisfies that contract.

The supplied `Guarantee.lean` instead uses Aeneas-facing types and separate C2SP-oriented expressions. It does not visibly instantiate `Blake3ServilCore.CoreApiContract` with the translated implementation.

This is an important assurance boundary for downstream consumers. Nevertheless, the standalone specification explicitly describes an interface for stating backend assumptions, so the absence of a direct bridge in these supplied files is **not independently counted as a defect**.

---

## 4. Scorecard reconciliation

I independently reconciled the quantities that can be calculated from the supplied text, without rerunning any verification engine.

| Metric | Published | Independently established from supplied text | Assessment |
|---|---:|---:|---|
| API suites | 14 | 14 rows | Matches |
| API claims | 480 | 480 summed claims | Matches |
| Planted controls | 291 | 291 summed controls | Matches |
| Standalone specification claims | 25 | 25 axiom requests | Matches |
| Standard MIR configurations | 14 | 14 entries | Matches |
| Build-std MIR configurations | 4 | 4 entries | Matches |
| Declared MIR configuration identities | 18 | 18 distinct triples | Matches |
| Allowlisted Drop identities | 2 | 2 entries | Matches |
| Listed assembly proof drivers | 13 | 13 distinct filenames | Matches |
| Machine-code premise labels | 5 | 5 labels | Matches |
| Open premise labels | 7 | 7 labels | Matches |
| Caller premise labels | 1 | 1 label | Matches |
| Standard-library premise labels | 1 | 1 label | Matches |

The published arithmetic is internally consistent. Findings TCB-06-003 through TCB-06-007 concern **what these quantities establish**, not demonstrated arithmetic errors.

### Unsafe audit accounting

`tools/verify/scorecard.py:488` obtains:

```python
shipped_rust = sorted(unsafe_reasons.shipped_files())
```

`tools/verify/scorecard.py:715` records:

```python
'shipped_rust_files_audited': len(shipped_rust),
```

The scorecard's 52-file metric is therefore a count of the inventory supplied by `unsafe_reasons.shipped_files()`.

It is not a count of individual unsafe blocks, unsafe functions, unsafe trait implementations, or independently enumerated unsafe obligations.

The published wording refers specifically to files, so I do not classify this as an additional confirmed misleading claim. The completeness of that inventory cannot be independently assessed without `tools/unsafe_reasons.py` and the shipped Rust-source inventory.

### Public-API coverage

No source was supplied for `tools/verify/api/check_public_coverage.py`.

Accordingly:

- I cannot establish that every exported public item is represented by an appropriate proof root.
- I cannot establish that any particular exported public item is absent.
- I cannot independently assess exclusions, aliases, feature-conditioned exports, or generated API surfaces.

No positive or negative finding is fabricated for that missing evidence.

---

## 5. Recommended release remediation

| Priority | Finding | Required action |
|---|---|---|
| 1 | TCB-06-001 | Align context validity with the Rust UTF-8 domain. |
| 1 | TCB-06-002 | Require a common supported batch input width. |
| 1 | TCB-06-003 | Reconcile typed Lean assumptions with driver-side premise classifications. |
| 2 | TCB-06-004 | Derive completeness classifications from required-versus-proved call domains, or qualify them. |
| 2 | TCB-06-005 | Replace textual symbol association with structured per-entry proof evidence. |
| 3 | TCB-06-006 | Correct the definition or labeling of called-routine metrics. |
| 3 | TCB-06-007 | Establish equality between supported and audited target configuration domains. |
| 3 | TCB-06-008 | Explicitly separate mechanical Drop inventory verification from trusted behavioral review. |

## 6. Final determination

**Partition disposition: QUALIFIED — confirmed TCB assurance deficiencies.**

The most important substantive defects are the two mismatches between the standalone contract's advertised exact Rust input domain and the implementation-facing API domain.

The remaining findings primarily affect the strength and interpretation of the verification assurance case. Successful machine-checked proofs and an accurate arithmetic scorecard can coexist with these deficiencies because proof validity, specification fidelity, and coverage completeness are distinct properties.

I would not issue an unqualified attestation that this partition establishes the advertised exact consumer contract and exhaustive verification coverage until the Medium findings are addressed or explicitly bounded, and the missing public-coverage checker has been reviewed.

**No Critical or High defect is established by the supplied evidence. No cryptographic implementation failure is demonstrated.**