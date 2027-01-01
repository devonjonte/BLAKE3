# TCB audit: `tcb-06-fv-specs-guarantees-gates` @ `72a0250`

**Verdict: confirmed TCB defects — 2 High, 7 Medium, 5 Low.** No hidden `sorry`, custom `axiom`, `opaque` or `implemented_by` appears in the three Lean files shown. The defects are overstated ledgers, spec-vs-contract drift, and scorecard values that are not derived from evidence.

Line numbers for the `.md`, `.lean` and `check_mir_drops.py` files match the stated file lengths. My count of the `scorecard.py` listing does not reach the stated 875 lines, so those citations are approximate (`~L`); anchor on the function name and quote.

## High

**H1. The Lean assumption ledger claims to be exhaustive, but the scorecard lists three open assumptions it does not contain.**
- `tools/verify/api/Guarantee.lean:14`: "Every assumption required across all public-API proofs lives explicitly in one of the four typed `Prop` structures below". Lines 26-27: "Any new assumption introduced anywhere in the sub-theorems fails to typecheck here unless explicitly declared".
- `Guarantee.lean:56-61`: `OpenAssumptions` has exactly four fields (`pairs`, `batches`, `tweak_groups`, `prefetch`).
- `docs/verification-scorecard.md:58`: "Open assumptions (`assumed`) | **7** | `Dispatch.Laws`, `HashAll.Pairs`, `Serial.Prefetch`, `Tweak.Groups`, `Walk.Batches`, `Walk.Laws`, `pair result`".
- Gap: `Dispatch.Laws`, `Walk.Laws` and `pair result` appear nowhere in `Guarantee.lean`. `Dispatch` is imported at line 4 but never referenced. Either some of the 141 `aarch64` claims rest on premises outside the "exhaustive" ledger, or the scorecard reports phantom assumptions.
- The "fails to typecheck" mechanism only binds sub-theorems this file actually invokes. `assumptions_consistent` (118-124) gives no non-vacuity evidence for the three extra premises.
- Fix: add the three to `OpenAssumptions` and the consistency witness, or remove them from `guarantee.py`. Then gate CI on set equality between the Lean structure fields and the Python labels, and reword lines 14 and 26.

**H2. The standalone spec is not connected to anything proved, yet is published as the downstream contract and counted as "Rust API specification claims".**
- `spec/lean/Blake3ServilCore.lean:6`: "A standalone, Mathlib-free, Aeneas-free Lean 4 specification". Lines 292-293: "Soundness contract tying any `CoreApiImpl` to the normative C2SP BLAKE3 specification … across Rust's exact input domain".
- `spec/lean/AxiomCheck.lean:29`: `#print axioms Blake3ServilCore.spec_satisfies_contract`.
- `docs/verification-scorecard.md:25`: "Standalone Rust API specification claims | **25**".
- Gap: `CoreApiContract` is a hypothesis record. Nothing in this partition instantiates `CoreApiImpl` with the extracted Rust, and `Guarantee.lean` never mentions `Blake3ServilCore.*`. I cannot rule out a bridge elsewhere, but the scorecard counts none.
- Going by names only (`Theorems.lean` is not in the partition), the 25 claims are spec-internal lemmas. Nine `*_onThisCore_*` claims hold by definition, since the model never reads `onThisCore`; `spec_satisfies_contract` by its name shows only that the spec satisfies itself.
- Scenario: `blincs-verified` assumes `CoreApiContract impl` believing it is backed by the 480 claims. A transcription error in, say, `merkleStepTrunc16` (141-146) would be caught by nothing.
- Fix: prove `CoreApiContract rustImpl` from the Aeneas suites under the four assumption records. Until then, relabel row 25 as "spec-internal sanity lemmas" and state in the header that the contract is an unproved transcription.

## Medium

**M1. `CoreApiContract` is wider than the Rust API's non-panicking domain.**
- `Blake3ServilCore.lean:305-306`: `compressManyAt_spec … inps.length = ctrs.length → (∀ x ∈ inps, x.size ≤ BLOCK_LEN) →` (same shape at 308-309). There is no width or uniformity precondition.
- `Guarantee.lean:164` proves `¬ Tweak.Width n → … = fail .assertionFailure` for the underlying `ffi_packed.compress_many_at_on`, and every `compress_many_at` success clause (270, 278) requires `Tweak.Width n`.
- Scenario: a downstream proof uses the contract with a width outside `Tweak.Width` or with mixed sizes; the contract asserts an output where the proved model fails or the type does not exist.
- Related (Low): line 38 says "Exact model of `Mode<'a>`", but `deriveKey (context : ByteArray)` (42) with `.deriveKey _ => True` (289) admits non-UTF-8 contexts, while the Rust side is `ctx : Str`.
- Fix: add the width and uniform-length preconditions; restrict `deriveKey` to valid UTF-8 or drop "exact".

**M2. "Checked against release machine code" is inferred from a CLI flag existing, not from a check having run.**
- `tools/verify/scorecard.py` ~L537-538 (`collect_scorecard`): `if fam == 'aarch64' and '--arm-chunk' in run_cli_flags: ran.add(guarantee.ARM)`.
- `docs/verification-scorecard.md:57`: "Checked against release machine code | **5**".
- Scenario: CI runs `run.py --suite all` (the command on line 49) without the opt-in `--arm-chunk`; the five premises are unchecked and the scorecard is unchanged.
- In Lean, `MachineChecked` (`Guarantee.lean:46-51`) is an ordinary hypothesis; its link to the machine-code check is by name only.
- Fix: derive the row from a signed run artifact for this commit, or relabel it "checkable via `--arm-chunk`".

**M3. The premise ledger covers 1 of 14 suites, while all 480 claims are labelled "Proved".**
- `scorecard.py` ~L531-534: `dmod = driver_mods.get(drv)` / `if dmod is None: continue`.
- `docs/verification-scorecard.md:53`: "Expanded from active `guarantee.FAMILY` drivers (`check.py (aarch64)`)". Line 49 totals "**480**" under "Proved Claims".
- Gap: premises for the other 13 suites (339 claims) are never classified. `FAMILY` entries not in `--suite all` are silently skipped, which includes any x86 family. The only x86 suite, `x86_scalar`, has 2 claims.
- There is no per-target breakdown, although Layer 3 claims completeness for x86-64, RISC-V and Cortex-M.
- Fix: fail if any suite lacks a `FAMILY` entry or the reverse, classify all suites, rename the column "Conditional claims", and add a target column.

**M4. `full_launch`'s hypotheses are not covered by the non-vacuity proof.**
- `Guarantee.lean:306-307`: `(hm : ∀ p, MachineChecked (Launch.after r now p) hot)` and `(ho : ∀ p, OpenAssumptions (Launch.after r now p) …)`.
- `assumptions_consistent` (118-124) proves only `∀ p, ∃ host …`, with a different host per platform.
- Gap: no witness shows one `r` satisfies both families for every `p`, and no machine-code check on one binary establishes them for every platform. Line 116's "Joint consistency (non-vacuity)" does not extend to the flagship startup theorem.
- Fix: add a witness of the form `∃ r, ∀ p, …`, or restate with the single detected platform.

**M5. The MIR Drop gate is narrower than its claim.**
- `tools/verify/check_mir_drops.py:92`: `"--release", "--lib", "--target", target, "--", "--emit=mir"`. There is no feature matrix and no debug profile, so a `Drop` impl behind a non-default feature or `cfg(debug_assertions)` is never seen. The `threads` and `stdio` suites suggest such surface exists.
- Lines 28-29 allowlist by `(file, type name)` only, while line 8 says "two reviewed non-recovery `Drop` implementations". Adding recovery logic to `Sme2Turn::drop` passes.
- Line 118 `for idx, (target, extra_flags, _)` discards the `(arch, os, mve)` label. The claim at 33-34 ("cover all 18 … accepted by `build/target.rs`") is never checked, so a new accepted target leaves the gate green at 14/4.
- Fix: add `--all-features`, `--no-default-features` and a debug-assertions pass; pin a hash of each allowlisted body; derive or cross-check the matrix from `build/target.rs`.

**M6. Layer 3 completeness statements are hard-coded strings.**
- `scorecard.py` `kernel_rows` (~L620-662): `'scope': 'Complete for all crate calls (Linux ELF harness)'`, `'Complete at 512-bit SVL for all crate calls …'`, `'Complete for all crate calls'`.
- `docs/verification-scorecard.md:7` says "derived directly from the repository proof drivers"; the strings land on lines 68-72.
- Scenario: a new crate call into a kernel with an uncovered parameter shape leaves `--check` green.
- "Called" prover counts (`_count_called_provers`, ~L174-180) count any name reference reachable from `main`, including gated branches.
- Fix: derive scope from a call-site inventory, or mark these as hand-asserted.

**M7. The RISC-V open-case list omits `vl = 1` and contradicts its own case count.**
- `scorecard.py` ~L326: `missing_vls = sorted(set(range(2, lanes + 1)) - set(valid_proved))`, while ~L323 accepts `1 <= vl`.
- `docs/verification-scorecard.md:76`: "2 RVV kernels x 8 `(vlen, vl)` cases" but only four distinct pairs are reported proved (128: 3,4; 256: 5,8).
- Gap: `vl = 1` is neither proved nor listed open, and four of eight pairs are dropped or deduplicated without disclosure.
- Fix: use `range(1, …)` or document why `vl = 1` is unreachable; fail if any pair is filtered.

## Low

- **L1. Unchecked spec definitions.** `Blake3ServilCore.lean:107-120`, `135-138`, `159-166`, `213-215`, `218-222` (sequential, counter-range, strided chains, Merkle paths, `leftLen`, `rootNode`) are documented as models of public functions but appear in no `CoreApiContract` field and no AxiomCheck claim. Fix: add them to the contract or mark them non-normative.
- **L2. Axiom audit is not self-enforcing.** `AxiomCheck.lean:5-29` only prints; a `sorryAx` would still compile. Enforcement lives in `spec/lean/check.py`, which is not in this partition, and nothing visible checks that the list covers every theorem in `Theorems.lean`. Fix: use `#guard_msgs in #print axioms …`.
- **L3. Cortex-M denominator is heuristic.** `scorecard.py` ~L347-349 drops any symbol ending in `_end` and globs only `*thumbv8m.S`. ~L379 counts any matching string literal in a prover body as "proved". Fix: use an explicit symbol-to-prover map.
- **L4. Version and toolchain drift.** `Blake3ServilCore.lean:4` says "`0.21.0+`" on a v0.22.0 candidate. Scorecard lines 14 and 16 pin the C2SP spec to Lean `v4.34.1` but prove against it under `v4.36.0`. The scorecard pins no Z3, LLVM or MIR-audit compiler.
- **L5. Overstated comments and counts.**
  - `Guarantee.lean:268` and `276` say "+ XOF window", but the statements give only `Tweak.Prefix` / `root32`.
  - `Guarantee.lean:149` says "Public invariants", but line 164 concerns internal `ffi_packed.compress_many_at_on` at width 16 only.
  - Scorecard line 26 counts files, not `unsafe` sites, and line 60 calls a hypothesis an "axiom".

## Not auditable from this partition

- `tools/verify/api/check_public_coverage.py` is named in scope but was not supplied, and the scorecard has no public-API coverage row. I make no finding on uncounted public surfaces.
- The top-level statements delegate meaning to `Entry.output`, `Tweak.Prefix`, `Launch.invoke/expected/after`, `OneBlock.call`, `Split.Correct` and `root32`, none of which are shown. These are hand-written TCB. For example, arbitrary-length keyed hashing (`Guarantee.lean:249`) is stated only via `Entry.output`.
- Also not supplied: `Theorems.lean`, `guarantee.py`, `spec/lean/check.py`, `build/target.rs`.

## Checked and found consistent

- Suite totals (480 / 291), the 13 drivers, 18 distinct MIR configs, and 25 AxiomCheck entries all add up.
- `XOF_COUNTER_LIMIT = 2^58` matches the `t.val < 2^58` bounds in `Guarantee.lean`.
- The chain and Merkle non-wrap preconditions are sufficient.
- The MIR header matcher is fail-closed, because it requires exactly the two allowlisted impls.
- `assumptions_consistent` witnesses all 11 fields of the four records.