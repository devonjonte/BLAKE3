### TCB Audit Report — `BLAKE3-Servil` `v0.22.0` (`tcb-06-fv-specs-guarantees-gates`)

---

### Finding 1 — Standalone `CoreApiContract` overstates `compress_many_at` input domain vs. Rust implementation and `Guarantee.lean`

- **Severity:** `High`
- **Location:**
  - `spec/lean/Blake3ServilCore.lean:292-310`
  - Contrasted with `tools/verify/api/Guarantee.lean:161-163`, `tools/verify/api/Guarantee.lean:268-285`
- **Primary-source quotes:**
  - `spec/lean/Blake3ServilCore.lean:292-310`:
    ```lean
    /-- Soundness contract tying any `CoreApiImpl` to the normative C2SP BLAKE3
        specification in `Blake3ServilCore` across Rust's exact input domain:
        ...
        - `inp.size ≤ 64` for `Compressor` single-block operations,
    ...
    structure CoreApiContract (impl : CoreApiImpl) : Prop where
      ...
      compressManyAt_spec : ∀ m own inps ctrs, m.valid →
        inps.length = ctrs.length → (∀ x ∈ inps, x.size ≤ BLOCK_LEN) →
        impl.compressManyAt m own inps ctrs = (Compressor.new m).compressManyAt inps ctrs
      compressManyAtTrunc16_spec : ∀ m own inps ctrs, m.valid →
        inps.length = ctrs.length → (∀ x ∈ inps, x.size ≤ BLOCK_LEN) →
        impl.compressManyAtTrunc16 m own inps ctrs = (Compressor.new m).compressManyAtTrunc16 inps ctrs
    ```
  - `tools/verify/api/Guarantee.lean:161-163` (`zero_assumption_invariants`):
    ```lean
    (∀ (host : Runtime) {n : Usize} (xs : Tweak.Inputs n) (ts : S U64) (cv : CV) (f : U8)
      (ys : Tweak.Outputs) (p : platform.Platform),
      ¬ Tweak.Width n → @ffi_packed.compress_many_at_on host g n 16#usize xs ts cv f ys p = fail .assertionFailure)
    ```
  - `tools/verify/api/Guarantee.lean:269-271` & `277-279` (`full_public_api`):
    ```lean
    (∀ {n : Usize} (s : Compressor) (xs : Tweak.Inputs n) (ts : S U64) (ys : Tweak.Outputs),
      Tweak.Width n → xs.val.length = ys.val.length → ts.val.length = ys.val.length →
      ∃ zs, s.compress_many_at xs ts ys = ok zs ∧ ...)
    ```
- **Concrete failure / gap scenario:**
  `Blake3ServilCore.CoreApiContract` is explicitly published for downstream formally verified Rust crates (`blincs-verified`, `git-bolt`, `b3sum`) to import as their backend soundness axiom for `blake3-servil-core` (`spec/lean/Blake3ServilCore.lean:11-14`). Unlike `hashMany_spec` (`spec/lean/Blake3ServilCore.lean:324-326`), which enforces uniform length across the batch, `compressManyAt_spec` and `compressManyAtTrunc16_spec` quantify over arbitrary `inps : List ByteArray` with `∀ x ∈ inps, x.size ≤ 64` — omitting both the uniform fixed-width constraint (`&[[u8; N]]`) and the `Tweak.Width n` restriction. In reality, `Guarantee.lean` only proves `Compressor::compress_many_at<N, 16>` and `<N, 32>` when `Tweak.Width n` holds, and proves that `ffi_packed::compress_many_at_on` panics (`fail .assertionFailure`) when `¬ Tweak.Width n`. Because `Blake3ServilCore.lean` is not mechanically linked to `Guarantee.lean` (`spec/lean/AxiomCheck.lean:29` only checks `spec_satisfies_contract` on the pure Lean model), a downstream crate assuming `CoreApiContract` can formally prove total, non-panicking behavior for `compress_many_at` at widths `n ≤ 64` where `¬ Tweak.Width n` (or with heterogeneous lengths), which `blake3-servil-core` rejects at runtime.
- **Recommended fix:**
  Define a `TweakWidth (n : Nat) : Prop` predicate in `spec/lean/Blake3ServilCore.lean` matching `Tweak.Width` in the Aeneas suite, and restrict `compressManyAt_spec` and `compressManyAtTrunc16_spec` to `(∃ n, TweakWidth n ∧ ∀ x ∈ inps, x.size = n)`. Add a bridge theorem in the Aeneas proof suite instantiating `Blake3ServilCore.CoreApiContract` from `Guarantee.full_public_api` so future contract drift fails typechecking.

---

### Finding 2 — Premise ledger and `Guarantee.lean` omit 13 of 14 API proof suites (339 of 480 proved claims, 70.6%)

- **Severity:** `High`
- **Location:**
  - `tools/verify/scorecard.py:514-541`
  - `docs/verification-scorecard.md:31-60`
  - `tools/verify/api/Guarantee.lean:11-28`
- **Primary-source quotes:**
  - `tools/verify/scorecard.py:522-539`:
    ```python
    for drv, fam in guarantee.FAMILY.items():
        dmod = driver_mods.get(drv)
        if dmod is None:
            continue
        ...
        all_declared = [p for ps in getattr(dmod, 'CLAIMS').values() for p in ps]
        ...
        c_chk, c_asm = guarantee.classify(all_declared, fam, ran, caller=c_call, library=c_std)
    ```
  - `docs/verification-scorecard.md:49-53`:
    ```markdown
    | **Total (14 suites)** | `tools/verify/api/run.py --suite all` | — | **480** | **291** |

    ### Reachable Guarantee Premise Ledger (`tools/verify/api/guarantee.py`)

    Expanded from active `guarantee.FAMILY` drivers (`check.py (aarch64)`) under release machine-code checks supported by `run.py`:
    ```
  - `tools/verify/api/Guarantee.lean:14-27`:
    ```lean
    Every assumption required across all public-API proofs lives explicitly in one of
    the four typed `Prop` structures below, checked directly by Lean's kernel ...
    Any new assumption introduced anywhere in the sub-theorems fails to typecheck
    here unless explicitly declared in one of these four structures.
    ```
- **Concrete failure / gap scenario:**
  The scorecard headlines **480 proved claims across 14 Rust-to-C2SP API proof suites**, but the Reachable Guarantee Premise Ledger immediately underneath only inspects drivers registered in `guarantee.FAMILY` — which is solely `check.py (aarch64)` (141 claims). The other **13 suites** (`hasher`, `extra`, `threads`, `inc`, `tree`, `batch`, `range`, `merkle`, `hex`, `output`, `core_complete`, `stdio`, `x86_scalar`), representing **339 claims (70.6%)** including concurrency (`threads`), I/O (`stdio`), streaming (`inc`/`hasher`), `output`, `merkle`, `core_complete`, and the only x86-64 API suite (`x86_scalar`), are silently skipped. If any of those 13 suites relies on open FFI/OS/threading/kernel assumptions—or introduces a new assumption in a future commit—neither `Guarantee.lean` nor `scorecard.py --check` will detect or report it, while its proved claims are still added to the 480-claim total. Correspondingly, `Guarantee.lean:14-27` overstates its enforcement ("across all public-API proofs") when it only aggregates the single AArch64 entry suite.
- **Recommended fix:**
  1. In `tools/verify/scorecard.py`, iterate over **all** `driver_mods` from `api_run.resolve_suites('all')` (not only `guarantee.FAMILY`). For any suite not covered by a machine-code discharge family in `guarantee.FAMILY`, classify every declared premise fail-closed as `assumed` (or emit a dedicated per-suite premise table / explicit count of suites & claims excluded from `guarantee.FAMILY`).
  2. Scope `tools/verify/api/Guarantee.lean:14-27` accurately to the AArch64 entry suite (`check.py`), or introduce equivalent kernel-checked umbrella theorems covering the remaining 13 suites.

---

### Finding 3 — Scorecard classifies 5 premises as "Checked against release machine code" based solely on CLI flag presence in `run.py` AST

- **Severity:** `Medium`
- **Location:**
  - `tools/verify/scorecard.py:188-199`, `tools/verify/scorecard.py:516-532`
  - `docs/verification-scorecard.md:49, 53-57`
- **Primary-source quotes:**
  - `tools/verify/scorecard.py:516-532`:
    ```python
    run_cli_flags = _extract_run_cli_flags(API_DIR / 'run.py')
    ...
    ran: set[str] = set()
    if fam == 'aarch64' and '--arm-chunk' in run_cli_flags:
        ran.add(guarantee.ARM)
    if fam == 'x86' and '--x86-chunk' in run_cli_flags:
        ran.add(guarantee.X86)
    ```
  - `docs/verification-scorecard.md:49, 57`:
    ```markdown
    | **Total (14 suites)** | `tools/verify/api/run.py --suite all` | — | **480** | **291** |
    ...
    | Checked against release machine code | **5** | `C1`, `C1u`, `ChunkKernel.Calls false`, `ChunkKernel.Calls true`, `OneBlock.Short` |
    ```
- **Concrete failure / gap scenario:**
  `scorecard.py` marks `C1`, `C1u`, `ChunkKernel.Calls false`, `ChunkKernel.Calls true`, and `OneBlock.Short` as **"Checked against release machine code"** solely because an `add_argument('--arm-chunk', ...)` call exists somewhere in `tools/verify/api/run.py`. It does not check whether `--arm-chunk` is enabled by default when invoking the documented Layer 2 command (`tools/verify/api/run.py --suite all` on line 49, which omits `--arm-chunk`), nor whether CI passes `--arm-chunk`, nor whether `--arm-chunk` is actually wired to `guarantee.ARM`. A user or CI job running the exact command printed in the scorecard (`run.py --suite all`) without `--arm-chunk` would leave those 5 premises unchecked against release machine code while the scorecard reports them as checked.
- **Recommended fix:**
  Either make `--arm-chunk` the default (fail-closed unless explicitly opted out) and update `docs/verification-scorecard.md` line 49 to display the exact command required to achieve the reported premise ledger (`tools/verify/api/run.py --suite all --arm-chunk`), or report the premise ledger explicitly split by invocation mode (default vs. `--arm-chunk`) and check default-enabled status rather than mere flag existence.

---

### Finding 4 — Hardcoded `"Complete for all crate calls"` Layer 3 scope claims for AArch64 and x86-64 (no `.S` symbol-coverage check), plus permissive AST matching in `_extract_thumb_spec`

- **Severity:** `Medium`
- **Location:**
  - `tools/verify/scorecard.py:619-656` (hardcoded scope strings)
  - `tools/verify/scorecard.py:336-385` (`_extract_thumb_spec`)
  - `docs/verification-scorecard.md:68-72`
- **Primary-source quotes:**
  - `tools/verify/scorecard.py:619-656`:
    ```python
    {
        'isa': 'AArch64 (NEON/hybrid)',
        'drivers': ['prove_hybrid.py'],
        'metric': f'{n_hybrid} live cases (`cases()`)',
        'scope': 'Complete for all crate calls (Linux ELF harness)',
    },
    {
        'isa': 'AArch64 (SME2)',
        ...
        'scope': 'Complete at 512-bit SVL for all crate calls (plain SME2 + SME2/integer hybrid)',
    },
    ...
    {
        'isa': 'AArch64 (output/chunks_keyed)',
        ...
        'scope': 'Complete for all crate calls',
    },
    {
        'isa': 'x86-64 (SSE4.1/AVX2/AVX-512/Zen 5)',
        ...
        'scope': f'Complete for all crate calls (`wide` requires Linux + >={x86_wide_gb} GiB RAM)',
    },
    ```
  - `tools/verify/scorecard.py:341-376` (`_extract_thumb_spec`):
    ```python
    for sf in sorted((ROOT / 'c').glob('*thumbv8m.S')):
        for sym in re.findall(r'^\s*\.glob(?:al|l)\s+([A-Za-z0-9_]+)', sf.read_text(encoding='utf-8'), re.M):
    ...
    def _collect_from_nodes(nodes: list[ast.AST]) -> None:
        for nd in nodes:
            for sub in ast.walk(nd):
                if isinstance(sub, ast.Constant) and isinstance(sub.value, str) and sub.value in exported:
                    proved.add(sub.value)
    ...
    callee = fns.get(node.func.id)
    if callee is not None:
        _collect_from_nodes(callee.body)
    ```
- **Concrete failure / gap scenario:**
  1. Despite claiming to derive coverage directly from repository proof drivers, `scorecard.py` only cross-checks exported `.global` symbols for Cortex-M (`c/*thumbv8m.S`). For all AArch64 and x86-64 assembly files (the bulk of the 21 `c/*.S` files), `"Complete for all crate calls"` is hardcoded verbatim. Adding a new `.global` kernel entry point to an AArch64 or x86-64 `.S` file (or dropping a kernel from `cases()`) without adding a Z3 proof passes `scorecard.py --check` silently while `docs/verification-scorecard.md` continues to report `"Complete for all crate calls"`.
  2. Even within `_extract_thumb_spec`, `_collect_from_nodes(callee.body)` counts **any** string constant equal to an exported symbol anywhere inside a `prove_*` helper's body (for example, an exclusion check `if sym == 'blake3_foo': continue` or an `assert`/`raise` message) as proved, and `^\s*\.glob(?:al|l)\s+([A-Za-z0-9_]+)` only extracts the first symbol if multiple symbols are listed on one `.global a, b` directive.
- **Recommended fix:**
  Extend symbol-export inventory checking to all `c/*.S` files across every ISA (comparing `.global`/`.globl` exported symbols—splitting comma-separated symbol lists—against the symbols actually enumerated by the corresponding Z3 driver's live case list, rather than raw AST string constants inside function bodies), and derive the `"Complete ..."` / `"unproved: ..."` scope text mechanically from that diff.

---

### Finding 5 — Crash-only MIR `Drop` gate ignores non-local `Drop` glue terminators and non-default build configurations

- **Severity:** `Medium`
- **Location:**
  - `tools/verify/check_mir_drops.py:62-93`
- **Primary-source quotes:**
  - `tools/verify/check_mir_drops.py:62-81`:
    ```python
    _RAW_DROP_HEADER_RE = re.compile(r"^fn\s+([^\n]*::drop\b[^\n]*)\{$", re.M)
    _EXACT_DROP_HEADER_RE = re.compile(
        r"^(?:[A-Za-z0-9_:]+::)?<impl at ([^:]+):\d+:\d+: \d+:\d+>::drop\(_1: &mut ([^)]+)\) -> \(\)\s*$"
    )
    ```
  - `tools/verify/check_mir_drops.py:88-93`:
    ```python
    def build_rustc_mir_cmd(target: str, *, build_std: bool) -> list[str]:
        cmd = ["sh", "tools/ci-locked.sh", "rustc"]
        if build_std:
            cmd.append("-Zbuild-std=core")
        cmd.extend(["-p", "blake3-servil-core", "--release", "--lib", "--target", target, "--", "--emit=mir"])
        return cmd
    ```
- **Concrete failure / gap scenario:**
  1. `rustc --emit=mir` only emits `fn ...::drop(...)` function headers for `impl Drop` blocks defined **inside** `blake3-servil-core`. If `blake3-servil-core` constructs or holds a type whose `Drop` implementation lives outside the crate (e.g., `core::cell::Ref` / `core::cell::RefMut`, or any `std`/dependency RAII guard introduced later), `rustc` emits no `fn ...::drop` header in `blake3_servil_core*.mir`; instead, it emits `drop(_N) -> [return: bbX, unwind: bbY]` MIR terminators invoking `core::ptr::drop_in_place`. Because `check_mir_drop_impls` only matches `_RAW_DROP_HEADER_RE`, such non-local `Drop` cleanup/unwind paths bypass the crash-only gate completely and exit `0` (`PASS`).
  2. `build_rustc_mir_cmd` always compiles `--release --lib` with default Cargo features only, so any `Drop` impl gated behind `#[cfg(debug_assertions)]` or optional Cargo features (if present or added later) is never audited.
- **Recommended fix:**
  Extend `check_mir_drop_impls` to parse MIR `drop(_N)` terminators inside every function body, resolve `_N`'s declared type in that MIR body (`let [mut] _N: <Ty>;`), and fail closed unless every `drop(...)` terminator targets an allowlisted type (or a type containing no non-allowlisted `Drop` fields). Also audit debug/non-default feature configurations if applicable.