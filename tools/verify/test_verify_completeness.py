"""Completeness gate for tools/verify (#633, #634): ensures no new assembly
generator, proved ISA, or Tier 2 verifier can land half-wired.

Checks automatically from the repository tree (no hardcoded allowlist of
generators or proof drivers to forget):
1. Every generated assembly file in `c/*.S` has its `tools/gen_*.py`
   script in both `long-proofs.sh`'s `inputs=$(...)` cache key and its
   `run generated` byte-match command.
2. Every `tools/verify/prove_*.py` driver is invoked by `long-proofs.sh`.
3. Every ISA verifier machine (`aarch64.py`, `x86.py`, `riscv64.py`,
   `thumb.py` — or any new `prove_<isa>.py` family) has:
   - a matching `cross_check*.py` instruction-model cross-checker,
   - planted-fault coverage (`mutants.py` or a `test_<isa>.py` unit suite),
   - and every Tier 2 proof + cross-checker (`prove_riscv.py`,
     `prove_thumb.py`) is executed in `.github/workflows/ci.yml`.
"""

from pathlib import Path
import re
import unittest

REPO = Path(__file__).resolve().parents[2]
VERIFY = REPO / "tools" / "verify"


class VerifyCompletenessTests(unittest.TestCase):
    def setUp(self):
        self.long_proofs = (VERIFY / "long-proofs.sh").read_text()
        self.ci = (REPO / ".github" / "workflows" / "ci.yml").read_text()
        self.mutants = (VERIFY / "mutants.py").read_text()

    def test_every_generated_asm_file_is_in_long_proofs_inputs_and_cmp(self):
        inputs_lines = [l for l in self.long_proofs.splitlines() if l.startswith("inputs=")]
        self.assertEqual(len(inputs_lines), 1)
        inputs_line = inputs_lines[0]
        gen_lines = [l for l in self.long_proofs.splitlines() if l.startswith("run generated ")]
        self.assertEqual(len(gen_lines), 1)
        gen_line = gen_lines[0]

        gen_re = re.compile(r"tools/(gen_[a-zA-Z0-9_]+\.py)")
        checked = 0
        for asm in sorted((REPO / "c").glob("*.S")):
            head = "\n".join(asm.read_text().splitlines()[:10])
            m = gen_re.search(head)
            if not m:
                continue
            gen_script = f"tools/{m.group(1)}"
            checked += 1
            self.assertTrue((REPO / gen_script).exists(), f"{asm.name} names missing {gen_script}")
            self.assertIn(gen_script, inputs_line, f"{gen_script} missing from long-proofs.sh inputs=")
            self.assertIn(f"{gen_script} | cmp - c/{asm.name}", gen_line, f"{asm.name} missing from long-proofs.sh run generated")
        self.assertGreaterEqual(checked, 15, "expected at least 15 generated assembly files")

    def test_every_prove_driver_is_in_long_proofs(self):
        drivers = sorted(p.name for p in VERIFY.glob("prove_*.py"))
        self.assertTrue(drivers)
        direct = {d for d in drivers if d in self.long_proofs}
        for drv in drivers:
            if drv in direct:
                continue
            mod = drv.removesuffix(".py")
            imported_by_direct = any(
                f"import {mod}" in (VERIFY / parent).read_text()
                for parent in direct
            )
            self.assertTrue(
                imported_by_direct,
                f"tools/verify/{drv} is neither invoked by long-proofs.sh nor imported by a proved driver",
            )

    def test_every_isa_family_has_cross_checker_and_planted_fault_coverage(self):
        # Discover ISA families from machine/prover files: any prove_<isa>.py
        # or cross_check_<isa>.py identifies a target family.
        families = {
            "aarch64": ("cross_check.py", "mutants.py"),
            "x86": ("cross_check_x86.py", "mutants.py"),
            "riscv": ("cross_check_riscv.py", "mutants.py"),
            "thumb": ("cross_check_thumb.py", "test_thumb.py"),
        }
        # Fail closed if a brand-new prove_<family>.py appears outside known families.
        known_tokens = {"aarch64", "x86", "riscv", "thumb", "hybrid", "sme2", "block", "output", "output8", "packed"}
        for drv in VERIFY.glob("prove_*.py"):
            stem = drv.stem.removeprefix("prove_")
            head = stem.split("_")[0]
            self.assertIn(
                head,
                known_tokens,
                f"new proof driver {drv.name} introduced an unregistered ISA family {head!r}: "
                "register its cross-checker, planted-fault controls, and CI job in test_verify_completeness.py",
            )
        combined = self.long_proofs + "\n" + self.ci
        for fam, (cc_file, fault_file) in families.items():
            self.assertTrue((VERIFY / cc_file).exists(), f"{fam} missing cross-checker {cc_file}")
            self.assertRegex(combined, rf"tools/verify/{re.escape(cc_file)}(?!\w)", f"{cc_file} not wired into long-proofs.sh or ci.yml")
            self.assertTrue((VERIFY / fault_file).exists(), f"{fam} missing planted-fault file {fault_file}")
            if fault_file == "mutants.py":
                self.assertIn(f"{fam}_mutant_jobs" if fam != "aarch64" else "def mutants(", self.mutants, f"{fam} missing mutant controls in mutants.py")

    def test_tier2_proofs_and_cross_checks_run_in_ci(self):
        for required in (
            "tools/verify/prove_riscv.py",
            "tools/verify/cross_check_riscv.py",
            "tools/gen_riscv_scalar.py | cmp - c/blake3_scalar_riscv64.S",
            "tools/gen_riscv_rvv.py | cmp - c/blake3_rvv_riscv64.S",
            "tools/verify/prove_thumb.py",
            "tools/verify/cross_check_thumb.py",
            "tools/gen_thumb_scalar.py | cmp - c/blake3_scalar_thumbv8m.S",
            "tools/gen_mve.py | cmp - c/blake3_mve_thumbv8m.S",
        ):
            self.assertIn(required, self.ci, f"{required!r} must run in .github/workflows/ci.yml")


    def test_every_isa_verifier_uses_shared_mem_contract(self):
        """Every ISA machine model must delegate memory-access safety to mem_contract.check_memory_access
        (or inherit aarch64.Machine, as x86.py does) so #634-class omissions cannot recur."""
        for fname in ("aarch64.py", "thumb.py", "riscv64.py"):
            txt = (VERIFY / fname).read_text()
            self.assertIn("mem_contract.check_memory_access", txt, f"{fname} must use shared mem_contract.check_memory_access")
        x86_txt = (VERIFY / "x86.py").read_text()
        self.assertIn("super().access(", x86_txt, "x86.py must delegate access() to aarch64.Machine")

    def test_land_proof_inputs_cover_all_check_builds_generators(self):
        import sys
        tools_dir = str(REPO / "tools")
        if tools_dir not in sys.path:
            sys.path.insert(0, tools_dir)
        import land
        cb = (REPO / "tools" / "check-builds.sh").read_text()
        gens = sorted(set(re.findall(r"tools/gen_[A-Za-z0-9_]+\.py", cb)))
        self.assertTrue(gens, "check-builds.sh should list generators")
        for g in gens:
            self.assertIn(g, land.PROOF_INPUTS, f"{g} missing from land.PROOF_INPUTS")

    def test_api_proofs_are_wired_into_ci_and_docs(self):
        """Every Rust-to-C2SP Lean 4 API proof driver under tools/verify/api/
        must be wired into the one-command user runner, CI, README.md, and
        QUALITY.md so formal verification never rots into maintainer-only tooling."""
        api_dir = VERIFY / "api"
        check_drivers = sorted(p.name for p in api_dir.glob("*check.py"))
        self.assertTrue(check_drivers, "expected at least one tools/verify/api/*check.py driver")
        runner = (api_dir / "run.py").read_text()
        for drv in check_drivers:
            self.assertIn(f'"{drv}"', runner, f"tools/verify/api/{drv} missing from tools/verify/api/run.py")
        # threads_isa includes core changes; core_isa alone skips threads-only PRs.
        job = self.ci.split("\n  api_proofs:\n", 1)[1]
        job = re.split(r"\n  [\w-]+:", job, maxsplit=1)[0]
        self.assertIn("if: needs.scope.outputs.threads_isa == 'true'", job)
        invocation, = [line for line in job.splitlines() if 'tools/verify/api/run.py --suite all' in line]
        self.assertIn('--arm-chunk', invocation.split())
        self.assertIn("github.event_name == 'schedule' && '--controls'", job)
        budgets = re.search(r"timeout-minutes: .*'schedule' && (\d+) \|\| (\d+)", job)
        self.assertIsNotNone(budgets, "the weekly controls need a separate CI budget")
        self.assertGreater(int(budgets[1]), int(budgets[2]))
        readme = (REPO / "README.md").read_text()
        quality = (REPO / "QUALITY.md").read_text()
        self.assertIn("tools/verify/api/run.py", readme, "README.md must document one-command tools/verify/api/run.py")
        self.assertIn("tools/verify/api/run.py", quality, "QUALITY.md must document one-command tools/verify/api/run.py")

    def test_core_production_drop_impls_are_crash_only(self):
        """Production `blake3-servil-core` follows a crash-only contract: only
        reviewed non-recovery `Drop` guards (`Failed` fail-stop and `Sme2Turn`
        normal resource release) may exist in compiled production MIR.
        Verify `tools/verify/check_mir_drops.py` covers every supported
        `(target_arch, target_os, MVE)` combination accepted by `build/target.rs`
        and that `.github/workflows/ci.yml` executes both groups."""
        import check_mir_drops as cmd

        supported_pairs = _parse_build_target_supported_pairs((REPO / "build" / "target.rs").read_text())
        expected_matrix: set[tuple[str, str, bool]] = set()
        for arch, os_name in supported_pairs:
            expected_matrix.add((arch, os_name, False))
            if arch == "arm":
                expected_matrix.add((arch, os_name, True))
        # Independently derive `(arch, os, mve)` from each actual Rust target triple + flags
        # rather than trusting spec metadata blindly.
        covered_matrix: set[tuple[str, str, bool]] = set()
        for target, extra, meta in (*cmd.STANDARD_SPECS, *cmd.BUILD_STD_SPECS):
            derived = _derive_target_meta(target, extra)
            self.assertEqual(meta, derived, f"spec metadata mismatch for {target!r} {extra!r}: {meta} != {derived}")
            covered_matrix.add(derived)
        self.assertEqual(
            covered_matrix,
            expected_matrix,
            f"check_mir_drops.py matrix does not match build/target.rs: "
            f"missing={sorted(expected_matrix - covered_matrix)}, extra={sorted(covered_matrix - expected_matrix)}",
        )
        # Ensure no duplicate `(target, flags)` specs across groups.
        spec_keys = [(t, f) for t, f, _ in (*cmd.STANDARD_SPECS, *cmd.BUILD_STD_SPECS)]
        self.assertEqual(len(spec_keys), len(set(spec_keys)), f"duplicate MIR specs: {spec_keys}")
        assert_ci_invokes_mir_drop_audit(self.ci)

    def test_mir_drop_checker_rejects_crate_root_and_unknown_drops(self):
        """Compiler-resolved MIR Drop checker must accept only the exact two
        crash-only Drop impls and fail closed (raising RuntimeError, safe under
        `python3 -O`) on crate-root, generic, duplicate, missing, or unrecognized
        `::drop(` MIR functions."""
        import check_mir_drops as cmd

        good_mir = (
            "fn platform::<impl at src/platform.rs:164:1: 164:23>::drop(_1: &mut Sme2Turn) -> () {\n"
            "fn self_test::<impl at src/self_test.rs:433:1: 433:21>::drop(_1: &mut Failed) -> () {\n"
        )
        self.assertEqual(cmd.check_mir_drop_impls(good_mir), list(cmd.ALLOWED_MIR_DROPS))
        for bad_line in (
            "fn <impl at src/lib.rs:1589:19: 1589:41>::drop(_1: &mut Guard) -> () {\n",
            "fn foo::<impl at src/a.rs:1:1: 1:20>::drop(_1: &mut Guard<T>) -> () {\n",
            "fn self_test::<impl at src/self_test.rs:433:1: 433:21>::drop(_1: &mut Failed) -> () {\n",
            "fn weird::drop(_1: usize) -> usize {\n",
        ):
            with self.assertRaises(RuntimeError, msg=bad_line):
                cmd.check_mir_drop_impls(good_mir + bad_line)
        with self.assertRaises(RuntimeError):
            cmd.check_mir_drop_impls("")

    def test_mir_drop_orchestrator_runs_all_specs_and_catches_mve_only_drop(self):
        """Directly execute `check_mir_drops.run_audit` with a mocked compiler:
        verify every spec is compiled with its exact target, `-Zbuild-std=core`
        flag, and `RUSTFLAGS`, and verify an extra Drop emitted ONLY when
        `-C target-cpu=cortex-m55` is present fails the audit."""
        import check_mir_drops as cmd

        good_mir = (
            "fn platform::<impl at src/platform.rs:164:1: 164:23>::drop(_1: &mut Sme2Turn) -> () {\n"
            "fn self_test::<impl at src/self_test.rs:433:1: 433:21>::drop(_1: &mut Failed) -> () {\n"
        )
        mve_bad_mir = good_mir + "fn outer::<impl at src/guard.rs:3:1: 3:21>::drop(_1: &mut Guard) -> () {\n"

        def make_runner(recorded, *, fail_on_mve: bool):
            def fake_run(argv, *, cwd=None, env=None, check=True):
                recorded.append((list(argv), dict(env or {})))
                if argv[0] == "rustup":
                    return None
                target = argv[argv.index("--target") + 1]
                out_dir = Path(env["CARGO_TARGET_DIR"])
                mir_file = out_dir / target / "release" / "deps" / "blake3_servil_core-test.mir"
                mir_file.parent.mkdir(parents=True, exist_ok=True)
                is_mve = "cortex-m55" in env.get("RUSTFLAGS", "")
                mir_file.write_text(mve_bad_mir if (fail_on_mve and is_mve) else good_mir)
                return None

            return fake_run

        # Clean run: both groups execute all 18 specs with exact flags and isolated dirs.
        rec_std: list[tuple[list[str], dict[str, str]]] = []
        res_std = cmd.run_audit(cmd.STANDARD_SPECS, build_std=False, install_targets=True, runner=make_runner(rec_std, fail_on_mve=False))
        self.assertEqual(len(res_std), len(cmd.STANDARD_SPECS))
        self.assertEqual(rec_std[0][0][:3], ["rustup", "target", "add"])
        rustc_calls = rec_std[1:]
        self.assertEqual(len(rustc_calls), len(cmd.STANDARD_SPECS))
        for (argv, env), (target, extra, _) in zip(rustc_calls, cmd.STANDARD_SPECS):
            self.assertEqual(
                argv,
                ["sh", "tools/ci-locked.sh", "rustc", "-p", "blake3-servil-core", "--release", "--lib", "--target", target, "--", "--emit=mir"],
            )
            self.assertEqual(env["RUSTFLAGS"], f"-D warnings {extra}".strip())
            self.assertNotIn("CARGO_ENCODED_RUSTFLAGS", env)

        rec_bstd: list[tuple[list[str], dict[str, str]]] = []
        res_bstd = cmd.run_audit(cmd.BUILD_STD_SPECS, build_std=True, install_targets=True, runner=make_runner(rec_bstd, fail_on_mve=False))
        self.assertEqual(len(res_bstd), len(cmd.BUILD_STD_SPECS))
        self.assertEqual(rec_bstd[0][0], ["rustup", "component", "add", "rust-src"])
        for (argv, env), (target, extra, _) in zip(rec_bstd[1:], cmd.BUILD_STD_SPECS):
            self.assertEqual(
                argv,
                ["sh", "tools/ci-locked.sh", "rustc", "-Zbuild-std=core", "-p", "blake3-servil-core", "--release", "--lib", "--target", target, "--", "--emit=mir"],
            )
            self.assertEqual(env["RUSTFLAGS"], f"-D warnings {extra}".strip())

        # Negative control: MVE-only Drop (triggered only by `-C target-cpu=cortex-m55`) MUST fail.
        rec_bad: list[tuple[list[str], dict[str, str]]] = []
        with self.assertRaisesRegex(RuntimeError, "cortex-m55"):
            cmd.run_audit(cmd.STANDARD_SPECS, build_std=False, runner=make_runner(rec_bad, fail_on_mve=True))

        # Causal CI wiring controls: commenting out or removing either invocation fails.
        for needle in (
            "python3 -I -B tools/verify/check_mir_drops.py --group standard --install-targets",
            "python3 -I -B tools/verify/check_mir_drops.py --group build-std --install-targets",
        ):
            commented = self.ci.replace(needle, f"# {needle}", 1)
            self.assertNotEqual(commented, self.ci)
            with self.assertRaises(AssertionError, msg=f"commenting out {needle!r} was not caught"):
                assert_ci_invokes_mir_drop_audit(commented)

    def test_eager_init_probe_isolation(self) -> None:
        """All startup OS/CPU feature probing and removed POSIX scratch syscalls
        must stay isolated from post-init production paths in `blake3-servil-core`."""
        src_dir = REPO / "src"
        test_only_files = {"test.rs", "test_support.rs", "ffi_avx512_32_guard_tests.rs"}
        probe_only_tokens = (
            "__cpuid",
            "_xgetbv",
            "getauxval",
            "sysctlbyname",
            "midr_el1",
            "SYS_RISCV_HWPROBE",
            "PR_RISCV_V_GET_CONTROL",
        )
        banned_prod_tokens = (
            "mmap(",
            "munmap(",
            "pthread_key_create",
            "pthread_getspecific",
            "pthread_setspecific",
        )
        for path in sorted(src_dir.glob("*.rs")):
            if path.name in test_only_files:
                continue
            prod = _strip_cfg_test_and_comments(path.read_text())
            for tok in banned_prod_tokens:
                self.assertNotIn(tok, prod, f"banned POSIX scratch token {tok!r} in production {path.name}")
            if path.name not in ("platform.rs", "self_test.rs"):
                self.assertNotIn("detect_unchecked(", prod, f"detect_unchecked() outside self_test/platform in {path.name}")
                self.assertNotIn("compiled_features_present(", prod, f"compiled_features_present() outside self_test/platform in {path.name}")
            if path.name != "platform.rs":
                for tok in probe_only_tokens:
                    self.assertNotIn(tok, prod, f"raw CPU/OS probe token {tok!r} outside platform::probe in {path.name}")
            else:
                before_probe, sep, probe_and_after = prod.partition("mod probe {")
                self.assertEqual(sep, "mod probe {", "src/platform.rs must define private `mod probe`")
                for tok in probe_only_tokens:
                    self.assertNotIn(tok, before_probe, f"raw probe token {tok!r} before `mod probe` in platform.rs")
                # Check nothing after `mod probe`'s closing brace uses raw probes either.
                depth = 1
                idx = 0
                while idx < len(probe_and_after) and depth > 0:
                    ch = probe_and_after[idx]
                    if ch == "{":
                        depth += 1
                    elif ch == "}":
                        depth -= 1
                    idx += 1
                self.assertEqual(depth, 0, "unbalanced braces in `mod probe`")
                after_probe = probe_and_after[idx:]
                outside_probe = before_probe + "\n" + after_probe
                for tok in probe_only_tokens:
                    self.assertNotIn(tok, after_probe, f"raw probe token {tok!r} after `mod probe` in platform.rs")
                # In platform.rs outside `mod probe`, only the single `pub(crate) fn` wrappers may name these,
                # and `probe::` may only be referenced by those exact two startup delegations.
                self.assertEqual(outside_probe.count("detect_unchecked("), 1, "platform.rs must define detect_unchecked() once with no internal callers")
                self.assertEqual(
                    outside_probe.count("compiled_features_present("),
                    2,
                    "platform.rs must only define compiled_features_present() and delegate to probe::compiled_features_present()",
                )
                probe_refs = re.findall(r"\bprobe::[A-Za-z_][A-Za-z0-9_]*", outside_probe)
                self.assertEqual(
                    sorted(probe_refs),
                    ["probe::compiled_features_present", "probe::detect_and_cache"],
                    f"unexpected production `probe::` reference(s) in platform.rs: {probe_refs}",
                )
            if path.name == "self_test.rs":
                self.assertEqual(prod.count("detect_unchecked("), 1, "self_test.rs must call detect_unchecked() once (in run_checks)")
                self.assertEqual(
                    prod.count("crate::platform::compiled_features_present("),
                    1,
                    "self_test.rs must delegate compiled_features_present() to platform once",
                )

        # Regression checks on `_strip_cfg_test_and_comments`: production-reachable
        # `any(test, ...)`, `not(any(test, ...))`, and multiline `not(test)` must NOT be stripped.
        self.assertIn("LEAK1", _strip_cfg_test_and_comments('#[cfg(any(test, target_arch = "x86_64"))]\nfn f() { LEAK1(); }\n'))
        self.assertIn("LEAK2", _strip_cfg_test_and_comments('#[cfg(not(any(test, target_arch = "arm")))]\nfn f() { LEAK2(); }\n'))
        self.assertIn("LEAK3", _strip_cfg_test_and_comments('#[cfg(not(\n    test\n))]\nfn f() { LEAK3(); }\n'))
        self.assertNotIn("TEST_ONLY", _strip_cfg_test_and_comments('#[cfg(all(test, target_arch = "x86_64"))]\nfn f() { TEST_ONLY(); }\n'))


def _cfg_is_false_without_test(expr: str) -> bool:
    """Three-valued Kleene evaluation of a Rust `cfg(...)` predicate with
    `test = False` and all other predicates unknown (`None`). Returns `True`
    only when the item is provably excluded from all non-test builds."""
    # Strip line and block comments before tokenizing so `/* test */` cannot fool the evaluator.
    clean = re.sub(r"//[^\n]*", "", expr)
    while "/*" in clean:
        nxt = re.sub(r"/\*[^*]*(?:\*(?!/)[^*]*)*\*/", "", clean)
        if nxt == clean:
            break
        clean = nxt
    tokens = re.findall(r"[A-Za-z_][A-Za-z0-9_]*|\"(?:\\.|[^\"\\])*\"|[(),=]", clean)
    pos = 0

    def parse_expr() -> bool | None:
        nonlocal pos
        if pos >= len(tokens):
            return None
        tok = tokens[pos]
        pos += 1
        if tok == "test" and (pos >= len(tokens) or tokens[pos] not in ("(", "=")):
            return False
        if tok in ("not", "all", "any") and pos < len(tokens) and tokens[pos] == "(":
            pos += 1
            args: list[bool | None] = []
            while pos < len(tokens) and tokens[pos] != ")":
                args.append(parse_expr())
                if pos < len(tokens) and tokens[pos] == ",":
                    pos += 1
            if pos < len(tokens) and tokens[pos] == ")":
                pos += 1
            if tok == "not":
                v = args[0] if len(args) == 1 else None
                return (not v) if isinstance(v, bool) else None
            if tok == "all":
                if any(a is False for a in args):
                    return False
                return True if all(a is True for a in args) else None
            if tok == "any":
                if any(a is True for a in args):
                    return True
                return False if all(a is False for a in args) else None
        # Consume `key = "val"` or unknown `pred(...)` as unknown (`None`).
        if pos < len(tokens) and tokens[pos] == "=":
            pos += 2
        elif pos < len(tokens) and tokens[pos] == "(":
            depth = 1
            pos += 1
            while pos < len(tokens) and depth > 0:
                if tokens[pos] == "(":
                    depth += 1
                elif tokens[pos] == ")":
                    depth -= 1
                pos += 1
        return None

    return parse_expr() is False


def _strip_cfg_test_and_comments(src: str) -> str:
    """Strip comments and `#[cfg(...test...)]` items from Rust source for static checks."""
    out: list[str] = []
    i = 0
    n = len(src)
    while i < n:
        if src.startswith("//", i):
            nl = src.find("\n", i)
            i = n if nl == -1 else nl + 1
            out.append("\n")
            continue
        if src.startswith("/*", i):
            depth = 1
            i += 2
            while i < n and depth > 0:
                if src.startswith("/*", i):
                    depth += 1
                    i += 2
                elif src.startswith("*/", i):
                    depth -= 1
                    i += 2
                else:
                    i += 1
            continue
        if src.startswith("#[cfg(", i):
            pdepth = 1
            k = i + 6
            while k < n and pdepth > 0:
                if src[k] == "(":
                    pdepth += 1
                elif src[k] == ")":
                    pdepth -= 1
                k += 1
            if pdepth == 0 and k < n and src[k] == "]":
                attr_body = src[i + 6 : k - 1]
                if _cfg_is_false_without_test(attr_body):
                    # Skip the attached `#[cfg(...test...)]` item (handling chained attributes).
                    j = k + 1
                    while j < n:
                        while j < n and src[j].isspace():
                            j += 1
                        if src.startswith("#[", j):
                            m_end = src.find("]", j)
                            if m_end == -1:
                                break
                            j = m_end + 1
                            continue
                        if src.startswith("//", j):
                            nl = src.find("\n", j)
                            j = n if nl == -1 else nl + 1
                            continue
                        break
                    # Advance to opening `{` or terminating `;`
                    while j < n and src[j] not in "{;":
                        j += 1
                    if j < n and src[j] == ";":
                        i = j + 1
                        continue
                    if j < n and src[j] == "{":
                        depth = 1
                        j += 1
                        while j < n and depth > 0:
                            if src.startswith("//", j):
                                nl = src.find("\n", j)
                                j = n if nl == -1 else nl + 1
                            elif src[j] == '"':
                                j += 1
                                while j < n:
                                    if src[j] == "\\":
                                        j += 2
                                    elif src[j] == '"':
                                        j += 1
                                        break
                                    else:
                                        j += 1
                            elif src[j] == "{":
                                depth += 1
                                j += 1
                            elif src[j] == "}":
                                depth -= 1
                                j += 1
                            else:
                                j += 1
                        i = j
                        continue
        out.append(src[i])
        i += 1
    return "".join(out)


def _derive_target_meta(target: str, extra_flags: str) -> tuple[str, str, bool]:
    """Independently derive `(target_arch, target_os, cortex_m_mve)` from a Rust
    target triple and `extra_flags`."""
    parts = target.split("-")
    raw_arch = parts[0]
    if raw_arch == "x86_64":
        arch = "x86_64"
    elif raw_arch == "aarch64":
        arch = "aarch64"
    elif raw_arch.startswith("riscv64"):
        arch = "riscv64"
    elif raw_arch.startswith("thumbv8m"):
        arch = "arm"
    else:
        raise AssertionError(f"unrecognized target arch in {target!r}")
    os_part = parts[1] if arch == "arm" else (parts[2] if len(parts) >= 3 else "")
    if os_part == "darwin":
        os_name = "macos"
    elif os_part in ("linux", "windows", "none", "freebsd", "openbsd", "netbsd"):
        os_name = os_part
    else:
        raise AssertionError(f"unrecognized target os in {target!r}")
    mve = arch == "arm" and ("cortex-m55" in extra_flags or "cortex-m85" in extra_flags or "+mve" in extra_flags)
    return (arch, os_name, mve)


def _parse_build_target_supported_pairs(target_rs: str) -> set[tuple[str, str]]:
    """Parse every `(arch, os)` combination accepted by `build/target.rs`'s
    `match (arch.as_str(), os.as_str(), ptr_width.as_str())` allowlist."""
    m = re.search(r"match\s*\(arch\.as_str\(\),\s*os\.as_str\(\),\s*ptr_width\.as_str\(\)\)\s*\{(.*?)_\s*=>\s*false", target_rs, re.S)
    if m is None:
        raise AssertionError("could not locate target match block in build/target.rs")
    pairs: set[tuple[str, str]] = set()
    for line in m.group(1).splitlines():
        code = line.split("//", 1)[0].strip()
        if "=>" not in code:
            continue
        arm = re.match(r"^\(([^,]+),\s*([^,]+),\s*\"(?:32|64)\"\)\s*=>", code)
        if arm is None:
            raise AssertionError(f"unparsed target arm in build/target.rs: {code!r}")
        arches = re.findall(r'"([^"]+)"', arm.group(1))
        oses = re.findall(r'"([^"]+)"', arm.group(2))
        if not arches or not oses:
            raise AssertionError(f"empty arch/os list in arm: {code!r}")
        for a in arches:
            for o in oses:
                pairs.add((a, o))
    return pairs


def assert_ci_invokes_mir_drop_audit(ci_text: str) -> None:
    """Verify `.github/workflows/ci.yml`'s `library_tests` job executes both
    `--group standard` and `--group build-std` invocations of
    `tools/verify/check_mir_drops.py` as live (uncommented) commands."""
    if "\n  library_tests:\n" not in ci_text:
        raise AssertionError("missing `library_tests` job in .github/workflows/ci.yml")
    job = ci_text.split("\n  library_tests:\n", 1)[1]
    job = re.split(r"\n  [\w-]+:", job, maxsplit=1)[0]
    active_lines = [
        ln.strip() for ln in job.splitlines()
        if ln.strip() and not ln.strip().startswith("#")
    ]
    std_cmd = "python3 -I -B tools/verify/check_mir_drops.py --group standard --install-targets"
    bstd_cmd = "python3 -I -B tools/verify/check_mir_drops.py --group build-std --install-targets"
    if not any(ln == std_cmd or ln == f"run: {std_cmd}" for ln in active_lines):
        raise AssertionError(f"missing active `{std_cmd}` in CI `library_tests` job")
    if not any(ln == bstd_cmd or ln == f"run: {bstd_cmd}" for ln in active_lines):
        raise AssertionError(f"missing active `{bstd_cmd}` in CI `library_tests` job")


if __name__ == "__main__":
    unittest.main()
