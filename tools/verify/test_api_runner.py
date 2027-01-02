"""Unit and planted-fault tests for tools/verify/api/run.py."""
from __future__ import annotations

from contextlib import ExitStack, redirect_stderr, redirect_stdout
from hashlib import sha256
from importlib import import_module
from io import StringIO
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

REPO = Path(__file__).resolve().parents[2]
API = REPO / "tools" / "verify" / "api"
sys.path.insert(0, str(API))
import run as api_run  # noqa: E402


class ApiRunnerTests(unittest.TestCase):
    def test_pinned_versions_match_check_drivers(self):
        drivers = sorted(p.name for p in API.glob("*check.py"))
        self.assertIn("stdio_check.py", drivers)
        for drv_name in drivers:
            mod = import_module(Path(drv_name).stem)
            self.assertEqual(mod.RUST, api_run.RUST_COMMIT, f"RUST commit drift in {drv_name}")
            self.assertEqual(mod.LEAN, api_run.LEAN_COMMIT, f"LEAN commit drift in {drv_name}")
            self.assertEqual(mod.AENEAS, api_run.AENEAS_TAG, f"AENEAS tag drift in {drv_name}")

    def test_default_runs_each_driver_once(self):
        default = api_run.resolve_suites("all")
        self.assertIn("stdio", default)
        self.assertCountEqual(
            [api_run.SUITES[s][0] for s in default],
            [p.name for p in API.glob("*check.py")],
        )
        self.assertCountEqual(api_run.resolve_suites("all-targets"), default)
        for s in api_run.SUITES:
            self.assertEqual(api_run.resolve_suites(s), [s])

    def test_chunk_checks_run_on_each_selected_release_and_propagate_failures(self):
        with tempfile.TemporaryDirectory() as td, ExitStack() as stack:
            # The driver resolves its output directory. macOS's default temporary
            # directory is a symbolic link, so compare resolved paths.
            root = Path(td).resolve()
            for name, value in (("host_key", ("Linux", "x86_64")), ("ensure_rust_toolchain", None),
                                ("ensure_lean", root), ("ensure_aeneas", root), ("ensure_cargo_cache", None),
                                ("run_suite", ("proof", 0, {"dev": "d", "release": "r"}))):
                stack.enter_context(patch.object(api_run, name, return_value=value))
            run = stack.enter_context(patch.object(api_run.subprocess, 'run'))
            stack.enter_context(redirect_stdout(StringIO()))
            stack.enter_context(redirect_stderr(StringIO()))
            args = ['--toolchain-dir', td, '--jobs', '1', '--arm-chunk']
            for choice in ('aarch64', 'all', 'all-targets'):
                out = root / choice
                run.reset_mock()
                self.assertEqual(api_run.main([*args, '--suite', choice, '--out-dir', str(out)]), 0)
                self.assertEqual([tuple(c.args[0][-4:]) for c in run.call_args_list],
                                 [(API/'chunk_call.py', out/'aarch64'/'release', '1', 'aarch64-apple-darwin')])
                self.assertTrue(all(c.kwargs['check'] for c in run.call_args_list))
            for invalid in (['--suite', 'hasher'], ['--bootstrap-only']):
                with self.assertRaises(SystemExit):
                    api_run.main([*args, *invalid])
            run.side_effect = subprocess.CalledProcessError(1, 'chunk_call.py')
            with self.assertRaises(subprocess.CalledProcessError):
                api_run.main([*args, '--suite', 'aarch64'])

    def test_bootstrap_installs_all_missing_proof_targets_on_each_host(self):
        wanted = {"aarch64-apple-darwin", "x86_64-unknown-linux-gnu"}
        version = "commit-hash: " + api_run.RUST_COMMIT
        components = "\n".join(api_run.RUST_COMPONENTS)
        for installed in ({"aarch64-unknown-linux-gnu"}, {"x86_64-unknown-linux-gnu"}, wanted):
            responses = [components, "\n".join(sorted(installed)), version]
            with self.subTest(installed=installed), patch.object(api_run.shutil, "which", return_value="rustup"), \
                    patch.object(subprocess, "check_output", side_effect=responses), \
                    patch.object(subprocess, "run", return_value=subprocess.CompletedProcess([], 0, version)) as invoke:
                api_run.ensure_rust_toolchain()
                calls = [call.args[0] for call in invoke.call_args_list if call.args[0][0] == "rustup"]
                if installed == wanted:
                    self.assertEqual(calls, [])
                else:
                    self.assertEqual(len(calls), 1)
                    self.assertEqual(calls[0][:5], ["rustup", "target", "add", "--toolchain", api_run.RUST_TOOLCHAIN])
                    self.assertCountEqual(calls[0][5:], wanted - installed)

    def test_every_control_is_scheduled_once_in_its_own_directory(self):
        expected = []
        for p in API.glob("*controls.py"):
            mod = import_module(p.stem)
            self.assertTrue(mod.CASES, p.name)
            expected.extend((mod.reject, case) for case in mod.CASES)
        with tempfile.TemporaryDirectory() as td:
            tasks = api_run.control_tasks(Path(td))
            self.assertCountEqual([(fn, case) for _, fn, _, case in tasks], expected)
            self.assertEqual(len({folder for _, _, folder, _ in tasks}), len(expected))
            for label, _, folder, case in tasks:
                self.assertEqual(folder, Path(td) / f"controls-{label}")
                self.assertEqual(folder.name, case[0])
                self.assertTrue(folder.parent.is_dir())
                self.assertFalse(folder.exists())

    def test_stdio_drivers_refuse_existing_output_before_starting_work(self):
        for driver in ("stdio_check.py", "stdio_controls.py", "x86_scalar_check.py", "x86_scalar_controls.py"):
            with self.subTest(driver=driver), tempfile.TemporaryDirectory() as td:
                out = Path(td) / "previous"
                out.mkdir()
                sentinel = out / "keep"
                sentinel.write_text("old result")
                result = subprocess.run(
                    [sys.executable, "-I", "-B", str(API / driver), str(out)],
                    capture_output=True, text=True, timeout=15,
                )
                self.assertNotEqual(result.returncode, 0)
                self.assertIn("FileExistsError", result.stderr)
                self.assertEqual(sentinel.read_text(), "old result")
        for driver in ("x86_scalar_check.py", "x86_scalar_controls.py"):
            with self.subTest(in_repo=driver):
                result = subprocess.run(
                    [sys.executable, "-I", "-B", str(API / driver), str(REPO / "target" / "in-repo-forbidden")],
                    capture_output=True, text=True, timeout=15,
                )
                self.assertNotEqual(result.returncode, 0)
                self.assertIn("must be outside repository root", result.stderr)

    def test_reported_totals_match_the_manifests(self):
        # Claim/control counts live in the CI-checked scorecard (`docs/verification-scorecard.md`);
        # `tools/verify/api/README.md` links to it and lists every active driver without hand-copied counts.
        manual = (API / "README.md").read_text()
        scorecard_md = (REPO / "docs" / "verification-scorecard.md").read_text()
        self.assertIn("docs/verification-scorecard.md", manual)
        self.assertIn("Guarantee.lean", manual)
        for driver in sorted(API.glob("*check.py")):
            self.assertIn(f"({driver.name})", manual, f"{driver.name} missing from api/README.md directory map")
            count = len(import_module(driver.stem).CLAIMS)
            faults = len(import_module(driver.stem.removesuffix("check") + "controls").CASES)
            self.assertRegex(
                scorecard_md,
                rf"`tools/verify/api/{re.escape(driver.name)}` \| \d+ \| {count} \| {faults} \|",
            )

    def test_range_model_rejects_unbound_step_calls_and_unknown_warnings(self):
        from block import iterator_models
        warnings = "\n".join(
            f"[Warn ] trait decl 'core::iter::{trait}', could not find the information for item '{item}'"
            for trait, item in (("traits::iterator::Iterator", "zip"), ("range::Step", "forward_overflowing"),
                                ("range::Step", "backward_overflowing"))
        )
        step = b"core.iter.range.IteratorRange.next core.iter.range.StepUsize"
        colored = warnings.replace("[Warn ]", "[\x1b[93mWarn\x1b[39m ]")
        for text in (warnings, colored):
            self.assertEqual(iterator_models(text, step), ["zip", "forward_overflowing", "backward_overflowing"])
        for used in (b"forward_overflowing", b"backward_overflowing"):
            with self.assertRaises(AssertionError):
                iterator_models(warnings, step + b"\n" + used)
        for bad in (warnings.replace("forward_overflowing", "forward_checked"),
                    warnings.replace("range::Step", "range::Other"),
                    warnings + "\n[Warn ] unexpected", warnings + "\n[Error] failed"):
            with self.assertRaises(AssertionError):
                iterator_models(bad, step)
        for calls in (b"", step + b"\n" + step):
            with self.assertRaises(AssertionError):
                iterator_models(warnings, calls)

    def test_dispatch_binding_is_local_and_preserves_callback_calls(self):
        from block import bind_dispatch
        before = b"| platform.Platform.NEON => ok 16#usize\n"
        after = b"\n\n| platform.Platform.SME2 => ok 128#usize\n"
        callback = b"core.ops.function.FnMut T\n"
        signature = b"def ffi_packed.run_packed_aarch64\n" + callback * 3 + b"  := do\n"
        body = b"| platform.Platform.NEON => ok false\n| platform.Platform.SME2 => ok true\n" + b"cb.call_mut\n" * 5
        raw = before + signature + body + b"ok row" + after
        bound = bind_dispatch(raw)
        self.assertTrue(bound.startswith(before) and bound.endswith(after))
        self.assertEqual(bound.count(b"FnMutWithRow OUT T"), 3)
        self.assertEqual(bound.count(b"| actual_api.platform.Platform."), 2)
        self.assertEqual(bound.count(b"cb.call_mut\n"), 5)
        misplaced = raw.replace(callback, b"", 1).replace(body, callback + body)
        duplicate = raw + b"def ffi_packed.run_packed_aarch64\n  (other : Unit) := other"
        for broken in (misplaced, raw + callback, duplicate,
                       raw.replace(callback, callback * 2, 1),
                       raw.replace(b"cb.call_mut", b"skip", 1),
                       raw.replace(body, body + b"cb.call_mut\n"),
                       raw.replace(body, body.replace(b"| platform.Platform.", b"| Platform.", 1)),
                       raw.replace(body, body + b"| platform.Platform.Other => ok false\n"),
                       raw.replace(body, b"FnMutWithRow OUT T\n" + body)):
            with self.subTest(broken=broken), self.assertRaises(AssertionError):
                bind_dispatch(broken)

    def test_tweak_closure_binding_is_exact_and_rejects_unexpected_fnonce(self):
        from block import bind_tweak_closures
        def mk_pair(clo, suf, ret_ty):
            base = f"ffi_packed.hash_packed_tweak_after.{clo}.Insts."
            once = base + f"CoreOpsFunctionFnOnce{suf}"
            mut = base + f"CoreOpsFunctionFnMut{suf}"
            return (
                f"@[reducible]\ndef\n  {once}\n"
                f"  (N : Std.Usize) (OUT : Std.Usize) : core.ops.function.FnOnce\n"
                f"  (T N OUT) Args {ret_ty} := {{\n  call_once :=\n    {once}.call_once\n}}\n\n"
                f"@[reducible]\ndef\n  {mut}\n"
                f"  (N : Std.Usize) (OUT : Std.Usize) : core.ops.function.FnMut\n"
                f"  (T N OUT) Args {ret_ty} := {{\n  FnOnceInst :=\n    {once}\n    N OUT\n"
                f"  call_mut :=\n    {mut}.call_mut\n}}\n\n"
            ).encode()
        raw = (
            mk_pair("closure", "TupleMut8SliceArrayU8OUTUsizeUsizeBool", "Bool")
            + mk_pair("closure_1", "TupleMut8SliceArrayU8OUTUsizeUsizeTuple", "Unit")
            + mk_pair("closure_2", "TupleMut8SliceArrayU8OUTTuple", "Unit")
        )
        bound = bind_tweak_closures(raw)
        self.assertEqual(bound.count(b"FnMutWithRow OUT\n"), 3)
        self.assertEqual(bound.count(b"FnOnceWithRow OUT\n"), 1)
        self.assertEqual(bound.count(b"FnOnceWithRowUnit OUT\n"), 2)
        self.assertNotIn(b"core.ops.function.FnOnce", bound)
        self.assertNotIn(b"core.ops.function.FnMut", bound)
        with self.assertRaises(AssertionError):
            bind_tweak_closures(raw + b"core.ops.function.FnOnce extra")

    def test_dispatch_controls_require_the_disputed_operand_in_the_proof_error(self):
        import controls
        # Excerpts from the four actual failures. Exercise the entry point so
        # accidentally skipping the operand check can't leave this test green.
        mismatch = "Application type mismatch: The argument"
        fixtures = {
            "dispatch-platform": ("dev", mismatch, "| platform.Platform.SME2 => ok false) ="),
            "dispatch-stride": ("dev", "unsolved goals", "let i ← q * 10#usize"),
            "dispatch-overlap": ("dev", mismatch, "let i ← Slice.len row - 10#usize"),
            "dispatch-threshold": ("release", mismatch, "rem2 > threshold"),
            "dispatch-sme2-overlap": ("dev", "unsolved goals", "let i1 ← Slice.len row - 15#usize"),
            "dispatch-sme2-threshold": ("release", "unsolved goals", "if rem > overlap then"),
        }
        cases = {c[0]: c for c in controls.CASES if c[-1] == "Dispatch"}
        for name, (profile, kind, operand) in fixtures.items():
            self.assertEqual(cases[name][-2], profile)
            line = "Dispatch.lean:1:1: error: " + kind
            other = "Dispatch.lean:1:1: error: Type mismatch"
            with self.subTest(name=name), patch.object(controls, "check_mutation") as check, redirect_stdout(StringIO()):
                check.return_value = (line, line + "\n" + operand)
                controls.reject(None, *cases[name])
                for bad in ((line, line), (other, other + "\n" + operand)):
                    check.return_value = bad
                    with self.assertRaises(AssertionError):
                        controls.reject(None, *cases[name])

    def test_control_lifetime_and_failure_propagation(self):
        # Exercise the CLI choice of output lifetime without provisioning any tools.
        for keep, fail in ((False, False), (True, False), (True, True)):
            with self.subTest(keep=keep, fail=fail), ExitStack() as stack:
                root = Path(stack.enter_context(tempfile.TemporaryDirectory())).resolve()
                seen = []

                def reject(folder):
                    self.assertEqual(os.environ.get("AEB"), str(root / "backends/lean"))
                    folder.mkdir()
                    seen.append(folder)
                    if fail:
                        raise RuntimeError("fault survived")

                def tasks(out):
                    return [("probe/case", reject, out / "case", ())]

                for name, value in (("host_key", ("Linux", "x86_64")),
                                    ("ensure_rust_toolchain", None), ("ensure_lean", root),
                                    ("ensure_aeneas", root), ("ensure_cargo_cache", None),
                                    ("run_suite", ("stdio", 0, {"dev": "d", "release": "r"}))):
                    stack.enter_context(patch.object(api_run, name, return_value=value))
                run = stack.enter_context(patch.object(api_run, "run_controls", wraps=api_run.run_controls))
                stack.enter_context(patch.object(api_run, "control_tasks", tasks))
                stack.enter_context(patch.dict(os.environ, AEB="before"))
                stack.enter_context(redirect_stdout(StringIO()))
                err = stack.enter_context(redirect_stderr(StringIO()))
                args = ["--toolchain-dir", str(root), "--suite", "stdio", "--jobs", "1", "--controls"]
                if keep:
                    args += ["--out-dir", str(root / "results")]
                if fail:
                    with self.assertRaisesRegex(RuntimeError, "fault survived"):
                        api_run.main(args)
                    self.assertIn("probe/case", err.getvalue())
                else:
                    self.assertEqual(api_run.main(args), 0)
                self.assertEqual(run.call_args.kwargs["discard"], not keep)
                self.assertEqual(len(seen), 1)
                self.assertEqual(seen[0].exists(), keep)
                self.assertEqual(os.environ["AEB"], "before")

    def test_serial_controls_release_space_before_next_and_stop_on_failure(self):
        # A single worker is the weekly CI configuration. Neither the global
        # TemporaryDirectory cleanup nor a race with a second worker can help.
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            started = []

            def control(folder):
                started.append(folder.name)
                if folder.name == "second":
                    self.assertFalse((root / "first").exists(), "retained first control workspace")
                    raise RuntimeError("survived")
                folder.mkdir()

            tasks = [(name, control, root / name, ()) for name in ("first", "second", "third")]
            with patch.object(api_run, "control_tasks", return_value=tasks), redirect_stdout(StringIO()), redirect_stderr(StringIO()):
                with self.assertRaisesRegex(RuntimeError, "survived"):
                    api_run.run_controls(root, {"AEB": "fixture"}, jobs=1, discard=True)
            self.assertEqual(started, ["first", "second"])

    def test_parallel_controls_refill_only_vacant_slots(self):
        # Report one completion at a time, regardless of real thread timing.
        # Submitting three more after reaping one would leave five outstanding.
        sizes = []

        def finish_one(active, *, return_when):
            sizes.append(len(active))
            first = next(iter(active))
            first.result(timeout=5)
            return {first}, set(active) - {first}

        with tempfile.TemporaryDirectory() as td, redirect_stdout(StringIO()):
            root = Path(td)
            tasks = [(str(i), Path.mkdir, root / str(i), ()) for i in range(7)]
            with patch.object(api_run, "control_tasks", return_value=tasks), patch.object(api_run, "wait", finish_one):
                api_run.run_controls(root, {"AEB": "fixture"}, jobs=3, discard=True)
            self.assertEqual(sizes, [3, 3, 3, 3, 3, 2, 1])
            self.assertEqual(list(root.iterdir()), [])

    def test_weekly_coverage_keeps_control_discard_and_passes_live_exports(self):
        # Weekly CI invokes `--suite all --jobs 1 --arm-chunk --guarantee --coverage --controls`
        # without `--out-dir`: controls MUST discard each workspace (`discard=True`) while
        # `check_public_coverage.py` receives the live temporary `--proof-out` BEFORE cleanup.
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            seen_ctrl = []
            cov_calls = []

            def reject(folder):
                folder.mkdir()
                seen_ctrl.append(folder)

            def fake_subproc(cmd, **kwargs):
                if any("check_public_coverage.py" in str(a) for a in cmd):
                    po = Path(cmd[cmd.index("--proof-out") + 1])
                    cov_calls.append((list(cmd), po.is_dir(), [p.exists() for p in seen_ctrl]))
                return subprocess.CompletedProcess(cmd, 0)

            with ExitStack() as stack:
                for name, value in (
                    ("host_key", ("Linux", "x86_64")),
                    ("ensure_rust_toolchain", None),
                    ("ensure_lean", root),
                    ("ensure_aeneas", root),
                    ("ensure_cargo_cache", None),
                    ("run_suite", ("aarch64", 0.0, {"dev": "d", "release": "r"})),
                ):
                    stack.enter_context(patch.object(api_run, name, return_value=value))
                run_ctrl = stack.enter_context(patch.object(api_run, "run_controls", wraps=api_run.run_controls))
                stack.enter_context(
                    patch.object(api_run, "control_tasks", lambda out: [("probe/case", reject, out / "case", ())])
                )
                stack.enter_context(patch.object(api_run.subprocess, "run", side_effect=fake_subproc))
                stack.enter_context(patch.dict(sys.modules, {"guarantee": type("G", (), {"main": staticmethod(lambda *a, **k: None)})()}))
                stack.enter_context(redirect_stdout(StringIO()))
                rc = api_run.main([
                    "--toolchain-dir", str(root),
                    "--suite", "all",
                    "--jobs", "1",
                    "--arm-chunk",
                    "--guarantee",
                    "--coverage",
                    "--controls",
                ])
                self.assertEqual(rc, 0)
                self.assertTrue(run_ctrl.call_args.kwargs["discard"])
                self.assertEqual(len(seen_ctrl), 1)
                self.assertFalse(seen_ctrl[0].exists())
                self.assertEqual(len(cov_calls), 1)
                cmd, out_existed, ctrl_existed = cov_calls[0]
                self.assertIn("--run-rustdoc", cmd)
                self.assertTrue(out_existed)
                self.assertEqual(ctrl_existed, [False])
                # After main() returns, temporary out_dir has been cleaned up.
                po_after = Path(cmd[cmd.index("--proof-out") + 1])
                self.assertFalse(po_after.exists())

    def test_coverage_rejects_partial_suites_bootstrap_only_and_subprocess_failure(self):
        from contextlib import redirect_stderr
        with redirect_stderr(StringIO()), self.assertRaises(SystemExit) as cm1:
            api_run.main(["--coverage", "--bootstrap-only"])
        self.assertEqual(cm1.exception.code, 2)
        with redirect_stderr(StringIO()), self.assertRaises(SystemExit) as cm2:
            api_run.main(["--coverage", "--suite", "hex"])
        self.assertEqual(cm2.exception.code, 2)
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            with ExitStack() as stack:
                for name, value in (
                    ("host_key", ("Linux", "x86_64")),
                    ("ensure_rust_toolchain", None),
                    ("ensure_lean", root),
                    ("ensure_aeneas", root),
                    ("ensure_cargo_cache", None),
                    ("run_suite", ("aarch64", 0.0, {"dev": "d", "release": "r"})),
                ):
                    stack.enter_context(patch.object(api_run, name, return_value=value))
                stack.enter_context(
                    patch.object(
                        api_run.subprocess,
                        "run",
                        side_effect=subprocess.CalledProcessError(1, ["check_public_coverage.py"]),
                    )
                )
                stack.enter_context(redirect_stdout(StringIO()))
                with self.assertRaises(subprocess.CalledProcessError):
                    api_run.main(["--toolchain-dir", str(root), "--suite", "all", "--jobs", "1", "--coverage"])

    def test_stdio_refuses_other_targets_before_creating_output(self):
        with tempfile.TemporaryDirectory() as td:
            out = Path(td) / "new"
            result = subprocess.run(
                [sys.executable, "-I", "-B", str(API / "stdio_check.py"), str(out), "x86_64-unknown-linux-gnu"],
                capture_output=True, text=True, timeout=15,
            )
            self.assertNotEqual(result.returncode, 0)
            self.assertIn("aarch64-apple-darwin", result.stderr)
            self.assertFalse(out.exists())

    def test_driver_failure_requires_the_lean_exit_code_and_correct_profile(self):
        from control_result import driver_failure
        with tempfile.TemporaryDirectory() as td:
            folder = Path(td)
            stage = folder / "check/release"
            (stage / "obj/Api").mkdir(parents=True)
            (stage / "obj/Api/Funs.olean").touch()
            (stage / "obj/Signatures.olean").touch()
            (stage / "log").mkdir()
            error = "Walk/Wide.lean:3:4: error: unsolved goals"
            (stage / "log/Walk-Wide.log").write_text(error)
            log = folder / "run.log"
            log.write_text("Walk/Wide: exit 1\n")
            args = (folder, "fixture", "release", "Walk-Wide", 1)
            with self.assertRaisesRegex(AssertionError, "dev should still pass"):
                driver_failure(*args)
            (folder / "check/dev").mkdir()
            (folder / "check/dev/checked.json").touch()
            self.assertEqual(driver_failure(*args), (error, error))
            passed = folder / "check/passed.json"
            passed.touch()
            with self.assertRaises(AssertionError):
                driver_failure(*args)
            passed.unlink()
            for file in (stage / "obj/Api/Funs.olean", stage / "obj/Signatures.olean"):
                file.unlink()
                with self.assertRaises(AssertionError):
                    driver_failure(*args)
                file.touch()
            # A release log is no evidence for a dev failure, or vice versa.
            with self.assertRaises(AssertionError):
                driver_failure(folder, "fixture", "dev", "Walk-Wide", 1)
            for status in ("Walk/Wide: exit 124", "Walk/Wide: exit 137", "Walk/Children: exit 1"):
                log.write_text(status + "\n")
                with self.assertRaises(AssertionError):
                    driver_failure(*args)

    def test_rejections_must_be_proof_errors_in_the_expected_module(self):
        from control_result import require_rejection

        def check(output, rc=1, module="WrappersAndIo"):
            return require_rejection("fixture", module, rc, output)

        error = "path/WrappersAndIo.lean:4:3: error: unsolved goals"
        self.assertEqual(check(error), error)
        for note in ("This simp argument is unused:", "unused termination hints, function is not recursive",
                     "`simp` made no progress"):
            lint = error.replace("unsolved goals", note)
            with self.assertRaisesRegex(AssertionError, "expected a proof error"):
                check(lint)
            for pair in ((lint, error), (error, lint)):
                self.assertEqual(check("\n".join(pair)), error)
            with self.assertRaises(AssertionError):
                check(error + "\n" + lint.replace("WrappersAndIo", "Other"))
        for rc in (0, 124, 137, -9):
            with self.assertRaises(AssertionError):
                check(error, rc)
        with self.assertRaises(AssertionError):
            check(error, module="OwnedAndPacked")
        for msg in ("Tactic `rewrite` failed: no match", "Type mismatch", "Application type mismatch: The argument",
                    "Not a definitional equality: the left-hand side", "omega could not prove the goal:"):
            diagnostic = error.replace("error: unsolved goals", "error(example): " + msg)
            self.assertEqual(check(diagnostic), diagnostic)
        with self.assertRaises(AssertionError):
            check(error.replace("unsolved goals", "unexpected text: unsolved goals"))
        self.assertTrue(check("timeout-lab/" + error))
        self.assertTrue(check(error.replace("WrappersAndIo", "Walk/Wide"), module="Walk/Wide"))
        with self.assertRaises(AssertionError):
            check(error.replace("WrappersAndIo", "Walk/NotWide"), module="Walk/Wide")

    def test_proof_failure_cannot_mask_another_error(self):
        from control_result import require_rejection
        prefix = "M.lean:9:2: error: "
        proof = prefix + "unsolved goals"
        # The reason for refusal may come after several pages of goal context.
        with self.subTest("late error"), self.assertRaisesRegex(AssertionError, "unrecognized diagnostic"):
            require_rejection("fixture", "M", 1, proof + "\n" + "x" * 2000 + "\n" + prefix + "unrecognized diagnostic")
        for bad in ("Not" + proof, "Other.lean:1:1: error: unsolved goals", "error: object file Foo.olean does not exist",
                    prefix + "Unknown constant `Foo`", prefix + "unexpected token `.`", prefix + "failed to synthesize",
                    prefix + "Insufficient number of fields for `⟨...⟩` constructor: Constructor `Iter.mk`",
                    prefix + "unsupported diagnostic", prefix + "unknown identifier `update`",
                    prefix + "(deterministic) timeout at `whnf`"):
            for pair in ((proof, bad), (bad, proof)):
                with self.subTest(pair=pair), self.assertRaises(AssertionError):
                    require_rejection("fixture", "M", 1, "\n".join(pair))
        for cause in ("maximum recursion depth has been reached", "deep recursion was detected at 'replace'",
                      "(kernel) deep recursion detected", "excessive memory consumption detected at 'whnf'",
                      "INTERNAL PANIC: out of memory", "Stack overflow detected", "The SAT solver timed out",
                      "`simp` failed: maximum number of steps exceeded", "(deterministic) timeout at `whnf`",
                      "unknown identifier `f`", "Unknown constant `f`"):
            for first in (proof, prefix + "Tactic `simp` failed with a nested error:"):
                with self.subTest(cause=cause, first=first), self.assertRaises(AssertionError):
                    require_rejection("fixture", "M", 1, first + "\n" + cause)

    def test_update_reader_residual_binding_requires_an_unused_field(self):
        from stdio_check import bind_reader_residual
        op = "core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual"
        start1 = "def wrappers.Hasher.update_reader\n"
        start2 = "def wrappers.Hasher.update_reader_with_buf\n"
        call = (f"    let (r1, _) ←\n      {op}\n"
                "        wrappers.Hasher (core.convert.FromSame core.io.error.Error) residual\n")
        before = f"def other := {op} Unit conv residual\n\n"
        mid = "    ok (r1, back)\n\n"
        after = "    ok (r1, back, buf1)\n\n" + before
        raw = before + start1 + call + mid + start2 + call + after
        want = (before + start1 + call.replace(op, "fromResidualBorrow") + mid
                + start2 + call.replace(op, "fromResidualBorrow") + after)
        self.assertEqual(bind_reader_residual(raw), want)
        for broken in (raw.replace("r1, _", "r1, used", 1), raw.replace("FromSame", "Other", 1),
                       raw.replace(call, call * 2, 1), raw + start1, raw.replace(start1, ""),
                       raw.replace(start2, ""), raw.replace(call, "", 1) + call,
                       raw.replace(call, call + "    let _ := fromResidualBorrow\n", 1)):
            with self.subTest(broken=broken), self.assertRaises(AssertionError):
                bind_reader_residual(broken)

    def test_update_reader_controls_require_the_affected_branch(self):
        from stdio_controls import CASES, reader_evidence
        pre = "update_reader_skips_precheck"
        expected = "ok (core.result.Result.Err e, fun x => saved)"
        fixtures = {
            pre: ("release", "⊢ (do let (r, self1) ← io.copy_wide inst r h; ...) =\n    fail e"),
            "update_reader_swallows_error": ("dev", "core.result.Result.is_err (core.result.Result.Err e)\n" + expected),
            "update_reader_rolls_back_on_error": ("dev", "ok (r1, fun r2 => h)\n" + expected),
        }
        for name, (profile, log) in fixtures.items():
            self.assertIn((name, "WrappersAndIo", profile), [(c[0], c[-2], c[-1]) for c in CASES])
            reader_evidence(name, "stop : update = fail e\n" + log)
            for partial in log.splitlines():
                with self.subTest(name=name, partial=partial), self.assertRaises(AssertionError):
                    reader_evidence(name, "stop : update = fail e\n" + partial)

    def test_stdio_profile_delta_catches_missing_checks_and_changed_operands(self):
        from stdio_check import check_profile_delta
        common = 'massert a\nmassert b\nmassert c\n'
        checked = common + ('i1 - filled\ni3 - filled\nfilled + n\nstart + filled\n'
                            'i3 * 4#usize\ni4 - 1#usize\ni8 + 1#usize\ni9 * 4096#usize\n'
                            'core.num.U64.MAX - i\ni1 + i2\n')
        wrapping = common + ('lift (Std.Usize.wrapping_sub i1 filled)\n'
                             'lift (Std.Usize.wrapping_sub i3 filled)\n'
                             'lift (Std.Usize.wrapping_add filled n)\n'
                             'lift (Std.Usize.wrapping_add start filled)\n'
                             'lift (Std.Usize.wrapping_mul i3 4#usize)\n'
                             'lift (Std.Usize.wrapping_sub i4 1#usize)\n'
                             'lift (Std.Usize.wrapping_add i8 1#usize)\n'
                             'lift (Std.Usize.wrapping_mul i9 4096#usize)\n'
                             'ok (Std.U64.wrapping_sub core.num.U64.MAX i)\n'
                             'lift (Std.I128.wrapping_add i1 i2)\n')
        with tempfile.TemporaryDirectory() as td:
            dev, rel = Path(td) / 'dev', Path(td) / 'release'
            for d, body in ((dev, checked), (rel, wrapping)):
                folder = d / 'gen/Api'
                folder.mkdir(parents=True)
                (folder / 'Types.lean').write_text('same')
                (folder / 'Funs.lean').write_text(body)
            self.assertEqual(check_profile_delta(dev, rel)['release_wrapping_ops'], 10)
            for stage, old, new in ((rel, 'massert a', ''), (dev, 'massert a', ''),
                                    (rel, 'wrapping_add', 'wrapping_sub'), (dev, 'i2', 'i1'),
                                    (rel, 'I128', 'U128'), (rel, 'i1 i2', 'i2 i1'),
                                    (rel, 'massert a', 'massert b'), (rel, '4#usize', '3#usize'),
                                    (dev, 'i1 + i2', 'wrapping_add i1 i2'), (rel, 'wrapping_add', 'add'),
                                    (rel, 'i1 i2', 'i1 i2 wrapping_add')):
                file = stage / 'gen/Api/Funs.lean'
                original = file.read_text()
                file.write_text(original.replace(old, new, 1))
                with self.subTest(old=old, new=new), self.assertRaises(AssertionError):
                    check_profile_delta(dev, rel)
                file.write_text(original)

    def test_archive_manifest_has_valid_sha256_and_hosts(self):
        hex64 = re.compile(r"^[0-9a-f]{64}$")
        self.assertEqual(
            set(api_run.ARCHIVES.keys()),
            {("Linux", "x86_64"), ("Linux", "aarch64"), ("Darwin", "arm64")},
        )
        for host, entries in api_run.ARCHIVES.items():
            self.assertEqual(set(entries.keys()), {"aeneas", "lean"}, host)
            for kind, (url, digest) in entries.items():
                self.assertTrue(url.startswith("https://"), (host, kind, url))
                self.assertRegex(digest, hex64, f"bad SHA-256 for {host}/{kind}")

    def test_host_key_normalization_and_fail_closed(self):
        self.assertEqual(api_run.host_key("Linux", "amd64"), ("Linux", "x86_64"))
        self.assertEqual(api_run.host_key("Linux", "arm64"), ("Linux", "aarch64"))
        self.assertEqual(api_run.host_key("Darwin", "aarch64"), ("Darwin", "arm64"))
        with self.assertRaises(RuntimeError):
            api_run.host_key("Windows", "x86_64")

    def test_verify_sha256_accepts_good_and_rejects_corrupted(self):
        with tempfile.TemporaryDirectory() as td:
            p = Path(td) / "blob.tar.gz"
            payload = b"blake3-servil pinned archive bytes"
            p.write_bytes(payload)
            good = sha256(payload).hexdigest()
            api_run.verify_sha256(p, good, "blob")
            bad = ("0" if good[0] != "0" else "1") + good[1:]
            with self.assertRaisesRegex(RuntimeError, "SHA-256 mismatch"):
                api_run.verify_sha256(p, bad, "blob")

    def test_proof_env_strips_compiler_overrides_and_isolates_cargo_home(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            aeneas = root / "aeneas"
            lean_bin = root / "lean" / "bin"
            cargo_home = root / "cargo-home"
            dirty = {
                "PATH": "/usr/bin:/bin",
                "RUSTFLAGS": "-D warnings",
                "RUSTC_WRAPPER": "sccache",
                "RUSTC_BOOTSTRAP": "1",
                "CARGO_PROFILE_RELEASE_LTO": "true",
                "CARGO_BUILD_RUSTFLAGS": "-C target-cpu=native",
                "CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_RUSTFLAGS": "-C lto",
                "LEAN_PATH": "/stale/lean",
                "HOME": "/home/tester",
            }
            clean = api_run.proof_env(dirty, aeneas, lean_bin, cargo_home)
            for forbidden in (
                "RUSTFLAGS",
                "RUSTC_WRAPPER",
                "RUSTC_BOOTSTRAP",
                "CARGO_PROFILE_RELEASE_LTO",
                "CARGO_BUILD_RUSTFLAGS",
                "CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_RUSTFLAGS",
                "LEAN_PATH",
            ):
                self.assertNotIn(forbidden, clean)
            self.assertEqual(clean["RUSTUP_TOOLCHAIN"], api_run.RUST_TOOLCHAIN)
            self.assertEqual(clean["AEB"], str((aeneas / "backends" / "lean").resolve()))
            self.assertEqual(clean["LEANBIN"], str(lean_bin.resolve()))
            self.assertEqual(clean["CARGO_HOME"], str(cargo_home.resolve()))
            self.assertTrue(clean["PATH"].startswith(f"{aeneas.resolve()}:"))

    def test_all_control_patterns_match_uniquely(self):
        """Every planted-fault control snippet across tools/verify/api/*controls.py
        must match its target source file exactly once so refactors cannot silently
        break weekly --controls CI (caught live on tree_controls.py)."""
        total = 0
        for driver in sorted(API.glob("*controls.py")):
            mod = import_module(driver.stem)
            for case in mod.CASES:
                name, rel, old = case[0], case[1], case[2]
                # `controls.py` names files relative to `src/`; every other `*controls.py` uses repo-relative paths.
                target = (REPO / "src" / rel) if driver.name == "controls.py" else (REPO / rel)
                self.assertTrue(target.is_file(), f"{driver.name}:{name} missing target {target}")
                count = target.read_text(encoding="utf-8").count(old)
                self.assertEqual(
                    count,
                    1,
                    f"{driver.name}:{name} expected 1 match in {target.relative_to(REPO)}, got {count}",
                )
                total += 1
        self.assertGreater(total, 150)

    def test_range_drivers_fail_closed_on_optimized_python_existing_or_overlapping_dirs(self):
        range_check = import_module("range_check")
        # Reject repository root, parent, descendant, and alternate-case alias on case-insensitive FS.
        for bad in (REPO, REPO.parent, REPO / "target" / "range-out"):
            with self.assertRaises(SystemExit):
                range_check.ensure_disjoint_from_root(bad)
        alt = Path(str(REPO).swapcase())
        if alt.exists() and alt.samefile(REPO):
            with self.assertRaises(SystemExit):
                range_check.ensure_disjoint_from_root(alt / "nested-out")
        # Verify `bind_range` checks exact import/trait/pattern counts and reversibility against raw Funs.lean.
        sample_raw = (
            "public import Api.Types\n"
            "public import Api.FunsExternal\n"
            "namespace range_api\n"
            + ("core.ops.function.FnMut x\n" * 6)
            + ("| platform.Platform.NEON => 0\n" * 8)
        )
        bound = range_check.bind_range(sample_raw)
        self.assertIn("public import Api.Types\n", bound)
        self.assertIn("public import Api.FunsExternal\n", bound)
        for broken in (
            sample_raw.replace("public import Api.Types\n", "", 1),
            sample_raw.replace("public import Api.Types\n", "-- public import Api.Types\n", 1),
            sample_raw + "public import Api.Types\n",
            sample_raw.replace("public import Api.FunsExternal\n", "", 1),
            sample_raw.replace("public import Api.FunsExternal\n", "-- public import Api.FunsExternal\n", 1),
            sample_raw + "public import Api.FunsExternal\n",
        ):
            with self.assertRaises(RuntimeError):
                range_check.bind_range(broken)
        for driver in ("range_check.py", "range_controls.py"):
            with self.subTest(driver=driver, mode="-O"):
                r = subprocess.run(
                    [sys.executable, "-O", "-I", "-B", str(API / driver)],
                    capture_output=True, text=True, timeout=15,
                )
                self.assertNotEqual(r.returncode, 0)
                self.assertIn("do not use -O", r.stderr)
            with self.subTest(driver=driver, mode="existing"), tempfile.TemporaryDirectory() as td:
                out = Path(td) / "previous"
                out.mkdir()
                sentinel = out / "keep"
                sentinel.write_text("old result")
                r = subprocess.run(
                    [sys.executable, "-I", "-B", str(API / driver), str(out)],
                    capture_output=True, text=True, timeout=15,
                )
                self.assertNotEqual(r.returncode, 0)
                self.assertIn("FileExistsError", r.stderr)
                self.assertEqual(sentinel.read_text(), "old result")

    def test_merkle_drivers_fail_closed_on_optimized_python_existing_or_overlapping_dirs(self):
        merkle_check = import_module("merkle_check")
        # Reject repository root, parent, descendant, and alternate-case alias on case-insensitive FS.
        for bad in (REPO, REPO.parent, REPO / "target" / "merkle-out"):
            with self.assertRaises(SystemExit):
                merkle_check.ensure_disjoint_from_root(bad)
        alt = Path(str(REPO).swapcase())
        if alt.exists() and alt.samefile(REPO):
            with self.assertRaises(SystemExit):
                merkle_check.ensure_disjoint_from_root(alt / "nested-out")
        # Verify `bind_merkle` checks exact-line imports, pattern/constructor counts,
        # profile validation, and reversibility against raw Funs.lean (no release shift patch).
        sample_dev = (
            "public import Api.Types\n"
            "public import Api.FunsExternal\n"
            "namespace merkle_api\n"
            + ("| platform.Platform.NEON => 0\n" * 6)
            + ("=> ok platform.Platform.NEON\n" * 2)
        )
        bound_dev = merkle_check.bind_merkle(sample_dev, "dev")
        bound_rel = merkle_check.bind_merkle(sample_dev, "release")
        self.assertEqual(bound_dev, bound_rel)
        self.assertIn("variable [MerkleHost]\n", bound_dev)
        self.assertNotIn("IScalar.hcast", bound_rel)
        with self.assertRaises(RuntimeError):
            merkle_check.bind_merkle(sample_dev, "invalid")
        for broken in (
            sample_dev.replace("public import Api.Types\n", "", 1),
            sample_dev.replace("public import Api.Types\n", "-- public import Api.Types\n", 1),
            sample_dev + "public import Api.Types\n",
            sample_dev.replace("public import Api.FunsExternal\n", "", 1),
            sample_dev.replace("public import Api.FunsExternal\n", "-- public import Api.FunsExternal\n", 1),
            sample_dev + "public import Api.FunsExternal\n",
            sample_dev.replace("namespace merkle_api\n", "", 1),
        ):
            with self.assertRaises(RuntimeError):
                merkle_check.bind_merkle(broken, "dev")
        for driver in ("merkle_check.py", "merkle_controls.py"):
            with self.subTest(driver=driver, mode="-O"):
                r = subprocess.run(
                    [sys.executable, "-O", "-I", "-B", str(API / driver)],
                    capture_output=True, text=True, timeout=15,
                )
                self.assertNotEqual(r.returncode, 0)
                self.assertIn("do not use -O", r.stderr)
            with self.subTest(driver=driver, mode="existing"), tempfile.TemporaryDirectory() as td:
                out = Path(td) / "previous"
                out.mkdir()
                sentinel = out / "keep"
                sentinel.write_text("old result")
                r = subprocess.run(
                    [sys.executable, "-I", "-B", str(API / driver), str(out)],
                    capture_output=True, text=True, timeout=15,
                )
                self.assertNotEqual(r.returncode, 0)
                self.assertIn("FileExistsError", r.stderr)
                self.assertEqual(sentinel.read_text(), "old result")

    def test_hex_drivers_fail_closed_on_optimized_python_existing_or_overlapping_dirs(self):
        hex_check = import_module("hex_check")
        # Reject repository root, parent, descendant, and alternate-case alias on case-insensitive FS.
        for bad in (REPO, REPO.parent, REPO / "target" / "hex-out"):
            with self.assertRaises(SystemExit):
                hex_check.ensure_disjoint_from_root(bad)
        alt = Path(str(REPO).swapcase())
        if alt.exists() and alt.samefile(REPO):
            with self.assertRaises(SystemExit):
                hex_check.ensure_disjoint_from_root(alt / "nested-out")
        # `prepare_generated` copies raw Types.lean / Funs.lean byte-for-byte unchanged
        # in both dev and release profiles (zero text patching), rejecting unknown profiles.
        with tempfile.TemporaryDirectory() as td:
            raw = Path(td) / "raw"
            raw.mkdir()
            (raw / "Types.lean").write_bytes(b"public import Api.TypesExternal\r\n")
            (raw / "Funs.lean").write_bytes(b"public import Api.Types\r\nnamespace hex_api\r\n")
            for prof in ("dev", "release"):
                gen = Path(td) / f"gen-{prof}"
                gen.mkdir()
                hex_check.prepare_generated(raw, gen, prof)
                self.assertEqual((gen / "Types.lean").read_bytes(), (raw / "Types.lean").read_bytes())
                self.assertEqual((gen / "Funs.lean").read_bytes(), (raw / "Funs.lean").read_bytes())
            with self.assertRaises(RuntimeError):
                hex_check.prepare_generated(raw, Path(td) / "gen-bad", "bogus")
        for driver in ("hex_check.py", "hex_controls.py"):
            with self.subTest(driver=driver, mode="-O"):
                r = subprocess.run(
                    [sys.executable, "-O", "-I", "-B", str(API / driver)],
                    capture_output=True, text=True, timeout=15,
                )
                self.assertNotEqual(r.returncode, 0)
                self.assertIn("do not use -O", r.stderr)
            with self.subTest(driver=driver, mode="existing"), tempfile.TemporaryDirectory() as td:
                out = Path(td) / "previous"
                out.mkdir()
                sentinel = out / "keep"
                sentinel.write_text("old result")
                r = subprocess.run(
                    [sys.executable, "-I", "-B", str(API / driver), str(out)],
                    capture_output=True, text=True, timeout=15,
                )
                self.assertNotEqual(r.returncode, 0)
                self.assertIn("FileExistsError", r.stderr)
                self.assertEqual(sentinel.read_text(), "old result")

    def test_hex_hardening_and_control_coverage(self):
        hex_check = import_module("hex_check")
        hex_controls = import_module("hex_controls")
        # 1. Unsupported/32-bit target is refused before creating output directory.
        with tempfile.TemporaryDirectory() as td:
            out = Path(td) / "should-not-exist"
            r = subprocess.run(
                [sys.executable, "-I", "-B", str(API / "hex_check.py"), str(out), "wasm32-unknown-unknown"],
                capture_output=True, text=True, timeout=15,
            )
            self.assertNotEqual(r.returncode, 0)
            self.assertIn("unsupported target", r.stderr)
            self.assertFalse(out.exists())
        # 2. Duplicate #print axioms records (even if later record is clean) must fail closed.
        clean_axioms = "\n".join(
            f"'{c}' depends on axioms: [propext, Classical.choice, Quot.sound]"
            for c in hex_check.CLAIMS
        )
        self.assertEqual(len(hex_check.check_axioms(clean_axioms)), len(hex_check.CLAIMS))
        poisoned_dup = (
            f"'{hex_check.CLAIMS[0]}' depends on axioms: [sorryAx]\n" + clean_axioms
        )
        with self.assertRaises(AssertionError):
            hex_check.check_axioms(poisoned_dup)
        # 3. Kernel-AST profile-delta validation (`certificate.profile_delta`) compares exported
        # Lean 4 kernel declarations directly using structured Lean Name tuples (immune to
        # comments/strings/dot-collisions), ordered levelParams, non-def decls, transitive
        # dependency closure, and replay SHA-256 binding.
        from hashlib import sha256
        import json
        certificate = import_module("certificate")

        def write_ndjson(
            path: Path,
            defs_spec: list[tuple[tuple[tuple[str, str | int], ...], list[tuple[str, object]], list[str]]],
            *,
            extra_decls: list[dict] | None = None,
            extra_levels: list[tuple[str, object]] | None = None,
            reverse_intern: bool = False,
        ) -> str:
            rows = [{"meta": {"format": {"version": "3.1.0"}, "lean": {"version": "4.36.0", "githash": certificate.LEAN}}}]
            name_ids: dict[tuple[tuple[str, str | int], ...], int] = {(): 0}
            next_name = 1

            def intern_nt(nt: tuple[tuple[str, str | int], ...]) -> int:
                nonlocal next_name
                if nt in name_ids:
                    return name_ids[nt]
                cur = 0
                acc: tuple[tuple[str, str | int], ...] = ()
                for kind_c, val_c in nt:
                    acc = acc + ((kind_c, val_c),)
                    if acc not in name_ids:
                        if kind_c == "str":
                            rows.append({"in": next_name, "str": {"pre": cur, "str": val_c}})
                        else:
                            rows.append({"in": next_name, "num": {"pre": cur, "i": val_c}})
                        name_ids[acc] = next_name
                        next_name += 1
                    cur = name_ids[acc]
                return cur

            def intern_dot(dotted: str) -> int:
                return intern_nt(tuple(("str", p) for p in dotted.split(".") if p))

            levels_count = 1
            for ltag, lval in (extra_levels or ()):
                if ltag == "param":
                    rows.append({"il": levels_count, "param": intern_dot(lval)})
                else:
                    rows.append({"il": levels_count, ltag: lval})
                levels_count += 1

            exprs: list[dict] = []

            def add_expr(body: dict) -> int:
                idx = len(exprs)
                rows.append({"ie": idx, **body})
                exprs.append(body)
                return idx

            ty_id = add_expr({"sort": 0})
            iter_defs = list(reversed(defs_spec)) if reverse_intern else list(defs_spec)
            for nt, atoms, lparams in iter_defs:
                nid = intern_nt(nt)
                cur_e = None
                for kind, val in atoms:
                    if kind == "const":
                        if isinstance(val, tuple) and len(val) == 2 and isinstance(val[1], list):
                            cname, us = val
                            cid = intern_nt(cname) if isinstance(cname, tuple) else intern_dot(cname)
                            ae = add_expr({"const": {"name": cid, "us": us}})
                        else:
                            cid = intern_nt(val) if isinstance(val, tuple) else intern_dot(val)
                            ae = add_expr({"const": {"name": cid, "us": []}})
                    elif kind == "lam":
                        ae = add_expr({"lam": {"name": intern_dot(val), "type": ty_id, "body": add_expr({"bvar": 0}), "binderInfo": "default"}})
                    else:
                        ae = add_expr({kind: val})
                    cur_e = ae if cur_e is None else add_expr({"app": {"fn": cur_e, "arg": ae}})
                assert cur_e is not None
                lp_ids = [intern_dot(lp) for lp in lparams]
                rows.append({"def": {"name": nid, "type": ty_id, "value": cur_e, "levelParams": lp_ids, "all": [nid], "hints": "opaque", "safety": "safe"}})
            for ed in (extra_decls or ()):
                if ed["kind"] == "inductive":
                    t_id = intern_dot(ed["name"])
                    t_expr = add_expr({"sort": ed.get("sort", 0)})
                    rows.append({
                        "inductive": {
                            "types": [{"name": t_id, "levelParams": [], "type": t_expr, "numParams": ed.get("numParams", 0), "numIndices": 0, "all": [t_id], "ctors": [], "isRec": False, "isUnsafe": False, "isReflexive": False}],
                            "ctors": [],
                            "recs": [],
                        }
                    })
                elif ed["kind"] == "axiom":
                    a_id = intern_dot(ed["name"])
                    a_expr = add_expr({"sort": ed.get("sort", 0)})
                    rows.append({"axiom": {"name": a_id, "levelParams": [], "type": a_expr, "isUnsafe": False}})
            data = ("\n".join(json.dumps(r) for r in rows) + "\n").encode("utf-8")
            path.write_bytes(data)
            return sha256(data).hexdigest()

        with tempfile.TemporaryDirectory() as td:
            root_td = Path(td)
            nt_hash = (("str", "hex_api"), ("str", "Hash"), ("str", "as_bytes"))
            nt_caller = (("str", "hex_api"), ("str", "Hash"), ("str", "calls_mut"))
            nt_mut = (("str", "hex_api"), ("str", "block"), ("str", "Blocks"), ("str", "from_mut"))
            nt_sub = (("str", "hex_api"), ("str", "hasher"), ("str", "subtree_len"))
            nt_leaf = (("str", "ext"), ("str", "leaf"))
            nt_helper = (("str", "ext"), ("str", "helper"))
            lv_spec = [("param", "u"), ("param", "v"), ("succ", 1), ("max", [1, 2]), ("imax", [2, 3])]

            base_spec = [
                (nt_leaf, [("natVal", "7")], []),
                (nt_helper, [("const", "ext.leaf")], []),
                (nt_hash, [("const", "Aeneas.Std.massert"), ("const", "ext.helper"), ("lam", "x")], ["u", "v"]),
                (nt_mut, [("const", "Aeneas.Std.Usize.sub"), ("const", "Aeneas.Std.massert")], []),
                (nt_sub, [("const", "Aeneas.Std.U32.sub")], []),
                (nt_caller, [("const", nt_mut)], []),
            ]
            # Equivalent AST with renamed binder ("y" vs "x"), reversed export-table intern order,
            # and an unchanged caller referencing an expected-changed callee must match!
            rel_spec = [
                (nt_leaf, [("natVal", "7")], []),
                (nt_helper, [("const", "ext.leaf")], []),
                (nt_hash, [("const", "Aeneas.Std.massert"), ("const", "ext.helper"), ("lam", "y")], ["u", "v"]),
                (nt_mut, [("const", "Aeneas.Std.Usize.wrapping_sub"), ("const", "Aeneas.Std.massert")], []),
                (nt_sub, [("const", "Aeneas.Std.U32.wrapping_sub")], []),
                (nt_caller, [("const", nt_mut)], []),
            ]
            dev_p, rel_p = root_td / "dev.ndjson", root_td / "rel.ndjson"
            dev_h = write_ndjson(dev_p, base_spec, extra_levels=lv_spec, extra_decls=[{"kind": "axiom", "name": "Aeneas.Std.massert"}, {"kind": "axiom", "name": "Aeneas.Std.Usize.sub"}, {"kind": "axiom", "name": "Aeneas.Std.U32.sub"}, {"kind": "inductive", "name": "hex_api.Hash"}])
            rel_h = write_ndjson(rel_p, rel_spec, extra_levels=lv_spec, extra_decls=[{"kind": "axiom", "name": "Aeneas.Std.massert"}, {"kind": "axiom", "name": "Aeneas.Std.Usize.wrapping_sub"}, {"kind": "axiom", "name": "Aeneas.Std.U32.wrapping_sub"}, {"kind": "inductive", "name": "hex_api.Hash"}], reverse_intern=True)
            req = ("hex_api.Hash.as_bytes", "hex_api.block.Blocks.from_mut", "hex_api.hasher.subtree_len")
            delta = certificate.profile_delta(
                dev_p, rel_p, "hex_api", req,
                expected_changed=("block.Blocks.from_mut", "hasher.subtree_len"),
                dev_sha256=dev_h, rel_sha256=rel_h,
            )
            self.assertEqual(delta["total_defs"], 4)
            self.assertEqual(delta["changed_defs"], ["block.Blocks.from_mut", "hasher.subtree_len"])
            self.assertEqual(delta["dev_massert"], 2)
            self.assertEqual(delta["release_massert"], 2)
            self.assertEqual(delta["dev_wrapping_ops"], 0)
            self.assertEqual(delta["release_wrapping_ops"], 2)

            # Isolated single-invariant failure checks with exact diagnostic regexes:
            # (a) TOCTOU digest mismatch
            with self.assertRaisesRegex(AssertionError, "digest changed after replay"):
                certificate.profile_delta(dev_p, rel_p, "hex_api", req, expected_changed=("block.Blocks.from_mut", "hasher.subtree_len"), dev_sha256="0" * 64, rel_sha256=rel_h)

            # (b) Reordered declaration universe params ([v, u] vs [u, v]) on unchanged def
            p_lp = root_td / "rel_lp.ndjson"
            write_ndjson(p_lp, [rel_spec[0], rel_spec[1], (nt_hash, rel_spec[2][1], ["v", "u"]), rel_spec[3], rel_spec[4], rel_spec[5]], extra_levels=lv_spec, extra_decls=[{"kind": "axiom", "name": "Aeneas.Std.massert"}, {"kind": "axiom", "name": "Aeneas.Std.Usize.wrapping_sub"}, {"kind": "axiom", "name": "Aeneas.Std.U32.wrapping_sub"}, {"kind": "inductive", "name": "hex_api.Hash"}])
            with self.assertRaisesRegex(AssertionError, "unexpected dev/release delta defs"):
                certificate.profile_delta(dev_p, p_lp, "hex_api", req, expected_changed=("block.Blocks.from_mut", "hasher.subtree_len"))

            # (c) Missing expected delta (only 1 of 2 expected defs changed, release still has wrapping ops)
            p_miss = root_td / "rel_miss.ndjson"
            write_ndjson(p_miss, [rel_spec[0], rel_spec[1], rel_spec[2], rel_spec[3], base_spec[4], rel_spec[5]], extra_levels=lv_spec, extra_decls=[{"kind": "axiom", "name": "Aeneas.Std.massert"}, {"kind": "axiom", "name": "Aeneas.Std.Usize.wrapping_sub"}, {"kind": "axiom", "name": "Aeneas.Std.U32.sub"}, {"kind": "inductive", "name": "hex_api.Hash"}])
            with self.assertRaisesRegex(AssertionError, "unexpected dev/release delta defs"):
                certificate.profile_delta(dev_p, p_miss, "hex_api", req, expected_changed=("block.Blocks.from_mut", "hasher.subtree_len"))

            # (d) Embedded-dot lookalike `Aeneas.Std.«Usize.wrapping_sub»` is NOT recognized as wrapping op
            fake_wrap_nt = (("str", "Aeneas"), ("str", "Std"), ("str", "Usize.wrapping_sub"))
            p_dot = root_td / "rel_dot.ndjson"
            write_ndjson(p_dot, [rel_spec[0], rel_spec[1], rel_spec[2], (nt_mut, [("const", fake_wrap_nt), ("const", "Aeneas.Std.massert")], []), (nt_sub, [("strVal", "wrapping_sub")], []), rel_spec[5]], extra_levels=lv_spec, extra_decls=[{"kind": "axiom", "name": "Aeneas.Std.massert"}, {"kind": "inductive", "name": "hex_api.Hash"}])
            with self.assertRaisesRegex(AssertionError, "wrapping op check failed"):
                certificate.profile_delta(dev_p, p_dot, "hex_api", req, expected_changed=("block.Blocks.from_mut", "hasher.subtree_len"))

            # (e) Numeric component `('num', 1)` vs decimal string `('str', '1')` remain distinct
            nt_num = (("str", "hex_api"), ("num", 1))
            nt_str = (("str", "hex_api"), ("str", "1"))
            p_ns1, p_ns2 = root_td / "ns1.ndjson", root_td / "ns2.ndjson"
            write_ndjson(p_ns1, base_spec + [(nt_num, [("natVal", "1")], [])], extra_levels=lv_spec, extra_decls=[{"kind": "axiom", "name": "Aeneas.Std.massert"}, {"kind": "axiom", "name": "Aeneas.Std.Usize.sub"}, {"kind": "axiom", "name": "Aeneas.Std.U32.sub"}, {"kind": "inductive", "name": "hex_api.Hash"}])
            write_ndjson(p_ns2, rel_spec + [(nt_str, [("natVal", "1")], [])], extra_levels=lv_spec, extra_decls=[{"kind": "axiom", "name": "Aeneas.Std.massert"}, {"kind": "axiom", "name": "Aeneas.Std.Usize.wrapping_sub"}, {"kind": "axiom", "name": "Aeneas.Std.U32.wrapping_sub"}, {"kind": "inductive", "name": "hex_api.Hash"}])
            with self.assertRaisesRegex(AssertionError, "namespace declaration inventory mismatch"):
                certificate.profile_delta(p_ns1, p_ns2, "hex_api", req, expected_changed=("block.Blocks.from_mut", "hasher.subtree_len"))

            # (f) Duplicate declaration identity rejected fail-closed
            p_dup = root_td / "dup.ndjson"
            write_ndjson(p_dup, base_spec + [base_spec[2]], extra_levels=lv_spec)
            with self.assertRaisesRegex(AssertionError, "duplicate declaration identity"):
                certificate.profile_delta(p_dup, rel_p, "hex_api", req, expected_changed=("block.Blocks.from_mut", "hasher.subtree_len"))

            # (g) Non-def inductive change under namespace rejected fail-closed
            p_ind = root_td / "rel_ind.ndjson"
            write_ndjson(p_ind, rel_spec, extra_levels=lv_spec, extra_decls=[{"kind": "axiom", "name": "Aeneas.Std.massert"}, {"kind": "axiom", "name": "Aeneas.Std.Usize.wrapping_sub"}, {"kind": "axiom", "name": "Aeneas.Std.U32.wrapping_sub"}, {"kind": "inductive", "name": "hex_api.Hash", "numParams": 1}])
            with self.assertRaisesRegex(AssertionError, "unexpected non-def delta"):
                certificate.profile_delta(dev_p, p_ind, "hex_api", req, expected_changed=("block.Blocks.from_mut", "hasher.subtree_len"))

            # (h) Two-hop transitive dependency outside namespace (`as_bytes -> ext.helper -> ext.leaf`)
            p_dep = root_td / "rel_dep.ndjson"
            write_ndjson(p_dep, [(nt_leaf, [("natVal", "999")], []), rel_spec[1], rel_spec[2], rel_spec[3], rel_spec[4], rel_spec[5]], extra_levels=lv_spec, extra_decls=[{"kind": "axiom", "name": "Aeneas.Std.massert"}, {"kind": "axiom", "name": "Aeneas.Std.Usize.wrapping_sub"}, {"kind": "axiom", "name": "Aeneas.Std.U32.wrapping_sub"}, {"kind": "inductive", "name": "hex_api.Hash"}])
            with self.assertRaisesRegex(AssertionError, "transitive dependency changed"):
                certificate.profile_delta(dev_p, p_dep, "hex_api", req, expected_changed=("block.Blocks.from_mut", "hasher.subtree_len"))

            # (i) Swapped per-def massert across expected-changed defs (same total, same changed set!)
            p_mas = root_td / "rel_mas.ndjson"
            write_ndjson(p_mas, [rel_spec[0], rel_spec[1], rel_spec[2], (nt_mut, [("const", "Aeneas.Std.Usize.wrapping_sub")], []), (nt_sub, [("const", "Aeneas.Std.U32.wrapping_sub"), ("const", "Aeneas.Std.massert")], []), rel_spec[5]], extra_levels=lv_spec, extra_decls=[{"kind": "axiom", "name": "Aeneas.Std.massert"}, {"kind": "axiom", "name": "Aeneas.Std.Usize.wrapping_sub"}, {"kind": "axiom", "name": "Aeneas.Std.U32.wrapping_sub"}, {"kind": "inductive", "name": "hex_api.Hash"}])
            with self.assertRaisesRegex(AssertionError, "unexpected massert delta"):
                certificate.profile_delta(dev_p, p_mas, "hex_api", req, expected_changed=("block.Blocks.from_mut", "hasher.subtree_len"))

            # (j) Unknown expected_massert_delta, unknown expected_changed, malformed dotted names, and duplicate normalized keys
            with self.assertRaisesRegex(AssertionError, "unknown expected_massert_delta keys"):
                certificate.profile_delta(dev_p, rel_p, "hex_api", req, expected_changed=("block.Blocks.from_mut", "hasher.subtree_len"), expected_massert_delta={"nonexistent.def": 1})
            with self.assertRaisesRegex(AssertionError, "expected_changed names not in"):
                certificate.profile_delta(dev_p, rel_p, "hex_api", req, expected_changed=("block.Blocks.from_mut", "hasher.subtree_len", "missing.fn"))
            with self.assertRaisesRegex(AssertionError, "malformed dotted name|empty dotted name"):
                certificate.profile_delta(dev_p, rel_p, "hex_api", req, expected_changed=("block..Blocks",))
            with self.assertRaisesRegex(AssertionError, "duplicate normalized expected_massert_delta key"):
                certificate.profile_delta(dev_p, rel_p, "hex_api", req, expected_changed=("block.Blocks.from_mut", "hasher.subtree_len"), expected_massert_delta={"block.Blocks.from_mut": 0, "hex_api.block.Blocks.from_mut": 0})
        # 4. All 12 START_FROM roots are directly covered by hex_controls.CASES, CASE_EVIDENCE, and hex_witnesses.
        hex_witnesses = import_module("hex_witnesses")
        case_names = [c[0] for c in hex_controls.CASES]
        self.assertEqual(set(case_names), set(hex_controls.CONTROL_ROOTS))
        self.assertEqual(set(case_names), set(hex_controls.CASE_EVIDENCE))
        self.assertEqual(set(case_names), set(hex_witnesses.WITNESSES))
        self.assertTrue(all(hex_controls.CASE_EVIDENCE[n] for n in case_names))
        missing_roots = set(hex_check.START_FROM) - set(hex_controls.CONTROL_ROOTS.values())
        self.assertEqual(missing_roots, set(), f"roots missing direct fault controls: {missing_roots}")
        # 6. Neutral diagnostic rejection + witness axiom enforcement.
        neutral_diag = (
            "HexAndHash.lean:394:6: error: Tactic `rewrite` failed: Did not find an occurrence\n"
            "⊢ (do let (s, _) ← core.slice.Slice.split_at (Array.to_slice h) 32#usize\n"
            "      Hash.from_slice s) = ok (core.result.Result.Ok h)\n"
        )
        with self.assertRaisesRegex(AssertionError, "missing expected evidence"):
            hex_controls.verify_rejection("hash_as_slice_return_empty", "HexAndHash", 1, neutral_diag)
        genuine_diag = (
            "HexAndHash.lean:399:6: error: Tactic `rewrite` failed: Did not find an occurrence\n"
            "⊢ Hash.from_slice (Std.Array.empty U8).to_slice = ok (core.result.Result.Ok h)\n"
        )
        self.assertIn(
            "HexAndHash.lean:399:6",
            hex_controls.verify_rejection("hash_as_slice_return_empty", "HexAndHash", 1, genuine_diag),
        )
        self.assertEqual(
            hex_controls.verify_witness_axioms(
                "fixture", "'HexWitness.refutes' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
            ),
            ["Classical.choice", "Quot.sound", "propext"],
        )
        for bad_ax in (
            "",
            "'HexWitness.refutes' depends on axioms: [propext, sorryAx]\n",
            "'HexWitness.refutes' depends on axioms: [propext, Lean.ofReduceBool]\n",
            "'HexWitness.refutes' depends on axioms: [sorryAx]\n'HexWitness.refutes' depends on axioms: [propext]\n",
        ):
            with self.assertRaises(AssertionError):
                hex_controls.verify_witness_axioms("fixture", bad_ax)

    def test_output_drivers_fail_closed_and_hardening(self):
        output_check = import_module("output_check")
        output_controls = import_module("output_controls")
        output_witnesses = import_module("output_witnesses")
        # 1. Disjoint work directory guard (including case-insensitive alias if present).
        for bad in (REPO, REPO.parent, REPO / "target" / "output-out"):
            with self.assertRaises(SystemExit):
                output_check.ensure_disjoint_from_root(bad)
        alt = Path(str(REPO).swapcase())
        if alt.exists() and alt.samefile(REPO):
            with self.assertRaises(SystemExit):
                output_check.ensure_disjoint_from_root(alt / "nested-out")
        # 2. Unsupported target refused before creating output directory.
        with tempfile.TemporaryDirectory() as td:
            out = Path(td) / "should-not-exist"
            r = subprocess.run(
                [sys.executable, "-I", "-B", str(API / "output_check.py"), str(out), "x86_64-unknown-linux-gnu"],
                capture_output=True, text=True, timeout=15,
            )
            self.assertNotEqual(r.returncode, 0)
            self.assertIn("unsupported target", r.stderr)
            self.assertFalse(out.exists())
        # 3. `-O` and existing output directory refused for both check and controls drivers.
        for driver in ("output_check.py", "output_controls.py"):
            with self.subTest(driver=driver, mode="-O"):
                r = subprocess.run(
                    [sys.executable, "-O", "-I", "-B", str(API / driver)],
                    capture_output=True, text=True, timeout=15,
                )
                self.assertNotEqual(r.returncode, 0)
                self.assertIn("do not use -O", r.stderr)
            with self.subTest(driver=driver, mode="existing"), tempfile.TemporaryDirectory() as td:
                out = Path(td) / "previous"
                out.mkdir()
                sentinel = out / "keep"
                sentinel.write_text("old result")
                r = subprocess.run(
                    [sys.executable, "-I", "-B", str(API / driver), str(out)],
                    capture_output=True, text=True, timeout=15,
                )
                self.assertNotEqual(r.returncode, 0)
                self.assertIn("FileExistsError", r.stderr)
                self.assertEqual(sentinel.read_text(), "old result")
        # 4. `bind_output`: reversible `OutputHost` injection at exact `namespace output_api` anchor.
        base_dev = (
            "public import Aeneas\n"
            "public import Api.Types\n"
            "public import Api.FunsExternal\n"
            "namespace output_api\n"
            "def hasher.Output.root_hash (self : hasher.Output) : Result Hash := do\n"
            "  let a ← hasher.Output.root_bytes self\n"
            "  ok a\n"
            "end output_api\n"
        )
        bound_dev = output_check.bind_output(base_dev, "dev")
        bound_rel = output_check.bind_output(base_dev, "release")
        self.assertEqual(bound_dev, bound_rel)
        self.assertIn("variable [OutputHost]\n", bound_dev)
        for bad_funs, prof in (
            (base_dev.replace("namespace output_api\n", "", 1), "dev"),
            (base_dev + "namespace output_api\n", "dev"),
            (bound_dev, "dev"),
            (base_dev, "invalid"),
        ):
            with self.assertRaises(RuntimeError):
                output_check.bind_output(bad_funs, prof)
        # 5. B3: Lean --json structured records reject split error+info, path-only, wrong-file, and plain-text.
        import json as _json
        good_json = _json.dumps({
            "severity": "error", "fileName": "tools/verify/api/output/KeyedAndCompressor.lean",
            "pos": {"line": 49, "column": 6},
            "data": "Tactic `rewrite` failed\n  OutputHost.compress_one_at 32#usize input 0#u64\n  OutputHost.compress_one_at 32#usize input counter",
        }) + "\n"
        self.assertIn(
            "KeyedAndCompressor.lean:49:6",
            output_controls.verify_rejection("compressor_compress_at_zero_counter", "KeyedAndCompressor", 1, good_json),
        )
        split_json = (
            _json.dumps({
                "severity": "error", "fileName": "tools/verify/api/output/KeyedAndCompressor.lean",
                "pos": {"line": 49, "column": 6},
                "data": "Tactic `rewrite` failed\n  OutputHost.compress_one_at 32#usize input 0#u64",
            }) + "\n"
            + _json.dumps({
                "severity": "information", "fileName": "tools/verify/api/output/KeyedAndCompressor.lean",
                "pos": {"line": 50, "column": 2},
                "data": "OutputHost.compress_one_at 32#usize input counter",
            }) + "\n"
        )
        path_only_json = _json.dumps({
            "severity": "error",
            "fileName": "/tmp/OutputHost.compress_one_at 32#usize input 0#u64/OutputHost.compress_one_at 32#usize input counter/KeyedAndCompressor.lean",
            "pos": {"line": 1, "column": 1},
            "data": "Type mismatch\n  unrelated goal",
        }) + "\n"
        for bad_diag in (split_json, path_only_json, "plain text error without json\n"):
            with self.assertRaises(AssertionError):
                output_controls.verify_rejection("compressor_compress_at_zero_counter", "KeyedAndCompressor", 1, bad_diag)
        # B4: strict witness and check axiom grammar (no empty/malformed brackets or unknown targets).
        for bad_wit in (
            "'OutputWitness.refutes' depends on axioms: [sorryAx]\n",
            "'OutputWitness.refutes' depends on axioms: []\n",
            "'OutputWitness.refutes' depends on axioms: [,,]\n",
            "'OutputWitness.refutes' depends on axioms: [propext,,propext,]\n",
            "'Other.thm' depends on axioms: [propext]\n",
        ):
            with self.assertRaises(AssertionError):
                output_controls.verify_witness_axioms("fixture", bad_wit)
        clean_ax = "\n".join(
            f"'{c}' depends on axioms: [propext, Classical.choice, Quot.sound]"
            for c in output_check.CLAIMS
        )
        with self.assertRaises(AssertionError):
            output_check.check_axioms(clean_ax + "\n'Extra.thm' depends on axioms: [propext]\n")
        # B5: verify_profile refuses existing profile directory and preserves sentinel (no rmtree).
        with tempfile.TemporaryDirectory() as td:
            prof_dir = Path(td) / "dev"
            prof_dir.mkdir()
            sentinel = prof_dir / "keep"
            sentinel.write_text("intact")
            with self.assertRaises(FileExistsError):
                output_check.verify_profile("dev", "aarch64-apple-darwin", Path(td), Path(td), {}, Path(td), Path(td))
            self.assertEqual(sentinel.read_text(), "intact")
        # Full 15/15 START_FROM coverage + witness completeness.
        case_names = {c[0] for c in output_controls.CASES}
        self.assertEqual(set(output_controls.CASE_ROOTS), case_names)
        self.assertEqual(set(output_controls.CASE_EVIDENCE), case_names)
        self.assertEqual(set(output_witnesses.WITNESS_BODIES), case_names)
        for root in output_check.START_FROM:
            self.assertIn(root, set(output_controls.CASE_ROOTS.values()), f"missing control for {root}")
        self.assertEqual(
            output_controls.verify_witness_axioms(
                "fixture", "'OutputWitness.refutes' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
            ),
            ["Classical.choice", "Quot.sound", "propext"],
        )

    def test_core_complete_suite_integrity(self):
        import json as _json
        cc = import_module("core_complete_check")
        ctrl = import_module("core_complete_controls")
        # 1. SignaturesAudit.lean standalone IO kernel audit covers every claim in CLAIMS.
        audit_lean = cc.render_signatures_audit()
        self.assertIn("import Lean", audit_lean)
        self.assertNotIn("import Signatures", audit_lean)
        self.assertIn("importModules #[{ module := `Claims }, { module := `Signatures }]", audit_lean)
        for c in cc.CLAIMS:
            short = c.split(".", 1)[1]
            self.assertIn(f"`_sig_{short}", audit_lean)
            self.assertIn(f"`_sig_match_{short}", audit_lean)
            self.assertIn(f"def _sig_{short} : Prop :=", cc.SIGNATURES)
            self.assertIn(f"theorem _sig_match_{short} : _sig_{short} :=", cc.SIGNATURES)
        # 2. Target validation, existing-dir refusal, and in-repo refusal (no rmtree).
        for bad in ("x86_64-unknown-linux-gnu", "riscv64gc-unknown-linux-gnu"):
            with self.assertRaises(SystemExit):
                cc.validate_target(bad)
        for driver in ("core_complete_check.py", "core_complete_controls.py"):
            with self.subTest(driver=driver), tempfile.TemporaryDirectory() as td:
                out = Path(td) / "existing"
                out.mkdir()
                sentinel = out / "keep"
                sentinel.write_text("intact")
                res = subprocess.run(
                    [sys.executable, "-I", "-B", str(API / driver), str(out)],
                    capture_output=True, text=True, timeout=15,
                )
                self.assertNotEqual(res.returncode, 0)
                self.assertIn("FileExistsError", res.stderr)
                self.assertEqual(sentinel.read_text(), "intact")
                res_repo = subprocess.run(
                    [sys.executable, "-I", "-B", str(API / driver), str(REPO / "target" / "in-repo-forbidden")],
                    capture_output=True, text=True, timeout=15,
                )
                self.assertNotEqual(res_repo.returncode, 0)
                self.assertIn("disjoint from repository root", res_repo.stderr)
        with tempfile.TemporaryDirectory() as td:
            prof_dir = Path(td) / "dev"
            prof_dir.mkdir()
            sentinel = prof_dir / "keep"
            sentinel.write_text("intact")
            with self.assertRaises(FileExistsError):
                cc.verify_profile("dev", "aarch64-apple-darwin", Path(td), Path(td), {}, Path(td), Path(td))
            self.assertEqual(sentinel.read_text(), "intact")
        # 3. Reversible `bind_core` binding (`fix_nonzero_trait` + `CoreHost` + `DropModel`).
        nz_types = (
            "module\npublic import Aeneas\npublic import Api.TypesExternal\nnamespace core_api\n"
            "structure core.num.nonzero.ZeroablePrimitive (Self : Type) where\n"
            "  markerCopyInst : core.marker.Copy Self\n"
            "  markerCopyInst : core.marker.Copy Self_NonZeroInner\n"
            "end core_api\n"
        )
        nz_funs = (
            "module\npublic import Aeneas\npublic import Api.Types\npublic import Api.FunsExternal\n"
            "namespace core_api\n"
            "def block.Batch.from_blocks_with\n"
            "  {T1 : Type _} (coreopsfunctionFnMutT1PairUsizeMutASliceU8TupleInst :\n"
            "  Unit) : Result Unit := ok ()\n"
            "def U64.Insts.CoreNumNonzeroZeroablePrimitiveNonZeroU64Inner : Unit := {\n"
            "  markerCopyInst := core.marker.CopyU64\n"
            "  markerCopyInst := core.num.niche_types.NonZeroU64Inner.Insts.CoreMarkerCopy\n"
            "}\nend core_api\n"
        )
        ft_dev, bf_dev = cc.bind_core(nz_types, nz_funs, "dev")
        ft_rel, bf_rel = cc.bind_core(nz_types, nz_funs, "release")
        self.assertEqual((ft_dev, bf_dev), (ft_rel, bf_rel))
        self.assertIn("innerCopyInst : core.marker.Copy Self_NonZeroInner\n", ft_dev)
        self.assertIn("variable [CoreHost]\n", bf_dev)
        self.assertIn("[core_api.DropModel T1]", bf_dev)
        for bad_t, bad_f, bad_p in (
            (nz_types, nz_funs, "invalid"),
            (nz_types, nz_funs.replace("namespace core_api\n", "", 1), "dev"),
            (nz_types, nz_funs.replace(cc._DROP_MODEL_OLD, "", 1), "dev"),
            (nz_types, bf_dev, "dev"),
            (nz_types + "  markerCopyInst : core.marker.Copy Self\n  markerCopyInst : core.marker.Copy Self_NonZeroInner\n", nz_funs, "dev"),
            (nz_types, nz_funs + "def sneak := core.num.nonzero.NonZero.new\n", "dev"),
        ):
            with self.assertRaises((RuntimeError, AssertionError)):
                cc.bind_core(bad_t, bad_f, bad_p)
        # 4. Strict check_axioms rejects extra/missing/non-standard axioms.
        clean_ax = "\n".join(
            f"'{c}' depends on axioms: [propext, Classical.choice, Quot.sound]"
            for c in cc.CLAIMS
        )
        self.assertEqual(len(cc.check_axioms(clean_ax)), len(cc.CLAIMS))
        for bad_ax in (
            clean_ax + "\n'Extra.thm' depends on axioms: [propext]\n",
            clean_ax.replace("Classical.choice", "sorryAx", 1),
            "\n".join(clean_ax.splitlines()[1:]),
        ):
            with self.assertRaises(AssertionError):
                cc.check_axioms(bad_ax)
        # 5. Full START_FROM control + witness parity.
        cw = import_module("core_complete_witnesses")
        case_names = {c[0] for c in ctrl.CASES}
        self.assertEqual(len(ctrl.CASES), len(case_names))
        self.assertEqual(set(ctrl.CASE_ROOTS), case_names)
        self.assertEqual(set(ctrl.CASE_EVIDENCE), case_names)
        self.assertEqual(set(cw.WITNESSES), case_names)
        for root in cc.START_FROM:
            self.assertIn(root, set(ctrl.CASE_ROOTS.values()), f"missing control for {root}")

    def test_profile_delta_aux_thm_strictness(self):
        """`certificate.profile_delta` allows Lean-elaborated auxiliary `thm`s
        (`_proof_<n>`, `eq_def`, `eq_<n>`) directly under an allowlisted changed `def`,
        while failing closed on unchanged parents, non-`thm` kinds, unknown suffixes,
        and nested grandchildren."""
        import json as _json
        certificate = import_module("certificate")

        def write_export(path: Path, *, wrap: bool, extra_decl=None, proof_val_idx: int = 1):
            # Minimal valid leanexport 3.1.0 stream:
            # Names: 1="ns", 2="ns.changed", 3="ns.same", 4="Aeneas", 5="Aeneas.Std",
            #        6="Aeneas.Std.Usize", 7="Aeneas.Std.Usize.wrapping_add",
            #        8="Prop", 9="True", 10="ns.changed._proof_1"
            recs = [
                {"meta": {"format": {"version": "3.1.0"}, "lean": {"version": "4.36.0", "githash": certificate.LEAN}}},
                {"in": 1, "str": {"pre": 0, "str": "ns"}},
                {"in": 2, "str": {"pre": 1, "str": "changed"}},
                {"in": 3, "str": {"pre": 1, "str": "same"}},
                {"in": 4, "str": {"pre": 0, "str": "Aeneas"}},
                {"in": 5, "str": {"pre": 4, "str": "Std"}},
                {"in": 6, "str": {"pre": 5, "str": "Usize"}},
                {"in": 7, "str": {"pre": 6, "str": "wrapping_add"}},
                {"in": 8, "str": {"pre": 0, "str": "Prop"}},
                {"in": 9, "str": {"pre": 0, "str": "True"}},
                {"in": 10, "str": {"pre": 2, "str": "_proof_1"}},
                {"ie": 0, "sort": 0},
                {"ie": 1, "const": {"name": 9, "us": []}},
                {"ie": 2, "const": {"name": 7, "us": []}},
                {"ie": 3, "const": {"name": 8, "us": []}},
                {"axiom": {"name": 9, "levelParams": [], "type": 0}},
                {"def": {"name": 2, "levelParams": [], "type": 0, "value": 2 if wrap else 1, "hints": "opaque", "all": [2]}},
                {"def": {"name": 3, "levelParams": [], "type": 0, "value": 1, "hints": "opaque", "all": [3]}},
            ]
            if extra_decl is not None:
                recs.extend(extra_decl(proof_val_idx))
            path.write_text("\n".join(_json.dumps(r) for r in recs) + "\n", encoding="utf-8")

        with tempfile.TemporaryDirectory() as td:
            d, r = Path(td) / "dev.ndjson", Path(td) / "rel.ndjson"
            # 1. `_proof_1` thm present only in dev (or differing across profiles) under changed def is accepted.
            write_export(d, wrap=False, extra_decl=lambda v: [{"thm": {"name": 10, "levelParams": [], "type": 0, "value": v}}])
            write_export(r, wrap=True, extra_decl=None)
            res = certificate.profile_delta(d, r, "ns", ("ns.changed", "ns.same"), expected_changed={"changed"})
            self.assertEqual(res["changed_defs"], ["changed"])

            # Changed `_proof_1` thm present in both profiles under changed def is accepted.
            write_export(r, wrap=True, extra_decl=lambda _: [{"thm": {"name": 10, "levelParams": [], "type": 0, "value": 3}}])
            res2 = certificate.profile_delta(d, r, "ns", ("ns.changed", "ns.same"), expected_changed={"changed"})
            self.assertEqual(res2["changed_defs"], ["changed"])

            # 2. Adversarial cases MUST all fail closed:
            bad_cases = [
                # (a) `_proof_1` under UNCHANGED def `ns.same`
                lambda _: [
                    {"in": 11, "str": {"pre": 3, "str": "_proof_1"}},
                    {"thm": {"name": 11, "levelParams": [], "type": 0, "value": 1}},
                ],
                # (b) non-`thm` (`axiom`) named `_proof_1` under changed def
                lambda _: [{"axiom": {"name": 10, "levelParams": [], "type": 0}}],
                # (c) unknown suffix `.helper` under changed def
                lambda _: [
                    {"in": 11, "str": {"pre": 2, "str": "helper"}},
                    {"thm": {"name": 11, "levelParams": [], "type": 0, "value": 1}},
                ],
                # (d) nested grandchild `ns.changed.sub._proof_1`
                lambda _: [
                    {"in": 11, "str": {"pre": 2, "str": "sub"}},
                    {"in": 12, "str": {"pre": 11, "str": "_proof_1"}},
                    {"thm": {"name": 12, "levelParams": [], "type": 0, "value": 1}},
                ],
                # (e) non-ASCII Unicode digits in `_proof_²` and `eq_١`
                lambda _: [
                    {"in": 11, "str": {"pre": 2, "str": "_proof_\u00b2"}},
                    {"thm": {"name": 11, "levelParams": [], "type": 0, "value": 1}},
                ],
                lambda _: [
                    {"in": 11, "str": {"pre": 2, "str": "eq_\u0661"}},
                    {"thm": {"name": 11, "levelParams": [], "type": 0, "value": 1}},
                ],
            ]
            for idx, make_extra in enumerate(bad_cases):
                with self.subTest(bad_case=idx):
                    write_export(d, wrap=False, extra_decl=make_extra)
                    write_export(r, wrap=True, extra_decl=None)
                    with self.assertRaises(AssertionError):
                        certificate.profile_delta(d, r, "ns", ("ns.changed", "ns.same"), expected_changed={"changed"})

            # 3. Asymmetric kind mismatch on shared allowlisted aux name MUST fail closed in both directions:
            thm_10 = lambda v: [{"thm": {"name": 10, "levelParams": [], "type": 0, "value": v}}]
            ax_10 = lambda _: [{"axiom": {"name": 10, "levelParams": [], "type": 0}}]
            ind_10 = lambda _: [{"inductive": {"types": [{"name": 10, "levelParams": [], "type": 0, "ctors": [], "numParams": 0, "numIndices": 0, "all": [10], "isRec": False, "isReflexive": False, "isNested": False}], "ctors": [], "recs": []}}]
            for label, dev_e, rel_e in (
                ("dev-thm-rel-axiom", thm_10, ax_10),
                ("dev-thm-rel-inductive", thm_10, ind_10),
                ("dev-axiom-rel-thm", ax_10, thm_10),
            ):
                with self.subTest(asymmetric=label):
                    write_export(d, wrap=False, extra_decl=dev_e)
                    write_export(r, wrap=True, extra_decl=rel_e)
                    with self.assertRaises(AssertionError):
                        certificate.profile_delta(d, r, "ns", ("ns.changed", "ns.same"), expected_changed={"changed"})

    def test_core_complete_controls_json_and_witness_hardening(self):
        import json as _json
        ctrl = import_module("core_complete_controls")
        ctrl.validate_case_inventory()
        xof_path = (ctrl.CORE_DIR / "XofAndHasher.lean").resolve()
        blk_path = (ctrl.CORE_DIR / "BlockAndBatch.lean").resolve()
        xof_file = str(xof_path)
        blk_file = str(blk_path)
        xof_lines = xof_path.read_text(encoding="utf-8").splitlines()
        blk_lines = blk_path.read_text(encoding="utf-8").splitlines()
        hasher_line = next(i for i, l in enumerate(xof_lines, 1) if l.startswith("theorem hasher_new_exact"))
        s16_line = next(i for i, l in enumerate(blk_lines, 1) if l.startswith("theorem prepared_slice16_as_batch_exact"))
        s32_line = next(i for i, l in enumerate(blk_lines, 1) if l.startswith("theorem prepared_slice32_as_batch_exact"))
        s64_line = next(i for i, l in enumerate(blk_lines, 1) if l.startswith("theorem prepared_slice64_as_batch_exact"))
        xof_spans = [
            ("hasher_new_exact", (hasher_line, 0), (hasher_line + 4, 20)),
            ("other_decl", (hasher_line + 4, 20), (hasher_line + 10, 10)),
        ]
        blk_spans = [
            ("prepared_slice16_as_batch_exact", (s16_line, 0), (s16_line + 10, 10)),
            ("prepared_slice32_as_batch_exact", (s32_line, 0), (s32_line + 10, 10)),
            ("prepared_slice64_as_batch_exact", (s64_line, 0), (s64_line + 10, 10)),
        ]

        # 1. Exact half-open `_decl_for_range` boundary semantics (including reversed range self-defense).
        self.assertEqual(ctrl._decl_for_range((hasher_line, 2), (hasher_line + 4, 20), xof_spans), ("hasher_new_exact", "hasher_new_exact"))
        self.assertEqual(ctrl._decl_for_range((hasher_line, 2), (hasher_line + 4, 21), xof_spans), ("hasher_new_exact", "other_decl"))
        self.assertEqual(ctrl._decl_for_range((hasher_line + 4, 20), (hasher_line + 4, 20), xof_spans), ("other_decl", "other_decl"))
        self.assertEqual(ctrl._decl_for_range((hasher_line + 2, 5), (hasher_line + 1, 0), xof_spans), (None, None))
        self.assertEqual(ctrl._decl_for_range((hasher_line, 5), (1, 0), xof_spans), (None, None))
        self.assertEqual(ctrl._decl_for_range((1, 0), (1, 5), xof_spans), (None, None))

        good_xof = _json.dumps({
            "severity": "error", "fileName": xof_file,
            "pos": {"line": hasher_line, "column": 2},
            "endPos": {"line": hasher_line + 4, "column": 20},
            "data": "Tactic `rfl` failed\nchunk_counter := 1#u64\nchunk_counter := 0#u64",
        }) + "\n"
        loc, _ = ctrl.verify_rejection("hasher_new_nonzero_counter", "XofAndHasher", 1, good_xof, decl_spans=xof_spans)
        self.assertIn(f"XofAndHasher.lean:{hasher_line}:2", loc)

        # 2. Plain text, wrong file, non-canonical path, bad severity, split evidence,
        #    unrelated elaboration error, 1-col endPos overflow, and wrong decl must all fail closed.
        bad_plain = "XofAndHasher.lean:1:1: error: Type mismatch\n"
        bad_wrong_file = _json.dumps({
            "severity": "error", "fileName": blk_file,
            "pos": {"line": 1, "column": 1}, "data": "Tactic `rfl` failed\nchunk_counter := 1#u64\nchunk_counter := 0#u64",
        }) + "\n"
        bad_noncanon = _json.dumps({
            "severity": "error", "fileName": "/tmp/XofAndHasher.lean",
            "pos": {"line": 1, "column": 1}, "data": "Tactic `rfl` failed\nchunk_counter := 1#u64\nchunk_counter := 0#u64",
        }) + "\n"
        bad_sev = _json.dumps({
            "severity": "errror", "fileName": xof_file,
            "pos": {"line": 1, "column": 1}, "data": "anything",
        }) + "\n" + good_xof
        split_ev = (
            _json.dumps({"severity": "error", "fileName": xof_file, "pos": {"line": hasher_line, "column": 0}, "data": "Tactic `rfl` failed\nchunk_counter := 1#u64"}) + "\n"
            + _json.dumps({"severity": "error", "fileName": xof_file, "pos": {"line": hasher_line + 1, "column": 0}, "data": "Tactic `rfl` failed\nchunk_counter := 0#u64"}) + "\n"
        )
        unrelated_elab = (
            _json.dumps({
                "severity": "error", "fileName": xof_file, "pos": {"line": hasher_line, "column": 0},
                "data": "Type mismatch\n  true\nhas type\n  Bool\nbut is expected to have type\n  Nat",
            }) + "\n" + good_xof
        )
        bad_1col_overflow = _json.dumps({
            "severity": "error", "fileName": xof_file,
            "pos": {"line": hasher_line, "column": 2},
            "endPos": {"line": hasher_line + 4, "column": 21},
            "data": "Tactic `rfl` failed\nchunk_counter := 1#u64\nchunk_counter := 0#u64",
        }) + "\n"
        bad_wrong_decl = _json.dumps({
            "severity": "error", "fileName": xof_file,
            "pos": {"line": hasher_line + 5, "column": 0},
            "data": "Tactic `rfl` failed\nchunk_counter := 1#u64\nchunk_counter := 0#u64",
        }) + "\n"
        bad_bool_pos = _json.dumps({
            "severity": "error", "fileName": xof_file,
            "pos": {"line": True, "column": 0},
            "data": "Tactic `rfl` failed\nchunk_counter := 1#u64\nchunk_counter := 0#u64",
        }) + "\n"
        bad_oob_col = _json.dumps({
            "severity": "error", "fileName": xof_file,
            "pos": {"line": hasher_line, "column": 9999},
            "data": "Tactic `rfl` failed\nchunk_counter := 1#u64\nchunk_counter := 0#u64",
        }) + "\n"
        bad_reversed = _json.dumps({
            "severity": "error", "fileName": xof_file,
            "pos": {"line": hasher_line + 1, "column": 5},
            "endPos": {"line": hasher_line, "column": 0},
            "data": "Tactic `rfl` failed\nchunk_counter := 1#u64\nchunk_counter := 0#u64",
        }) + "\n"
        bad_traversal = _json.dumps({
            "severity": "error", "fileName": str(xof_path.parent / ".." / "core_complete" / "XofAndHasher.lean"),
            "pos": {"line": hasher_line, "column": 2},
            "data": "Tactic `rfl` failed\nchunk_counter := 1#u64\nchunk_counter := 0#u64",
        }) + "\n"
        bad_failed_synth = _json.dumps({
            "severity": "error", "fileName": xof_file,
            "pos": {"line": hasher_line, "column": 2},
            "data": "failed to synthesize\nchunk_counter := 1#u64\nchunk_counter := 0#u64",
        }) + "\n"
        bad_orphan_rfl = (
            _json.dumps({
                "severity": "error", "fileName": xof_file,
                "pos": {"line": hasher_line, "column": 2},
                "data": "Type mismatch\n  hrfl\nhas type\n  Bool\nbut is expected to have type\n  Nat",
            }) + "\n" + good_xof
        )
        for bad_diag in (
            bad_plain, bad_wrong_file, bad_noncanon, bad_sev, split_ev, unrelated_elab,
            bad_1col_overflow, bad_wrong_decl, bad_bool_pos, bad_oob_col, bad_reversed,
            bad_traversal, bad_failed_synth, bad_orphan_rfl,
        ):
            with self.assertRaises(RuntimeError):
                ctrl.verify_rejection("hasher_new_nonzero_counter", "XofAndHasher", 1, bad_diag, decl_spans=xof_spans)

        # 2b. Strict `_is_rfl_companion_error` & `_is_allowed_slices_tm` (B9) guards.
        self.assertTrue(ctrl._is_rfl_companion_error("Type mismatch", "Type mismatch rfl has type ?m.1 = ?m.1"))
        self.assertFalse(ctrl._is_rfl_companion_error("Type mismatch", "Type mismatch hrfl has type Nat"))
        self.assertFalse(ctrl._is_rfl_companion_error("Application type mismatch", "Application type mismatch rfl has type ?m.1"))
        tree_path = (ctrl.CORE_DIR / "TreeAndEach.lean").resolve()
        tree_lines = tree_path.read_text(encoding="utf-8").splitlines()
        slices_line = next(i for i, l in enumerate(tree_lines, 1) if l.startswith("theorem tree_hasher_hash_slices_exact"))
        tree_spans = [("tree_hasher_hash_slices_exact", (slices_line, 0), (slices_line + 10, 10))]
        genuine_slices = _json.dumps({
            "severity": "error", "fileName": str(tree_path),
            "pos": {"line": slices_line, "column": 2},
            "data": (
                "Type mismatch\n  hbuf_tier\nhas type\n"
                "  { «end» := UScalar.ofNatCore (concatSlices ↑slices).length _ }\n"
                "but is expected to have type\n  { «end» := 0#usize }\n"
            ),
        }) + "\n"
        ctrl.verify_rejection("tree_hasher_hash_slices_drop_tail", "TreeAndEach", 1, genuine_slices, decl_spans=tree_spans)
        unrelated_not_hbuf = _json.dumps({
            "severity": "error", "fileName": str(tree_path),
            "pos": {"line": slices_line, "column": 2},
            "data": "Type mismatch\n  not_hbuf_tier\nhas type\n  Nat\nbut is expected to have type\n  Bool\n",
        }) + "\n"
        with self.assertRaises(RuntimeError):
            ctrl.verify_rejection("tree_hasher_hash_slices_drop_tail", "TreeAndEach", 1, unrelated_not_hbuf + genuine_slices, decl_spans=tree_spans)

        # 3. Slice macro control requires ALL THREE separate records in their 3 concrete theorems (16, 32, 64 bytes),
        #    and rejects permuted widths (e.g. 32 in slice16 theorem).
        slice_recs = [
            _json.dumps({
                "severity": "error", "fileName": blk_file, "pos": {"line": lno, "column": 2},
                "data": f"Tactic `rfl` failed\nlet i ← {w}#usize + 1#usize\nmessage_len := {w}#usize, slot := i",
            })
            for w, lno in ((16, s16_line), (32, s32_line), (64, s64_line))
        ]
        ctrl.verify_rejection("prepared_slice_as_batch_wrong_slot", "BlockAndBatch", 1, "\n".join(slice_recs) + "\n", decl_spans=blk_spans)
        for drop_idx in range(3):
            partial = "\n".join(r for idx, r in enumerate(slice_recs) if idx != drop_idx) + "\n"
            with self.assertRaises(RuntimeError):
                ctrl.verify_rejection("prepared_slice_as_batch_wrong_slot", "BlockAndBatch", 1, partial, decl_spans=blk_spans)
        permuted_slices = "\n".join(
            _json.dumps({
                "severity": "error", "fileName": blk_file, "pos": {"line": lno, "column": 2},
                "data": f"Tactic `rfl` failed\nlet i ← {w}#usize + 1#usize\nmessage_len := {w}#usize, slot := i",
            })
            for w, lno in ((32, s16_line), (64, s32_line), (16, s64_line))
        ) + "\n"
        with self.assertRaises(RuntimeError):
            ctrl.verify_rejection("prepared_slice_as_batch_wrong_slot", "BlockAndBatch", 1, permuted_slices, decl_spans=blk_spans)

        # 4. Witness & compat axiom checkers strictly enforce standard axioms.
        self.assertEqual(
            ctrl._check_witness_axioms(
                "fixture",
                "'CoreCompleteWitness.refutes' depends on axioms: [propext, Classical.choice, Quot.sound]\n",
            ),
            ["Classical.choice", "Quot.sound", "propext"],
        )
        for bad_ax in (
            "'CoreCompleteWitness.refutes' depends on axioms: [sorryAx]\n",
            "'Other.thm' depends on axioms: [propext]\n",
            "",
        ):
            with self.assertRaises(RuntimeError):
                ctrl._check_witness_axioms("fixture", bad_ax)
        compat_ok = "\n".join(
            f"'CoreCompleteWitness.{nm}' depends on axioms: [propext, Classical.choice, Quot.sound]"
            for nm in ("xofCompat", "sliceCompat", "bareCompat", "thresholdCompat", "resetCompat", "windowCompat")
        ) + "\n"
        self.assertEqual(len(ctrl._check_compat_axioms(compat_ok)), 6)
        with self.assertRaises(RuntimeError):
            ctrl._check_compat_axioms(compat_ok.replace("Classical.choice", "sorryAx", 1))

    def test_pure_rust_helpers_are_not_opaque_in_extra_and_core_complete(self):
        extra = import_module("extra_check")
        cc = import_module("core_complete_check")
        out = import_module("output_check")
        self.assertNotIn("crate::platform::words_from_le_bytes_32", extra.OPAQUE)
        self.assertIn("extra_api.platform.words_from_le_bytes_32", extra.DEFINITIONS)
        self.assertIn("ExtraVerify.words_from_le_bytes_32_c2sp", extra.CLAIMS)
        self.assertNotIn("crate::platform::_::to_own_core", cc.OPAQUE)
        self.assertIn("core_api.platform.Platform.to_own_core", cc.DEFINITIONS)
        self.assertNotIn("crate::_::key", out.OPAQUE)
        self.assertIn("output_api.Mode.key", out.DEFINITIONS)
        self.assertIn("output_api.domain.Domain.from_mode", out.DEFINITIONS)
        self.assertIn("OutputVerify.mode_key_exact", out.CLAIMS)


if __name__ == "__main__":
    unittest.main()
