"""Focused regression tests for `tools/verify/api/driver.py` shared API proof driver."""
from __future__ import annotations

from hashlib import sha256
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

REPO = Path(__file__).resolve().parents[2]
API = REPO / "tools" / "verify" / "api"
if str(API) not in sys.path:
    sys.path.insert(0, str(API))

import driver  # noqa: E402
import output_check  # noqa: E402


def _make_spec(**overrides) -> driver.SuiteSpec:
    defaults = dict(
        name="probe",
        suite_dir=API / "hex",
        ns="probe_api",
        start_from=("crate::f",),
        opaque=(),
        modules=("Claims",),
        claims=("Probe.c1",),
        definitions=("probe_api.f",),
        signatures=None,
        prepare_generated=lambda _raw, _gen, _prof: None,
        check_profile_delta=lambda _d, _r, _res: {"ok": True},
        api_modules=("Types", "Funs"),
        blake3_spec=None,
        supported_targets=("aarch64-apple-darwin",),
    )
    defaults.update(overrides)
    return driver.SuiteSpec(**defaults)


class DriverTests(unittest.TestCase):
    def test_cli_arity_and_target_rejected_before_filesystem_or_pinned(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            fresh = Path(td) / "should-not-exist"
            req_spec = _make_spec(require_out_dir_arg=True)
            opt_spec = _make_spec(require_out_dir_arg=False)
            with patch.object(driver, "pinned", side_effect=AssertionError("must not call pinned")):
                with patch.object(driver, "validate_target", side_effect=AssertionError("must not validate target on bad arity")):
                    for spec, argv in (
                        (req_spec, []),
                        (req_spec, [str(fresh), "aarch64-apple-darwin", "extra"]),
                        (opt_spec, [str(fresh), "aarch64-apple-darwin", "extra"]),
                    ):
                        with self.assertRaises(SystemExit):
                            driver.run_main(spec, argv)
                        self.assertFalse(fresh.exists(), f"created dir on invalid argv={argv!r}")
                with self.assertRaises(SystemExit):
                    driver.run_main(opt_spec, [str(fresh), "wasm32-unknown-unknown"])
                self.assertFalse(fresh.exists())

    def test_existing_profile_dir_rejected_without_clobbering_sentinel(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            out_dir = Path(td) / "run"
            prof_dir = out_dir / "dev"
            prof_dir.mkdir(parents=True)
            sentinel = prof_dir / "keep"
            sentinel.write_text("precious")
            with self.assertRaises(FileExistsError):
                driver.verify_profile(_make_spec(), "dev", "aarch64-apple-darwin", out_dir, Path(td), {}, Path(td), Path(td))
            self.assertEqual(sentinel.read_text(), "precious")

    def test_check_axioms_strict_grammar_and_output_check_delegation(self) -> None:
        claims = ("Suite.a", "Suite.b")
        ok_out = (
            "  'Suite.a' depends on axioms: [propext, Classical.choice, Quot.sound]  \n"
            "'Suite.b' does not depend on any axioms\n"
        )
        parsed = driver.check_axioms(ok_out, claims)
        self.assertEqual(parsed, {"Suite.a": ["Classical.choice", "Quot.sound", "propext"], "Suite.b": []})

        # Lean 4 wraps long `#print axioms` lines across indented continuation lines.
        wrapped_out = (
            "'Suite.a' depends on axioms: [propext,\n"
            " Classical.choice,\n"
            " Quot.sound]\n"
            "'Suite.b' does not depend on any axioms\n"
        )
        self.assertEqual(driver.check_axioms(wrapped_out, claims), parsed)
        with self.assertRaisesRegex(AssertionError, "non-standard axioms"):
            driver.check_axioms(
                "'Suite.a' depends on axioms: [propext,\n sorryAx]\n'Suite.b' does not depend on any axioms\n",
                claims,
            )

        for label, bad_out, bad_claims, pat in (
            ("empty-claims", "", (), "non-empty claims"),
            ("dup-claims", "'Suite.a' does not depend on any axioms\n", ("Suite.a", "Suite.a"), "duplicate entries in claims manifest"),
            ("dup-dep-dep", "'Suite.a' depends on axioms: [propext]\n" + ok_out, claims, "duplicate #print axioms"),
            ("dup-none-none", "'Suite.b' does not depend on any axioms\n" + ok_out, claims, "duplicate #print axioms"),
            ("dup-dep-none", "'Suite.a' does not depend on any axioms\n" + ok_out, claims, "duplicate #print axioms"),
            ("unexpected-claim", ok_out + "'Suite.extra' depends on axioms: [propext]\n", claims, "unexpected #print axioms"),
            ("missing-claim", "'Suite.a' depends on axioms: [propext]\n", claims, "missing #print axioms"),
            ("non-std-axiom", "'Suite.a' depends on axioms: [sorryAx]\n'Suite.b' does not depend on any axioms\n", claims, "non-standard axioms"),
            ("dup-axiom-in-list", "'Suite.a' depends on axioms: [propext, propext]\n'Suite.b' does not depend on any axioms\n", claims, "duplicate axiom"),
            ("malformed-axiom-line", ok_out + "extra depends on axioms: malformed\n", claims, "malformed #print axioms"),
            ("malformed-claim-line", ok_out + "Suite.a malformed diagnostic\n", claims, "malformed #print axioms"),
        ):
            with self.subTest(label=label), self.assertRaisesRegex(AssertionError, pat):
                driver.check_axioms(bad_out, bad_claims)

        # Confirm output_check.check_axioms delegates to driver.check_axioms.
        with patch.object(driver, "check_axioms", return_value={"delegated": []}) as spy:
            self.assertEqual(output_check.check_axioms("sample"), {"delegated": []})
            spy.assert_called_once_with("sample", output_check.CLAIMS)

    def test_invalid_blake3_spec_rejected(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            aeb = root / "aeb"
            (aeb / ".lake" / "packages").mkdir(parents=True)
            spec = _make_spec(blake3_spec="bogus")
            with patch.object(driver, "extract_charon_aeneas"), patch.object(driver, "compile_lean"):
                with self.assertRaisesRegex(ValueError, "invalid blake3_spec"):
                    driver.verify_profile(spec, "dev", "aarch64-apple-darwin", root / "out", root, {}, aeb, root, replay=False)

    def test_extraction_hooks_and_replay_forwarding_and_failure(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            aeb = root / "aeb"
            (aeb / ".lake" / "packages").mkdir(parents=True)

            # 1. Generic extraction calls prepare_generated once and forwards replay digest/claims/defs.
            prep_calls: list[str] = []
            spec_gen = _make_spec(prepare_generated=lambda _r, _g, p: prep_calls.append(p))

            def fake_compile(_lb, src, _obj, _log, **_kw):
                return "'Probe.c1' depends on axioms: [propext]\n" if src.name == "Claims.lean" else ""

            def fake_bounded(_cmd, *, stdout=None, **_kw):
                stdout.write(b"ndjson-bytes")
                return subprocess.CompletedProcess(_cmd, 0, None, b"")

            with patch.object(driver, "extract_charon_aeneas") as ext_spy, \
                 patch.object(driver, "compile_lean", side_effect=fake_compile), \
                 patch.object(driver.proc, "run_bounded", side_effect=fake_bounded), \
                 patch.object(driver.certificate, "replay", return_value={"sha256": sha256(b"ndjson-bytes").hexdigest()}) as rep_spy:
                rec = driver.verify_profile(spec_gen, "dev", "aarch64-apple-darwin", root / "out1", root, {}, aeb, root, replay=True)
                ext_spy.assert_called_once()
                self.assertEqual(ext_spy.call_args.kwargs["c_env"]["CARGO_NET_OFFLINE"], "true")
                self.assertEqual(prep_calls, ["dev"])
                rep_spy.assert_called_once_with(
                    (root / "out1" / "dev" / "proof.ndjson").resolve(),
                    sha256(b"ndjson-bytes").hexdigest(),
                    spec_gen.claims,
                    spec_gen.definitions,
                )
                self.assertEqual(rec["certificate"]["sha256"], sha256(b"ndjson-bytes").hexdigest())

            # 2. Custom extract_hook runs once and skips generic extract_charon_aeneas.
            hook_calls: list[str] = []
            spec_hook = _make_spec(prepare_generated=None, extract_hook=lambda p, *_a: (hook_calls.append(p) or {"k": 1}))
            with patch.object(driver, "extract_charon_aeneas", side_effect=AssertionError("must not call generic")), \
                 patch.object(driver, "compile_lean", side_effect=fake_compile):
                rec2 = driver.verify_profile(spec_hook, "release", "aarch64-apple-darwin", root / "out2", root, {}, aeb, root, replay=False)
                self.assertEqual(hook_calls, ["release"])
                self.assertEqual(rec2["extraction"], {"k": 1})

            # 3. Nonzero leanexport exit aborts before calling certificate.replay.
            with patch.object(driver, "extract_charon_aeneas"), \
                 patch.object(driver, "compile_lean", side_effect=fake_compile), \
                 patch.object(driver.proc, "run_bounded", return_value=subprocess.CompletedProcess([], 1, None, b"export boom")), \
                 patch.object(driver.certificate, "replay", side_effect=AssertionError("must not replay")) as rep_no:
                with self.assertRaises(SystemExit):
                    driver.verify_profile(spec_gen, "dev", "aarch64-apple-darwin", root / "out_exp", root, {}, aeb, root, replay=True)
                rep_no.assert_not_called()

            # 4. Real certificate.replay failure propagates through verify_profile and aborts run_main before summary.json.
            out3 = root / "out3"
            with patch.object(driver, "pinned"), \
                 patch.object(driver, "stage_workspace", return_value=root), \
                 patch.object(driver, "extract_charon_aeneas"), \
                 patch.object(driver, "compile_lean", side_effect=fake_compile), \
                 patch.object(driver.proc, "run_bounded", side_effect=fake_bounded), \
                 patch.object(driver.certificate, "replay", side_effect=AssertionError("replay failed")):
                with patch.dict("os.environ", {"AEB": str(aeb), "LEANBIN": str(root)}):
                    with self.assertRaisesRegex(AssertionError, "replay failed"):
                        driver.run_main(spec_gen, [str(out3), "aarch64-apple-darwin"])
            self.assertFalse((out3 / "summary.json").exists())

    def test_rejected_temp_dir_cleaned_up_and_pinned_checks(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            for exc in (RuntimeError("disjoint fail"), KeyboardInterrupt()):
                fake_tmp = Path(td) / f"temp-ws-{type(exc).__name__}"
                fake_tmp.mkdir()
                with patch.object(driver.tempfile, "mkdtemp", return_value=str(fake_tmp)), \
                     patch.object(driver, "ensure_disjoint_from_root", side_effect=exc):
                    with self.assertRaises(type(exc)):
                        driver.run_main(_make_spec(), [])
                self.assertFalse(fake_tmp.exists(), f"temp workspace leaked on {type(exc).__name__}")

            # Verify individual driver.pinned checks fail closed on mismatch (incl. C2SP SPEC_SHA256).
            aeb = Path(td) / "aeb"
            olean = aeb / ".lake/build/lib/lean/Aeneas.olean"
            olean.parent.mkdir(parents=True)
            olean.write_bytes(b"ok")
            good = {
                "rustc": f"commit-hash: {driver.RUST}",
                "charon": driver.CHARON,
                "aeneas": driver.AENEAS,
                "lean": driver.LEAN,
            }

            def mk_run(override: dict[str, str]):
                vals = good | override
                return lambda cmd, **_kw: vals[Path(cmd[0]).name]

            with patch.object(driver, "run", side_effect=mk_run({})):
                driver.pinned({}, aeb, Path(td))
            for key in ("rustc", "charon", "aeneas", "lean"):
                with self.subTest(bad_pin=key), patch.object(driver, "run", side_effect=mk_run({key: "wrong"})):
                    with self.assertRaises(AssertionError):
                        driver.pinned({}, aeb, Path(td))
            with patch.object(driver, "run", side_effect=mk_run({})), \
                 patch.object(driver, "SPEC_SHA256", "0" * 64):
                with self.assertRaisesRegex(AssertionError, "Blake3.lean pin mismatch"):
                    driver.pinned({}, aeb, Path(td))
            olean.unlink()
            with patch.object(driver, "run", side_effect=mk_run({})):
                with self.assertRaises(AssertionError):
                    driver.pinned({}, aeb, Path(td))

    def test_pre_run_and_post_compile_hooks_order_and_failure(self) -> None:
        with tempfile.TemporaryDirectory() as td:
            root = Path(td)
            aeb = root / "aeb"
            (aeb / ".lake" / "packages").mkdir(parents=True)
            events: list[str] = []

            def fake_compile(_lb, src, _obj, _log, **_kw):
                events.append(f"compile:{src.name}")
                return "'Probe.c1' depends on axioms: [propext]\n" if src.name == "Claims.lean" else ""

            spec = _make_spec(
                signatures="import Claims\n",
                pre_run_hook=lambda staged: events.append(f"pre:{staged.name}"),
                post_compile_hook=lambda w, build: (
                    events.append(f"post:{w.name}"),
                    build(w / "Extra.lean", w / "obj" / "Extra.olean", w / "Extra.log", root=w),
                ),
            )
            out1 = root / "out1"
            with patch.object(driver, "pinned"), \
                 patch.object(driver, "stage_workspace", return_value=root / "staged"), \
                 patch.object(driver, "extract_charon_aeneas"), \
                 patch.object(driver, "compile_lean", side_effect=fake_compile), \
                 patch.object(driver, "verify_profile", wraps=driver.verify_profile):
                # Test post_compile_hook directly under replay=False (runs right after Signatures.lean).
                driver.verify_profile(spec, "dev", "aarch64-apple-darwin", out1, root, {}, aeb, root, replay=False)
            self.assertEqual(
                events[-4:],
                ["compile:Claims.lean", "compile:Signatures.lean", "post:dev", "compile:Extra.lean"],
            )

            # pre_run_hook failure aborts run_main before verify_profile is invoked.
            spec_pre_fail = _make_spec(pre_run_hook=lambda _s: (_ for _ in ()).throw(RuntimeError("pre boom")))
            with patch.object(driver, "pinned"), \
                 patch.object(driver, "stage_workspace", return_value=root / "staged"), \
                 patch.object(driver, "verify_profile", side_effect=AssertionError("must not verify")) as vp_no:
                with patch.dict("os.environ", {"AEB": str(aeb), "LEANBIN": str(root)}):
                    with self.assertRaisesRegex(RuntimeError, "pre boom"):
                        driver.run_main(spec_pre_fail, [str(root / "out_pre"), "aarch64-apple-darwin"])
                vp_no.assert_not_called()

            # post_compile_hook failure propagates before check_axioms / replay.
            spec_post_fail = _make_spec(post_compile_hook=lambda _w, _b: (_ for _ in ()).throw(RuntimeError("post boom")))
            with patch.object(driver, "extract_charon_aeneas"), \
                 patch.object(driver, "compile_lean", side_effect=fake_compile), \
                 patch.object(driver, "check_axioms", side_effect=AssertionError("must not check axioms")) as ax_no:
                with self.assertRaisesRegex(RuntimeError, "post boom"):
                    driver.verify_profile(spec_post_fail, "dev", "aarch64-apple-darwin", root / "out_post", root, {}, aeb, root, replay=False)
                ax_no.assert_not_called()

    def test_optimized_python_refused_on_import(self) -> None:
        r = subprocess.run(
            [sys.executable, "-O", "-I", "-B", "-c", f"import sys; sys.path.insert(0, {str(API)!r}); import driver"],
            capture_output=True, text=True, timeout=15,
        )
        self.assertNotEqual(r.returncode, 0)
        self.assertIn("do not use -O", r.stderr)


if __name__ == "__main__":
    unittest.main()
