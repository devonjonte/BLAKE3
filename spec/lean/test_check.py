#!/usr/bin/env python3
"""Planted-fault negative controls for `spec/lean/check.py` and `Tests.lean`.

Proves fail-closed behavior against:
1. Disallowed axioms (`Lean.ofReduceBool` via `native_decide` end-to-end, plus `sorryAx`).
2. Duplicate, omitted, unexpected, or unrecognized axiom-inventory lines.
3. Missing required replay binaries (`leanexport` / `leanchecker-paranoid`) and
   forbidding `--allow-missing-replay` in CI.
4. Empty (`cases: []`) and bit-corrupted official vector JSON files.
"""
from __future__ import annotations

import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

SPEC_DIR = Path(__file__).resolve().parent
REPO_ROOT = SPEC_DIR.parents[1]
CHECK_PY = SPEC_DIR / "check.py"
VECTORS = REPO_ROOT / "test_vectors" / "test_vectors.json"

sys.path.insert(0, str(SPEC_DIR))
import check as spec_check  # noqa: E402


def copy_spec(dst: Path) -> Path:
    dst.mkdir(parents=True, exist_ok=True)
    for name in ("Blake3ServilCore.lean", "Theorems.lean", "AxiomCheck.lean", "Tests.lean"):
        shutil.copy2(SPEC_DIR / name, dst / name)
    return dst


def run_check(
    spec_dir: Path,
    vectors: Path = VECTORS,
    extra_args: list[str] | None = None,
    extra_env: dict[str, str] | None = None,
) -> subprocess.CompletedProcess[str]:
    env = os.environ.copy()
    if extra_env:
        env.update(extra_env)
    cmd = [sys.executable, str(CHECK_PY), "--spec-dir", str(spec_dir), "--vectors", str(vectors), *(extra_args or [])]
    return subprocess.run(cmd, cwd=REPO_ROOT, env=env, text=True, capture_output=True)


class SpecCheckControlsTest(unittest.TestCase):
    def test_parser_rejects_sorry_ofreducebool_missing_duplicate_and_junk(self) -> None:
        expected = ["Blake3ServilCore.t1", "Blake3ServilCore.t2"]
        # Valid exact inventory passes.
        spec_check.parse_axiom_output(
            "'Blake3ServilCore.t1' depends on axioms: [propext, Classical.choice, Quot.sound]\n"
            "'Blake3ServilCore.t2' does not depend on any axioms\n",
            expected,
        )
        # Disallowed sorryAx.
        with self.assertRaises(SystemExit) as ctx:
            spec_check.parse_axiom_output(
                "'Blake3ServilCore.t1' depends on axioms: [propext, sorryAx]\n"
                "'Blake3ServilCore.t2' does not depend on any axioms\n",
                expected,
            )
        self.assertIn("sorryAx", str(ctx.exception))
        # Disallowed Lean.ofReduceBool.
        with self.assertRaises(SystemExit) as ctx:
            spec_check.parse_axiom_output(
                "'Blake3ServilCore.t1' depends on axioms: [Lean.ofReduceBool]\n"
                "'Blake3ServilCore.t2' does not depend on any axioms\n",
                expected,
            )
        self.assertIn("Lean.ofReduceBool", str(ctx.exception))
        # Missing claim.
        with self.assertRaises(SystemExit) as ctx:
            spec_check.parse_axiom_output("'Blake3ServilCore.t1' does not depend on any axioms\n", expected)
        self.assertIn("missing axiom reports", str(ctx.exception))
        # Duplicate claim in output.
        with self.assertRaises(SystemExit) as ctx:
            spec_check.parse_axiom_output(
                "'Blake3ServilCore.t1' does not depend on any axioms\n"
                "'Blake3ServilCore.t1' does not depend on any axioms\n"
                "'Blake3ServilCore.t2' does not depend on any axioms\n",
                expected,
            )
        self.assertIn("duplicate axiom report", str(ctx.exception))
        # Unrecognized line.
        with self.assertRaises(SystemExit) as ctx:
            spec_check.parse_axiom_output(
                "42\n'Blake3ServilCore.t1' does not depend on any axioms\n"
                "'Blake3ServilCore.t2' does not depend on any axioms\n",
                expected,
            )
        self.assertIn("unrecognized", str(ctx.exception))

    def test_e2e_rejects_native_decide_disallowed_axiom(self) -> None:
        with tempfile.TemporaryDirectory(prefix="spec-ctrl-nativedecide-") as td:
            sd = copy_spec(Path(td) / "spec")
            theorems = sd / "Theorems.lean"
            theorems.write_text(
                theorems.read_text(encoding="utf-8")
                + "\ntheorem Blake3ServilCore.planted_native_decide : (1 : Nat) + 1 = 2 := by native_decide\n",
                encoding="utf-8",
            )
            ax = sd / "AxiomCheck.lean"
            ax.write_text(
                ax.read_text(encoding="utf-8") + "#print axioms Blake3ServilCore.planted_native_decide\n",
                encoding="utf-8",
            )
            res = run_check(sd)
            self.assertNotEqual(res.returncode, 0, "check.py must reject native_decide")
            combined = res.stderr + res.stdout
            self.assertIn("uses disallowed axioms", combined)
            self.assertTrue("native_decide" in combined or "ofReduceBool" in combined, combined)

    def test_e2e_rejects_sorry_theorem(self) -> None:
        with tempfile.TemporaryDirectory(prefix="spec-ctrl-sorry-") as td:
            sd = copy_spec(Path(td) / "spec")
            theorems = sd / "Theorems.lean"
            theorems.write_text(
                theorems.read_text(encoding="utf-8")
                + "\ntheorem Blake3ServilCore.planted_sorry : False := by sorry\n",
                encoding="utf-8",
            )
            res = run_check(sd)
            self.assertNotEqual(res.returncode, 0, "check.py must reject sorry")
            self.assertIn("sorry", (res.stderr + res.stdout).lower())

    def test_e2e_rejects_duplicate_and_omitted_claim_in_axiom_check(self) -> None:
        with tempfile.TemporaryDirectory(prefix="spec-ctrl-claims-") as td:
            sd_dup = copy_spec(Path(td) / "dup")
            ax_dup = sd_dup / "AxiomCheck.lean"
            ax_dup.write_text(
                ax_dup.read_text(encoding="utf-8") + "#print axioms Blake3ServilCore.compressAt_size\n",
                encoding="utf-8",
            )
            res_dup = run_check(sd_dup)
            self.assertNotEqual(res_dup.returncode, 0)
            self.assertIn("duplicate axiom claim", res_dup.stderr)

            sd_short = copy_spec(Path(td) / "short")
            ax_short = sd_short / "AxiomCheck.lean"
            lines = [ln for ln in ax_short.read_text(encoding="utf-8").splitlines() if "compressAt_size" not in ln]
            ax_short.write_text("\n".join(lines) + "\n", encoding="utf-8")
            res_short = run_check(sd_short)
            self.assertNotEqual(res_short.returncode, 0)
            self.assertIn("expected >= 25 claims", res_short.stderr)

    def test_e2e_rejects_missing_replay_binaries_and_ci_bypass(self) -> None:
        res_exp = run_check(SPEC_DIR, extra_env={"LEANEXPORT_BIN": "/nonexistent/leanexport"})
        self.assertNotEqual(res_exp.returncode, 0)
        self.assertIn("LEANEXPORT_BIN", res_exp.stderr)

        res_par = run_check(SPEC_DIR, extra_env={"LEANCHECKER_PARANOID_BIN": "/nonexistent/leanchecker-paranoid"})
        self.assertNotEqual(res_par.returncode, 0)
        self.assertIn("LEANCHECKER_PARANOID_BIN", res_par.stderr)

        res_ci = run_check(SPEC_DIR, extra_args=["--allow-missing-replay"], extra_env={"CI": "true"})
        self.assertNotEqual(res_ci.returncode, 0)
        self.assertIn("forbidden in CI", res_ci.stderr)

    def test_e2e_rejects_empty_and_corrupted_vectors(self) -> None:
        raw = json.loads(VECTORS.read_text(encoding="utf-8"))
        with tempfile.TemporaryDirectory(prefix="spec-ctrl-vecs-") as td:
            empty_path = Path(td) / "empty.json"
            empty_data = dict(raw, cases=[])
            empty_path.write_text(json.dumps(empty_data), encoding="utf-8")
            res_empty = run_check(SPEC_DIR, vectors=empty_path)
            self.assertNotEqual(res_empty.returncode, 0, "Tests.lean must reject empty vector cases")
            self.assertIn("expected 23 official vector lengths", res_empty.stderr + res_empty.stdout)

            bad_path = Path(td) / "corrupt.json"
            bad_cases = [dict(c) for c in raw["cases"]]
            orig = bad_cases[0]["hash"]
            flipped = ("1" if orig[0] != "1" else "0") + orig[1:]
            bad_cases[0]["hash"] = flipped
            bad_path.write_text(json.dumps(dict(raw, cases=bad_cases)), encoding="utf-8")
            res_bad = run_check(SPEC_DIR, vectors=bad_path)
            self.assertNotEqual(res_bad.returncode, 0, "Tests.lean must reject corrupted digest")
            self.assertIn("MISMATCH", res_bad.stderr + res_bad.stdout)


if __name__ == "__main__":
    unittest.main()
