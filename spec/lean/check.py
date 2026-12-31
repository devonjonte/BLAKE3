#!/usr/bin/env python3
"""Verify the standalone `blake3-servil-core` Lean 4 API specification.

Compiles `c2sp/BLAKE3/Blake3.lean`, `Blake3ServilCore.lean`, and `Theorems.lean`
with `lean -DwarningAsError=true`, replays every module with external `leanchecker`,
enforces strict standard axioms `[propext, Classical.choice, Quot.sound]`, and
executes `Tests.lean` against `test_vectors/test_vectors.json`.
"""
from __future__ import annotations

import argparse
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

SPEC_DIR = Path(__file__).resolve().parent
REPO_ROOT = SPEC_DIR.parents[1]
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
MIN_CLAIMS = 26


def is_ci() -> bool:
    return os.environ.get("CI") == "true" or os.environ.get("BLAKE3_CI") == "1"


def find_bin(env_var: str, fallback_name: str, lean_dir: Path | None = None, required: bool = True) -> str | None:
    override = os.environ.get(env_var)
    if override:
        p = Path(override)
        if p.is_file():
            return str(p)
        if required:
            raise SystemExit(f"ERROR: {env_var}={override!r} does not exist")
        return None
    if lean_dir is not None:
        sibling = lean_dir / fallback_name
        if sibling.is_file():
            return str(sibling)
    cached = Path.home() / ".cache" / "blake3-servil-api-verify" / "lean-4.36.0" / "bin" / fallback_name
    if cached.is_file():
        return str(cached)
    found = shutil.which(fallback_name)
    if found:
        return found
    if required:
        raise SystemExit(f"ERROR: could not locate {fallback_name} (set {env_var} or install Lean 4.36.0)")
    return None


def parse_expected_claims(axiom_check_path: Path) -> list[str]:
    """Parse exact `#print axioms <name>` claim inventory from `AxiomCheck.lean`.

    Rejects duplicate claims, empty inventories, or unexpected directives so no
    theorem can be silently omitted or doubled.
    """
    claims: list[str] = []
    seen: set[str] = set()
    in_block_comment = False
    for lineno, raw in enumerate(axiom_check_path.read_text(encoding="utf-8").splitlines(), start=1):
        line = raw.strip()
        if in_block_comment:
            if "-/" in line:
                in_block_comment = False
            continue
        if not line or line.startswith("--"):
            continue
        if line.startswith("/-"):
            if "-/" not in line[2:]:
                in_block_comment = True
            continue
        if line.startswith("import "):
            continue
        m = re.match(r"^#print axioms\s+([A-Za-z0-9_.'-]+)\s*$", line)
        if not m:
            raise SystemExit(f"ERROR: {axiom_check_path.name}:{lineno}: unexpected line in axiom inventory: {raw!r}")
        name = m.group(1)
        if name in seen:
            raise SystemExit(f"ERROR: {axiom_check_path.name}:{lineno}: duplicate axiom claim {name!r}")
        seen.add(name)
        claims.append(name)
    if len(claims) < MIN_CLAIMS:
        raise SystemExit(f"ERROR: {axiom_check_path.name}: expected >= {MIN_CLAIMS} claims, found {len(claims)}")
    return claims


def parse_axiom_output(ax_out: str, expected_claims: list[str]) -> None:
    """Verify `lean AxiomCheck.lean` output matches `expected_claims` 1-to-1 with strict axioms."""
    expected_set = set(expected_claims)
    seen: set[str] = set()
    for lineno, raw in enumerate(ax_out.splitlines(), start=1):
        line = raw.strip()
        if not line:
            continue
        m_dep = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", line)
        m_none = re.match(r"^'([^']+)' does not depend on any axioms$", line)
        if m_dep:
            thm = m_dep.group(1)
            axs = {a.strip() for a in m_dep.group(2).split(",") if a.strip()}
            bad = axs - ALLOWED_AXIOMS
            if bad:
                raise SystemExit(f"ERROR: {thm} uses disallowed axioms: {sorted(bad)}")
        elif m_none:
            thm = m_none.group(1)
        else:
            raise SystemExit(f"ERROR: AxiomCheck.lean output line {lineno} unrecognized: {raw!r}")
        if thm in seen:
            raise SystemExit(f"ERROR: duplicate axiom report for {thm!r}")
        if thm not in expected_set:
            raise SystemExit(f"ERROR: unexpected theorem in axiom output: {thm!r}")
        seen.add(thm)
    missing = [c for c in expected_claims if c not in seen]
    if missing:
        raise SystemExit(f"ERROR: missing axiom reports for {len(missing)} claim(s): {missing}")


def run(cmd: list[str], cwd: Path, env: dict[str, str]) -> str:
    proc = subprocess.run(cmd, cwd=cwd, env=env, text=True, capture_output=True)
    if proc.returncode != 0:
        sys.stderr.write(f"FAILED ({proc.returncode}): {' '.join(cmd)}\n")
        if proc.stdout:
            sys.stderr.write(proc.stdout)
        if proc.stderr:
            sys.stderr.write(proc.stderr)
        raise SystemExit(proc.returncode)
    return proc.stdout


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--spec-dir", type=Path, default=SPEC_DIR, help="directory containing Blake3ServilCore.lean et al.")
    ap.add_argument("--vectors", type=Path, default=REPO_ROOT / "test_vectors" / "test_vectors.json", help="path to test_vectors.json")
    ap.add_argument(
        "--allow-missing-replay",
        action="store_true",
        help="local dev only (forbidden when CI=true or BLAKE3_CI=1): skip leanexport/leanchecker-paranoid if absent",
    )
    args = ap.parse_args(argv)

    if args.allow_missing_replay and is_ci():
        raise SystemExit("ERROR: --allow-missing-replay is forbidden in CI")

    spec_dir = args.spec_dir.resolve()
    vectors_path = args.vectors.resolve()
    lean = find_bin("LEAN_BIN", "lean")
    assert lean is not None
    lean_dir = Path(lean).resolve().parent
    leanchecker = find_bin("LEANCHECKER_BIN", "leanchecker", lean_dir=lean_dir)
    assert leanchecker is not None

    replay_required = not args.allow_missing_replay
    leanexport = find_bin("LEANEXPORT_BIN", "leanexport", lean_dir=lean_dir, required=replay_required)
    paranoid = find_bin("LEANCHECKER_PARANOID_BIN", "leanchecker-paranoid", lean_dir=lean_dir, required=replay_required)

    expected_claims = parse_expected_claims(spec_dir / "AxiomCheck.lean")

    with tempfile.TemporaryDirectory(prefix="blake3-servil-spec-") as td:
        work = Path(td)
        shutil.copy2(REPO_ROOT / "c2sp" / "BLAKE3" / "Blake3.lean", work / "Blake3.lean")
        for name in ("Blake3ServilCore.lean", "Theorems.lean", "AxiomCheck.lean", "Tests.lean"):
            shutil.copy2(spec_dir / name, work / name)

        env = os.environ.copy()
        env["LEAN_PATH"] = str(work)
        env["PATH"] = f"{lean_dir}{os.pathsep}{env.get('PATH', '')}"

        for mod in ("Blake3", "Blake3ServilCore", "Theorems"):
            print(f"=== Building {mod}.lean ===")
            run([lean, "-DwarningAsError=true", "-o", f"{mod}.olean", f"{mod}.lean"], work, env)
            print(f"=== Checking {mod} with leanchecker ===")
            run([leanchecker, mod], work, env)

        print(f"=== Checking exact axiom inventory ({len(expected_claims)} claims in AxiomCheck.lean) ===")
        ax_out = run([lean, "-DwarningAsError=true", "AxiomCheck.lean"], work, env)
        parse_axiom_output(ax_out, expected_claims)
        print(f"PASS: exact {len(expected_claims)}/{len(expected_claims)} claims depend ONLY on {sorted(ALLOWED_AXIOMS)}")

        if leanexport and paranoid:
            print(f"=== Exporting {len(expected_claims)} theorems & replaying via leanchecker-paranoid ===")
            exp_path = work / "Theorems.export"
            with open(exp_path, "wb") as out_f:
                proc = subprocess.run(
                    [leanexport, "Theorems", "--", *expected_claims],
                    cwd=work,
                    env=env,
                    stdout=out_f,
                    stderr=subprocess.PIPE,
                )
                if proc.returncode != 0:
                    sys.stderr.write(proc.stderr.decode("utf-8", errors="replace"))
                    raise SystemExit(proc.returncode)
            clean_env = {k: v for k, v in env.items() if k not in ("LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT")}
            for checker_name, checker_bin in (("leanchecker", leanchecker), ("leanchecker-paranoid", paranoid)):
                msg = run([checker_bin, "--from-export", str(exp_path)], work, clean_env).strip()
                if msg != "Lean default kernel accepts the solution":
                    raise SystemExit(f"ERROR: {checker_name} unexpected output: {msg!r}")
                print(f"PASS: {checker_name} --from-export ({len(expected_claims)} claims)")
        else:
            print("WARN: skipping independent replay (--allow-missing-replay set locally)")

        print(f"=== Running Tests.lean against {vectors_path.name} ===")
        test_out = run([lean, "--run", "Tests.lean", str(vectors_path)], work, env)
        print(test_out.strip())
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
