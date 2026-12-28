#!/usr/bin/env python3
"""Compiler-resolved MIR Drop audit for `blake3-servil-core`.

Enforces the crash-only policy across every supported `(target_arch, target_os, MVE)`
configuration accepted by `build/target.rs`: compiles `blake3-servil-core --release --lib`
with `--emit=mir` in an isolated target directory per configuration and verifies
(fail-closed, without relying on Python `assert`) that the emitted MIR contains
only the two reviewed non-recovery `Drop` implementations (`Sme2Turn` and `Failed`).

Usage:
    python3 -I -B tools/verify/check_mir_drops.py --group standard [--install-targets]
    python3 -I -B tools/verify/check_mir_drops.py --group build-std [--install-targets]
"""
from __future__ import annotations

import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

REPO = Path(__file__).resolve().parents[2]

ALLOWED_MIR_DROPS: tuple[tuple[str, str], ...] = (
    ("src/platform.rs", "Sme2Turn"),
    ("src/self_test.rs", "Failed"),
)

# Each entry: `(rust_target, extra_rustflags, (arch, os, cortex_m_mve))`.
# Together `STANDARD_SPECS + BUILD_STD_SPECS` cover all 18 `(arch, os, MVE)`
# combinations accepted by `build/target.rs`.
STANDARD_SPECS: tuple[tuple[str, str, tuple[str, str, bool]], ...] = (
    ("x86_64-unknown-linux-gnu", "", ("x86_64", "linux", False)),
    ("x86_64-apple-darwin", "", ("x86_64", "macos", False)),
    ("x86_64-pc-windows-msvc", "", ("x86_64", "windows", False)),
    ("x86_64-unknown-none", "", ("x86_64", "none", False)),
    ("x86_64-unknown-freebsd", "", ("x86_64", "freebsd", False)),
    ("x86_64-unknown-netbsd", "", ("x86_64", "netbsd", False)),
    ("aarch64-unknown-linux-gnu", "", ("aarch64", "linux", False)),
    ("aarch64-apple-darwin", "", ("aarch64", "macos", False)),
    ("aarch64-pc-windows-msvc", "", ("aarch64", "windows", False)),
    ("aarch64-unknown-none", "", ("aarch64", "none", False)),
    ("riscv64gc-unknown-linux-gnu", "", ("riscv64", "linux", False)),
    ("riscv64imac-unknown-none-elf", "", ("riscv64", "none", False)),
    ("thumbv8m.main-none-eabihf", "", ("arm", "none", False)),
    ("thumbv8m.main-none-eabihf", "-C target-cpu=cortex-m55", ("arm", "none", True)),
)

BUILD_STD_SPECS: tuple[tuple[str, str, tuple[str, str, bool]], ...] = (
    ("x86_64-unknown-openbsd", "", ("x86_64", "openbsd", False)),
    ("aarch64-unknown-freebsd", "", ("aarch64", "freebsd", False)),
    ("aarch64-unknown-openbsd", "", ("aarch64", "openbsd", False)),
    ("aarch64-unknown-netbsd", "", ("aarch64", "netbsd", False)),
)

_RAW_DROP_HEADER_RE = re.compile(r"^fn\s+([^\n]*::drop\b[^\n]*)\{$", re.M)
_EXACT_DROP_HEADER_RE = re.compile(
    r"^(?:[A-Za-z0-9_:]+::)?<impl at ([^:]+):\d+:\d+: \d+:\d+>::drop\(_1: &mut ([^)]+)\) -> \(\)\s*$"
)


def check_mir_drop_impls(mir: str, *, context: str = "") -> list[tuple[str, str]]:
    """Fail-closed compiler-resolved MIR check (safe even under `python3 -O`).

    Matches every `fn ...::drop(` header in rustc `--emit=mir` output — including
    crate-root `<impl at src/lib.rs:...>::drop`, module-nested impls, generic
    impls, aliased/Unicode/macro-generated impls, and unexpected signatures —
    and raises `RuntimeError` unless the exact sorted set equals `ALLOWED_MIR_DROPS`.
    """
    prefix = f"{context}: " if context else ""
    raw_headers = _RAW_DROP_HEADER_RE.findall(mir)
    parsed: list[tuple[str, str]] = []
    for hdr in raw_headers:
        m = _EXACT_DROP_HEADER_RE.match(hdr)
        if m is None:
            raise RuntimeError(f"{prefix}unrecognized compiler-resolved MIR drop header (fail-closed): {hdr!r}")
        parsed.append((m.group(1), m.group(2)))
    parsed.sort()
    expected = list(ALLOWED_MIR_DROPS)
    if parsed != expected:
        raise RuntimeError(f"{prefix}unexpected compiler-resolved MIR Drop impls: {parsed} != {expected}")
    return parsed


def build_rustc_mir_cmd(target: str, *, build_std: bool) -> list[str]:
    cmd = ["sh", "tools/ci-locked.sh", "rustc"]
    if build_std:
        cmd.append("-Zbuild-std=core")
    cmd.extend(["-p", "blake3-servil-core", "--release", "--lib", "--target", target, "--", "--emit=mir"])
    return cmd


def run_audit(
    specs: tuple[tuple[str, str, tuple[str, str, bool]], ...],
    *,
    build_std: bool,
    install_targets: bool = False,
    repo: Path = REPO,
    runner=subprocess.run,
) -> list[tuple[str, str, list[tuple[str, str]]]]:
    """Compile each `(target, extra_rustflags, ...)` spec with `--emit=mir` and
    verify its MIR Drop impls fail-closed."""
    if not specs:
        raise RuntimeError("refusing to run MIR Drop audit with empty spec list")
    if install_targets:
        if build_std:
            runner(["rustup", "component", "add", "rust-src"], cwd=repo, check=True)
        else:
            unique_targets = list(dict.fromkeys(t for t, _, _ in specs))
            runner(["rustup", "target", "add", *unique_targets], cwd=repo, check=True)

    results: list[tuple[str, str, list[tuple[str, str]]]] = []
    with tempfile.TemporaryDirectory(prefix="blake3-mir-audit-") as td:
        tmp_root = Path(td)
        for idx, (target, extra_flags, _) in enumerate(specs):
            out_dir = tmp_root / str(idx)
            env = {k: v for k, v in os.environ.items() if k != "CARGO_ENCODED_RUSTFLAGS"}
            env["CARGO_TARGET_DIR"] = str(out_dir)
            env["RUSTFLAGS"] = f"-D warnings {extra_flags}".strip()
            cmd = build_rustc_mir_cmd(target, build_std=build_std)
            runner(cmd, cwd=repo, env=env, check=True)
            rel_dir = out_dir / target / "release"
            matches = sorted(rel_dir.rglob("blake3_servil_core*.mir")) if rel_dir.is_dir() else []
            label = f"{target}{(' ' + extra_flags) if extra_flags else ''}"
            if len(matches) != 1:
                raise RuntimeError(f"{label}: expected exactly 1 MIR file under {rel_dir}, found {len(matches)}")
            drops = check_mir_drop_impls(matches[0].read_text(), context=label)
            results.append((target, extra_flags, drops))
            shutil.rmtree(out_dir, ignore_errors=True)
    return results


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description="Compiler-resolved MIR Drop audit for blake3-servil-core")
    ap.add_argument("--group", choices=("standard", "build-std", "all"), required=True)
    ap.add_argument("--install-targets", action="store_true")
    args = ap.parse_args(argv)
    if args.group in ("standard", "all"):
        res = run_audit(STANDARD_SPECS, build_std=False, install_targets=args.install_targets)
        print(f"[mir-drops] PASS standard ({len(res)}/{len(STANDARD_SPECS)} configs)")
    if args.group in ("build-std", "all"):
        res = run_audit(BUILD_STD_SPECS, build_std=True, install_targets=args.install_targets)
        print(f"[mir-drops] PASS build-std ({len(res)}/{len(BUILD_STD_SPECS)} configs)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
