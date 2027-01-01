#!/usr/bin/env python3
"""Enforce single-frame release stack budgets via ELF `.stack_sizes`.

Builds `blake3-servil-core` and `blake3-servil-multithreaded` (`threads/`) with
`RUSTC_BOOTSTRAP=1 RUSTFLAGS="-Z emit-stack-sizes"` into a dedicated target
subdirectory so it never invalidates the main Cargo cache, invokes
`llvm-readobj --stack-sizes --demangle --elf-output-style=JSON` over the probe
executable and both `.rlib` archives (delegating Rust v0/legacy demangling and
structured output directly to LLVM instead of hand-parsing mangled names), and
enforces the caps approved for #499:

- `blake3_servil_core`: <= 128 KiB (131,072 bytes)
- `blake3_servil_core` `Hasher` non-update methods: <= 32 KiB (32,768 bytes)
- `blake3_servil_multithreaded` (`threads/`): <= 16 KiB (16,384 bytes)
"""

from __future__ import annotations

import json
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

CAP_CORE_B3SUM = 128 * 1024  # 131,072 B
CAP_HASHER = 32 * 1024       #  32,768 B
CAP_THREADS = 16 * 1024      #  16,384 B

SHIPPED_CRATES = frozenset({"blake3_servil_core", "blake3_servil_multithreaded", "stack_budget_probe"})
EXPECTED_BUCKETS = frozenset({"core", "core::Hasher", "threads"})
EXPECTED_PROBE_WRAPPERS = (
    "probe_threads_initialize",
    "probe_core_batch_prepare",
    "probe_core_hasher_update",
    "probe_core_hasher_finalize",
    "probe_threads_update_mt",
    "probe_threads_one_shot",
    "probe_threads_pipeline_rooms",
    "probe_threads_pipeline_owned",
    "probe_threads_pipeline_batch",
    "probe_threads_pipeline_message_with",
    "probe_threads_pipeline_cancel",
)

# Strip trailing LLVM/linker clone suffixes (` (.llvm.123)`, ` (.cold)`,
# `.llvm.123`, `.cold`, `.cold.1`, `.part.0`, `.constprop.0`, `.isra.0`)
# and legacy disambiguator hashes (`::h0123456789abcdef`), iteratively.
_LLVM_DEMANGLED_SUFFIX_RE = re.compile(
    r"(?:\s*\(\.[A-Za-z0-9_.]+\)|\.(?:llvm\.\d+|cold|part|constprop|isra)(?:\.\d+)*)+$"
)
_HASH_SUFFIX_RE = re.compile(r"::h[0-9a-f]{16}$")
_IDENT_RE = re.compile(r"^[A-Za-z_][A-Za-z0-9_]*")
_SHIPPED_TOKEN_RE = re.compile(r"(?:blake3_servil_core|blake3_servil_multithreaded|stack_budget_probe)")
_DEMANGLED_SHIPPED_CRATE_RE = re.compile(
    r"\b(blake3_servil_core|blake3_servil_multithreaded|stack_budget_probe)(?:\[[0-9a-f]+\])?::([A-Za-z_][A-Za-z0-9_]*)?"
)
# Matches `blake3_servil_core::...::Hasher::method` and `<...blake3_servil_core::...::Hasher>::method`
# anywhere inside a demangled symbol (including closures/fn items nested in std/core generics).
_DEMANGLED_HASHER_METHOD_RE = re.compile(
    r"\bblake3_servil_core(?:\[[0-9a-f]+\])?(?:::[A-Za-z_][A-Za-z0-9_]*)*::Hasher>?::([A-Za-z_][A-Za-z0-9_]*)"
)


class SymbolParseError(ValueError):
    """Raised when a demangled/undemangled shipped symbol or llvm-readobj JSON cannot be parsed cleanly."""


def _strip_demangled_suffixes(sym: str) -> str:
    s = sym.strip()
    while True:
        prev = s
        s = _LLVM_DEMANGLED_SUFFIX_RE.sub("", s).strip()
        s = _HASH_SUFFIX_RE.sub("", s).strip()
        if s == prev:
            return s


def _find_matching_angle(s: str, start: int = 0) -> int | None:
    depth = 0
    for i in range(start, len(s)):
        ch = s[i]
        if ch == "<":
            depth += 1
        elif ch == ">":
            if i > 0 and s[i - 1] == "-":
                continue
            depth -= 1
            if depth == 0:
                return i
    return None


def _split_top_level_as(inner: str) -> tuple[str, str | None]:
    angle = paren = brace = bracket = 0
    for i, ch in enumerate(inner):
        if ch == "<":
            angle += 1
        elif ch == ">":
            if not (i > 0 and inner[i - 1] == "-"):
                angle = max(0, angle - 1)
        elif ch == "(":
            paren += 1
        elif ch == ")":
            paren = max(0, paren - 1)
        elif ch == "{":
            brace += 1
        elif ch == "}":
            brace = max(0, brace - 1)
        elif ch == "[":
            bracket += 1
        elif ch == "]":
            bracket = max(0, bracket - 1)
        elif angle == paren == brace == bracket == 0 and inner.startswith(" as ", i):
            return inner[:i].strip(), inner[i + 4 :].strip()
    return inner.strip(), None


def _strip_generics(path: str) -> str:
    out: list[str] = []
    depth = 0
    for i, ch in enumerate(path):
        if ch == "<":
            depth += 1
        elif ch == ">":
            if i > 0 and path[i - 1] == "-":
                if depth == 0:
                    out.append(ch)
                continue
            depth = max(0, depth - 1)
        elif depth == 0:
            out.append(ch)
    return "".join(out)


def _strip_crate_disambiguator(name: str) -> str:
    """Strip GNU `c++filt` / LLVM crate hash suffixes like `blake3_servil_core[4edb22372a9d6ceb]`."""
    return re.sub(r"\[[0-9a-f]+\]$", "", name)


def _strip_leading_refs(path: str) -> str:
    s = path.strip()
    while s.startswith("&"):
        s = s[1:].lstrip()
        if s.startswith("mut "):
            s = s[4:].lstrip()
    return s


def _leading_crate(path: str) -> str | None:
    s = _strip_leading_refs(path)
    if s.startswith("<"):
        close = _find_matching_angle(s)
        if close is None:
            return None
        recv, trait = _split_top_level_as(s[1:close])
        c = _leading_crate(recv)
        if c in SHIPPED_CRATES:
            return c
        if trait is not None:
            ct = _leading_crate(trait)
            if ct in SHIPPED_CRATES:
                return ct
        return c
    m = _IDENT_RE.match(s)
    if not m:
        return None
    name = m.group(0)
    rest = s[m.end() :]
    if rest.startswith("["):
        end_br = rest.find("]")
        if end_br != -1:
            rest = rest[end_br + 1 :]
    if rest.startswith("::") or rest == "":
        return name
    return None


def _first_segment(tail: str) -> str:
    s = tail.lstrip(":").strip()
    s = _strip_generics(s)
    return s.split("::", 1)[0] if s else ""


def _bucket_for(owner_crate: str | None, receiver: str, method: str) -> tuple[str, int] | None:
    if owner_crate == "blake3_servil_core":
        if receiver == "Hasher" and not (method == "update" or method.startswith("update_")):
            return ("core::Hasher", CAP_HASHER)
        return ("core", CAP_CORE_B3SUM)
    if owner_crate == "blake3_servil_multithreaded":
        return ("threads", CAP_THREADS)
    if owner_crate == "stack_budget_probe":
        if method.startswith("probe_threads_"):
            return ("threads", CAP_THREADS)
        if method.startswith("probe_core_hasher_finalize"):
            return ("core::Hasher", CAP_HASHER)
        if method.startswith("probe_core_"):
            return ("core", CAP_CORE_B3SUM)
        return None
    return None


def _tightest_bucket(candidates: list[tuple[str, int]]) -> tuple[str, int] | None:
    if not candidates:
        return None
    return min(candidates, key=lambda item: (item[1], item[0]))


def classify_symbol(sym: str) -> tuple[str, int] | None:
    """Return `(bucket_name, cap_bytes)` for a demangled symbol from `llvm-readobj --demangle`, or None.

    Selects the tightest applicable shipped cap across direct receivers, traits,
    inlined generics, and nested `Hasher` methods/closures so looser caps never
    mask tighter ones. Raises `SymbolParseError` if a symbol mentioning one of
    our shipped crates remained mangled (`_R...` / `_ZN...`) or has unbalanced
    angle brackets (fail-closed).
    """
    raw = sym.strip()
    if not raw:
        return None
    if raw.startswith(("_R", "_ZN")):
        if _SHIPPED_TOKEN_RE.search(raw):
            raise SymbolParseError(f"undemangled shipped symbol (expected llvm-readobj --demangle): {raw}")
        return None

    s = _strip_demangled_suffixes(raw)
    if not s:
        return None

    candidates: list[tuple[str, int]] = []
    receiver = ""
    method = ""
    owner_crate: str | None = None

    if s.startswith("<"):
        close = _find_matching_angle(s)
        if close is None:
            if _SHIPPED_TOKEN_RE.search(s):
                raise SymbolParseError(f"unbalanced '<' in shipped symbol: {s}")
            return None
        inner = s[1:close]
        tail = s[close + 1 :]
        recv, trait = _split_top_level_as(inner)
        method = _first_segment(tail)
        recv_crate = _leading_crate(recv)
        if recv_crate in SHIPPED_CRATES:
            owner_crate = recv_crate
            recv_clean = _strip_leading_refs(_strip_generics(recv))
            receiver = _strip_crate_disambiguator(recv_clean.split("::")[-1]) if recv_clean else ""
            b = _bucket_for(owner_crate, receiver, method)
            if b is not None:
                candidates.append(b)
        if trait is not None:
            trait_crate = _leading_crate(trait)
            if trait_crate in SHIPPED_CRATES:
                b = _bucket_for(trait_crate, "", method)
                if b is not None:
                    candidates.append(b)
    else:
        owner_crate = _leading_crate(s)
        if owner_crate in SHIPPED_CRATES:
            segs = [_strip_crate_disambiguator(seg) for seg in _strip_generics(s).split("::") if seg]
            if owner_crate == "stack_budget_probe":
                method = next(
                    (seg for seg in segs[1:] if seg.startswith(("probe_threads_", "probe_core_"))),
                    segs[-1] if segs else "",
                )
            elif "Hasher" in segs:
                h_idx = segs.index("Hasher")
                if h_idx + 1 < len(segs):
                    receiver = "Hasher"
                    method = segs[h_idx + 1]
            elif segs:
                method = segs[-1]
            b = _bucket_for(owner_crate, receiver, method)
            if b is not None:
                candidates.append(b)

    # Catch nested `Hasher` non-update methods/closures anywhere inside std/core
    # generics or blanket impls (e.g. `FnOnce::call_once::<<...::Hasher>::finalize::{closure#0}>`).
    for m in _DEMANGLED_HASHER_METHOD_RE.finditer(s):
        b = _bucket_for("blake3_servil_core", "Hasher", m.group(1))
        if b is not None:
            candidates.append(b)

    # Budget std/core/alloc generics and blanket impls instantiated over any shipped
    # type, closure, or fn item under the tightest shipped cap named in the symbol.
    for m in _DEMANGLED_SHIPPED_CRATE_RE.finditer(s):
        b = _bucket_for(m.group(1), "", m.group(2) or "")
        if b is not None:
            candidates.append(b)
    return _tightest_bucket(candidates)


def parse_llvm_readobj_stack_sizes_json(text: str) -> list[tuple[int, str]]:
    """Parse `llvm-readobj --stack-sizes --demangle --elf-output-style=JSON` output, fail-closed."""
    try:
        objects = json.loads(text)
    except json.JSONDecodeError as exc:
        raise SymbolParseError(f"invalid llvm-readobj JSON: {exc}") from exc
    if not isinstance(objects, list):
        raise SymbolParseError(f"expected top-level JSON list from llvm-readobj, got {type(objects).__name__}")
    entries: list[tuple[int, str]] = []
    for obj in objects:
        if not isinstance(obj, dict):
            raise SymbolParseError(f"expected JSON object in llvm-readobj list, got {type(obj).__name__}")
        stack_sizes = obj.get("StackSizes")
        if stack_sizes is None:
            continue
        if not isinstance(stack_sizes, list):
            raise SymbolParseError(f"expected StackSizes list, got {type(stack_sizes).__name__}")
        for item in stack_sizes:
            if not isinstance(item, dict) or not isinstance(item.get("Entry"), dict):
                raise SymbolParseError(f"malformed StackSizes item: {item!r}")
            entry = item["Entry"]
            size = entry.get("Size")
            funcs = entry.get("Functions")
            if not isinstance(size, int) or isinstance(size, bool) or size < 0 or not isinstance(funcs, list):
                raise SymbolParseError(f"malformed StackSizes entry: {entry!r}")
            for fn in funcs:
                if not isinstance(fn, str):
                    raise SymbolParseError(f"non-string function name in StackSizes entry: {fn!r}")
                if fn.strip():
                    entries.append((size, fn.strip()))
    return entries


def check_entries(
    entries: list[tuple[int, str]],
) -> tuple[dict[str, tuple[int, str]], list[str], int]:
    """Return `(max_by_bucket, violation_messages, budgeted_count)`."""
    max_by_bucket: dict[str, tuple[int, str]] = {}
    violations: list[str] = []
    budgeted = 0
    for size, sym in entries:
        cls = classify_symbol(sym)
        if cls is None:
            continue
        budgeted += 1
        bucket, cap = cls
        prev = max_by_bucket.get(bucket)
        if prev is None or size > prev[0]:
            max_by_bucket[bucket] = (size, sym)
        if size > cap:
            violations.append(f"{bucket}: {size} B > {cap} B cap in {sym}")
    return max_by_bucket, violations, budgeted


def _direct_probe_wrapper(sym: str) -> str | None:
    """Return the `stack_budget_probe` wrapper function name when `sym` is the
    wrapper's own direct symbol (not a nested closure or std/core generic
    instantiated over a closure)."""
    raw = sym.strip()
    if not raw or raw.startswith(("_R", "_ZN")):
        return None
    s = _strip_demangled_suffixes(raw)
    if not s or s.startswith("<"):
        return None
    segs = [_strip_crate_disambiguator(seg) for seg in _strip_generics(s).split("::") if seg]
    if len(segs) == 2 and segs[0] == "stack_budget_probe" and _bucket_for("stack_budget_probe", "", segs[1]) is not None:
        return segs[1]
    return None


def evaluate_stack_sizes(
    text: str,
    required_wrappers: tuple[str, ...] = (),
) -> tuple[int, str, list[str]]:
    """Parse and evaluate `llvm-readobj --stack-sizes --demangle --elf-output-style=JSON` output."""
    try:
        entries = parse_llvm_readobj_stack_sizes_json(text)
    except SymbolParseError as exc:
        return 1, f"stack_budget: failed to parse stack sizes: {exc}", []
    if not entries:
        return 1, "stack_budget: no .stack_sizes entries found in binary", []

    try:
        max_by_bucket, violations, budgeted = check_entries(entries)
    except SymbolParseError as exc:
        return 1, f"stack_budget: failed to parse shipped symbol: {exc}", []

    missing = sorted(EXPECTED_BUCKETS - set(max_by_bucket))
    if missing:
        return (
            1,
            f"stack_budget: expected shipped buckets missing from .stack_sizes: {', '.join(missing)}",
            [],
        )

    if required_wrappers:
        direct_wrappers = {
            w for _, sym in entries if (w := _direct_probe_wrapper(sym)) is not None
        }
        missing_wrappers = [w for w in required_wrappers if w not in direct_wrappers]
        if missing_wrappers:
            return (
                1,
                f"stack_budget: required probe wrappers missing from budgeted .stack_sizes: {', '.join(missing_wrappers)}",
                [],
            )

    summary = ", ".join(
        f"{bucket}={sz}B" for bucket, (sz, _) in sorted(max_by_bucket.items())
    )
    if violations:
        return (
            1,
            f"stack_budget: FAILED ({len(violations)} violation(s); {budgeted}/{len(entries)} symbols budgeted; max: {summary})",
            violations,
        )

    return (
        0,
        f"stack_budget: OK ({budgeted}/{len(entries)} symbols budgeted; max: {summary})",
        [],
    )


def collect_build_artifacts(cargo_json_stdout: str) -> list[Path]:
    """Extract the exact object files produced by the current Cargo build from
    `cargo build --message-format=json`: the linked `stack_budget_probe`
    executable plus the `blake3-servil-core` and `blake3-servil-multithreaded`
    `.rlib` archives."""
    probe_exe: Path | None = None
    rlibs: dict[str, Path] = {}
    for line in cargo_json_stdout.splitlines():
        if not line.startswith("{"):
            continue
        try:
            msg = json.loads(line)
        except json.JSONDecodeError:
            continue
        if msg.get("reason") != "compiler-artifact":
            continue
        target = msg.get("target") or {}
        name = target.get("name", "")
        kinds = set(target.get("kind") or [])
        if name == "stack_budget_probe" and "example" in kinds and msg.get("executable"):
            probe_exe = Path(msg["executable"])
        elif name in ("blake3_servil_core", "blake3_servil_multithreaded") and "lib" in kinds:
            for fn in msg.get("filenames") or []:
                if fn.endswith(".rlib"):
                    rlibs[name] = Path(fn)
    artifacts: list[Path] = []
    if probe_exe is not None:
        artifacts.append(probe_exe)
    for key in ("blake3_servil_core", "blake3_servil_multithreaded"):
        if key in rlibs:
            artifacts.append(rlibs[key])
    return artifacts


def main() -> int:
    readobj = shutil.which("llvm-readobj")
    if not readobj:
        print("stack_budget: llvm-readobj not found in PATH", file=sys.stderr)
        return 1

    repo = Path(__file__).resolve().parent.parent
    base_target = Path(os.environ.get("CARGO_TARGET_DIR", str(repo / "target")))
    stack_target = base_target / "stack-budget"

    env = os.environ.copy()
    env["RUSTC_BOOTSTRAP"] = "1"
    existing_flags = env.get("RUSTFLAGS", "").strip()
    env["RUSTFLAGS"] = f"{existing_flags} -Z emit-stack-sizes".strip()
    env["CARGO_TARGET_DIR"] = str(stack_target)

    build = subprocess.run(
        [
            "sh",
            str(repo / "tools" / "ci-locked.sh"),
            "build",
            "--quiet",
            "--release",
            "-p",
            "blake3-servil-multithreaded",
            "--example",
            "stack_budget_probe",
            "--message-format=json",
        ],
        cwd=repo,
        env=env,
        capture_output=True,
        text=True,
    )
    if build.returncode != 0:
        sys.stderr.write(build.stderr)
        return build.returncode

    artifacts = collect_build_artifacts(build.stdout)
    if len(artifacts) != 3:
        print(
            f"stack_budget: expected stack_budget_probe executable plus core and threads rlibs from Cargo JSON, found {artifacts}",
            file=sys.stderr,
        )
        return 1
    proc = subprocess.run(
        [readobj, "--stack-sizes", "--demangle", "--elf-output-style=JSON", *(str(p) for p in artifacts)],
        capture_output=True,
        text=True,
        check=True,
    )
    code, headline, details = evaluate_stack_sizes(
        proc.stdout,
        required_wrappers=EXPECTED_PROBE_WRAPPERS,
    )
    stream = sys.stdout if code == 0 else sys.stderr
    print(headline, file=stream)
    for line in details:
        print(f"  {line}", file=stream)
    return code


if __name__ == "__main__":
    raise SystemExit(main())
