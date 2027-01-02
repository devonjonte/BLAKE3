"""Shared driver infrastructure for the Rust-to-C2SP Lean 4 API proof suites.

Eliminates duplicated subprocess, workspace-staging, toolchain-pin, axiom-check,
Lean-compilation, certificate-replay, and CLI boilerplate across `*_check.py`
drivers while enforcing uniform fail-closed hardening (disjoint output dirs,
non-clobbering `mkdir(exist_ok=False)`, offline Cargo, strict duplicate/extra
`#print axioms` rejection, and `if not __debug__` guards).
"""
from __future__ import annotations

from dataclasses import dataclass
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time
from typing import Callable

if not __debug__:
    raise SystemExit('Proof checks require Python assertions; do not use -O')

ROOT = Path(__file__).resolve().parents[3]
API = ROOT / 'tools' / 'verify' / 'api'
if str(API) not in sys.path:
    sys.path.insert(0, str(API))
import certificate  # noqa: E402
import proc  # noqa: E402

RUST = '739adecd444342128b4ef32cbbd8352856cb1651'
CHARON = '0.1.341'
AENEAS = 'nightly-2026.12.12-b89ab1e'
LEAN = '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9'
SPEC_SHA256 = 'ef233d0586e1ba85ea3634be9fefb6721937504579ec50d73b47f300d092fd65'

_AXIOM_IDENT = r"[A-Za-z_][A-Za-z0-9_.']*"
_AXIOM_DEP_RE = re.compile(rf"^'([^']+)' depends on axioms: \[({_AXIOM_IDENT}(?:, {_AXIOM_IDENT})*)\]$")
_AXIOM_NONE_RE = re.compile(r"^'([^']+)' does not depend on any axioms$")


def run(cmd, *, cwd=None, env=None, out=None, timeout=180):
    p = proc.run_bounded(
        cmd,
        timeout=timeout,
        cwd=cwd,
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        text=True,
    )
    if out is not None:
        Path(out).write_text(p.stdout)
    if p.returncode != 0:
        sys.stderr.write(p.stdout)
        raise SystemExit(p.returncode)
    return p.stdout


def stage_workspace(src_root: Path, dst: Path) -> Path:
    shutil.copytree(
        src_root,
        dst,
        symlinks=True,
        ignore=shutil.ignore_patterns('.git', 'target', '.lake', '__pycache__', 'tmp'),
    )
    shutil.copy2(src_root / 'tools' / 'release' / 'Cargo.lock', dst / 'Cargo.lock')
    return dst


def pinned(env: dict, aeb: Path, leanbin: Path) -> None:
    assert f'commit-hash: {RUST}' in run(['rustc', '-vV'], env=env)
    assert CHARON in run(['charon', 'version'], env=env)
    assert AENEAS in run(['aeneas', '-version'], env=env)
    assert LEAN in run([str(leanbin / 'lean'), '--version'], env=env)
    spec = ROOT / 'c2sp' / 'BLAKE3' / 'Blake3.lean'
    assert sha256(spec.read_bytes()).hexdigest() == SPEC_SHA256, 'c2sp/BLAKE3/Blake3.lean pin mismatch'
    assert (aeb / '.lake/build/lib/lean/Aeneas.olean').is_file()


def ensure_disjoint_from_root(path: Path) -> Path:
    cand = path.resolve()
    root = ROOT.resolve()
    msg = f'work directory {cand} must be outside repository root {root} (disjoint from repository root)'
    if cand == root or cand.is_relative_to(root) or root.is_relative_to(cand):
        raise SystemExit(msg)
    # Also guard case-insensitive aliases (e.g. macOS APFS) via samefile on nearest existing ancestor.
    cur = cand
    while not cur.exists() and cur.parent != cur:
        cur = cur.parent
    if cur.exists():
        for anc in (cur, *cur.parents):
            if anc.samefile(root):
                raise SystemExit(msg)
        if cur == cand:
            for ranc in (root, *root.parents):
                if cur.samefile(ranc):
                    raise SystemExit(msg)
    return cand


def validate_target(target: str, supported: tuple[str, ...] | None) -> str:
    if supported is not None and target not in supported:
        raise SystemExit(
            f'unsupported target {target!r} (supported: {", ".join(supported)})'
        )
    return target


def _join_axiom_lines(text: str) -> list[str]:
    records: list[str] = []
    for raw_ln in text.splitlines():
        if not raw_ln.strip():
            continue
        if (
            raw_ln.startswith(' ')
            and records
            and 'depends on axioms: [' in records[-1]
            and not records[-1].endswith(']')
        ):
            records[-1] = records[-1] + ' ' + raw_ln.strip()
        else:
            records.append(raw_ln.strip())
    return records


def check_axioms(text: str, claims) -> dict[str, list[str]]:
    assert claims, 'check_axioms requires non-empty claims'
    claim_set = set(claims)
    assert len(claim_set) == len(claims), 'duplicate entries in claims manifest'
    seen: dict[str, set[str]] = {}
    for ln in _join_axiom_lines(text):
        m_dep = _AXIOM_DEP_RE.match(ln)
        m_none = _AXIOM_NONE_RE.match(ln)
        if m_dep:
            name = m_dep.group(1)
            assert name in claim_set, f'unexpected #print axioms target: {name}'
            assert name not in seen, f'duplicate #print axioms for: {name}'
            ax_list = m_dep.group(2).split(', ')
            assert len(ax_list) == len(set(ax_list)), f'duplicate axiom in #print axioms list for {name}: {ln!r}'
            seen[name] = set(ax_list)
        elif m_none:
            name = m_none.group(1)
            assert name in claim_set, f'unexpected #print axioms target: {name}'
            assert name not in seen, f'duplicate #print axioms for: {name}'
            seen[name] = set()
        elif 'axiom' in ln.lower() or any(c in ln for c in claim_set):
            raise AssertionError(f'malformed #print axioms line: {ln!r}')
    missing = [c for c in claims if c not in seen]
    assert not missing, f'missing #print axioms for: {missing}'
    for c in claims:
        bad = seen[c] - certificate.AXIOMS
        assert not bad, f'{c} depends on non-standard axioms: {bad}'
    return {c: sorted(seen[c]) for c in claims}


def lean_path_env(env: dict, obj_dir: Path, aeb: Path) -> dict:
    libs = [str(obj_dir), str(aeb / '.lake/build/lib/lean')]
    for pkg in sorted((aeb / '.lake/packages').iterdir()):
        lib = pkg / '.lake/build/lib/lean'
        if lib.is_dir():
            libs.append(str(lib))
    return dict(env, LEAN_PATH=':'.join(libs))


def compile_lean(
    leanbin: Path,
    src: Path,
    obj: Path,
    log: Path,
    *,
    root: Path,
    l_env: dict,
    disable_name_check: bool = False,
    timeout: int = 180,
) -> str:
    cmd = [
        str(leanbin / 'lean'), '-s', '192000', '-R', str(root),
        '-Dweak.linter.concreteInstances=false',
    ]
    if disable_name_check:
        cmd.append('-Dweak.linter.style.nameCheck=false')
    cmd += ['-DwarningAsError=true', '-o', str(obj), str(src)]
    return run(cmd, env=l_env, out=log, timeout=timeout)


def extract_charon_aeneas(
    *,
    prof: str,
    target: str,
    w: Path,
    staged_src: Path,
    c_env: dict,
    ns: str,
    start_from,
    opaque,
    max_heartbeats: int = 8000000,
    max_recdepth: int = 16000,
) -> None:
    charon_cmd = [
        'charon', 'cargo', '--sysroot', 'default', '--preset=aeneas',
        '--dest-file', str(w / 'api.llbc'),
    ]
    for s in start_from:
        charon_cmd += ['--start-from', s]
    for o in opaque:
        charon_cmd += ['--opaque', o]
    charon_cmd += ['--', '--lib', '--locked', '--target', target]
    if prof == 'release':
        charon_cmd.append('--release')
    run(charon_cmd, cwd=staged_src, env=c_env, out=w / 'charon.log', timeout=180)
    run([
        'aeneas', '-backend', 'lean', '-namespace', ns, '-split-files',
        '-no-progress-bar', '-emit-json',
        '-max-heartbeats', str(max_heartbeats),
        '-max-recdepth', str(max_recdepth),
        '-print-error-emitters', '-filter-trait-methods',
        '-dest', str(w / 'raw'), str(w / 'api.llbc'),
    ], cwd=staged_src, env=c_env, out=w / 'aeneas.log', timeout=120)


@dataclass(frozen=True)
class SuiteSpec:
    name: str
    suite_dir: Path
    ns: str
    start_from: tuple[str, ...]
    opaque: tuple[str, ...]
    modules: tuple[str, ...]
    claims: tuple[str, ...]
    definitions: tuple[str, ...]
    signatures: str | None
    prepare_generated: Callable[[Path, Path, str], None] | None
    check_profile_delta: Callable[[Path, Path, dict], dict]
    api_modules: tuple[str, ...] = ('TypesExternal', 'Types', 'FunsExternal', 'Funs')
    blake3_spec: str | None = 'flat'  # None | 'flat' (obj/Blake3.olean) | 'nested' (obj/BLAKE3/Blake3.olean)
    disable_name_check: bool = False
    default_target: str = 'aarch64-apple-darwin'
    supported_targets: tuple[str, ...] | None = None
    extract_hook: Callable[[str, str, Path, Path, dict], dict | None] | None = None
    pre_run_hook: Callable[[Path], None] | None = None
    post_compile_hook: Callable[[Path, Callable[..., str]], None] | None = None
    require_out_dir_arg: bool = False
    max_heartbeats: int = 8000000
    max_recdepth: int = 16000


def verify_profile(
    spec: SuiteSpec,
    prof: str,
    target: str,
    out_dir: Path,
    staged_src: Path,
    env: dict,
    aeb: Path,
    leanbin: Path,
    *,
    replay: bool = True,
) -> dict:
    validate_target(target, spec.supported_targets)
    if prof not in ('dev', 'release'):
        raise RuntimeError(f'{spec.name}: unexpected profile {prof!r}')
    if spec.blake3_spec not in (None, 'flat', 'nested'):
        raise ValueError(f'{spec.name}: invalid blake3_spec {spec.blake3_spec!r}')
    t0 = time.monotonic()
    w = ensure_disjoint_from_root(out_dir / prof)
    w.mkdir(parents=True, exist_ok=False)
    dirs = ['raw', 'gen/Api', 'obj/Api']
    if spec.blake3_spec == 'nested':
        dirs.append('obj/BLAKE3')
    for d in dirs:
        (w / d).mkdir(parents=True, exist_ok=True)
    c_env = dict(env, CARGO_TARGET_DIR=str(out_dir / 'cargo-target'), CARGO_NET_OFFLINE='true')

    extraction = None
    if spec.extract_hook is not None:
        extraction = spec.extract_hook(prof, target, w, staged_src, c_env)
    else:
        extract_charon_aeneas(
            prof=prof,
            target=target,
            w=w,
            staged_src=staged_src,
            c_env=c_env,
            ns=spec.ns,
            start_from=spec.start_from,
            opaque=spec.opaque,
            max_heartbeats=spec.max_heartbeats,
            max_recdepth=spec.max_recdepth,
        )
        assert spec.prepare_generated is not None
        spec.prepare_generated(w / 'raw', w / 'gen' / 'Api', prof)

    l_env = lean_path_env(env, w / 'obj', aeb)

    def build(src: Path, obj: Path, log: Path, *, root: Path) -> str:
        return compile_lean(
            leanbin, src, obj, log,
            root=root, l_env=l_env,
            disable_name_check=spec.disable_name_check,
        )

    if spec.blake3_spec == 'flat':
        build(ROOT / 'c2sp' / 'BLAKE3' / 'Blake3.lean', w / 'obj' / 'Blake3.olean', w / 'Blake3.log', root=ROOT / 'c2sp' / 'BLAKE3')
    elif spec.blake3_spec == 'nested':
        build(ROOT / 'c2sp' / 'BLAKE3' / 'Blake3.lean', w / 'obj' / 'BLAKE3' / 'Blake3.olean', w / 'Blake3.log', root=ROOT / 'c2sp')

    build(API / 'Checked.lean', w / 'obj' / 'Checked.olean', w / 'Checked.log', root=API)
    for m in spec.api_modules:
        build(w / 'gen' / 'Api' / f'{m}.lean', w / 'obj' / 'Api' / f'{m}.olean', w / f'Api.{m}.log', root=w / 'gen')

    claims_out = ''
    for m in spec.modules:
        out = build(spec.suite_dir / f'{m}.lean', w / 'obj' / f'{m}.olean', w / f'{m}.log', root=spec.suite_dir)
        if m == 'Claims':
            claims_out = out

    if spec.signatures is not None:
        sig = w / 'Signatures.lean'
        sig.write_text(spec.signatures)
        build(sig, w / 'obj' / 'Signatures.olean', w / 'Signatures.log', root=w)
    if spec.post_compile_hook is not None:
        spec.post_compile_hook(w, build)

    axioms = check_axioms(claims_out, spec.claims)
    rec: dict = {
        'profile': prof,
        'target': target,
        'claims': len(spec.claims),
        'axioms': axioms,
        'seconds': round(time.monotonic() - t0, 2),
    }
    if extraction is not None:
        rec['extraction'] = extraction
    if replay:
        ndjson = w / 'proof.ndjson'
        with ndjson.open('wb') as fh:
            p = proc.run_bounded(
                [str(leanbin / 'leanexport'), 'Claims', '--', *spec.claims],
                timeout=180, env=l_env, stdout=fh, stderr=subprocess.PIPE,
            )
        if p.returncode != 0:
            sys.stderr.write(p.stderr.decode(errors='replace'))
            raise SystemExit(p.returncode)
        digest = sha256(ndjson.read_bytes()).hexdigest()
        rec['certificate'] = certificate.replay(ndjson, digest, spec.claims, spec.definitions)
    print(
        f'[{target}][{spec.name}] {prof} passed in {rec["seconds"]}s '
        f'({rec.get("certificate", {}).get("sha256", "")[:16]})',
        flush=True,
    )
    return rec


def run_main(spec: SuiteSpec, argv: list[str] | None = None) -> None:
    args = sys.argv[1:] if argv is None else argv
    if len(args) > 2 or (spec.require_out_dir_arg and not args):
        dir_arg = 'NEW_DIRECTORY' if spec.require_out_dir_arg else '[NEW_DIRECTORY]'
        raise SystemExit(f'Usage: python3 -I -B {spec.name}_check.py {dir_arg} [{spec.default_target}]')
    target = validate_target(args[1] if len(args) > 1 else spec.default_target, spec.supported_targets)
    if len(args) > 0:
        out_dir = ensure_disjoint_from_root(Path(args[0]))
        out_dir.mkdir(parents=True, exist_ok=False)
    else:
        tmp = Path(tempfile.mkdtemp(prefix=f'blake3-{spec.name}-verify-'))
        try:
            out_dir = ensure_disjoint_from_root(tmp)
        except BaseException:
            shutil.rmtree(tmp, ignore_errors=True)
            raise
    aeb = Path(os.environ['AEB']).resolve()
    leanbin = Path(os.environ['LEANBIN']).resolve()
    env = dict(os.environ)
    pinned(env, aeb, leanbin)
    staged = stage_workspace(ROOT, out_dir / 'src')
    if spec.pre_run_hook is not None:
        spec.pre_run_hook(staged)
    res = {p: verify_profile(spec, p, target, out_dir, staged, env, aeb, leanbin, replay=True) for p in ('dev', 'release')}
    delta = spec.check_profile_delta(out_dir / 'dev', out_dir / 'release', res)
    summary = {
        'target': target,
        'claims': len(spec.claims),
        'definitions': len(spec.definitions),
        'profile_delta': delta,
        'profiles': res,
    }
    (out_dir / 'summary.json').write_text(json.dumps(summary, indent=2) + '\n')
    print(f'[{spec.name}-verify] PASS: {len(spec.claims)} claims, {len(spec.definitions)} defs replayed on dev+release ({target})')
