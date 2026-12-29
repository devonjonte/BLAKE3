"""Extract unmodified pure-Rust x86-64 scalar compression functions
(`Platform::compress_x86_scalar_le32_state` and
`Platform::compress_in_place_x86_scalar_le32` in `src/platform.rs`) with
Charon + Aeneas, prove cryptographic equivalence to C2SP
`Blake3.BLAKE3_COMPRESS` with zero opaque cuts and zero assembly hypotheses,
and replay the exported proof certificate with both `leanchecker` and
`leanchecker-paranoid` in both `dev` and `release` profiles.

Run from the repository root:
    python3 tools/verify/api/x86_scalar_check.py [OUTPUT_DIR] [TARGET]
"""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[3]
API = ROOT / 'tools' / 'verify' / 'api'
SUITE_DIR = API / 'x86_scalar'
sys.path.insert(0, str(API))
import certificate

RUST = '739adecd444342128b4ef32cbbd8352856cb1651'
CHARON = '0.1.341'
AENEAS = 'nightly-2026.12.12-b89ab1e'
LEAN = '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9'
SPEC_SHA256 = 'ef233d0586e1ba85ea3634be9fefb6721937504579ec50d73b47f300d092fd65'
NS = 'x86_scalar_api'

START_FROM = (
    'crate::platform::Platform::compress_x86_scalar_le32_state',
    'crate::platform::Platform::compress_in_place_x86_scalar_le32',
)

OPAQUE = ()

MODULES = ('ScalarCompress', 'Claims')

CLAIMS = (
    'X86Scalar.state_eq',
    'X86Scalar.compress_eq',
)

DEFINITIONS = (
    'x86_scalar_api.platform.Platform.compress_x86_scalar_le32_state',
    'x86_scalar_api.platform.Platform.compress_in_place_x86_scalar_le32',
)

SIGNATURES = """import Claims
open Aeneas Aeneas.Std Result x86_scalar_api X86Scalar Checked

#check (state_eq :
    ∀ (cv m8 : CV) (n : U8) (t : U64) (f : U8),
      platform.Platform.compress_x86_scalar_le32_state cv m8 n t f =
        ok (arr16 (compressState (words cv) (zeroTailWords m8) t.val.toUInt64 n.val.toUInt32 f.val.toUInt32)))
#check (compress_eq :
    ∀ (cv : CV) (b : Block) (n : U8) (t : U64) (f : U8),
      (∀ j : Nat, 32 ≤ j → (hj : j < 64) → b.val[j]'(by rw [b.property, lit]; exact hj) = 0#u8) →
      platform.Platform.compress_in_place_x86_scalar_le32 cv b n t f =
        ok (rust (Blake3.first8 (Blake3.BLAKE3_COMPRESS (words cv)
          (Blake3.wordsLE (bytes b.val) 0 16) t.val.toUInt64 n.val.toUInt32 f.val.toUInt32))))
"""


def run(cmd, *, cwd=None, env=None, out=None, timeout=180):
    p = subprocess.run(
        ['timeout', '-k', '2s', f'{timeout}s', *cmd],
        cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
    )
    if out is not None:
        out.write_text(p.stdout)
    if p.returncode != 0:
        sys.stderr.write(f'FAILED ({p.returncode}): {" ".join(cmd)}\n{p.stdout[-4000:]}\n')
        raise SystemExit(p.returncode)
    return p.stdout


def stage_workspace(src_root: Path, dst: Path) -> Path:
    shutil.copytree(
        src_root, dst, symlinks=True,
        ignore=shutil.ignore_patterns('.git', 'target', '.lake', '__pycache__', 'tmp'),
    )
    shutil.copy2(src_root / 'tools' / 'release' / 'Cargo.lock', dst / 'Cargo.lock')
    return dst


def pinned(env, aeb, leanbin):
    if f'commit-hash: {RUST}' not in run(['rustc', '-vV'], env=env):
        raise RuntimeError('rustc pin mismatch')
    if CHARON not in run(['charon', 'version'], env=env):
        raise RuntimeError('charon pin mismatch')
    if AENEAS not in run(['aeneas', '-version'], env=env):
        raise RuntimeError('aeneas pin mismatch')
    if LEAN not in run([str(leanbin / 'lean'), '--version'], env=env):
        raise RuntimeError('lean pin mismatch')
    spec = ROOT / 'c2sp' / 'BLAKE3' / 'Blake3.lean'
    if sha256(spec.read_bytes()).hexdigest() != SPEC_SHA256:
        raise RuntimeError('c2sp/BLAKE3/Blake3.lean pin mismatch')
    if not (aeb / '.lake/build/lib/lean/Aeneas.olean').is_file():
        raise RuntimeError('missing Aeneas.olean')


def check_axioms(text):
    seen = {}
    for line in text.splitlines():
        m = re.match(r"'([^']+)' depends on axioms: \[([^\]]*)\]", line)
        if m:
            seen[m.group(1)] = {x.strip() for x in m.group(2).split(',') if x.strip()}
        elif 'does not depend on any axioms' in line:
            seen[line.split("'")[1]] = set()
    missing = [c for c in CLAIMS if c not in seen]
    if missing:
        raise RuntimeError(f'missing #print axioms for: {missing}')
    for c in CLAIMS:
        bad = seen[c] - certificate.AXIOMS
        if bad:
            raise RuntimeError(f'{c} depends on non-standard axioms: {bad}')
    return {c: sorted(seen[c]) for c in CLAIMS}


def check_profile_delta(dev_dir: Path, rel_dir: Path) -> dict:
    if (dev_dir / 'gen' / 'Api' / 'Types.lean').read_text() != (rel_dir / 'gen' / 'Api' / 'Types.lean').read_text():
        raise RuntimeError('Types.lean differs between dev and release')
    df = (dev_dir / 'gen' / 'Api' / 'Funs.lean').read_text()
    rf = (rel_dir / 'gen' / 'Api' / 'Funs.lean').read_text()
    dm, rm = df.count('massert '), rf.count('massert ')
    if dm != 0 or rm != 0:
        raise RuntimeError(f'unexpected massert counts: dev={dm} release={rm}')
    ops = ('wrapping_add', 'wrapping_sub', 'wrapping_mul', 'wrapping_shl', 'wrapping_shr')
    dw = sum(df.count(w) for w in ops)
    rw = sum(rf.count(w) for w in ops)
    if dw != rw or dw < 6:
        raise RuntimeError(f'unexpected wrapping op counts: dev={dw} release={rw}')
    return {
        'types_identical': True,
        'dev_massert': dm,
        'release_massert': rm,
        'dev_wrapping_ops': dw,
        'release_wrapping_ops': rw,
    }


def prepare_generated(raw_dir: Path, gen_api: Path):
    if (raw_dir / 'FunsExternal_Template.lean').exists():
        raise RuntimeError('unexpected FunsExternal_Template.lean in zero-opaque x86_scalar extraction')
    if (raw_dir / 'TypesExternal_Template.lean').exists():
        raise RuntimeError('unexpected TypesExternal_Template.lean in zero-opaque x86_scalar extraction')
    shutil.copy2(raw_dir / 'Types.lean', gen_api / 'Types.lean')
    funs = (raw_dir / 'Funs.lean').read_text()
    funs = funs.replace('public import Types', 'public import Api.Types')
    (gen_api / 'Funs.lean').write_text(funs)


def verify_profile(prof: str, target: str, out_dir: Path, staged_src: Path, env: dict, aeb: Path, leanbin: Path, *, replay: bool = True):
    t0 = time.monotonic()
    w = out_dir / prof
    shutil.rmtree(w, ignore_errors=True)
    for d in ('raw', 'gen/Api', 'obj/Api', 'obj/BLAKE3'):
        (w / d).mkdir(parents=True, exist_ok=True)
    c_env = dict(env, CARGO_TARGET_DIR=str(out_dir / 'cargo-target'))
    charon_cmd = [
        'charon', 'cargo', '--sysroot', 'default', '--preset=aeneas',
        '--dest-file', str(w / 'api.llbc'),
    ]
    for s in START_FROM:
        charon_cmd += ['--start-from', s]
    for o in OPAQUE:
        charon_cmd += ['--opaque', o]
    charon_cmd += ['--', '--lib', '--locked', '--target', target]
    if prof == 'release':
        charon_cmd.append('--release')
    run(charon_cmd, cwd=staged_src, env=c_env, out=w / 'charon.log', timeout=180)
    run([
        'aeneas', '-backend', 'lean', '-namespace', NS, '-split-files',
        '-no-progress-bar', '-emit-json', '-max-heartbeats', '8000000',
        '-max-recdepth', '16000', '-print-error-emitters', '-filter-trait-methods',
        '-dest', str(w / 'raw'), str(w / 'api.llbc'),
    ], cwd=staged_src, env=c_env, out=w / 'aeneas.log', timeout=120)

    prepare_generated(w / 'raw', w / 'gen' / 'Api')

    libs = [str(w / 'obj'), str(aeb / '.lake/build/lib/lean')]
    for pkg in sorted((aeb / '.lake/packages').iterdir()):
        lib = pkg / '.lake/build/lib/lean'
        if lib.is_dir():
            libs.append(str(lib))
    l_env = dict(env, LEAN_PATH=':'.join(libs))

    def compile_lean(src: Path, obj: Path, log: Path, *, root: Path):
        return run([
            str(leanbin / 'lean'), '-s', '192000', '-R', str(root),
            '-Dweak.linter.concreteInstances=false', '-Dweak.linter.style.nameCheck=false',
            '-DwarningAsError=true',
            '-o', str(obj), str(src),
        ], env=l_env, out=log, timeout=180)

    compile_lean(ROOT / 'c2sp' / 'BLAKE3' / 'Blake3.lean', w / 'obj' / 'BLAKE3' / 'Blake3.olean', w / 'Blake3.log', root=ROOT / 'c2sp')
    compile_lean(API / 'Checked.lean', w / 'obj' / 'Checked.olean', w / 'Checked.log', root=API)
    for m in ('Types', 'Funs'):
        compile_lean(w / 'gen' / 'Api' / f'{m}.lean', w / 'obj' / 'Api' / f'{m}.olean', w / f'Api.{m}.log', root=w / 'gen')

    axioms = None
    for m in MODULES:
        out = compile_lean(SUITE_DIR / f'{m}.lean', w / 'obj' / f'{m}.olean', w / f'{m}.log', root=SUITE_DIR)
        if m == 'Claims':
            axioms = check_axioms(out)

    sig = w / 'Signatures.lean'
    sig.write_text(SIGNATURES)
    compile_lean(sig, w / 'obj' / 'Signatures.olean', w / 'Signatures.log', root=w)

    rec = {'profile': prof, 'target': target, 'claims': len(CLAIMS), 'axioms': axioms, 'seconds': round(time.monotonic() - t0, 2)}
    if replay:
        ndjson = w / 'proof.ndjson'
        with ndjson.open('wb') as fh:
            p = subprocess.run(
                ['timeout', '-k', '2s', '180s', str(leanbin / 'leanexport'), 'Claims', '--', *CLAIMS],
                env=l_env, stdout=fh, stderr=subprocess.PIPE,
            )
        if p.returncode != 0:
            sys.stderr.write(p.stderr.decode(errors='replace'))
            raise SystemExit(p.returncode)
        digest = sha256(ndjson.read_bytes()).hexdigest()
        rec['certificate'] = certificate.replay(ndjson, digest, CLAIMS, DEFINITIONS)
    print(f'[{target}][x86_scalar] {prof} passed in {rec["seconds"]}s ({rec.get("certificate", {}).get("sha256", "")[:16]})', flush=True)
    return rec


def main():
    if len(sys.argv) > 1:
        out_dir = Path(sys.argv[1]).resolve()
        if out_dir.is_relative_to(ROOT):
            raise SystemExit(f'x86_scalar_check: output directory {out_dir} must be outside repository root {ROOT}')
        out_dir.mkdir(parents=True, exist_ok=False)
    else:
        import tempfile
        out_dir = Path(tempfile.mkdtemp(prefix='blake3-x86-scalar-')).resolve()
    target = sys.argv[2] if len(sys.argv) > 2 else 'x86_64-unknown-linux-gnu'
    aeb = Path(os.environ['AEB']).resolve()
    leanbin = Path(os.environ['LEANBIN']).resolve()
    env = dict(os.environ)
    pinned(env, aeb, leanbin)
    staged = stage_workspace(ROOT, out_dir / 'src')
    res = {p: verify_profile(p, target, out_dir, staged, env, aeb, leanbin, replay=True) for p in ('dev', 'release')}
    delta = check_profile_delta(out_dir / 'dev', out_dir / 'release')
    summary = {'target': target, 'claims': len(CLAIMS), 'definitions': len(DEFINITIONS), 'profile_delta': delta, 'profiles': res}
    (out_dir / 'summary.json').write_text(json.dumps(summary, indent=2) + '\n')
    print(f'[x86_scalar-verify] PASS: {len(CLAIMS)} claims, {len(DEFINITIONS)} defs replayed on dev+release ({target})')


if __name__ == '__main__':
    main()
