"""Planted semantic Rust fault controls for tools/verify/api/x86_scalar_check.py.

Each control mutates one line of `src/platform.rs` in a temporary copy and
verifies Lean rejects the proof cleanly in `ScalarCompress`.
"""
from concurrent.futures import ThreadPoolExecutor, as_completed
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[3]
API = ROOT / 'tools' / 'verify' / 'api'
SUITE_DIR = API / 'x86_scalar'
sys.path.insert(0, str(API))
import x86_scalar_check
from control_result import require_rejection

# (name, rel_path, old_text, new_text, expected_module, profile)
CASES: tuple[tuple[str, str, str, str, str, str], ...] = (
    (
        'x86_scalar_rot16_off_by_one',
        'src/platform.rs',
        '            s[d] = (s[d] ^ s[a]).rotate_right(16);',
        '            s[d] = (s[d] ^ s[a]).rotate_right(15);',
        'ScalarCompress',
        'dev',
    ),
    (
        'x86_scalar_msg_schedule_swap',
        'src/platform.rs',
        '            [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8],',
        '            [6, 2, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8],',
        'ScalarCompress',
        'dev',
    ),
    (
        'x86_scalar_skip_round6',
        'src/platform.rs',
        '        round(&mut s, &m, 5);\n        round(&mut s, &m, 6);',
        '        round(&mut s, &m, 5);',
        'ScalarCompress',
        'release',
    ),
    (
        'x86_scalar_swap_counter_halves',
        'src/platform.rs',
        '            u32::from_le_bytes([c_le[0], c_le[1], c_le[2], c_le[3]]),\n            u32::from_le_bytes([c_le[4], c_le[5], c_le[6], c_le[7]]),',
        '            u32::from_le_bytes([c_le[4], c_le[5], c_le[6], c_le[7]]),\n            u32::from_le_bytes([c_le[0], c_le[1], c_le[2], c_le[3]]),',
        'ScalarCompress',
        'dev',
    ),
    (
        'x86_scalar_wrong_iv',
        'src/platform.rs',
        '            crate::IV[0],\n            crate::IV[1],',
        '            crate::IV[1],\n            crate::IV[1],',
        'ScalarCompress',
        'release',
    ),
    (
        'x86_scalar_drop_feedforward_xor',
        'src/platform.rs',
        '        cv[7] = s[7] ^ s[15];',
        '        cv[7] = s[7];',
        'ScalarCompress',
        'dev',
    ),
)


def reject(folder: Path, name: str, rel: str, old: str, new: str, expected_mod: str, prof: str, target: str = 'x86_64-unknown-linux-gnu') -> dict:
    t0 = time.monotonic()
    folder.mkdir(parents=True, exist_ok=False)
    staged = x86_scalar_check.stage_workspace(ROOT, folder / 'src')
    fpath = staged / rel
    text = fpath.read_text()
    if text.count(old) != 1:
        raise RuntimeError(f'{name}: expected 1 match in {rel}, got {text.count(old)}')
    fpath.write_text(text.replace(old, new, 1))

    aeb = Path(os.environ['AEB']).resolve()
    leanbin = Path(os.environ['LEANBIN']).resolve()
    env = dict(os.environ)
    w = folder / prof
    for d in ('raw', 'gen/Api', 'obj/Api', 'obj/BLAKE3'):
        (w / d).mkdir(parents=True, exist_ok=True)
    c_env = dict(env, CARGO_TARGET_DIR=str(folder / 'cargo-target'))

    charon_cmd = [
        'charon', 'cargo', '--sysroot', 'default', '--preset=aeneas',
        '--dest-file', str(w / 'api.llbc'),
    ]
    for s in x86_scalar_check.START_FROM:
        charon_cmd += ['--start-from', s]
    for o in x86_scalar_check.OPAQUE:
        charon_cmd += ['--opaque', o]
    charon_cmd += ['--', '--lib', '--locked', '--target', target]
    if prof == 'release':
        charon_cmd.append('--release')
    x86_scalar_check.run(charon_cmd, cwd=staged, env=c_env, out=w / 'charon.log', timeout=180)
    x86_scalar_check.run([
        'aeneas', '-backend', 'lean', '-namespace', x86_scalar_check.NS, '-split-files',
        '-no-progress-bar', '-emit-json', '-max-heartbeats', '8000000',
        '-max-recdepth', '16000', '-print-error-emitters', '-filter-trait-methods',
        '-dest', str(w / 'raw'), str(w / 'api.llbc'),
    ], cwd=staged, env=c_env, out=w / 'aeneas.log', timeout=120)

    x86_scalar_check.prepare_generated(w / 'raw', w / 'gen' / 'Api')

    libs = [str(w / 'obj'), str(aeb / '.lake/build/lib/lean')]
    for pkg in sorted((aeb / '.lake/packages').iterdir()):
        lib = pkg / '.lake/build/lib/lean'
        if lib.is_dir():
            libs.append(str(lib))
    l_env = dict(env, LEAN_PATH=':'.join(libs))

    def try_lean(src: Path, obj: Path, root: Path):
        return subprocess.run(
            ['timeout', '-k', '2s', '180s', str(leanbin / 'lean'), '-s', '192000', '-R', str(root),
             '-Dweak.linter.concreteInstances=false', '-Dweak.linter.style.nameCheck=false',
             '-DwarningAsError=true', '-o', str(obj), str(src)],
            env=l_env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
        )

    prereqs = [
        (ROOT / 'c2sp' / 'BLAKE3' / 'Blake3.lean', w / 'obj' / 'BLAKE3' / 'Blake3.olean', ROOT / 'c2sp'),
        (API / 'Checked.lean', w / 'obj' / 'Checked.olean', API),
        (w / 'gen' / 'Api' / 'Types.lean', w / 'obj' / 'Api' / 'Types.olean', w / 'gen'),
        (w / 'gen' / 'Api' / 'Funs.lean', w / 'obj' / 'Api' / 'Funs.olean', w / 'gen'),
    ]
    for src, obj, root in prereqs:
        p = try_lean(src, obj, root)
        if p.returncode != 0:
            raise RuntimeError(f'{name}: prereq {src.name} failed (rc={p.returncode}):\n{p.stdout[-1200:]}')

    p = try_lean(SUITE_DIR / f'{expected_mod}.lean', w / 'obj' / f'{expected_mod}.olean', SUITE_DIR)
    require_rejection(name, expected_mod, p.returncode, p.stdout)
    elapsed = round(time.monotonic() - t0, 2)
    print(f'[x86_scalar-control] PASS {name} ({prof}) -> rejected in {expected_mod} ({elapsed}s)', flush=True)
    return {'name': name, 'profile': prof, 'rejected_in': expected_mod, 'seconds': elapsed}


def main():
    if len(sys.argv) > 1:
        out_dir = Path(sys.argv[1]).resolve()
        if out_dir.is_relative_to(ROOT):
            raise SystemExit(f'x86_scalar_controls: work directory {out_dir} must be outside repository root {ROOT}')
        out_dir.mkdir(parents=True, exist_ok=False)
    else:
        out_dir = Path(tempfile.mkdtemp(prefix='blake3-x86-scalar-controls-')).resolve()
    jobs = int(sys.argv[2]) if len(sys.argv) > 2 else min(4, os.cpu_count() or 2)
    results = []
    t0 = time.monotonic()
    with ThreadPoolExecutor(max_workers=max(1, jobs)) as pool:
        futs = {pool.submit(reject, out_dir / c[0], *c): c[0] for c in CASES}
        for fut in as_completed(futs):
            results.append(fut.result())
    results.sort(key=lambda r: r['name'])
    summary = {'passed': len(results), 'total': len(CASES), 'seconds': round(time.monotonic() - t0, 2), 'controls': results}
    (out_dir / 'summary.json').write_text(json.dumps(summary, indent=2) + '\n')
    print(f'[x86_scalar-controls] PASS {len(results)}/{len(CASES)} controls in {summary["seconds"]}s')


if __name__ == '__main__':
    main()
