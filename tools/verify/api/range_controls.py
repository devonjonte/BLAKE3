"""Planted semantic Rust fault controls for tools/verify/api/range_check.py (Rule #6).

Each control mutates one line of blake3-servil-core in a temporary copy and
verifies Lean rejects the proof cleanly at the exact intended module.
"""
from concurrent.futures import ThreadPoolExecutor, as_completed
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import time

if not __debug__:
    raise SystemExit('Proof controls require Python assertions; do not use -O')

ROOT = Path(__file__).resolve().parents[3]
API = ROOT / 'tools' / 'verify' / 'api'
RANGE_DIR = API / 'range'
sys.path.insert(0, str(API))
import range_check
from control_result import require_rejection

# (name, rel_path, old_text, new_text, expected_module, profile)
CASES: tuple[tuple[str, str, str, str, str, str], ...] = (
    (
        'for_non_wrap_counter_off_by_one',
        'src/ffi_tweak.rs',
        '        let cur_ctr = start_counter.wrapping_add(offset as u64);',
        '        let cur_ctr = start_counter.wrapping_add((offset as u64).wrapping_add(1));',
        'Ladder',
        'dev',
    ),
    (
        'for_non_wrap_ignore_cur_ctr',
        'src/ffi_tweak.rs',
        '        let seg_len = non_wrap_u32_len(cur_ctr, outputs.len() - offset);',
        '        let seg_len = non_wrap_u32_len(0, outputs.len() - offset);',
        'Ladder',
        'release',
    ),
    (
        'ladder_sme2_overlap_offset_wrong',
        'src/ffi_tweak.rs',
        '                if rem >= min_ov && run_sme2_16(seg_len - 16, 1, seg_out) {',
        '                if rem >= min_ov && run_sme2_16(seg_len - 15, 1, seg_out) {',
        'Ladder',
        'dev',
    ),
    (
        'ladder_neon_overlap_offset_wrong',
        'src/ffi_tweak.rs',
        '            run_neon_11(seg_len - 11, 1, seg_out);',
        '            run_neon_11(seg_len - 10, 1, seg_out);',
        'Ladder',
        'release',
    ),
    (
        'ladder_neon_drop_overlap_tail',
        'src/ffi_tweak.rs',
        '        if overlap_tail && done > 0 && seg_len - done >= 4 {',
        '        if overlap_tail && done > 0 && seg_len - done >= 5 {',
        'Ladder',
        'dev',
    ),
    (
        'ladder_neon_skip_11_pass',
        'src/ffi_tweak.rs',
        '        if g11 > 0 {',
        '        if g11 > 1 {',
        'Ladder',
        'release',
    ),
    (
        'tiled_range_counter_off_by_one',
        'src/ffi_tweak.rs',
        '            *slot = start_counter.wrapping_add((offset + i) as u64);',
        '            *slot = start_counter.wrapping_add((offset + i) as u64).wrapping_add(1);',
        'CounterRange',
        'dev',
    ),
    (
        'tiled_range_wrong_output_slice_end',
        'src/ffi_tweak.rs',
        '        compress_many_at_on::<N, OUT>(&tile[..take], &ctrs[..take], key, flags, &mut outputs[offset..offset + take], platform);',
        '        compress_many_at_on::<N, OUT>(&tile[..take], &ctrs[..take], key, flags, &mut outputs[..take], platform);',
        'CounterRange',
        'release',
    ),
    (
        'counter_range_on_allow_65_byte_input',
        'src/ffi_tweak.rs',
        '    assert!(input.len() <= crate::BLOCK_LEN, "single-block input must be <= 64 bytes, got {}", input.len());',
        '    assert!(input.len() <= crate::BLOCK_LEN || input.len() == 65, "single-block input must be <= 64 bytes, got {}", input.len());',
        'CounterRange',
        'dev',
    ),
    (
        'counter_range_on_allow_width_24',
        'src/ffi_tweak.rs',
        '    const { assert!(OUT == 16 || OUT == 32, "compress_counter_range output width must be 16 or 32") };',
        '    const { assert!(OUT == 16 || OUT == 24 || OUT == 32, "compress_counter_range output width must be 16 or 32") };',
        'CounterRange',
        'release',
    ),
    (
        'counter_range_on_scalar_ctr_off_by_one',
        'src/ffi_tweak.rs',
        '                *slot = compress_one_at::<OUT>(input, start_counter.wrapping_add(i as u64), key, flags, platform);',
        '                *slot = compress_one_at::<OUT>(input, start_counter.wrapping_add((i as u64).wrapping_add(1)), key, flags, platform);',
        'CounterRange',
        'dev',
    ),
    (
        'compressor_counter_range_drop_sme2_threshold',
        'src/throughput.rs',
        '        let turn = self.turn_if(out.len() >= crate::SME2_SIZED_BATCH);\n        crate::ffi_tweak::compress_counter_range_on::<OUT_LEN>(input, start_counter, self.domain.key(), self.domain.flags(), out, turn.platform());',
        '        let turn = self.turn_if(out.len() > crate::SME2_SIZED_BATCH);\n        crate::ffi_tweak::compress_counter_range_on::<OUT_LEN>(input, start_counter, self.domain.key(), self.domain.flags(), out, turn.platform());',
        'CounterRange',
        'dev',
    ),
    (
        'compressor_counter_range_trunc16_wrong_counter',
        'src/throughput.rs',
        '        let turn = self.turn_if(out.len() >= crate::SME2_SIZED_BATCH);\n        crate::ffi_tweak::compress_counter_range_on::<16>(input, start_counter, self.domain.key(), self.domain.flags(), out, turn.platform());',
        '        let turn = self.turn_if(out.len() >= crate::SME2_SIZED_BATCH);\n        crate::ffi_tweak::compress_counter_range_on::<16>(input, start_counter.wrapping_add(1), self.domain.key(), self.domain.flags(), out, turn.platform());',
        'CounterRange',
        'release',
    ),
)


def reject(folder: Path, name: str, rel_path: str, old_text: str, new_text: str, expected_mod: str, prof: str, target: str = 'aarch64-apple-darwin') -> dict:
    t0 = time.monotonic()
    folder = range_check.ensure_disjoint_from_root(folder)
    folder.mkdir(parents=True, exist_ok=False)
    src = range_check.stage_workspace(ROOT, folder / 'src')
    f = src / rel_path
    text = f.read_text()
    if text.count(old_text) != 1:
        raise AssertionError(f'{name}: expected 1 match in {rel_path}, found {text.count(old_text)}')
    f.write_text(text.replace(old_text, new_text, 1))

    aeb = Path(os.environ['AEB']).resolve()
    leanbin = Path(os.environ['LEANBIN']).resolve()
    env = dict(os.environ)
    w = folder / prof
    for d in ('raw', 'gen/Api', 'obj/Api'):
        (w / d).mkdir(parents=True, exist_ok=True)
    c_env = dict(env, CARGO_TARGET_DIR=str(folder / 'cargo-target'))
    charon_cmd = [
        'charon', 'cargo', '--sysroot', 'default', '--preset=aeneas',
        '--dest-file', str(w / 'api.llbc'),
    ]
    for s in range_check.START_FROM:
        charon_cmd += ['--start-from', s]
    for o in range_check.OPAQUE:
        charon_cmd += ['--opaque', o]
    charon_cmd += ['--', '--lib', '--locked', '--target', target]
    if prof == 'release':
        charon_cmd.append('--release')
    p = subprocess.run(['timeout', '-k', '2s', '180s', *charon_cmd], cwd=src, env=c_env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if p.returncode != 0:
        raise AssertionError(f'{name}: Charon failed unexpectedly:\n{p.stdout}')
    p = subprocess.run([
        'timeout', '-k', '2s', '120s', 'aeneas', '-backend', 'lean', '-namespace', range_check.NS, '-split-files',
        '-no-progress-bar', '-emit-json', '-max-heartbeats', '8000000',
        '-max-recdepth', '16000', '-print-error-emitters', '-filter-trait-methods',
        '-dest', str(w / 'raw'), str(w / 'api.llbc'),
    ], cwd=src, env=c_env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if p.returncode != 0:
        raise AssertionError(f'{name}: Aeneas failed unexpectedly:\n{p.stdout}')

    range_check.prepare_generated(w / 'raw', w / 'gen' / 'Api')

    libs = [str(w / 'obj'), str(aeb / '.lake/build/lib/lean')]
    for pkg in sorted((aeb / '.lake/packages').iterdir()):
        lib = pkg / '.lake/build/lib/lean'
        if lib.is_dir():
            libs.append(str(lib))
    l_env = dict(env, LEAN_PATH=':'.join(libs))

    def lean_try(lean_src: Path, obj: Path, root: Path):
        return subprocess.run([
            'timeout', '-k', '2s', '120s', str(leanbin / 'lean'), '-s', '192000', '-R', str(root),
            '-Dweak.linter.concreteInstances=false', '-Dweak.linter.style.nameCheck=false',
            '-DwarningAsError=true', '-o', str(obj), str(lean_src),
        ], env=l_env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)

    for src_p, obj_p, root_p in (
        (API / 'Checked.lean', w / 'obj' / 'Checked.olean', API),
        (w / 'gen' / 'Api' / 'Types.lean', w / 'obj' / 'Api' / 'Types.olean', w / 'gen'),
        (w / 'gen' / 'Api' / 'FunsExternal.lean', w / 'obj' / 'Api' / 'FunsExternal.olean', w / 'gen'),
        (w / 'gen' / 'Api' / 'Funs.lean', w / 'obj' / 'Api' / 'Funs.olean', w / 'gen'),
    ):
        r = lean_try(src_p, obj_p, root_p)
        if r.returncode != 0:
            raise AssertionError(f'{name}: generated module {src_p.name} failed unexpectedly:\n{r.stdout}')

    r = lean_try(RANGE_DIR / f'{expected_mod}.lean', w / 'obj' / f'{expected_mod}.olean', RANGE_DIR)
    diag = require_rejection(name, expected_mod, r.returncode, r.stdout)
    elapsed = round(time.monotonic() - t0, 2)
    print(f'[range-control] PASS {name} ({prof}) -> rejected in {expected_mod} ({elapsed}s)', flush=True)
    return {
        'name': name,
        'profile': prof,
        'rejected_in': expected_mod,
        'diagnostic': diag,
        'seconds': elapsed,
    }


def main():
    if len(sys.argv) > 1:
        out_dir = range_check.ensure_disjoint_from_root(Path(sys.argv[1]))
        out_dir.mkdir(parents=True, exist_ok=False)
    else:
        tmp = Path(tempfile.mkdtemp(prefix='blake3-range-controls-'))
        try:
            out_dir = range_check.ensure_disjoint_from_root(tmp)
        except SystemExit:
            tmp.rmdir()
            raise
    aeb = Path(os.environ['AEB']).resolve()
    leanbin = Path(os.environ['LEANBIN']).resolve()
    range_check.pinned(dict(os.environ), aeb, leanbin)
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
    print(f'[range-controls] PASS {len(results)}/{len(CASES)} controls in {summary["seconds"]}s')


if __name__ == '__main__':
    main()
