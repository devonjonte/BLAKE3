"""Planted semantic Rust fault controls for tools/verify/api/output_check.py (Rule #6).

Each control mutates one target site of blake3-servil-core in a temporary copy
and verifies:
  1. Charon + Aeneas translate cleanly and `output_check.prepare_generated` binds cleanly.
  2. The positive Lean proof fails in the exact target module with case-specific evidence.
  3. A concrete Lean 4 refutation witness (`OutputWitness.refutes`, strictly standard
     axioms `[propext, Classical.choice, Quot.sound]`) compiles against the mutated
     extraction, proving the mutation actually violates the exported specification.
"""
from concurrent.futures import ThreadPoolExecutor, as_completed
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

if not __debug__:
    raise SystemExit('Proof controls require Python assertions; do not use -O')

ROOT = Path(__file__).resolve().parents[3]
API = ROOT / 'tools' / 'verify' / 'api'
OUTPUT_DIR = API / 'output'
sys.path.insert(0, str(API))
import proc
import certificate
import control_result
import output_check
import output_witnesses

# (name, rel_path, old_text, new_text, expected_module, profile)
CASES: tuple[tuple[str, str, str, str, str, str], ...] = (
    (
        'le_bytes_be',
        'src/hasher.rs',
        '        bytes.copy_from_slice(&word.to_le_bytes());',
        '        bytes.copy_from_slice(&word.to_be_bytes());',
        'OutputAndStack',
        'dev',
    ),
    (
        'words_from_le_be',
        'src/platform.rs',
        '        *word = u32::from_le_bytes(*chunk);',
        '        *word = u32::from_be_bytes(*chunk);',
        'OutputAndStack',
        'release',
    ),
    (
        'output_chaining_value_zero_counter',
        'src/hasher.rs',
        '        self.platform.compress_in_place(&mut cv, &self.block, self.block_len, self.counter, self.flags);',
        '        self.platform.compress_in_place(&mut cv, &self.block, self.block_len, 0, self.flags);',
        'OutputAndStack',
        'dev',
    ),
    (
        'output_root_bytes_drop_root_flag',
        'src/hasher.rs',
        '        self.platform.compress_in_place(&mut cv, &self.block, self.block_len, 0, self.flags | ROOT);',
        '        self.platform.compress_in_place(&mut cv, &self.block, self.block_len, 0, self.flags | (ROOT & 0));',
        'OutputAndStack',
        'release',
    ),
    (
        'output_root_bytes_keep_counter',
        'src/hasher.rs',
        '        self.platform.compress_in_place(&mut cv, &self.block, self.block_len, 0, self.flags | ROOT);',
        '        self.platform.compress_in_place(&mut cv, &self.block, self.block_len, self.counter, self.flags | ROOT);',
        'OutputAndStack',
        'dev',
    ),
    (
        'output_root_hash_calls_cv',
        'src/hasher.rs',
        '        crate::Hash(self.root_bytes())',
        '        crate::Hash(self.chaining_value())',
        'OutputAndStack',
        'dev',
    ),
    (
        'parent_output_swap_children',
        'src/hasher.rs',
        '    block[..32].copy_from_slice(left);\n    block[32..].copy_from_slice(right);',
        '    block[..32].copy_from_slice(right);\n    block[32..].copy_from_slice(left);',
        'OutputAndStack',
        'dev',
    ),
    (
        'parent_output_drop_parent_flag',
        'src/hasher.rs',
        '    Output { block, input_chaining_value: *key, block_len: u8::try_from(BLOCK_LEN).unwrap(), counter: 0, flags: flags | PARENT, platform }',
        '    Output { block, input_chaining_value: *key, block_len: u8::try_from(BLOCK_LEN).unwrap(), counter: 0, flags: flags | (PARENT & 0), platform }',
        'OutputAndStack',
        'release',
    ),
    (
        'ones_add_one',
        'src/hasher.rs',
        'pub fn ones(x: u64) -> usize {\n    x.count_ones() as usize\n}',
        'pub fn ones(x: u64) -> usize {\n    (x.count_ones() as usize) + 1\n}',
        'OutputAndStack',
        'release',
    ),
    (
        'cv_stack_clear_one',
        'src/hasher.rs',
        '    pub fn clear(&mut self) {\n        self.len = 0;\n    }',
        '    pub fn clear(&mut self) {\n        self.len = 1;\n    }',
        'OutputAndStack',
        'dev',
    ),
    (
        'cv_stack_value_allow_oob',
        'src/hasher.rs',
        '    pub fn value(&self, rows: &[Cv; ROWS], i: usize) -> Cv {\n        assert!(i < self.len, "a value below the stack\'s length");',
        '    pub fn value(&self, rows: &[Cv; ROWS], i: usize) -> Cv {\n        assert!(i <= self.len, "a value below the stack\'s length");',
        'OutputAndStack',
        'dev',
    ),
    (
        'cv_stack_value_invert_row',
        'src/hasher.rs',
        '        if self.is_row(i) {\n            return rows[i % ROWS];\n        }',
        '        if !self.is_row(i) {\n            return rows[i % ROWS];\n        }',
        'OutputAndStack',
        'release',
    ),
    (
        'cv_stack_push_set_wide',
        'src/hasher.rs',
        '        self.wide &= !(1u64 << (self.len as u32));',
        '        self.wide |= 1u64 << (self.len as u32);',
        'OutputAndStack',
        'dev',
    ),
    (
        'cv_stack_push_no_inc',
        'src/hasher.rs',
        '        self.wide &= !(1u64 << (self.len as u32));\n        self.len += 1;',
        '        self.wide &= !(1u64 << (self.len as u32));\n        self.len += 0;',
        'OutputAndStack',
        'release',
    ),
    (
        'tree_hasher_compressor_force_neon',
        'src/throughput.rs',
        '        Compressor { domain: self.domain, platform: self.platform }',
        '        Compressor { domain: self.domain, platform: crate::platform::Platform::NEON }',
        'KeyedAndCompressor',
        'dev',
    ),
    (
        'tree_hasher_hash_blocks_zero_flags',
        'src/throughput.rs',
        '        crate::hash_serial_blocks_on(self.platform, input, self.domain.key(), self.domain.flags())',
        '        crate::hash_serial_blocks_on(self.platform, input, self.domain.key(), 0)',
        'KeyedAndCompressor',
        'dev',
    ),
    (
        'compressor_compress_at_zero_counter',
        'src/throughput.rs',
        '        let bytes = crate::ffi_packed::compress_one_at::<OUT_LEN>(input, counter, self.domain.key(), self.domain.flags(), self.platform());',
        '        let bytes = crate::ffi_packed::compress_one_at::<OUT_LEN>(input, 0, self.domain.key(), self.domain.flags(), self.platform());',
        'KeyedAndCompressor',
        'dev',
    ),
    (
        'compressor_compress_at_16_zero_counter',
        'src/throughput.rs',
        '        crate::ffi_packed::compress_one_at::<16>(input, counter, self.domain.key(), self.domain.flags(), self.platform())',
        '        crate::ffi_packed::compress_one_at::<16>(input, 0, self.domain.key(), self.domain.flags(), self.platform())',
        'KeyedAndCompressor',
        'release',
    ),
    (
        'mode_key_plain_nonzero_flags',
        'src/lib.rs',
        '            Mode::Plain => (IV, 0),',
        '            Mode::Plain => (IV, 1),',
        'KeyedAndCompressor',
        'dev',
    ),
    (
        'hash_blocks_zero_flags',
        'src/throughput.rs',
        '    crate::hash_serial_blocks_on(crate::platform::Platform::detect(), input, key, flags)',
        '    crate::hash_serial_blocks_on(crate::platform::Platform::detect(), input, key, 0)',
        'KeyedAndCompressor',
        'dev',
    ),
    (
        'hash_many_keyed_one_drop_len_check',
        'src/throughput.rs',
        '    assert_eq!(keys.len(), out.len(), "one digest per key");',
        '    assert!(keys.len() <= out.len(), "one digest per key");',
        'KeyedAndCompressor',
        'dev',
    ),
    (
        'hash_many_keyed_one_strict_block_len',
        'src/throughput.rs',
        '    if input.len() <= BLOCK_LEN {',
        '    if input.len() < BLOCK_LEN {',
        'KeyedAndCompressor',
        'release',
    ),
    (
        'hash_many_keyed_one_short_wrong_flags',
        'src/throughput.rs',
        '            out[i] = crate::ffi_packed::compress_one_at::<OUT_LEN>(input, 0, &cv, KEYED_HASH, plat);',
        '            out[i] = crate::ffi_packed::compress_one_at::<OUT_LEN>(input, 0, &cv, 0, plat);',
        'KeyedAndCompressor',
        'dev',
    ),
    (
        'hash_many_keyed_one_long_wrong_flags',
        'src/throughput.rs',
        '            *dst = *crate::hash_serial_on(input, &cv, KEYED_HASH, run_plat).as_bytes();',
        '            *dst = *crate::hash_serial_on(input, &cv, 0, run_plat).as_bytes();',
        'KeyedAndCompressor',
        'release',
    ),
    (
        'hash_many_keyed_one_long_wrong_threshold',
        'src/throughput.rs',
        '        let turn = crate::platform::Sme2Turn::take(plat, input.len() >= crate::SME2_SIZED_LEN);',
        '        let turn = crate::platform::Sme2Turn::take(plat, input.len() > crate::SME2_SIZED_LEN);',
        'KeyedAndCompressor',
        'dev',
    ),
)

CASE_ROOTS: dict[str, str] = {
    'le_bytes_be': 'crate::hasher::le_bytes',
    'words_from_le_be': 'crate::platform::words_from_le_bytes_32',
    'output_chaining_value_zero_counter': 'crate::hasher::Output::chaining_value',
    'output_root_bytes_drop_root_flag': 'crate::hasher::Output::root_bytes',
    'output_root_bytes_keep_counter': 'crate::hasher::Output::root_bytes',
    'output_root_hash_calls_cv': 'crate::hasher::Output::root_hash',
    'parent_output_swap_children': 'crate::hasher::parent_output',
    'parent_output_drop_parent_flag': 'crate::hasher::parent_output',
    'ones_add_one': 'crate::hasher::ones',
    'cv_stack_clear_one': 'crate::hasher::CvStack::clear',
    'cv_stack_value_allow_oob': 'crate::hasher::CvStack::value',
    'cv_stack_value_invert_row': 'crate::hasher::CvStack::value',
    'cv_stack_push_set_wide': 'crate::hasher::CvStack::push',
    'cv_stack_push_no_inc': 'crate::hasher::CvStack::push',
    'tree_hasher_compressor_force_neon': 'crate::throughput::TreeHasher::compressor',
    'tree_hasher_hash_blocks_zero_flags': 'crate::throughput::TreeHasher::hash_blocks',
    'compressor_compress_at_zero_counter': 'crate::throughput::Compressor::compress_at',
    'compressor_compress_at_16_zero_counter': 'crate::throughput::Compressor::compress_at_16',
    'mode_key_plain_nonzero_flags': 'crate::Mode::key',
    'hash_blocks_zero_flags': 'crate::throughput::hash_blocks',
    'hash_many_keyed_one_drop_len_check': 'crate::throughput::hash_many_keyed_one',
    'hash_many_keyed_one_strict_block_len': 'crate::throughput::hash_many_keyed_one',
    'hash_many_keyed_one_short_wrong_flags': 'crate::throughput::hash_many_keyed_one',
    'hash_many_keyed_one_long_wrong_flags': 'crate::throughput::hash_many_keyed_one',
    'hash_many_keyed_one_long_wrong_threshold': 'crate::throughput::hash_many_keyed_one',
}

# Pairwise-distinct case-specific evidence predicates required inside ONE single
# proof-error diagnostic block of the target module (whitespace-normalized).
CASE_EVIDENCE: dict[str, tuple[str, ...]] = {
    'le_bytes_be': (
        'core.num.U32.to_be_bytes',
        'core.num.U32.to_le_bytes',
    ),
    'words_from_le_be': (
        'core.num.U32.from_be_bytes',
        'Chunks.full 4#usize',
    ),
    'output_chaining_value_zero_counter': (
        'self.block_len 0#u64 self.flags',
        'self.block_len self.counter self.flags',
    ),
    'output_root_bytes_drop_root_flag': (
        'self.block_len 0#u64 (self.flags ||| 8#u8 &&& 0#u8)',
        'self.block_len 0#u64 (self.flags ||| 8#u8)',
    ),
    'output_root_bytes_keep_counter': (
        'self.block_len self.counter (self.flags ||| 8#u8)',
        'self.block_len 0#u64 (self.flags ||| 8#u8)',
    ),
    'output_root_hash_calls_cv': (
        '.chaining_value = ok (leBytesSpec cv)',
        'counter := 0#u64',
    ),
    'parent_output_swap_children': (
        'core.slice.Slice.copy_from_slice core.marker.CopyU8 (Slice.from (List.slice 0 32 ↑blk0) ⋯) (Array.to_slice right)',
        'core.slice.Slice.copy_from_slice core.marker.CopyU8 s3 (Array.to_slice left)',
    ),
    'parent_output_drop_parent_flag': (
        'flags := flags ||| 4#u8 &&& 0#u8',
        'flags := flags ||| 4#u8,',
    ),
    'ones_add_one': (
        'Usize.wrapping_add i1 1#usize',
        'popcountAux',
    ),
    'cv_stack_clear_one': (
        'len := 1#usize, wide := self.wide',
        'len := 0#usize, wide := self.wide',
    ),
    'cv_stack_value_allow_oob': (
        'if ↑i ≤ ↑self.len then ok () else fail assertionFailure',
        'else self.cv_at i) = fail assertionFailure',
    ),
    'cv_stack_value_invert_row': (
        'self.cv_at i = ok (↑rows)[↑i % 8]',
    ),
    'cv_stack_push_set_wide': (
        'wide := self.wide ||| 1#64 <<< ↑self.len#uscalar',
        'wide := wide\'',
    ),
    'cv_stack_push_no_inc': (
        'len := self.len.wrapping_add 0#usize',
        "len' : Usize := UScalar.ofNatCore (↑self.len + 1)",
    ),
    'tree_hasher_compressor_force_neon': (
        'platform := platform.Platform.NEON',
        'platform := self.platform',
    ),
    'tree_hasher_hash_blocks_zero_flags': (
        'OutputHost.hash_serial_blocks_on self.platform { ptr := input.ptr, len := input.len, _borrow := () } self.domain.key 0#u8',
        'OutputHost.hash_serial_blocks_on self.platform { ptr := input.ptr, len := input.len, _borrow := () } self.domain.key self.domain.flags',
    ),
    'compressor_compress_at_zero_counter': (
        'OutputHost.compress_one_at 32#usize input 0#u64',
        'OutputHost.compress_one_at 32#usize input counter',
    ),
    'compressor_compress_at_16_zero_counter': (
        'OutputHost.compress_one_at 16#usize input 0#u64',
        'OutputHost.compress_one_at 16#usize input counter',
    ),
    'mode_key_plain_nonzero_flags': (
        'ok ((IV, 1#u8), room)',
        'ok ((IV, 0#u8), room)',
    ),
    'hash_blocks_zero_flags': (
        'OutputHost.hash_serial_blocks_on plat { ptr := input.ptr, len := input.len, _borrow := () } key 0#u8',
        'OutputHost.hash_serial_blocks_on plat { ptr := input.ptr, len := input.len, _borrow := () } key flags',
    ),
    'hash_many_keyed_one_drop_len_check': (
        'massert (keys.len ≤ out.len)',
        'Type mismatch',
    ),
    'hash_many_keyed_one_strict_block_len': (
        "⊢ (if input.len < BLOCK_LEN then ok out'",
        'SME2_SIZED_LEN',
    ),
    'hash_many_keyed_one_short_wrong_flags': (
        'OutputHost.compress_one_at 32#usize input 0#u64 (wordsFromLeSpec (↑keys)[↑cur]) 0#u8 plat',
        'KEYED_HASH',
    ),
    'hash_many_keyed_one_long_wrong_flags': (
        'OutputHost.hash_serial_on input (wordsFromLeSpec (↑keys)[k]) 0#u8 runPlat',
        'OutputHost.hash_serial_on input (wordsFromLeSpec (↑keys)[k]) 16#u8 runPlat',
    ),
    'hash_many_keyed_one_long_wrong_threshold': (
        'OutputHost.take plat (decide (input.len > 16384#usize))',
        'throughput.hash_many_keyed_one_loop1',
    ),
}

def verify_witness_axioms(name: str, output: str) -> list[str]:
    seen: list[set[str]] = []
    for raw_ln in output.splitlines():
        ln = raw_ln.strip()
        if not ln:
            continue
        m_dep = output_check._AXIOM_DEP_RE.match(ln)
        m_none = output_check._AXIOM_NONE_RE.match(ln)
        if m_dep:
            if m_dep.group(1) != 'OutputWitness.refutes':
                raise AssertionError(f'{name}: unexpected #print axioms target: {ln!r}')
            ax_list = m_dep.group(2).split(', ')
            if len(ax_list) != len(set(ax_list)):
                raise AssertionError(f'{name}: duplicate axiom in witness #print axioms: {ln!r}')
            seen.append(set(ax_list))
        elif m_none:
            if m_none.group(1) != 'OutputWitness.refutes':
                raise AssertionError(f'{name}: unexpected #print axioms target: {ln!r}')
            seen.append(set())
        elif 'axiom' in ln.lower() or 'OutputWitness.refutes' in ln:
            raise AssertionError(f'{name}: malformed witness #print axioms line: {ln!r}')
    if len(seen) != 1:
        raise AssertionError(
            f'{name}: expected 1 #print axioms for OutputWitness.refutes, got {len(seen)}:\n{output[:1200]}'
        )
    bad = seen[0] - certificate.AXIOMS
    if bad:
        raise AssertionError(f'{name}: OutputWitness.refutes depends on non-standard axioms: {bad}')
    return sorted(seen[0])


def _extract_json_proof_errors(name: str, expected_mod: str, rc: int, output: str) -> tuple[str, list[str]]:
    """Parse Lean `--json` output strictly record-by-record (zero plain-text block merging)."""
    def refusal(detail: str) -> AssertionError:
        return AssertionError(f'{name}: expected structured Lean proof error in {expected_mod}, rc={rc}:\n{detail[:1200]}')

    if rc != 1:
        raise refusal(output)
    first_diag: str | None = None
    proof_bodies: list[str] = []
    for raw_ln in output.splitlines():
        ln = raw_ln.strip()
        if not ln:
            continue
        try:
            rec = json.loads(ln)
        except json.JSONDecodeError as exc:
            raise refusal(f'non-JSON line in Lean --json output ({exc}): {ln}') from exc
        if not isinstance(rec, dict):
            raise refusal(f'unexpected JSON diagnostic record: {ln}')
        sev = rec.get('severity')
        data = rec.get('data')
        file_name = rec.get('fileName')
        if not isinstance(data, str) or not isinstance(sev, str):
            raise refusal(f'malformed JSON diagnostic fields: {ln}')
        if sev != 'error':
            # Non-error (`info`/`warning`) records are never merged into error evidence.
            continue
        lower = data.lower()
        if any(word in lower for word in control_result._INVALID):
            raise refusal(data)
        if not isinstance(file_name, str) or Path(file_name).suffix != '.lean' or Path(file_name).stem != expected_mod:
            raise refusal(f'error in unexpected file {file_name!r}: {data}')
        first_line = data.splitlines()[0].strip() if data.splitlines() else ''
        if first_line in control_result._SECONDARY:
            continue
        if not first_line.startswith(control_result._PROOF_ERRORS):
            raise refusal(data)
        pos = rec.get('pos') or {}
        loc = f'{expected_mod}.lean:{pos.get("line", 0)}:{pos.get("column", 0)}: error: {first_line}'
        first_diag = first_diag or loc
        proof_bodies.append(' '.join(data.split()))
    if not first_diag or not proof_bodies:
        raise refusal(output)
    return first_diag, proof_bodies


def verify_rejection(name: str, expected_mod: str, rc: int, output: str) -> str:
    required = CASE_EVIDENCE.get(name)
    if not required:
        raise AssertionError(f'{name}: missing CASE_EVIDENCE entry')
    diag, bodies = _extract_json_proof_errors(name, expected_mod, rc, output)
    if not any(all(tok in body for tok in required) for body in bodies):
        raise AssertionError(
            f'{name}: no single Lean JSON error record in {expected_mod}.lean contained expected evidence {required!r}:\n{output[:1200]}'
        )
    return diag


def reject(
    folder: Path,
    name: str,
    rel_path: str,
    old_text: str,
    new_text: str,
    expected_mod: str,
    prof: str,
    target: str = 'aarch64-apple-darwin',
) -> dict:
    output_check.validate_target(target)
    t0 = time.monotonic()
    folder = output_check.ensure_disjoint_from_root(folder)
    folder.mkdir(parents=True, exist_ok=False)
    src = output_check.stage_workspace(ROOT, folder / 'src')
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
    c_env = dict(env, CARGO_TARGET_DIR=str(folder / 'cargo-target'), CARGO_NET_OFFLINE='true')
    charon_cmd = [
        'charon', 'cargo', '--sysroot', 'default', '--preset=aeneas',
        '--dest-file', str(w / 'api.llbc'),
    ]
    for s in output_check.START_FROM:
        charon_cmd += ['--start-from', s]
    for o in output_check.OPAQUE:
        charon_cmd += ['--opaque', o]
    charon_cmd += ['--', '--lib', '--locked', '--target', target]
    if prof == 'release':
        charon_cmd.append('--release')
    p = proc.run_bounded(
        charon_cmd,
        timeout=180, cwd=src, env=c_env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
    )
    if p.returncode != 0:
        raise AssertionError(f'{name}: Charon failed unexpectedly:\n{p.stdout}')
    p = proc.run_bounded(
        [
            'aeneas', '-backend', 'lean', '-namespace', output_check.NS,
            '-split-files', '-no-progress-bar', '-emit-json', '-max-heartbeats', '8000000',
            '-max-recdepth', '16000', '-print-error-emitters', '-filter-trait-methods',
            '-dest', str(w / 'raw'), str(w / 'api.llbc'),
        ],
        timeout=120, cwd=src, env=c_env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
    )
    if p.returncode != 0:
        raise AssertionError(f'{name}: Aeneas failed unexpectedly:\n{p.stdout}')

    output_check.prepare_generated(w / 'raw', w / 'gen' / 'Api', prof)

    libs = [str(w / 'obj'), str(aeb / '.lake/build/lib/lean')]
    for pkg in sorted((aeb / '.lake/packages').iterdir()):
        lib = pkg / '.lake/build/lib/lean'
        if lib.is_dir():
            libs.append(str(lib))
    l_env = dict(env, LEAN_PATH=':'.join(libs))

    def lean_try(lean_src: Path, obj: Path, root: Path, *, json_diag: bool = False):
        cmd = [
            str(leanbin / 'lean'), '-s', '192000', '-R', str(root),
            '-Dweak.linter.concreteInstances=false', '-Dweak.linter.style.nameCheck=false',
            '-DwarningAsError=true',
        ]
        if json_diag:
            cmd.append('--json')
        cmd += ['-o', str(obj), str(lean_src)]
        return proc.run_bounded(cmd, timeout=120, env=l_env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)

    for src_p, obj_p, root_p in (
        (API / 'Checked.lean', w / 'obj' / 'Checked.olean', API),
        (w / 'gen' / 'Api' / 'TypesExternal.lean', w / 'obj' / 'Api' / 'TypesExternal.olean', w / 'gen'),
        (w / 'gen' / 'Api' / 'Types.lean', w / 'obj' / 'Api' / 'Types.olean', w / 'gen'),
        (w / 'gen' / 'Api' / 'FunsExternal.lean', w / 'obj' / 'Api' / 'FunsExternal.olean', w / 'gen'),
        (w / 'gen' / 'Api' / 'Funs.lean', w / 'obj' / 'Api' / 'Funs.olean', w / 'gen'),
    ):
        r = lean_try(src_p, obj_p, root_p)
        if r.returncode != 0:
            raise AssertionError(f'{name}: prerequisite {src_p.name} failed unexpectedly:\n{r.stdout}')

    # Step 1: Compile concrete Lean 4 refutation witness against the mutated Api.Funs.
    wit_src = w / 'Witness.lean'
    wit_src.write_text(output_witnesses.witness_source(name))
    wr = lean_try(wit_src, w / 'obj' / 'Witness.olean', w)
    if wr.returncode != 0:
        raise AssertionError(
            f'{name}: concrete refutation witness failed to compile (rc={wr.returncode}):\n{wr.stdout[:1600]}'
        )
    witness_axioms = verify_witness_axioms(name, wr.stdout)

    # Step 2: Positive proof module must reject with structured JSON diagnostic evidence.
    for mod in output_check.MODULES:
        r = lean_try(OUTPUT_DIR / f'{mod}.lean', w / 'obj' / f'{mod}.olean', OUTPUT_DIR, json_diag=(mod == expected_mod))
        if mod == expected_mod:
            diag = verify_rejection(name, expected_mod, r.returncode, r.stdout)
            return {
                'name': name,
                'root': CASE_ROOTS[name],
                'profile': prof,
                'module': expected_mod,
                'diagnostic': diag,
                'witness_axioms': witness_axioms,
                'seconds': round(time.monotonic() - t0, 2),
            }
        if r.returncode != 0:
            raise AssertionError(f'{name}: failed earlier in {mod} instead of {expected_mod}:\n{r.stdout[:1200]}')
    raise AssertionError(f'{name}: expected_mod {expected_mod!r} not in MODULES')


def main():
    target = output_check.validate_target(sys.argv[2] if len(sys.argv) > 2 else 'aarch64-apple-darwin')
    if len(sys.argv) > 1:
        out_dir = output_check.ensure_disjoint_from_root(Path(sys.argv[1]))
        out_dir.mkdir(parents=True, exist_ok=False)
    else:
        tmp = Path(tempfile.mkdtemp(prefix='blake3-output-controls-'))
        try:
            out_dir = output_check.ensure_disjoint_from_root(tmp)
        except SystemExit:
            tmp.rmdir()
            raise
    aeb = Path(os.environ['AEB']).resolve()
    leanbin = Path(os.environ['LEANBIN']).resolve()
    output_check.pinned(dict(os.environ), aeb, leanbin)

    t0 = time.monotonic()
    jobs = max(1, min(int(os.environ.get('JOBS', '4')), len(CASES)))
    results: dict[str, dict] = {}
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        futs = {
            pool.submit(reject, out_dir / name, name, rel, old, new, mod, prof, target): name
            for name, rel, old, new, mod, prof in CASES
        }
        for fut in as_completed(futs):
            rec = fut.result()
            results[rec['name']] = rec
            print(
                f'[output-control] PASS {rec["name"]} ({rec["profile"]}, {rec["module"]}, {rec["seconds"]}s): {rec["diagnostic"]}',
                flush=True,
            )

    ordered = [results[c[0]] for c in CASES]
    summary = {
        'target': target,
        'controls': len(ordered),
        'seconds': round(time.monotonic() - t0, 2),
        'cases': ordered,
    }
    (out_dir / 'summary.json').write_text(json.dumps(summary, indent=2) + '\n')
    print(f'[output-controls] PASS: {len(ordered)}/{len(ordered)} controls rejected + refuted in {summary["seconds"]}s')


if __name__ == '__main__':
    main()
