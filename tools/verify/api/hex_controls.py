"""Planted semantic Rust fault controls for tools/verify/api/hex_check.py (Rule #6).

Each control mutates one target site of blake3-servil-core in a temporary copy
and verifies Lean rejects the proof cleanly at the exact intended module with
case-specific evidence identifying the disputed expression or failed equality.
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
HEX_DIR = API / 'hex'
sys.path.insert(0, str(API))
import certificate
import hex_check
import hex_witnesses
from control_result import require_rejection

# (name, rel_path, old_text, new_text, expected_module, profile)
CASES: tuple[tuple[str, str, str, str, str, str], ...] = (
    (
        'to_hex_wrong_letter_offset',
        'src/lib.rs',
        "        let nibble = |n: u8| b'0' + n + ((n + 6) >> 4) * 39;",
        "        let nibble = |n: u8| b'0' + n + ((n + 6) >> 4) * 38;",
        'HexAndHash',
        'dev',
    ),
    (
        'to_hex_wrong_shift_threshold',
        'src/lib.rs',
        "        let nibble = |n: u8| b'0' + n + ((n + 6) >> 4) * 39;",
        "        let nibble = |n: u8| b'0' + n + ((n + 5) >> 4) * 39;",
        'HexAndHash',
        'release',
    ),
    (
        'to_hex_swap_nibble_order',
        'src/lib.rs',
        '            bytes[2 * i] = nibble(b >> 4);\n            bytes[2 * i + 1] = nibble(b & 0xf);',
        '            bytes[2 * i + 1] = nibble(b >> 4);\n            bytes[2 * i] = nibble(b & 0xf);',
        'HexAndHash',
        'dev',
    ),
    (
        'to_hex_wrong_low_mask',
        'src/lib.rs',
        '            bytes[2 * i + 1] = nibble(b & 0xf);',
        '            bytes[2 * i + 1] = nibble(b & 0x7);',
        'HexAndHash',
        'release',
    ),
    (
        'hash_from_slice_flip_first_byte',
        'src/lib.rs',
        '    pub fn from_slice(bytes: &[u8]) -> Result<Self, core::array::TryFromSliceError> {\n        Ok(Self::from_bytes(bytes.try_into()?))\n    }',
        '    pub fn from_slice(bytes: &[u8]) -> Result<Self, core::array::TryFromSliceError> {\n        let mut arr: [u8; OUT_LEN] = bytes.try_into()?;\n        arr[0] ^= 1;\n        Ok(Self::from_bytes(arr))\n    }',
        'HexAndHash',
        'dev',
    ),
    (
        'hash_as_slice_return_empty',
        'src/lib.rs',
        '    pub const fn as_slice(&self) -> &[u8] {\n        self.0.as_slice()\n    }',
        '    pub const fn as_slice(&self) -> &[u8] {\n        &[]\n    }',
        'HexAndHash',
        'release',
    ),
    (
        'hash_from_bytes_flip_first_byte',
        'src/lib.rs',
        '    pub const fn from_bytes(bytes: [u8; OUT_LEN]) -> Self {\n        Self(bytes)\n    }',
        '    pub const fn from_bytes(mut bytes: [u8; OUT_LEN]) -> Self {\n        bytes[0] ^= 1;\n        Self(bytes)\n    }',
        'HexAndHash',
        'dev',
    ),
    (
        'hash_as_bytes_return_zero',
        'src/lib.rs',
        '    pub const fn as_bytes(&self) -> &[u8; OUT_LEN] {\n        &self.0\n    }',
        '    pub const fn as_bytes(&self) -> &[u8; OUT_LEN] {\n        &[0u8; OUT_LEN]\n    }',
        'HexAndHash',
        'release',
    ),
    (
        'hex_hash_as_bytes_return_zero',
        'src/lib.rs',
        '    pub fn as_bytes(&self) -> &[u8; 2 * OUT_LEN] {\n        &self.0\n    }',
        '    pub fn as_bytes(&self) -> &[u8; 2 * OUT_LEN] {\n        &[0u8; 2 * OUT_LEN]\n    }',
        'HexAndHash',
        'release',
    ),
    (
        'context_key_as_bytes_return_zero',
        'src/lib.rs',
        '    pub const fn as_bytes(&self) -> &[u8; KEY_LEN] {\n        &self.0\n    }',
        '    pub const fn as_bytes(&self) -> &[u8; KEY_LEN] {\n        &[0u8; KEY_LEN]\n    }',
        'HexAndHash',
        'dev',
    ),
    (
        'chunk_state_start_flag_clear_flag',
        'src/hasher.rs',
        '        if self.blocks_compressed == 0 { CHUNK_START } else { 0 }',
        '        if self.blocks_compressed == 0 { CHUNK_START ^ CHUNK_START } else { 0 }',
        'SubtreeAndBlocks',
        'dev',
    ),
    (
        'subtree_len_halve_leading_zeros_shift',
        'src/hasher.rs',
        '    let len = 1usize << (usize::BITS - 1 - remaining.leading_zeros());',
        '    let len = 1usize << ((usize::BITS - 1 - remaining.leading_zeros()) / 2);',
        'SubtreeAndBlocks',
        'release',
    ),
    (
        'subtree_len_skip_lsb_mask',
        'src/hasher.rs',
        '        usize::try_from((len as u64).min(so_far & so_far.wrapping_neg())).expect("bounded by len: usize")',
        '        usize::try_from((len as u64).min(so_far | (so_far & so_far.wrapping_neg()))).expect("bounded by len: usize")',
        'SubtreeAndBlocks',
        'dev',
    ),
    (
        'blocks_from_mut_fill_nonzero_tail',
        'src/block.rs',
        '            blocks[used - 1].0[rem..].fill(0);',
        '            blocks[used - 1].0[rem..].fill(1);',
        'SubtreeAndBlocks',
        'dev',
    ),
    (
        'blocks_from_mut_return_empty_oversized',
        'src/block.rs',
        '        assert!(len <= cap, "message length {len} exceeds {} block bytes", cap);',
        '        if len > cap {\n            return Self::from_parts(blocks, 0);\n        }',
        'SubtreeAndBlocks',
        'release',
    ),
    (
        'blocks_from_mut_strict_cap_check',
        'src/block.rs',
        '        assert!(len <= cap, "message length {len} exceeds {} block bytes", cap);',
        '        assert!(len < cap, "message length {len} exceeds {} block bytes", cap);',
        'SubtreeAndBlocks',
        'dev',
    ),
    (
        'blocks_from_zero_padded_skip_tail_check',
        'src/block.rs',
        '        if rem != 0 && blocks[used - 1].0[rem..].iter().any(|&b| b != 0) {',
        '        if rem != 0 && blocks[used - 1].0[rem..].iter().any(|&b| b == 0 && b != 0) {',
        'SubtreeAndBlocks',
        'dev',
    ),
    (
        'blocks_from_parts_wrong_dangling',
        'src/block.rs',
        '        let ptr = if used == 0 {',
        '        let ptr = if used == 0 || used == 2 {',
        'SubtreeAndBlocks',
        'release',
    ),
    (
        'batch_len_wrong_blocks_per_min',
        'src/block.rs',
        'pub(crate) fn blocks_per(message_len: usize) -> usize {\n    message_len.div_ceil(BLOCK_LEN).max(1)\n}',
        'pub(crate) fn blocks_per(message_len: usize) -> usize {\n    message_len.div_ceil(BLOCK_LEN).max(2)\n}',
        'SubtreeAndBlocks',
        'dev',
    ),
    (
        'batch_len_add_one',
        'src/block.rs',
        '    pub fn len(&self) -> usize {\n        self.blocks.len() / blocks_per(self.message_len)\n    }',
        '    pub fn len(&self) -> usize {\n        (self.blocks.len() / blocks_per(self.message_len)).wrapping_add(1)\n    }',
        'SubtreeAndBlocks',
        'release',
    ),
    (
        'batch_is_empty_invert',
        'src/block.rs',
        '    pub fn is_empty(&self) -> bool {\n        self.blocks.is_empty()\n    }',
        '    pub fn is_empty(&self) -> bool {\n        !self.blocks.is_empty()\n    }',
        'SubtreeAndBlocks',
        'release',
    ),
    (
        'batch_message_len_add_one',
        'src/block.rs',
        '    pub fn message_len(&self) -> usize {\n        self.message_len\n    }',
        '    pub fn message_len(&self) -> usize {\n        self.message_len.wrapping_add(1)\n    }',
        'SubtreeAndBlocks',
        'dev',
    ),
    (
        'batch_message_blocks_strict_oob_check',
        'src/block.rs',
        '        assert!(end.is_some_and(|end| end <= self.blocks.len()), "message {i} of a batch of {}", self.len());',
        '        assert!(end.is_some_and(|end| end < self.blocks.len()), "message {i} of a batch of {}", self.len());',
        'SubtreeAndBlocks',
        'dev',
    ),
    (
        'batch_message_blocks_return_empty_oob',
        'src/block.rs',
        '        assert!(end.is_some_and(|end| end <= self.blocks.len()), "message {i} of a batch of {}", self.len());',
        '        if !end.is_some_and(|end| end <= self.blocks.len()) {\n            let _ = self.len();\n            return Blocks::from_trusted_slot(self.blocks, 0);\n        }',
        'SubtreeAndBlocks',
        'release',
    ),
    (
        'batch_message_blocks_wrong_slot_offset',
        'src/block.rs',
        '        Blocks::from_trusted_slot(&self.blocks[i * per..][..per], self.message_len)',
        '        Blocks::from_trusted_slot(&self.blocks[0..][..per], self.message_len)',
        'SubtreeAndBlocks',
        'release',
    ),
)

# Direct mapping from each planted control to the Rust item it mutates.
CONTROL_ROOTS: dict[str, str] = {
    'to_hex_wrong_letter_offset': 'crate::Hash::to_hex',
    'to_hex_wrong_shift_threshold': 'crate::Hash::to_hex',
    'to_hex_swap_nibble_order': 'crate::Hash::to_hex',
    'to_hex_wrong_low_mask': 'crate::Hash::to_hex',
    'hash_from_slice_flip_first_byte': 'crate::Hash::from_slice',
    'hash_as_slice_return_empty': 'crate::Hash::as_slice',
    'hash_from_bytes_flip_first_byte': 'crate::Hash::from_bytes',
    'hash_as_bytes_return_zero': 'crate::Hash::as_bytes',
    'hex_hash_as_bytes_return_zero': 'crate::HexHash::as_bytes',
    'context_key_as_bytes_return_zero': 'crate::ContextKey::as_bytes',
    'chunk_state_start_flag_clear_flag': 'crate::hasher::ChunkState::start_flag',
    'subtree_len_halve_leading_zeros_shift': 'crate::hasher::subtree_len',
    'subtree_len_skip_lsb_mask': 'crate::hasher::subtree_len',
    'blocks_from_mut_fill_nonzero_tail': 'crate::block::Blocks::from_mut',
    'blocks_from_mut_return_empty_oversized': 'crate::block::Blocks::from_mut',
    'blocks_from_mut_strict_cap_check': 'crate::block::Blocks::from_mut',
    'blocks_from_zero_padded_skip_tail_check': 'crate::block::Blocks::from_zero_padded',
    'blocks_from_parts_wrong_dangling': 'crate::block::Blocks::from_parts',
    'batch_len_wrong_blocks_per_min': 'crate::block::blocks_per',
    'batch_len_add_one': 'crate::block::Batch::len',
    'batch_is_empty_invert': 'crate::block::Batch::is_empty',
    'batch_message_len_add_one': 'crate::block::Batch::message_len',
    'batch_message_blocks_strict_oob_check': 'crate::block::Batch::message_blocks',
    'batch_message_blocks_return_empty_oob': 'crate::block::Batch::message_blocks',
    'batch_message_blocks_wrong_slot_offset': 'crate::block::Batch::message_blocks',
}

# Required case-specific tokens in Lean's proof-error output so generic shape
# mismatches (e.g. a semantically equivalent refactor) cannot pass as a control.
CASE_EVIDENCE: dict[str, tuple[str, ...]] = {
    'to_hex_wrong_letter_offset': ('38#u8', 'ok (hexNibble ↑n)'),
    'to_hex_wrong_shift_threshold': ('wrapping_add 5#u8', 'ok (hexNibble ↑n)'),
    'to_hex_swap_nibble_order': ('bytes.update idx1 (hexNibble ↑hi_n)', 'bytes1.update idx0 (hexNibble ↑(b &&& 15#u8))'),
    'to_hex_wrong_low_mask': ('b &&& 7#u8', 'bytes1.update idx1'),
    'hash_from_slice_flip_first_byte': ('^^^ 1#u8', 'update 0#usize'),
    'hash_as_slice_return_empty': ('Hash.from_slice (Std.Array.empty U8).to_slice = ok (core.result.Result.Ok h)',),
    'hash_from_bytes_flip_first_byte': ('^^^ 1#u8', 'update 0#usize'),
    'hash_as_bytes_return_zero': ('Array.repeat 32#usize 0#u8 = bytes',),
    'hex_hash_as_bytes_return_zero': ('Array.repeat 64#usize 0#u8', 'ok hex'),
    'context_key_as_bytes_return_zero': ('Array.repeat 32#usize 0#u8', 'ok k'),
    'chunk_state_start_flag_clear_flag': ('h0 : self.blocks_compressed = 0#u8', '⊢ False'),
    'subtree_len_halve_leading_zeros_shift': ('sh / 2#u32', 'ok len_u'),
    'subtree_len_skip_lsb_mask': ('so_far ||| so_far &&& U64.wrapping_sub 0#u64 so_far', 'ok res'),
    'blocks_from_mut_fill_nonzero_tail': ('core.slice.Slice.fill core.clone.CloneU8 tailSlice 1#u8',),
    'blocks_from_mut_return_empty_oversized': ('block.Blocks.from_parts blocks 0#usize', 'if ↑cap < ↑len'),
    'blocks_from_mut_strict_cap_check': ('if len < cap then', 'expectedBlocksPtr blocks len'),
    'blocks_from_zero_padded_skip_tail_check': ('if (↑s)[idx] = 0#u8 then ok (true, ())',),
    'blocks_from_parts_wrong_dangling': ('if u = 2#usize then', 'NonNull.dangling block.Block'),
    'batch_len_wrong_blocks_per_min': ('OrdUsize.max u 2#usize = core.cmp.impls.OrdUsize.max u 1#usize',),
    'batch_len_add_one': ('core.num.Usize.wrapping_add q 1#usize = q',),
    'batch_is_empty_invert': ('self : block.Batch', '⊢ False'),
    'batch_message_len_add_one': ('wrapping_add', '1#usize', 'ok self.message_len'),
    'batch_message_blocks_strict_oob_check': ('decide (end_u < self.blocks.len) = true',),
    'batch_message_blocks_return_empty_oob': ('block.Blocks.from_trusted_slot self.blocks 0#usize', 'fail Error.panic'),
    'batch_message_blocks_wrong_slot_offset': ('self.blocks.drop 0#usize', 'from_trusted_slot s1 self.message_len'),
}


def verify_witness_axioms(name: str, output: str) -> list[str]:
    seen: list[set[str]] = []
    for m in re.finditer(r"'HexWitness\.refutes' depends on axioms: \[([^\]]*)\]", output):
        seen.append({x.strip() for x in m.group(1).split(',') if x.strip()})
    for _ in re.finditer(r"'HexWitness\.refutes' does not depend on any axioms", output):
        seen.append(set())
    if len(seen) != 1:
        raise AssertionError(f'{name}: expected 1 #print axioms for HexWitness.refutes, got {len(seen)}:\n{output[:1200]}')
    bad = seen[0] - certificate.AXIOMS
    if bad:
        raise AssertionError(f'{name}: HexWitness.refutes depends on non-standard axioms: {bad}')
    return sorted(seen[0])


def verify_rejection(name: str, expected_mod: str, rc: int, output: str) -> str:
    diag = require_rejection(name, expected_mod, rc, output)
    required = CASE_EVIDENCE.get(name)
    if not required:
        raise AssertionError(f'{name}: missing CASE_EVIDENCE entry')
    missing = [tok for tok in required if tok not in output]
    if missing:
        raise AssertionError(
            f'{name}: rejection diagnostic missing expected evidence {missing!r}:\n{output[:1200]}'
        )
    return diag


def reject(folder: Path, name: str, rel_path: str, old_text: str, new_text: str, expected_mod: str, prof: str, target: str = 'aarch64-apple-darwin') -> dict:
    hex_check.validate_target(target)
    t0 = time.monotonic()
    folder = hex_check.ensure_disjoint_from_root(folder)
    folder.mkdir(parents=True, exist_ok=False)
    src = hex_check.stage_workspace(ROOT, folder / 'src')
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
    for s in hex_check.START_FROM:
        charon_cmd += ['--start-from', s]
    for o in hex_check.OPAQUE:
        charon_cmd += ['--opaque', o]
    charon_cmd += ['--', '--lib', '--locked', '--target', target]
    if prof == 'release':
        charon_cmd.append('--release')
    p = subprocess.run(['timeout', '-k', '2s', '180s', *charon_cmd], cwd=src, env=c_env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if p.returncode != 0:
        raise AssertionError(f'{name}: Charon failed unexpectedly:\n{p.stdout}')
    p = subprocess.run([
        'timeout', '-k', '2s', '120s', 'aeneas', '-backend', 'lean', '-namespace', hex_check.NS, '-split-files',
        '-no-progress-bar', '-emit-json', '-max-heartbeats', '8000000',
        '-max-recdepth', '16000', '-print-error-emitters', '-filter-trait-methods',
        '-dest', str(w / 'raw'), str(w / 'api.llbc'),
    ], cwd=src, env=c_env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if p.returncode != 0:
        raise AssertionError(f'{name}: Aeneas failed unexpectedly:\n{p.stdout}')

    hex_check.prepare_generated(w / 'raw', w / 'gen' / 'Api', prof)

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
        (w / 'gen' / 'Api' / 'TypesExternal.lean', w / 'obj' / 'Api' / 'TypesExternal.olean', w / 'gen'),
        (w / 'gen' / 'Api' / 'Types.lean', w / 'obj' / 'Api' / 'Types.olean', w / 'gen'),
        (w / 'gen' / 'Api' / 'FunsExternal.lean', w / 'obj' / 'Api' / 'FunsExternal.olean', w / 'gen'),
        (w / 'gen' / 'Api' / 'Funs.lean', w / 'obj' / 'Api' / 'Funs.olean', w / 'gen'),
    ):
        r = lean_try(src_p, obj_p, root_p)
        if r.returncode != 0:
            raise AssertionError(f'{name}: generated module {src_p.name} failed unexpectedly:\n{r.stdout}')

    r = lean_try(HEX_DIR / f'{expected_mod}.lean', w / 'obj' / f'{expected_mod}.olean', HEX_DIR)
    (w / 'reject.log').write_text(r.stdout)
    diag = verify_rejection(name, expected_mod, r.returncode, r.stdout)

    witness_src = w / 'Witness.lean'
    witness_src.write_text(hex_witnesses.render_witness(name))
    wr = lean_try(witness_src, w / 'obj' / 'Witness.olean', w)
    (w / 'witness.log').write_text(wr.stdout)
    if wr.returncode != 0:
        raise AssertionError(f'{name}: observable refutation witness failed (rc={wr.returncode}):\n{wr.stdout[:2000]}')
    witness_axioms = verify_witness_axioms(name, wr.stdout)

    elapsed = round(time.monotonic() - t0, 2)
    print(f'[hex-control] PASS {name} ({prof}) -> rejected in {expected_mod} + refutation witnessed ({elapsed}s)', flush=True)
    return {
        'name': name,
        'profile': prof,
        'rejected_in': expected_mod,
        'diagnostic': diag,
        'witness_axioms': witness_axioms,
        'seconds': elapsed,
    }


def main():
    if len(sys.argv) > 1:
        out_dir = hex_check.ensure_disjoint_from_root(Path(sys.argv[1]))
        out_dir.mkdir(parents=True, exist_ok=False)
    else:
        tmp = Path(tempfile.mkdtemp(prefix='blake3-hex-controls-'))
        try:
            out_dir = hex_check.ensure_disjoint_from_root(tmp)
        except SystemExit:
            tmp.rmdir()
            raise
    aeb = Path(os.environ['AEB']).resolve()
    leanbin = Path(os.environ['LEANBIN']).resolve()
    hex_check.pinned(dict(os.environ), aeb, leanbin)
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
    print(f'[hex-controls] PASS {len(results)}/{len(CASES)} controls in {summary["seconds"]}s')


if __name__ == '__main__':
    main()
