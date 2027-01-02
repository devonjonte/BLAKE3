"""Extract unmodified blake3-servil-multithreaded (`threads/`) multi-threaded lane-splitting,
FIFO wire-queue, room-refword, park/wake fanout, and lazy Merkle piece-fold APIs
with Charon + Aeneas, prove 20 Lean claims against C2SP Blake3.lean, and replay
the exported proof certificate with leanchecker in both dev and release profiles.

Run from the repository root:
    python3 tools/verify/api/threads_check.py [OUTPUT_DIR] [TARGET]
"""
from pathlib import Path
import shutil
import sys

if not __debug__:
    raise SystemExit('Proof checks require Python assertions; do not use -O')

ROOT = Path(__file__).resolve().parents[3]
API = ROOT / 'tools' / 'verify' / 'api'
THREADS_DIR = API / 'threads'
sys.path.insert(0, str(API))
import driver
from driver import AENEAS, CHARON, LEAN, RUST, SPEC_SHA256, pinned, run, stage_workspace
NS = 'threads_api'

START_FROM = (
    'crate::lanes::parts',
    'crate::lanes::whole',
    'crate::lanes::next_piece_len',
    'crate::pipeline_wire::IndexRing::is_empty',
    'crate::pipeline_wire::IndexRing::front',
    'crate::pipeline_wire::IndexRing::push_back',
    'crate::pipeline_wire::IndexRing::pop_front',
    'crate::pipeline_wire::RoomRefword::from_raw',
    'crate::pipeline_wire::RoomRefword::is_closing',
    'crate::pipeline_wire::RoomRefword::credits',
    'crate::pipeline_wire::ActionExec::from_flags',
    'crate::pipeline_wire::ActionExec::is_custom',
    'crate::pipeline_wire::ActionExec::is_sme2',
    'crate::pipeline::slot_tier',
    'crate::pipeline::merge_pieces',
    'crate::pipeline::push_piece',
    'crate::pipeline::finish_pieces',
    'crate::pipeline::fold_multi_cvs',
    'crate::park::split',
    'crate::wrappers::OutputReader::from_core',
    'crate::wrappers::OutputReader::fill',
    'crate::wrappers::OutputReader::position',
    'crate::wrappers::OutputReader::remaining',
    'crate::wrappers::OutputReader::set_position',
)

OPAQUE = (
    'blake3_servil_core::CHUNK_LEN',
    'blake3_servil_core::Hash',
    'blake3_servil_core::ContextKey',
    'blake3_servil_core::OutputReader',
    'blake3_servil_core::throughput',
    'core::fmt',
    'core::panicking',
)

MODULES = ('Contract', 'Lanes', 'Wire', 'Fold', 'Claims')

CLAIMS = (
    'ThreadsVerify.runtime_consistent',
    'ThreadsVerify.mode_parts_whole_roundtrip',
    'ThreadsVerify.mode_whole_missing_key_refused',
    'ThreadsVerify.next_piece_len_exact',
    'ThreadsVerify.next_piece_len_zero_threads_refused',
    'ThreadsVerify.index_ring_is_empty_exact',
    'ThreadsVerify.index_ring_front_exact',
    'ThreadsVerify.index_ring_push_back_exact',
    'ThreadsVerify.index_ring_push_back_full_refused',
    'ThreadsVerify.index_ring_pop_front_exact',
    'ThreadsVerify.index_ring_fifo_roundtrip',
    'ThreadsVerify.room_refword_disjoint',
    'ThreadsVerify.action_exec_roundtrip',
    'ThreadsVerify.slot_tier_exact',
    'ThreadsVerify.park_split_exact',
    'ThreadsVerify.output_reader_from_core_exact',
    'ThreadsVerify.output_reader_position_remaining_exact',
    'ThreadsVerify.output_reader_set_position_exact',
    'ThreadsVerify.output_reader_fill_c2sp',
    'ThreadsVerify.merge_pieces_noop',
    'ThreadsVerify.merge_pieces_exact',
    'ThreadsVerify.push_piece_exact',
    'ThreadsVerify.finish_pieces_c2sp',
    'ThreadsVerify.finish_pieces_empty_refused',
    'ThreadsVerify.fold_multi_cvs_c2sp',
    'ThreadsVerify.fold_multi_cvs_empty_refused',
)

DEFINITIONS = (
    'threads_api.lanes.parts',
    'threads_api.lanes.whole',
    'threads_api.lanes.next_piece_len',
    'threads_api.pipeline_wire.IndexRing.is_empty',
    'threads_api.pipeline_wire.IndexRing.front',
    'threads_api.pipeline_wire.IndexRing.push_back',
    'threads_api.pipeline_wire.IndexRing.pop_front',
    'threads_api.pipeline_wire.RoomRefword.from_raw',
    'threads_api.pipeline_wire.RoomRefword.is_closing',
    'threads_api.pipeline_wire.RoomRefword.credits',
    'threads_api.pipeline_wire.ActionExec.from_flags',
    'threads_api.pipeline_wire.ActionExec.is_custom',
    'threads_api.pipeline_wire.ActionExec.is_sme2',
    'threads_api.pipeline.slot_tier',
    'threads_api.pipeline.merge_pieces',
    'threads_api.pipeline.push_piece',
    'threads_api.pipeline.finish_pieces',
    'threads_api.pipeline.fold_multi_cvs',
    'threads_api.park.split',
    'threads_api.wrappers.OutputReader.from_core',
    'threads_api.wrappers.OutputReader.fill',
    'threads_api.wrappers.OutputReader.position',
    'threads_api.wrappers.OutputReader.remaining',
    'threads_api.wrappers.OutputReader.set_position',
)

SIGNATURES = """import Claims
open Aeneas Aeneas.Std Result threads_api ThreadsVerify

#check (runtime_consistent : ∃ rt : ThreadsRuntime, ThreadsContract rt)
#check (mode_parts_whole_roundtrip :
    ∀ [ThreadsRuntime] (m : blake3_servil_core.Mode),
      (do let (k, key, ck) ← lanes.parts m; lanes.whole k key ck) = ok m)
#check (next_piece_len_exact :
    ∀ [ThreadsRuntime] (remaining threads : Usize), 0 < threads.val →
      ∃ out k, lanes.next_piece_len remaining threads = ok out ∧
        13 ≤ k ∧ k ≤ 17 ∧ out.val = 2 ^ k ∧
        8192 ≤ out.val ∧ out.val ≤ 131072 ∧ out.val % 1024 = 0 ∧
        have want := min (max (remaining.val / threads.val) 8192) 131072;
        out.val ≤ want ∧ want < 2 * out.val)
#check (index_ring_fifo_roundtrip :
    ∀ [ThreadsRuntime] (r : pipeline_wire.IndexRing),
      ValidRing r → 0 < r.buf.val.length → r.len.val = 0 → ∀ (item : U32),
      ∃ r' : pipeline_wire.IndexRing,
        (do let r1 ← pipeline_wire.IndexRing.push_back r item
            pipeline_wire.IndexRing.pop_front r1) = ok (some item, r') ∧
        r'.len.val = 0 ∧ ringView r' = [])
#check (room_refword_disjoint :
    ∀ [ThreadsRuntime] (raw : Usize),
      ∃ (closing : Bool) (cred : Usize),
        (do let rw ← pipeline_wire.RoomRefword.from_raw raw
            let c ← rw.is_closing
            let k ← rw.credits
            ok (c, k)) = ok (closing, cred) ∧
        closing = decide (2 ^ (UScalarTy.Usize.numBits - 1) ≤ raw.val) ∧
        cred.val = raw.val % 2 ^ (UScalarTy.Usize.numBits - 1) ∧
        cred.val < 2 ^ (UScalarTy.Usize.numBits - 1) ∧
        (if closing then 2 ^ (UScalarTy.Usize.numBits - 1) else 0) + cred.val = raw.val)
#check (park_split_exact :
    ∀ [ThreadsRuntime] (need fanout : Usize),
      ∃ (now owed : Usize),
        park.split need fanout = ok (now, owed) ∧
        now.val = min need.val fanout.val ∧
        now.val ≤ fanout.val ∧
        now.val + owed.val = need.val)
#check (finish_pieces_c2sp :
    ∀ [rt : ThreadsRuntime], ThreadsContract rt →
      ∀ (th : CoreTree) (stack : Slice (Option CoreCv)) (first : CoreCv) (rest : List CoreCv)
        (used : Usize) (count : U64) (last final : CoreLastCv) (len : U64) (l : Nat),
        used.val ≤ popcount64 count → used.val ≤ stack.val.length →
        stack.val.take used.val = (first :: rest).map some →
        ValidPlace l 0 → first.place.val = placeNat l 0 →
        RightFold th rest last final →
        final.first_chunk.val = 2 ^ l → 1024 * 2 ^ l + final.len.val = len.val →
        ∃ h : CoreHash,
          pipeline.finish_pieces th stack used count last len = ok (h, stack) ∧
          bytes h.val = c2spRootBytes th first.value final.value)
"""



def check_axioms(text):
    return driver.check_axioms(text, CLAIMS)


def check_profile_delta(dev_dir: Path, rel_dir: Path) -> dict:
    assert (dev_dir / 'gen' / 'Api' / 'Types.lean').read_text() == (rel_dir / 'gen' / 'Api' / 'Types.lean').read_text()
    df = (dev_dir / 'gen' / 'Api' / 'Funs.lean').read_text()
    rf = (rel_dir / 'gen' / 'Api' / 'Funs.lean').read_text()
    dm, rm = df.count('massert '), rf.count('massert ')
    # dev has debug_assert!(threads > 0) in next_piece_len + assert!(len < cap) in IndexRing::push_back;
    # release drops debug_assert! (remaining / 0 still fails with divisionByZero) and keeps assert!(len < cap).
    assert dm == 2 and rm == 1, (dm, rm)
    ops = ('wrapping_add', 'wrapping_sub', 'wrapping_mul', 'wrapping_shl', 'wrapping_shr')
    dw = sum(df.count(w) for w in ops)
    rw = sum(rf.count(w) for w in ops)
    assert dw == 0 and rw == 16, (dw, rw)
    return {
        'types_identical': True,
        'dev_massert': dm,
        'release_massert': rm,
        'dev_wrapping_ops': dw,
        'release_wrapping_ops': rw,
    }


def extract_and_stage(prof: str, target: str, w: Path, staged_src: Path, c_env: dict):
    charon_cmd = [
        'charon', 'cargo', '--sysroot', 'default', '--preset=aeneas',
        '--dest-file', str(w / 'api.llbc'),
    ]
    for s in START_FROM:
        charon_cmd += ['--start-from', s]
    for o in OPAQUE:
        charon_cmd += ['--opaque', o]
    charon_cmd += ['--', '--manifest-path', 'threads/Cargo.toml', '--lib', '--locked', '--target', target]
    if prof == 'release':
        charon_cmd.append('--release')
    run(charon_cmd, cwd=staged_src, env=c_env, out=w / 'charon.log', timeout=180)
    run([
        'aeneas', '-backend', 'lean', '-namespace', NS, '-split-files',
        '-no-progress-bar', '-emit-json', '-max-heartbeats', '4000000',
        '-max-recdepth', '4000', '-print-error-emitters', '-filter-trait-methods',
        '-dest', str(w / 'raw'), str(w / 'api.llbc'),
    ], cwd=staged_src, env=c_env, out=w / 'aeneas.log', timeout=120)

    shutil.copy2(THREADS_DIR / 'Api' / 'TypesExternal.lean', w / 'gen' / 'Api' / 'TypesExternal.lean')
    shutil.copy2(THREADS_DIR / 'Api' / 'FunsExternal.lean', w / 'gen' / 'Api' / 'FunsExternal.lean')
    types = (w / 'raw' / 'Types.lean').read_text().replace('public import TypesExternal', 'public import Api.TypesExternal')
    (w / 'gen' / 'Api' / 'Types.lean').write_text(types)
    funs = (w / 'raw' / 'Funs.lean').read_text()
    funs = funs.replace('public import Types', 'public import Api.Types')
    funs = funs.replace('public import FunsExternal', 'public import Api.FunsExternal')
    marker = f'namespace {NS}\n'
    assert marker in funs
    funs = funs.replace(marker, marker + 'variable [ThreadsRuntime]\n', 1)
    (w / 'gen' / 'Api' / 'Funs.lean').write_text(funs)


SPEC = driver.SuiteSpec(
    name='threads',
    suite_dir=THREADS_DIR,
    ns=NS,
    start_from=START_FROM,
    opaque=OPAQUE,
    modules=MODULES,
    claims=CLAIMS,
    definitions=DEFINITIONS,
    signatures=SIGNATURES,
    prepare_generated=None,
    check_profile_delta=lambda dev, rel, _res: check_profile_delta(dev, rel),
    extract_hook=extract_and_stage,
)


def verify_profile(prof: str, target: str, out_dir: Path, staged_src: Path, env: dict, aeb: Path, leanbin: Path, *, replay: bool = True):
    return driver.verify_profile(SPEC, prof, target, out_dir, staged_src, env, aeb, leanbin, replay=replay)


def main():
    driver.run_main(SPEC)


if __name__ == '__main__':
    main()
