"""Extract unmodified blake3-servil-core public Hasher / HasherCore lifecycle
functions with Charon and Aeneas, prove all 25 Lean 4.36.0 claims against
C2SP Blake3.lean, and replay the exported proof certificate with leanchecker
in both Cargo dev and release profiles.

Run from the repository root:
    python3 tools/verify/api/inc_check.py [OUTPUT_DIR] [TARGET]
"""
from pathlib import Path
import shutil
import sys

API = Path(__file__).resolve().parent
INC_DIR = API / 'inc'
ROOT = API.parents[2]
sys.path.insert(0, str(API))
import certificate
import driver
from driver import AENEAS, CHARON, LEAN, RUST, SPEC_SHA256, ensure_disjoint_from_root, pinned, run, stage_workspace
NS = 'inc_api'

START_FROM = (
    'crate::incremental::Hasher::new_with_domain',
    'crate::incremental::Hasher::on_this_core',
    'crate::incremental::Hasher::is_plain',
    'crate::incremental::Hasher::reset',
    'crate::incremental::Hasher::take_held',
    'crate::incremental::Hasher::root_output',
    'crate::incremental::Hasher::finalize',
    'crate::incremental::Hasher::finalize_xof',
    'crate::incremental::Hasher::update',
    'crate::incremental::HasherCore::reset',
    'crate::incremental::HasherCore::push_group',
    'crate::incremental::HasherCore::update',
    'crate::incremental::HasherCore::final_output',
)

OPAQUE = (
    'crate::incremental::stage::Stage',
    'crate::incremental::stage::_::_',
    'crate::incremental::HasherKernels',
    'crate::incremental::HasherHooks',
    'crate::incremental::Pool',
    'crate::incremental::_::check_room',
    'crate::incremental::_::gather_part',
    'crate::incremental::_::update_groups_guarded',
    'crate::incremental::_::flush_stage_guarded',
    'crate::incremental::_::update_groups',
    'crate::incremental::_::update_pooled',
    'crate::incremental::_::kernels',
    'crate::incremental::kernels_on',
    'crate::incremental::_::subtree_cv',
    'crate::incremental::_::children',
    'crate::incremental::_::cuts',
    'crate::incremental::_::cut',
    'crate::incremental::_::parents',
    'crate::incremental::_::buffer_cap',
    'crate::hasher::CvStack',
    'crate::hasher::ChunkState',
    'crate::hasher::Output',
    'crate::hasher::Kernels',
    'crate::hasher::_::_',
    'crate::hasher::le_bytes',
    'crate::hasher::final_node',
    'crate::hasher::above',
    'crate::hasher::feed',
    'crate::hasher::fill',
    'crate::hasher::push',
    'crate::hasher::parent_output',
    'crate::platform::_::_',
    'crate::platform::_',
    'crate::sme2::_',
    'crate::neon_hybrid::_',
    'crate::tree::_',
    'crate::tree::_::_',
    'crate::hash_one_chunk_root',
    'crate::hash_serial_from',
    'crate::hash_serial_cold',
    'crate::hash_serial_on',
    'crate::subtree_output',
    'crate::compress_chunks_parallel',
    'crate::compress_parents_parallel',
    'crate::prefetch_cold',
    'crate::prefetch_kernels',
    'crate::prefetch_update_kernels',
    'crate::OutputReader',
    'crate::_::new',
    'core::fmt::_',
)

MODULES = ('Contract', 'GroupPush', 'Lifecycle', 'Claims')

CLAIMS = (
    'IncVerify.runtime_consistent',
    'IncVerify.new_with_domain_exact',
    'IncVerify.is_plain_exact',
    'IncVerify.fresh_key_ok',
    'IncVerify.fresh_key_nonfresh_refused',
    'IncVerify.push_group_overflow_refused',
    'IncVerify.push_group_nonempty_chunk_refused',
    'IncVerify.push_group_unaligned_counter_refused',
    'IncVerify.push_group_first_group_two_halves',
    'IncVerify.push_group_later_group_single_cv',
    'IncVerify.take_held_exact',
    'IncVerify.take_held_short_stage_refused',
    'IncVerify.hasher_core_reset_exact',
    'IncVerify.hasher_reset_exact',
    'IncVerify.root_output_empty_stage_c2sp',
    'IncVerify.root_output_partial_chunk_c2sp',
    'IncVerify.root_output_unaligned_counter_c2sp',
    'IncVerify.root_output_tail_apart_zero_c2sp',
    'IncVerify.root_output_tail_apart_above_c2sp',
    'IncVerify.finalize_c2sp',
    'IncVerify.finalize_xof_c2sp',
    'IncVerify.update_c2sp',
    'IncVerify.update_split_c2sp',
    'IncVerify.on_this_core_exact',
    'IncVerify.on_this_core_finalize_c2sp',
)

DEFINITIONS = (
    'inc_api.incremental.Hasher.new_with_domain',
    'inc_api.incremental.Hasher.on_this_core',
    'inc_api.incremental.Hasher.is_plain',
    'inc_api.incremental.Hasher.fresh_key',
    'inc_api.incremental.Hasher.take_held',
    'inc_api.incremental.Hasher.root_output',
    'inc_api.incremental.Hasher.finalize',
    'inc_api.incremental.Hasher.finalize_xof',
    'inc_api.incremental.Hasher.update',
    'inc_api.incremental.Hasher.update_longer',
    'inc_api.incremental.Hasher.gather',
    'inc_api.incremental.Hasher.reset',
    'inc_api.incremental.Hasher.count',
    'inc_api.incremental.HasherCore.reset',
    'inc_api.incremental.HasherCore.count',
    'inc_api.incremental.HasherCore.merge_cv_stack',
    'inc_api.incremental.HasherCore.push_cv',
    'inc_api.incremental.HasherCore.push_group',
    'inc_api.incremental.HasherCore.update',
    'inc_api.incremental.HasherCore.final_output',
    'inc_api.incremental.check_input_room',
    'inc_api.hasher.ones',
)


def check_axioms(text):
    return driver.check_axioms(text, CLAIMS)


def check_profile_delta(dev_dir: Path, rel_dir: Path) -> dict:
    assert (dev_dir / 'gen' / 'Api' / 'Types.lean').read_text() == (rel_dir / 'gen' / 'Api' / 'Types.lean').read_text()
    df = (dev_dir / 'gen' / 'Api' / 'Funs.lean').read_text()
    rf = (rel_dir / 'gen' / 'Api' / 'Funs.lean').read_text()
    dm, rm = df.count('massert '), rf.count('massert ')
    # Both dev and release preserve both assert!(chunk.count() == 0) and assert!(counter % CHUNKS == 0) in push_group.
    assert dm == 2 and rm == 2, (dm, rm)
    ops = ('wrapping_add', 'wrapping_sub', 'wrapping_mul', 'wrapping_shl', 'wrapping_shr')
    dw = sum(df.count(w) for w in ops)
    rw = sum(rf.count(w) for w in ops)
    # dev has 1 explicit wrapping_add in update_longer (CHUNK_LEN + 1); release adds 4 wrapping ops in
    # check_input_room (1), HasherCore::count (2), and Hasher::count (1).
    assert dw == 1 and rw == 5, (dw, rw)
    return {
        'types_identical': True,
        'dev_massert': dm,
        'release_massert': rm,
        'dev_wrapping_ops': dw,
        'release_wrapping_ops': rw,
    }


def prepare_generated(raw_dir: Path, gen_api: Path):
    shutil.copy2(INC_DIR / 'Api' / 'TypesExternal.lean', gen_api / 'TypesExternal.lean')
    shutil.copy2(INC_DIR / 'Api' / 'FunsExternal.lean', gen_api / 'FunsExternal.lean')
    types_text = (raw_dir / 'Types.lean').read_text()
    funs_text = (raw_dir / 'Funs.lean').read_text().replace('Aeneas.Std.toStr', 'toStr')
    funs_text = funs_text.replace(f'namespace {NS}\n', f'namespace {NS}\nvariable [IncRuntime]\n', 1)
    (gen_api / 'Types.lean').write_text(types_text)
    (gen_api / 'Funs.lean').write_text(funs_text)


def extract_and_stage(prof: str, target: str, w: Path, staged_src: Path, c_env: dict):
    driver.extract_charon_aeneas(
        prof=prof, target=target, w=w, staged_src=staged_src, c_env=c_env,
        ns=NS, start_from=START_FROM, opaque=OPAQUE, max_heartbeats=4000000, max_recdepth=4000,
    )
    prepare_generated(w / 'raw', w / 'gen' / 'Api')


SPEC = driver.SuiteSpec(
    name='inc',
    suite_dir=INC_DIR,
    ns=NS,
    start_from=START_FROM,
    opaque=OPAQUE,
    modules=MODULES,
    claims=CLAIMS,
    definitions=DEFINITIONS,
    signatures=None,
    prepare_generated=None,
    check_profile_delta=lambda dev, rel, _res: check_profile_delta(dev, rel),
    extract_hook=extract_and_stage,
    max_heartbeats=4000000,
    max_recdepth=4000,
)


def verify_profile(prof: str, target: str, out_dir: Path, staged_src: Path, env: dict, aeb: Path, leanbin: Path, replay: bool = True) -> dict:
    return driver.verify_profile(SPEC, prof, target, out_dir, staged_src, env, aeb, leanbin, replay=replay)


def main():
    driver.run_main(SPEC)


if __name__ == '__main__':
    main()
