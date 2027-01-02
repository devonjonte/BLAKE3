"""Extract unmodified blake3-servil-core public TreeHasher and convenience::hash_xof
APIs with Charon + Aeneas, prove 29 Lean claims against C2SP Blake3.lean, and
replay the exported proof certificate with leanchecker in both dev and release
profiles.

Run from the repository root:
    python3 tools/verify/api/tree_check.py [OUTPUT_DIR] [TARGET]
"""
from pathlib import Path
import shutil
import sys

ROOT = Path(__file__).resolve().parents[3]
API = ROOT / 'tools' / 'verify' / 'api'
TREE_DIR = API / 'tree'
sys.path.insert(0, str(API))
import certificate
import driver
from driver import AENEAS, CHARON, LEAN, RUST, SPEC_SHA256, ensure_disjoint_from_root, pinned, run, stage_workspace
NS = 'tree_api'

START_FROM = (
    'crate::convenience::hash_xof',
    'crate::throughput::TreeHasher::new',
    'crate::throughput::TreeHasher::on_this_core',
    'crate::throughput::TreeHasher::turn',
    'crate::throughput::TreeHasher::turn_if',
    'crate::throughput::TreeHasher::hash',
    'crate::throughput::TreeHasher::hasher',
    'crate::throughput::TreeHasher::compressor',
    'crate::throughput::TreeHasher::subtree_cv',
    'crate::throughput::TreeHasher::subtree_cv_under',
    'crate::throughput::TreeHasher::subtree_halves',
    'crate::throughput::TreeHasher::last_cv',
    'crate::throughput::TreeHasher::root_children',
    'crate::throughput::TreeHasher::root_hash',
    'crate::throughput::last_max',
    'crate::throughput::left_len',
)

OPAQUE = (
    'crate::domain::_::from_mode',
    'crate::platform::_',
    'crate::platform::_::_',
    'crate::neon_hybrid::_',
    'crate::throughput::aarch64_parent_compress',
    'crate::throughput::_::cv_on',
    'crate::throughput::_::halves_on',
    'crate::hash_one_block_root',
    'crate::hash_serial_on',
    'crate::prefetch_cold',
    'crate::subtree_output',
    'crate::incremental::_',
    'crate::incremental::_::_',
    'core::fmt',
    'core::panicking',
)

MODULES = ('Contract', 'LeftAndLast', 'RootAndApi', 'Claims')

CLAIMS = (
    'TreeVerify.runtime_consistent',
    'TreeVerify.left_len_c2sp',
    'TreeVerify.left_len_bounds',
    'TreeVerify.left_len_refuses',
    'TreeVerify.last_max_zero',
    'TreeVerify.last_max_pos',
    'TreeVerify.last_max_refuses',
    'TreeVerify.tree_hasher_new_c2sp',
    'TreeVerify.tree_hasher_on_this_core_exact',
    'TreeVerify.tree_hasher_turn_threshold',
    'TreeVerify.tree_hasher_hash_c2sp',
    'TreeVerify.subtree_cv_c2sp',
    'TreeVerify.subtree_cv_refuses_bad_len',
    'TreeVerify.subtree_cv_under_pins_core',
    'TreeVerify.subtree_cv_under_c2sp',
    'TreeVerify.subtree_halves_c2sp',
    'TreeVerify.subtree_halves_refuses_level_zero',
    'TreeVerify.last_cv_c2sp',
    'TreeVerify.last_cv_refuses_empty',
    'TreeVerify.last_cv_refuses_oversized',
    'TreeVerify.root_children_valid',
    'TreeVerify.root_children_refuses_nonzero_index',
    'TreeVerify.root_children_refuses_chunk_mismatch',
    'TreeVerify.root_children_refuses_len_mismatch',
    'TreeVerify.root_hash_c2sp',
    'TreeVerify.root_hash_refuses_truncation',
    'TreeVerify.hash_xof_c2sp',
    'TreeVerify.tree_hasher_hasher_exact',
    'TreeVerify.tree_hasher_compressor_exact',
)

DEFINITIONS = (
    'tree_api.convenience.hash_xof',
    'tree_api.throughput.TreeHasher.new',
    'tree_api.throughput.TreeHasher.on_this_core',
    'tree_api.throughput.TreeHasher.turn_if',
    'tree_api.throughput.TreeHasher.turn',
    'tree_api.throughput.TreeHasher.hash',
    'tree_api.throughput.TreeHasher.hasher',
    'tree_api.throughput.TreeHasher.compressor',
    'tree_api.throughput.TreeHasher.hash_long',
    'tree_api.throughput.TreeHasher.bare_root_hash',
    'tree_api.throughput.TreeHasher.subtree_cv_on_platform',
    'tree_api.throughput.TreeHasher.subtree_cv',
    'tree_api.throughput.TreeHasher.subtree_cv_under',
    'tree_api.throughput.TreeHasher.subtree_halves',
    'tree_api.throughput.TreeHasher.last_cv',
    'tree_api.throughput.TreeHasher.root_children',
    'tree_api.throughput.TreeHasher.root_hash',
    'tree_api.throughput.last_max',
    'tree_api.throughput.left_len',
)

SIGNATURES = """import Claims
open Aeneas Aeneas.Std Result tree_api TreeVerify

#check (runtime_consistent : ∃ rt : TreeRuntime, TreeContract rt)
#check (left_len_c2sp :
    ∀ [TreeRuntime] (len : U64), 1024 < len.val →
      ∃ out : U64, throughput.left_len len = ok out ∧
        out.val = 1024 * Blake3.leftCount ((len.val + 1023) / 1024))
#check (tree_hasher_hash_c2sp :
    ∀ [rt : TreeRuntime], TreeContract rt →
      ∀ (th : throughput.TreeHasher) (input : Slice U8),
        ∃ out : Hash,
          throughput.TreeHasher.hash th input = ok out ∧
          bytes out.val =
            Blake3.blake3 (cvWords th.domain.key) (u8ToWord th.domain.flags) (bytes input.val) 32)
#check (root_hash_c2sp :
    ∀ [rt : TreeRuntime], TreeContract rt →
      ∀ (th : throughput.TreeHasher) (left : throughput.Cv) (right : throughput.LastCv)
        (len : U64) (l : Nat),
        l ≤ 53 → left.place.val = placeNat l 0 → right.first_chunk.val = 2 ^ l →
        1024 * 2 ^ l + right.len.val = len.val →
        ∃ out : Hash,
          throughput.TreeHasher.root_hash th left right len = ok out ∧
          bytes out.val =
            c2spParentRootBytes (cvWords th.domain.key) (u8ToWord th.domain.flags)
              left.value right.value)
#check (hash_xof_c2sp :
    ∀ [rt : TreeRuntime], TreeContract rt → ∀ (mode : Mode) (input : Slice U8),
      ∃ r : OutputReader,
        convenience.hash_xof mode input = ok r ∧
        r.inner.counter = 0#u64 ∧
        r.inner.platform = .detected ∧
        r.position_within_block = 0#u8 ∧
        r.cache_valid = false ∧
        ∀ outLen : Nat,
          Blake3.output (outputToNode r.inner) outLen =
            Blake3.blake3 (modeKey mode) (modeFlags mode) (bytes input.val) outLen)
#check (tree_hasher_hasher_exact :
    ∀ [rt : TreeRuntime], TreeContract rt →
      ∀ (th : throughput.TreeHasher),
        ∃ h : incremental.Hasher,
          throughput.TreeHasher.hasher th = ok h ∧
          h.key = th.domain.key ∧
          h.flags = th.domain.flags ∧
          h.platform = th.platform ∧
          h.absorbed = [])
#check (tree_hasher_compressor_exact :
    ∀ [TreeRuntime] (th : throughput.TreeHasher),
      throughput.TreeHasher.compressor th =
        ok { domain := th.domain, platform := th.platform })
"""


def check_axioms(text):
    return driver.check_axioms(text, CLAIMS)


def check_profile_delta(dev_dir: Path, rel_dir: Path) -> dict:
    assert (dev_dir / 'gen' / 'Api' / 'Types.lean').read_text() == (rel_dir / 'gen' / 'Api' / 'Types.lean').read_text()
    df = (dev_dir / 'gen' / 'Api' / 'Funs.lean').read_text()
    rf = (rel_dir / 'gen' / 'Api' / 'Funs.lean').read_text()
    dm, rm = df.count('massert '), rf.count('massert ')
    assert dm == 7 and rm == 7, (dm, rm)
    ops = ('wrapping_add', 'wrapping_sub', 'wrapping_mul', 'wrapping_shl', 'wrapping_shr')
    dw = sum(df.count(w) for w in ops)
    rw = sum(rf.count(w) for w in ops)
    assert dw == 1 and rw == 28, (dw, rw)
    return {
        'types_identical': True,
        'dev_massert': dm,
        'release_massert': rm,
        'dev_wrapping_ops': dw,
        'release_wrapping_ops': rw,
    }


def prepare_generated(raw_dir: Path, gen_api: Path):
    shutil.copy2(TREE_DIR / 'Api' / 'TypesExternal.lean', gen_api / 'TypesExternal.lean')
    shutil.copy2(TREE_DIR / 'Api' / 'FunsExternal.lean', gen_api / 'FunsExternal.lean')
    types = (raw_dir / 'Types.lean').read_text()
    types = types.replace('public import TypesExternal', 'public import Api.TypesExternal')
    funs = (raw_dir / 'Funs.lean').read_text()
    funs = funs.replace('public import Types', 'public import Api.Types')
    funs = funs.replace('public import FunsExternal', 'public import Api.FunsExternal')
    types, funs = certificate.fix_nonzero_trait(types, funs)
    (gen_api / 'Types.lean').write_text(types)
    marker = f'namespace {NS}\n'
    assert marker in funs
    funs = funs.replace(marker, marker + 'variable [rt : TreeRuntime]\n', 1)
    (gen_api / 'Funs.lean').write_text(funs)


SPEC = driver.SuiteSpec(
    name='tree',
    suite_dir=TREE_DIR,
    ns=NS,
    start_from=START_FROM,
    opaque=OPAQUE,
    modules=MODULES,
    claims=CLAIMS,
    definitions=DEFINITIONS,
    signatures=SIGNATURES,
    prepare_generated=lambda raw, gen, _prof: prepare_generated(raw, gen),
    check_profile_delta=lambda dev, rel, _res: check_profile_delta(dev, rel),
)


def verify_profile(prof: str, target: str, out_dir: Path, staged_src: Path, env: dict, aeb: Path, leanbin: Path, *, replay: bool = True):
    return driver.verify_profile(SPEC, prof, target, out_dir, staged_src, env, aeb, leanbin, replay=replay)


def main():
    driver.run_main(SPEC)


if __name__ == '__main__':
    main()
