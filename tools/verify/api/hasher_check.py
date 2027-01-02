"""Extract unmodified blake3-servil-core hasher/incremental/Hash/convenience APIs
with Charon + Aeneas, prove 16 Lean claims against C2SP Blake3.lean, and replay
the exported proof certificate with leanchecker in both dev and release profiles.

Run from the repository root:
    python3 tools/verify/api/hasher_check.py [OUTPUT_DIR] [TARGET]
"""
from pathlib import Path
import shutil
import sys

ROOT = Path(__file__).resolve().parents[3]
API = ROOT / 'tools' / 'verify' / 'api'
HASHER_DIR = API / 'hasher'
sys.path.insert(0, str(API))
import certificate
import driver
from driver import AENEAS, CHARON, LEAN, RUST, SPEC_SHA256, ensure_disjoint_from_root, pinned, run, stage_workspace
NS = 'hasher_api'

START_FROM = (
    'crate::hasher::push',
    'crate::hasher::fill',
    'crate::Hash::from_slice',
    'crate::Hash::from_bytes',
    'crate::Hash::as_bytes',
    'crate::convenience::hash',
    'crate::incremental::check_input_room',
    'crate::incremental::Hasher::count',
    'crate::incremental::Hasher::is_plain_single_chunk_staged',
)

OPAQUE = (
    'crate::hasher::CvStack',
    'crate::hasher::_::merge',
    'crate::hasher::_::push',
    'crate::incremental::stage::Stage',
    'crate::incremental::stage::_::len',
    'crate::hash_serial_cold',
    'crate::platform::_::compress_in_place',
    'crate::platform::_::compress_blocks',
    'crate::platform::_::compress_xof',
    'crate::platform::_::xof_many',
    'crate::platform::_::simd_degree',
    'crate::platform::_::hash_many',
    'crate::platform::_::detect',
    'core::fmt::_',
)

MODULES = ('Contract', 'HashApi', 'State', 'StackFill', 'Claims')

CLAIMS = (
    'HasherVerify.runtime_consistent',
    'HasherVerify.hash_bytes_roundtrip',
    'HasherVerify.hash_from_slice_ok',
    'HasherVerify.hash_from_slice_err',
    'HasherVerify.convenience_hash_c2sp',
    'HasherVerify.check_input_room_ok',
    'HasherVerify.check_input_room_overflow',
    'HasherVerify.domain_is_plain_exact',
    'HasherVerify.hasher_core_count_exact',
    'HasherVerify.hasher_count_exact',
    'HasherVerify.is_plain_single_chunk_staged_exact',
    'HasherVerify.hasher_ones_exact',
    'HasherVerify.hasher_push_exact',
    'HasherVerify.hasher_fill_empty_noop',
    'HasherVerify.hasher_fill_partial_no_rollover',
    'HasherVerify.hasher_fill_rollover_exact',
)

DEFINITIONS = (
    'hasher_api.Hash.as_bytes',
    'hasher_api.Hash.from_bytes',
    'hasher_api.Hash.from_slice',
    'hasher_api.convenience.hash',
    'hasher_api.incremental.check_input_room',
    'hasher_api.domain.Domain.is_plain',
    'hasher_api.incremental.HasherCore.count',
    'hasher_api.incremental.Hasher.count',
    'hasher_api.incremental.Hasher.is_plain_single_chunk_staged',
    'hasher_api.hasher.ones',
    'hasher_api.hasher.push',
    'hasher_api.hasher.fill',
)

SIGNATURES = """import Claims
open Aeneas Aeneas.Std Result hasher_api HasherVerify

#check (runtime_consistent : ∃ rt : HasherRuntime, RuntimeContract rt)
#check (hash_from_slice_ok :
    ∀ [HasherRuntime] (s : S U8), s.val.length = 32 →
      ∃ h : Hash, Hash.from_slice s = ok (.Ok h) ∧ h.val = s.val)
#check (convenience_hash_c2sp :
    ∀ [rt : HasherRuntime], RuntimeContract rt → ∀ (input : S U8),
      ∃ h : Hash, convenience.hash input = ok h ∧ h.val.map byte = c2spHash input.val)
#check (check_input_room_ok :
    ∀ [HasherRuntime] (count : U64) (incoming : Usize),
      count.val + incoming.val < 2 ^ 64 → incremental.check_input_room count incoming = ok ())
#check (check_input_room_overflow :
    ∀ [HasherRuntime] (count : U64) (incoming : Usize),
      2 ^ 64 ≤ count.val + incoming.val → incremental.check_input_room count incoming = fail .panic)
#check (hasher_push_exact :
    ∀ [rt : HasherRuntime], RuntimeContract rt →
      ∀ {H : Type} (hi : hasher.Hooks H) (k : hasher.Kernels H)
        (stack : hasher.CvStack) (counter : U64) (cv : CvBytes),
        ∃ merged : hasher.CvStack,
          hasher.push hi k stack cv counter = ok (merged ++ [cv]) ∧
          merged.length ≤ max (popcount64 counter) stack.length ∧
          (popcount64 counter ≤ stack.length → (merged ++ [cv]).length = popcount64 counter + 1))
"""


def check_axioms(text):
    return driver.check_axioms(text, CLAIMS)


def check_profile_delta(dev_dir: Path, rel_dir: Path) -> dict:
    assert (dev_dir / 'gen' / 'Api' / 'Types.lean').read_text() == (rel_dir / 'gen' / 'Api' / 'Types.lean').read_text()
    df = (dev_dir / 'gen' / 'Api' / 'Funs.lean').read_text()
    rf = (rel_dir / 'gen' / 'Api' / 'Funs.lean').read_text()
    dm, rm = df.count('massert '), rf.count('massert ')
    assert dm == 1 and rm == 1, (dm, rm)
    dw = sum(df.count(w) for w in ('wrapping_add', 'wrapping_sub', 'wrapping_mul'))
    rw = sum(rf.count(w) for w in ('wrapping_add', 'wrapping_sub', 'wrapping_mul'))
    assert dw == 0 and rw == 16, (dw, rw)
    return {
        'types_identical': True,
        'dev_massert': dm,
        'release_massert': rm,
        'dev_wrapping_ops': dw,
        'release_wrapping_ops': rw,
    }


def prepare_generated(raw_dir: Path, gen_api: Path):
    shutil.copy2(HASHER_DIR / 'Api' / 'TypesExternal.lean', gen_api / 'TypesExternal.lean')
    shutil.copy2(HASHER_DIR / 'Api' / 'FunsExternal.lean', gen_api / 'FunsExternal.lean')
    (gen_api / 'Types.lean').write_text(
        (raw_dir / 'Types.lean').read_text().replace('public import TypesExternal', 'public import Api.TypesExternal')
    )
    funs = (raw_dir / 'Funs.lean').read_text()
    funs = funs.replace('public import Types', 'public import Api.Types')
    funs = funs.replace('public import FunsExternal', 'public import Api.FunsExternal')
    marker = f'namespace {NS}\n'
    assert marker in funs
    funs = funs.replace(marker, marker + 'variable [rt : HasherRuntime]\n', 1)
    (gen_api / 'Funs.lean').write_text(funs)


SPEC = driver.SuiteSpec(
    name='hasher',
    suite_dir=HASHER_DIR,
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
