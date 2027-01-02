"""Extract unmodified blake3-servil-core constant-time, C ABI descriptor,
Domain/Mode key-derivation, and parallel Merkle-tree algebra APIs with
Charon + Aeneas, prove 26 Lean claims against C2SP Blake3.lean, and replay
the exported proof certificate with leanchecker in both dev and release profiles.

Run from the repository root:
    python3 tools/verify/api/extra_check.py [OUTPUT_DIR] [TARGET]
"""
from pathlib import Path
import shutil
import sys

ROOT = Path(__file__).resolve().parents[3]
API = ROOT / 'tools' / 'verify' / 'api'
EXTRA_DIR = API / 'extra'
sys.path.insert(0, str(API))
import certificate
import driver
from driver import AENEAS, CHARON, LEAN, RUST, SPEC_SHA256, ensure_disjoint_from_root, pinned, run, stage_workspace
NS = 'extra_api'

START_FROM = (
    'crate::ct::eq_slice_32',
    'crate::throughput::level_of',
    'crate::throughput::subtree_place',
    'crate::throughput::half_places',
    'crate::throughput::Cv::halves_bytes',
    'crate::throughput::Cv::as_bytes',
    'crate::throughput::Cv::level',
    'crate::throughput::Cv::index',
    'crate::throughput::LastCv::as_bytes',
    'crate::throughput::LastCv::first_chunk',
    'crate::throughput::LastCv::len',
    'crate::throughput::TreeHasher::of_domain',
    'crate::throughput::TreeHasher::last_parent_cv',
    'crate::ContextKey::new',
    'crate::domain::Domain::from_mode',
    'crate::domain::Domain::key',
    'crate::domain::Domain::flags',
    'crate::ContextKey::as_bytes',
    'crate::ContextKey::from_bytes',
    'crate::Hash::as_slice',
    'crate::output_common::Input::new',
)

OPAQUE = (
    'crate::ct::eq_32',
    'crate::throughput::_::bare_parent_cv',
    'crate::hash_serial',
    'core::fmt',
    'core::panicking',
)

MODULES = ('Contract', 'CtDesc', 'DomainMode', 'TreeAlgebra', 'Claims')

CLAIMS = (
    'ExtraVerify.runtime_consistent',
    'ExtraVerify.eq_slice_32_wrong_len',
    'ExtraVerify.eq_slice_32_exact',
    'ExtraVerify.context_key_roundtrip',
    'ExtraVerify.hash_as_slice_exact',
    'ExtraVerify.input_new_zero_pad',
    'ExtraVerify.context_key_c2sp',
    'ExtraVerify.words_from_le_bytes_32_c2sp',
    'ExtraVerify.domain_plain_c2sp',
    'ExtraVerify.domain_from_mode_plain',
    'ExtraVerify.domain_from_mode_keyed',
    'ExtraVerify.domain_from_mode_derive_key',
    'ExtraVerify.tree_hasher_of_domain_exact',
    'ExtraVerify.level_of_exact',
    'ExtraVerify.level_of_refuses',
    'ExtraVerify.place_exact',
    'ExtraVerify.place_invalid',
    'ExtraVerify.subtree_place_exact',
    'ExtraVerify.subtree_place_refuses_bad_len',
    'ExtraVerify.half_places_exact',
    'ExtraVerify.cv_accessors_exact',
    'ExtraVerify.last_cv_accessors_exact',
    'ExtraVerify.halves_bytes_exact',
    'ExtraVerify.halves_bytes_refuses',
    'ExtraVerify.last_parent_cv_c2sp',
    'ExtraVerify.last_parent_cv_refuses_non_siblings',
)

DEFINITIONS = (
    'extra_api.ct.eq_slice_32',
    'extra_api.ContextKey.from_bytes',
    'extra_api.ContextKey.as_bytes',
    'extra_api.Hash.as_slice',
    'extra_api.output_common.Input.new',
    'extra_api.ContextKey.new',
    'extra_api.platform.words_from_le_bytes_32',
    'extra_api.domain.Domain.plain',
    'extra_api.domain.Domain.from_mode',
    'extra_api.domain.Domain.impl.key',
    'extra_api.domain.Domain.impl.flags',
    'extra_api.throughput.TreeHasher.of_domain',
    'extra_api.throughput.level_of',
    'extra_api.throughput.place',
    'extra_api.throughput.subtree_place',
    'extra_api.throughput.half_places',
    'extra_api.throughput.Cv.as_bytes',
    'extra_api.throughput.Cv.level',
    'extra_api.throughput.Cv.index',
    'extra_api.throughput.Cv.halves_bytes',
    'extra_api.throughput.LastCv.as_bytes',
    'extra_api.throughput.LastCv.impl.first_chunk',
    'extra_api.throughput.LastCv.impl.len',
    'extra_api.throughput.TreeHasher.last_parent_cv',
)

SIGNATURES = """import Claims
open Aeneas Aeneas.Std Result extra_api ExtraVerify

#check (runtime_consistent : ∃ rt : ExtraRuntime, ExtraContract rt)
#check (eq_slice_32_exact :
    ∀ [rt : ExtraRuntime], ExtraContract rt → ∀ (a : CvBytes) (b : Slice U8),
      ct.eq_slice_32 a b = ok (decide (b.val = a.val)))
#check (input_new_zero_pad :
    ∀ [ExtraRuntime] (block : Std.Array U8 64#usize) (cv : CV) (len flags : U8),
      ∃ inp : output_common.Input,
        output_common.Input.new block cv len flags = ok inp ∧
        inp.block = block ∧ inp.cv = cv ∧ inp.len = len ∧ inp.flags = flags ∧
        inp._pad.val = [0#u8, 0#u8, 0#u8, 0#u8, 0#u8, 0#u8])
#check (context_key_c2sp :
    ∀ [rt : ExtraRuntime], ExtraContract rt → ∀ (context : Str),
      ∃ ck : ContextKey,
        ContextKey.new context = ok ck ∧
        bytes ck.val = Blake3.blake3 Blake3.IV Blake3.DERIVE_KEY_CONTEXT (bytes context.val) 32)
#check (words_from_le_bytes_32_c2sp :
    ∀ [ExtraRuntime] (k : CvBytes),
      ∃ out : CV,
        platform.words_from_le_bytes_32 k = ok out ∧
        cvWords out = Blake3.wordsLE (bytes k.val) 0 8)
#check (domain_from_mode_keyed :
    ∀ [ExtraRuntime] (k : CvBytes),
      ∃ d : domain.Domain,
        domain.Domain.from_mode (.Keyed k) = ok d ∧
        cvWords d.key = Blake3.wordsLE (bytes k.val) 0 8 ∧
        UInt32.ofBitVec (d.flags.bv.zeroExtend 32) = Blake3.KEYED_HASH)
#check (domain_from_mode_derive_key :
    ∀ [ExtraRuntime] (ck : ContextKey),
      ∃ d : domain.Domain,
        domain.Domain.from_mode (.DeriveKey ck) = ok d ∧
        cvWords d.key = Blake3.wordsLE (bytes ck.val) 0 8 ∧
        UInt32.ofBitVec (d.flags.bv.zeroExtend 32) = Blake3.DERIVE_KEY_MATERIAL)
#check (level_of_exact :
    ∀ [ExtraRuntime] (len : U64) (k : Nat), k ≤ 53 → len.val = 1024 * 2 ^ k →
      ∃ out : U32, throughput.level_of len = ok out ∧ out.val = k)
#check (last_parent_cv_c2sp :
    ∀ [rt : ExtraRuntime], ExtraContract rt →
      ∀ (th : throughput.TreeHasher) (left : throughput.Cv) (right : throughput.LastCv) (l k : Nat),
        ValidPlace l (2 * k) → left.place.val = placeNat l (2 * k) →
        right.first_chunk.val = (2 * k + 1) * 2 ^ l → 1024 * 2 ^ l + right.len.val < 2 ^ 64 →
        ∃ out : throughput.LastCv,
          throughput.TreeHasher.last_parent_cv th left right = ok out ∧
          out.first_chunk.val = 2 * k * 2 ^ l ∧
          out.len.val = 1024 * 2 ^ l + right.len.val ∧
          (bytes out.value.val).data.toList =
            c2spParentCv (cvWords th.domain.key)
              (UInt32.ofBitVec (th.domain.flags.bv.zeroExtend 32)) left.value right.value)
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
    assert dw == 0 and rw == 18, (dw, rw)
    return {
        'types_identical': True,
        'dev_massert': dm,
        'release_massert': rm,
        'dev_wrapping_ops': dw,
        'release_wrapping_ops': rw,
    }


def prepare_generated(raw_dir: Path, gen_api: Path):
    shutil.copy2(EXTRA_DIR / 'Api' / 'TypesExternal.lean', gen_api / 'TypesExternal.lean')
    shutil.copy2(EXTRA_DIR / 'Api' / 'FunsExternal.lean', gen_api / 'FunsExternal.lean')
    types = (raw_dir / 'Types.lean').read_text().replace('public import TypesExternal', 'public import Api.TypesExternal')
    funs = (raw_dir / 'Funs.lean').read_text()
    funs = funs.replace('public import Types', 'public import Api.Types')
    funs = funs.replace('public import FunsExternal', 'public import Api.FunsExternal')
    types, funs = certificate.fix_nonzero_trait(types, funs)
    (gen_api / 'Types.lean').write_text(types)
    marker = f'namespace {NS}\n'
    assert marker in funs
    funs = funs.replace(marker, marker + 'variable [rt : ExtraRuntime]\n', 1)
    (gen_api / 'Funs.lean').write_text(funs)


SPEC = driver.SuiteSpec(
    name='extra',
    suite_dir=EXTRA_DIR,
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
