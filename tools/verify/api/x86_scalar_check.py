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
from pathlib import Path
import shutil
import sys

ROOT = Path(__file__).resolve().parents[3]
API = ROOT / 'tools' / 'verify' / 'api'
SUITE_DIR = API / 'x86_scalar'
sys.path.insert(0, str(API))
import certificate
import driver
from driver import AENEAS, CHARON, LEAN, RUST, SPEC_SHA256, ensure_disjoint_from_root, pinned, run, stage_workspace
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


def check_axioms(text):
    return driver.check_axioms(text, CLAIMS)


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


SPEC = driver.SuiteSpec(
    name='x86_scalar',
    suite_dir=SUITE_DIR,
    ns=NS,
    start_from=START_FROM,
    opaque=OPAQUE,
    modules=MODULES,
    claims=CLAIMS,
    definitions=DEFINITIONS,
    signatures=SIGNATURES,
    prepare_generated=lambda raw, gen, _prof: prepare_generated(raw, gen),
    check_profile_delta=lambda dev, rel, _res: check_profile_delta(dev, rel),
    api_modules=('Types', 'Funs'),
    blake3_spec='nested',
    disable_name_check=True,
    default_target='x86_64-unknown-linux-gnu',
)


def verify_profile(prof: str, target: str, out_dir: Path, staged_src: Path, env: dict, aeb: Path, leanbin: Path, *, replay: bool = True):
    return driver.verify_profile(SPEC, prof, target, out_dir, staged_src, env, aeb, leanbin, replay=replay)


def main():
    driver.run_main(SPEC)


if __name__ == '__main__':
    main()
