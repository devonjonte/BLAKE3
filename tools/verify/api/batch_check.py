"""Extract unmodified blake3-servil-core batch/slot/Prepared/SME2-sizing APIs
(src/block.rs and src/many.rs) with Charon + Aeneas, prove 27 zero-runtime-axiom
Lean claims, and replay the exported proof certificate with leanchecker in both
dev and release profiles.

Run from the repository root:
    python3 tools/verify/api/batch_check.py [OUTPUT_DIR] [TARGET]
"""
from pathlib import Path
import shutil
import sys

ROOT = Path(__file__).resolve().parents[3]
API = ROOT / 'tools' / 'verify' / 'api'
BATCH_DIR = API / 'batch'
sys.path.insert(0, str(API))
import certificate
import driver
from driver import AENEAS, CHARON, LEAN, RUST, SPEC_SHA256, ensure_disjoint_from_root, pinned, run, stage_workspace
NS = 'batch_api'

START_FROM = (
    'crate::block::blocks_per',
    'crate::block::batch_slot_bytes',
    'crate::block::Batch::from_blocks',
    'crate::block::Batch::bytes',
    'crate::block::Batch::message_len',
    'crate::block::Batch::slot',
    'crate::block::Batch::len',
    'crate::block::Batch::is_empty',
    'crate::block::Batch::from_checked_slots',
    'crate::block::Batch::part',
    'crate::block::Prepared::part',
    'crate::many::slot_len',
    'crate::many::packed',
    'crate::many::assert_slots',
    'crate::many::chunked',
    'crate::many::sme2_chunked_min',
    'crate::many::sme2_sized',
    'crate::ffi_packed::non_wrap_u32_len',
    'crate::ffi_tweak::tweak_root_flags',
    'crate::ffi_tweak::merkle_batch_no_u32_wrap',
)

OPAQUE = (
    'crate::block::_::blocks_as_bytes_raw',
    'core::fmt',
    'core::panicking::assert_failed',
)

MODULES = ('BlockSlots', 'ManySlots', 'WrapGuards', 'Claims')

CLAIMS = (
    'BatchVerify.blocks_per_exact',
    'BatchVerify.batch_slot_bytes_exact',
    'BatchVerify.batch_slot_bytes_refuses_overflow',
    'BatchVerify.batch_slot_bytes_refuses_partial',
    'BatchVerify.batch_from_blocks_valid',
    'BatchVerify.batch_from_blocks_refuses_unaligned',
    'BatchVerify.batch_accessors_exact',
    'BatchVerify.part_from_checked_slots_valid',
    'BatchVerify.part_from_checked_slots_refuses',
    'BatchVerify.part_from_checked_slots_refuses_overflow',
    'BatchVerify.prepared_part_exact',
    'BatchVerify.prepared_part_refuses_inverted',
    'BatchVerify.prepared_part_refuses_oob',
    'BatchVerify.slot_len_exact',
    'BatchVerify.slot_len_refuses_overflow',
    'BatchVerify.packed_exact',
    'BatchVerify.assert_slots_valid',
    'BatchVerify.assert_slots_refuses_bad_slot',
    'BatchVerify.assert_slots_refuses_wrong_len',
    'BatchVerify.chunked_exact',
    'BatchVerify.sme2_chunked_min_exact',
    'BatchVerify.sme2_sized_zero_false',
    'BatchVerify.sme2_sized_packed',
    'BatchVerify.sme2_sized_one_block',
    'BatchVerify.sme2_sized_single_chunk',
    'BatchVerify.sme2_sized_chunked',
    'BatchVerify.sme2_sized_long',
    'BatchVerify.non_wrap_u32_len_exact',
    'BatchVerify.non_wrap_u32_len_no_carry',
    'BatchVerify.tweak_root_flags_exact',
    'BatchVerify.merkle_batch_no_u32_wrap_iff',
    'BatchVerify.merkle_batch_no_u32_wrap_sound',
)

DEFINITIONS = (
    'batch_api.block.blocks_per',
    'batch_api.block.batch_slot_bytes',
    'batch_api.block.Batch.from_blocks',
    'batch_api.block.Batch.impl.bytes',
    'batch_api.block.Batch.impl.message_len',
    'batch_api.block.Batch.impl.slot',
    'batch_api.block.Batch.len',
    'batch_api.block.Batch.is_empty',
    'batch_api.block.Batch.from_checked_slots',
    'batch_api.block.Batch.part',
    'batch_api.block.Prepared.part.default',
    'batch_api.many.slot_len',
    'batch_api.many.packed',
    'batch_api.many.assert_slots',
    'batch_api.many.chunked',
    'batch_api.many.sme2_chunked_min',
    'batch_api.many.sme2_sized',
    'batch_api.ffi_packed.non_wrap_u32_len',
    'batch_api.ffi_tweak.tweak_root_flags',
    'batch_api.ffi_tweak.merkle_batch_no_u32_wrap',
)

SIGNATURES = """import Claims
open Aeneas Aeneas.Std Result batch_api BatchVerify

#check (blocks_per_exact :
    ∀ len : Usize, ∃ out : Usize, block.blocks_per len = ok out ∧ out.val = blocksPerNat len.val)
#check (part_from_checked_slots_valid :
    ∀ (bytes : Slice U8) (message_len slot : Usize),
      message_len.val ≤ UScalar.max .Usize - 63 →
      (slot.val = slotLenNat message_len.val ∨ packedProp message_len.val slot.val) →
      bytes.val.length % slot.val = 0 →
      block.Batch.from_checked_slots bytes message_len slot = ok { bytes, message_len, slot })
#check (part_from_checked_slots_refuses_overflow :
    ∀ (bytes : Slice U8) (message_len slot : Usize),
      UScalar.max .Usize - 63 < message_len.val →
      block.Batch.from_checked_slots bytes message_len slot = fail .assertionFailure)
#check (assert_slots_valid :
    ∀ (input : Slice U8) (len slot count : Usize),
      len.val ≤ UScalar.max .Usize - 63 →
      (slot.val = slotLenNat len.val ∨ packedProp len.val slot.val) →
      input.val.length = slot.val * count.val →
      ZeroPadded input.val len.val slot.val →
      many.assert_slots input len slot count = ok ())
#check (assert_slots_refuses_wrong_len :
    ∀ (input : Slice U8) (len slot count : Usize),
      len.val ≤ UScalar.max .Usize - 63 →
      (slot.val = slotLenNat len.val ∨ packedProp len.val slot.val) →
      input.val.length ≠ slot.val * count.val →
      many.assert_slots input len slot count = fail .panic)
#check (sme2_sized_chunked :
    ∀ (len slot count : Usize), 1025 ≤ len.val → len.val ≤ 15360 → 0 < count.val →
      many.sme2_sized len slot count =
        ok (decide (sme2ChunkedMinSpec ((len.val + 1023) / 1024) ≤ count.val)))
#check (non_wrap_u32_len_exact :
    ∀ (cur_ctr : U64) (rem : Usize),
      ∃ out : Usize,
        ffi_packed.non_wrap_u32_len cur_ctr rem = ok out ∧
        out.val = min rem.val (2 ^ 32 - cur_ctr.val % 2 ^ 32))
#check (non_wrap_u32_len_no_carry :
    ∀ (cur_ctr : U64) (rem : Usize),
      ∃ out : Usize,
        ffi_packed.non_wrap_u32_len cur_ctr rem = ok out ∧
        out.val ≤ rem.val ∧
        (0 < rem.val → 0 < out.val) ∧
        (∀ i : Nat, i < out.val → (cur_ctr.val + i) / 2 ^ 32 = cur_ctr.val / 2 ^ 32) ∧
        (out.val < rem.val → (cur_ctr.val + out.val) % 2 ^ 32 = 0))
#check (tweak_root_flags_exact :
    ∀ (OUT : Usize) (flags : U8),
      ∃ out : U32,
        ffi_tweak.tweak_root_flags OUT flags = ok out ∧
        out.val = (flags.val ||| 11) + (if OUT.val = 16 then 256 else 0))
#check (merkle_batch_no_u32_wrap_iff :
    ∀ (bases : Slice U64) (idxs : Slice U32) (height : Usize) (level_stride : U64),
      ∃ b : Bool,
        ffi_tweak.merkle_batch_no_u32_wrap bases idxs height level_stride = ok b ∧
        (b = true ↔
          height.val = 0 ∨
          (level_stride.val < 2 ^ 32 ∧
           (height.val - 1) * level_stride.val < 2 ^ 32 ∧
           ∀ i : Nat, (hb : i < bases.val.length) → (hi : i < idxs.val.length) →
             bases.val[i].val % 2 ^ 32 + (height.val - 1) * level_stride.val + idxs.val[i].val / 2 < 2 ^ 32)))
#check (merkle_batch_no_u32_wrap_sound :
    ∀ (bases : Slice U64) (idxs : Slice U32) (height : Usize) (level_stride : U64),
      ffi_tweak.merkle_batch_no_u32_wrap bases idxs height level_stride = ok true →
      ∀ (i : Nat) (hb : i < bases.val.length) (hi : i < idxs.val.length) (h : Nat),
        h < height.val →
        let base := bases.val[i].val
        let idx := idxs.val[i].val
        let off := h * level_stride.val + idx / 2 ^ (h + 1)
        base % 2 ^ 32 + off < 2 ^ 32 ∧
        (base + off) / 2 ^ 32 = base / 2 ^ 32)
"""


def check_axioms(text):
    return driver.check_axioms(text, CLAIMS)


def check_profile_delta(dev_dir: Path, rel_dir: Path) -> dict:
    assert (dev_dir / 'gen' / 'Api' / 'Types.lean').read_text() == (rel_dir / 'gen' / 'Api' / 'Types.lean').read_text()
    df = (dev_dir / 'gen' / 'Api' / 'Funs.lean').read_text()
    rf = (rel_dir / 'gen' / 'Api' / 'Funs.lean').read_text()
    dm, rm = df.count('massert '), rf.count('massert ')
    assert dm == 5 and rm == 4, (dm, rm)
    ops = ('wrapping_add', 'wrapping_sub', 'wrapping_mul', 'wrapping_shl', 'wrapping_shr')
    dw = sum(df.count(w) for w in ops)
    rw = sum(rf.count(w) for w in ops)
    assert dw == 2 and rw == 10, (dw, rw)
    return {
        'types_identical': True,
        'dev_massert': dm,
        'release_massert': rm,
        'dev_wrapping_ops': dw,
        'release_wrapping_ops': rw,
    }


def prepare_generated(raw_dir: Path, gen_api: Path):
    shutil.copy2(BATCH_DIR / 'Api' / 'FunsExternal.lean', gen_api / 'FunsExternal.lean')
    shutil.copy2(raw_dir / 'Types.lean', gen_api / 'Types.lean')
    funs = (raw_dir / 'Funs.lean').read_text()
    funs = funs.replace('public import Types', 'public import Api.Types')
    funs = funs.replace('public import FunsExternal', 'public import Api.FunsExternal')
    (gen_api / 'Funs.lean').write_text(funs)


SPEC = driver.SuiteSpec(
    name='batch',
    suite_dir=BATCH_DIR,
    ns=NS,
    start_from=START_FROM,
    opaque=OPAQUE,
    modules=MODULES,
    claims=CLAIMS,
    definitions=DEFINITIONS,
    signatures=SIGNATURES,
    prepare_generated=lambda raw, gen, _prof: prepare_generated(raw, gen),
    check_profile_delta=lambda dev, rel, _res: check_profile_delta(dev, rel),
    api_modules=('Types', 'FunsExternal', 'Funs'),
    blake3_spec=None,
    disable_name_check=True,
)


def verify_profile(prof: str, target: str, out_dir: Path, staged_src: Path, env: dict, aeb: Path, leanbin: Path, *, replay: bool = True):
    return driver.verify_profile(SPEC, prof, target, out_dir, staged_src, env, aeb, leanbin, replay=replay)


def main():
    driver.run_main(SPEC)


if __name__ == '__main__':
    main()
