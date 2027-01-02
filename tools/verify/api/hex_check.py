"""Extract unmodified pure-Rust blake3-servil-core APIs (Hash/ContextKey
conversions, ChunkState::start_flag, hasher::subtree_len, Blocks::{from_mut,
from_zero_padded}, and Batch::{message_len, len, is_empty}) with Charon +
Aeneas, prove zero-runtime-axiom Lean claims with zero Host class and zero
opaque crate functions, and replay the exported proof certificate with
leanchecker in both dev and release profiles.

Run from the repository root:
    python3 tools/verify/api/hex_check.py [OUTPUT_DIR] [TARGET]
"""
from pathlib import Path
import shutil
import sys

if not __debug__:
    raise SystemExit('Proof checks require Python assertions; do not use -O')

ROOT = Path(__file__).resolve().parents[3]
API = ROOT / 'tools' / 'verify' / 'api'
HEX_DIR = API / 'hex'
sys.path.insert(0, str(API))
import certificate
import driver
from driver import AENEAS, CHARON, LEAN, RUST, SPEC_SHA256, ensure_disjoint_from_root, pinned, run, stage_workspace
NS = 'hex_api'

START_FROM = (
    'crate::Hash::from_slice',
    'crate::Hash::as_slice',
    'crate::Hash::from_bytes',
    'crate::Hash::as_bytes',
    'crate::ContextKey::as_bytes',
    'crate::hasher::ChunkState::start_flag',
    'crate::hasher::subtree_len',
    'crate::block::Blocks::from_mut',
    'crate::block::Blocks::from_zero_padded',
    'crate::block::Batch::message_len',
    'crate::block::Batch::len',
    'crate::block::Batch::is_empty',
)

OPAQUE: tuple[str, ...] = ()

MODULES = ('HexAndHash', 'SubtreeAndBlocks', 'Claims')

CLAIMS = (
    'HexVerify.hash_from_slice_exact',
    'HexVerify.hash_from_slice_refuses_bad_len',
    'HexVerify.hash_from_slice_as_slice_roundtrip',
    'HexVerify.hash_bytes_roundtrip',
    'HexVerify.context_key_as_bytes_exact',
    'HexVerify.chunk_state_start_flag_exact',
    'HexVerify.subtree_len_exact',
    'HexVerify.blocks_from_mut_refuses_oversized',
    'HexVerify.blocks_from_mut_exact',
    'HexVerify.blocks_from_zero_padded_iff',
    'HexVerify.blocks_from_mut_then_from_zero_padded',
    'HexVerify.batch_message_len_exact',
    'HexVerify.batch_is_empty_exact',
    'HexVerify.batch_len_exact',
)

DEFINITIONS = (
    'hex_api.Hash.from_slice',
    'hex_api.Hash.as_slice',
    'hex_api.Hash.from_bytes',
    'hex_api.Hash.as_bytes',
    'hex_api.ContextKey.as_bytes',
    'hex_api.hasher.ChunkState.start_flag',
    'hex_api.hasher.subtree_len',
    'hex_api.block.Blocks.from_parts',
    'hex_api.block.Blocks.from_mut',
    'hex_api.block.Blocks.from_zero_padded',
    'hex_api.block.Batch.impl.message_len',
    'hex_api.block.Batch.len',
    'hex_api.block.Batch.is_empty',
)

SIGNATURES = """import Claims
open Aeneas Aeneas.Std Result hex_api HexVerify

#check (@hash_from_slice_exact :
    ∀ (bytes : Slice U8), bytes.val.length = 32 →
      ∃ h : Hash, Hash.from_slice bytes = ok (.Ok h) ∧ h.val = bytes.val)

#check (@hash_from_slice_refuses_bad_len :
    ∀ (bytes : Slice U8), bytes.val.length ≠ 32 →
      Hash.from_slice bytes = ok (.Err ()))

#check (@hash_from_slice_as_slice_roundtrip :
    ∀ (h : Hash),
      (do let s ← Hash.as_slice h; Hash.from_slice s) = ok (.Ok h))

#check (@hash_bytes_roundtrip :
    ∀ (bytes : Array U8 32#usize),
      (do let h ← Hash.from_bytes bytes; Hash.as_bytes h) = ok bytes)

#check (@context_key_as_bytes_exact :
    ∀ (k : ContextKey), ContextKey.as_bytes k = ok k)

#check (@chunk_state_start_flag_exact :
    ∀ (self : hasher.ChunkState),
      hasher.ChunkState.start_flag self = ok (if self.blocks_compressed = 0#u8 then 1#u8 else 0#u8))

#check (@subtree_len_exact :
    ∀ (counter : U64) (remaining : Usize),
      0 < remaining.val → counter.val * 1024 < 2 ^ 64 →
      ∃ (res : Usize) (k : Nat),
        hasher.subtree_len counter remaining = ok res ∧
        res.val = 2 ^ k ∧
        1 ≤ res.val ∧ res.val ≤ remaining.val ∧
        (0 < counter.val → res.val ∣ counter.val * 1024) ∧
        (∀ m : Nat, 2 ^ m ≤ remaining.val →
          (0 < counter.val → 2 ^ m ∣ counter.val * 1024) → 2 ^ m ≤ res.val))

#check (@blocks_from_mut_refuses_oversized :
    ∀ (blocks : Slice block.Block) (len : Usize),
      blocks.val.length * 64 < len.val →
      block.Blocks.from_mut blocks len = fail .panic)

#check (@blocks_from_mut_exact :
    ∀ (blocks : Slice block.Block) (len : Usize),
      len.val ≤ blocks.val.length * 64 →
      ∃ (b : block.Blocks) (blocks' : Slice block.Block),
        block.Blocks.from_mut blocks len = ok (b, blocks') ∧
        b.len = len ∧
        b.ptr = expectedBlocksPtr blocks' len ∧
        ∃ (hlen' : blocks'.val.length = blocks.val.length),
          TrailingZeroPadded blocks' len.val ∧
          ∀ (bi : Nat) (hbi : bi < blocks.val.length) (k : Nat) (hk : k < 64),
            bi * 64 + k < len.val →
            (blocks'.val[bi]'(by omega)).val[k]'(by have := block_val_len (blocks'.val[bi]'(by omega)); omega) =
              (blocks.val[bi]'hbi).val[k]'(by have := block_val_len (blocks.val[bi]'hbi); omega))

#check (@blocks_from_zero_padded_iff :
    ∀ (blocks : Slice block.Block) (len : Usize),
      (TrailingZeroPadded blocks len.val →
        block.Blocks.from_zero_padded blocks len =
          ok (some { ptr := expectedBlocksPtr blocks len, len := len, _borrow := () })) ∧
      (¬ TrailingZeroPadded blocks len.val →
        block.Blocks.from_zero_padded blocks len = ok none))

#check (@blocks_from_mut_then_from_zero_padded :
    ∀ (blocks : Slice block.Block) (len : Usize),
      len.val ≤ blocks.val.length * 64 →
      ∃ (b : block.Blocks) (blocks' : Slice block.Block),
        block.Blocks.from_mut blocks len = ok (b, blocks') ∧
        block.Blocks.from_zero_padded blocks' len = ok (some b))

#check (@batch_message_len_exact :
    ∀ (self : block.Batch), block.Batch.impl.message_len self = ok self.message_len)

#check (@batch_is_empty_exact :
    ∀ (self : block.Batch),
      block.Batch.is_empty self = ok (decide (self.bytes.val.length = 0)))

#check (@batch_len_exact :
    ∀ (self : block.Batch), self.slot.val ≠ 0 →
      ∃ n : Usize, block.Batch.len self = ok n ∧
        n.val = self.bytes.val.length / self.slot.val)
"""


SUPPORTED_TARGETS = (
    'aarch64-apple-darwin',
    'x86_64-unknown-linux-gnu',
    'aarch64-unknown-linux-gnu',
    'x86_64-apple-darwin',
)

EXPECTED_PROFILE_DELTA_DEFS = frozenset({
    'block.Blocks.from_mut',
    'block.Blocks.from_zero_padded',
    'hasher.subtree_len',
})


def validate_target(target: str) -> str:
    return driver.validate_target(target, SUPPORTED_TARGETS)


def check_axioms(text):
    return driver.check_axioms(text, CLAIMS)


def prepare_generated(raw_dir: Path, gen_api: Path, prof: str):
    if prof not in ('dev', 'release'):
        raise RuntimeError(f'prepare_generated: unexpected profile {prof!r}')
    shutil.copy2(HEX_DIR / 'Api' / 'TypesExternal.lean', gen_api / 'TypesExternal.lean')
    shutil.copy2(HEX_DIR / 'Api' / 'FunsExternal.lean', gen_api / 'FunsExternal.lean')
    shutil.copy2(raw_dir / 'Types.lean', gen_api / 'Types.lean')
    shutil.copy2(raw_dir / 'Funs.lean', gen_api / 'Funs.lean')


def check_profile_delta(
    dev_dir: Path,
    rel_dir: Path,
    *,
    dev_sha256: str | None = None,
    rel_sha256: str | None = None,
) -> dict:
    assert (dev_dir / 'gen' / 'Api' / 'Types.lean').read_bytes() == (rel_dir / 'gen' / 'Api' / 'Types.lean').read_bytes(), \
        'Types.lean must be identical across dev and release'
    return {'types_identical': True} | certificate.profile_delta(
        dev_dir / 'proof.ndjson',
        rel_dir / 'proof.ndjson',
        NS,
        DEFINITIONS,
        expected_changed=EXPECTED_PROFILE_DELTA_DEFS,
        dev_sha256=dev_sha256,
        rel_sha256=rel_sha256,
    )


SPEC = driver.SuiteSpec(
    name='hex',
    suite_dir=HEX_DIR,
    ns=NS,
    start_from=START_FROM,
    opaque=OPAQUE,
    modules=MODULES,
    claims=CLAIMS,
    definitions=DEFINITIONS,
    signatures=SIGNATURES,
    prepare_generated=prepare_generated,
    check_profile_delta=lambda dev, rel, res: check_profile_delta(
        dev, rel,
        dev_sha256=res['dev']['certificate']['sha256'],
        rel_sha256=res['release']['certificate']['sha256'],
    ),
    blake3_spec=None,
    disable_name_check=True,
    supported_targets=SUPPORTED_TARGETS,
)


def verify_profile(prof: str, target: str, out_dir: Path, staged_src: Path, env: dict, aeb: Path, leanbin: Path, *, replay: bool = True):
    return driver.verify_profile(SPEC, prof, target, out_dir, staged_src, env, aeb, leanbin, replay=replay)


def main():
    driver.run_main(SPEC)


if __name__ == '__main__':
    main()
