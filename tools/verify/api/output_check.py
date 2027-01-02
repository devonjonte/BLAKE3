"""Extract 15 unmodified pure-Rust blake3-servil-core APIs across src/hasher.rs
and src/throughput.rs (`le_bytes`, `Output::{chaining_value, root_bytes, root_hash}`,
`parent_output`, `ones`, `CvStack::{clear, value, push}`,
`TreeHasher::{compressor, hash_blocks}`, `Compressor::{compress_at, compress_at_16}`,
`hash_blocks`, and `hash_many_keyed_one`) with Charon + Aeneas, prove 25
zero-runtime-axiom Lean claims parameterized by `OutputHost`, and replay the
exported proof certificate with leanchecker in both dev and release profiles.

Run from the repository root:
    python3 tools/verify/api/output_check.py [OUTPUT_DIR] [TARGET]
"""
from pathlib import Path
import shutil
import sys

if not __debug__:
    raise SystemExit('Proof checks require Python assertions; do not use -O')

ROOT = Path(__file__).resolve().parents[3]
API = ROOT / 'tools' / 'verify' / 'api'
OUTPUT_DIR = API / 'output'
sys.path.insert(0, str(API))
import certificate
import driver
from driver import (
    AENEAS,
    CHARON,
    LEAN,
    RUST,
    SPEC_SHA256,
    _AXIOM_DEP_RE,
    _AXIOM_NONE_RE,
    ensure_disjoint_from_root,
    pinned,
    run,
    stage_workspace,
)
NS = 'output_api'

START_FROM = (
    'crate::hasher::le_bytes',
    'crate::hasher::Output::chaining_value',
    'crate::hasher::Output::root_bytes',
    'crate::hasher::Output::root_hash',
    'crate::hasher::parent_output',
    'crate::hasher::ones',
    'crate::hasher::CvStack::clear',
    'crate::hasher::CvStack::value',
    'crate::hasher::CvStack::push',
    'crate::throughput::TreeHasher::compressor',
    'crate::throughput::TreeHasher::hash_blocks',
    'crate::throughput::Compressor::compress_at',
    'crate::throughput::Compressor::compress_at_16',
    'crate::throughput::hash_blocks',
    'crate::throughput::hash_many_keyed_one',
)

OPAQUE = (
    'crate::output_common::hash_many_keyed_one_block',
    'crate::ffi_packed::compress_one_at',
    'crate::platform::_::compress_in_place',
    'crate::platform::_::detect',
    'crate::platform::_::take',
    'crate::platform::_::drop',
    'crate::hash_serial_blocks_on',
    'crate::hash_serial_on',
)

MODULES = ('OutputAndStack', 'KeyedAndCompressor', 'Claims')

CLAIMS = (
    'OutputVerify.le_bytes_exact',
    'OutputVerify.words_from_le_bytes_32_exact',
    'OutputVerify.le_bytes_words_roundtrip',
    'OutputVerify.words_le_bytes_roundtrip',
    'OutputVerify.output_chaining_value_exact',
    'OutputVerify.output_root_bytes_exact',
    'OutputVerify.output_root_hash_exact',
    'OutputVerify.parent_output_exact',
    'OutputVerify.ones_exact',
    'OutputVerify.cv_stack_clear_exact',
    'OutputVerify.cv_stack_value_refuses_oob',
    'OutputVerify.cv_stack_value_row_exact',
    'OutputVerify.cv_stack_value_cv_exact',
    'OutputVerify.cv_stack_push_refuses_full',
    'OutputVerify.cv_stack_push_exact',
    'OutputVerify.cv_stack_push_then_value',
    'OutputVerify.tree_hasher_compressor_exact',
    'OutputVerify.tree_hasher_hash_blocks_exact',
    'OutputVerify.compressor_compress_at_exact',
    'OutputVerify.compressor_compress_at_16_exact',
    'OutputVerify.mode_key_exact',
    'OutputVerify.hash_blocks_exact',
    'OutputVerify.hash_many_keyed_one_refuses_len_mismatch',
    'OutputVerify.hash_many_keyed_one_empty',
    'OutputVerify.hash_many_keyed_one_short_exact',
    'OutputVerify.hash_many_keyed_one_long_exact',
)

DEFINITIONS = (
    'output_api.hasher.le_bytes',
    'output_api.platform.words_from_le_bytes_32',
    'output_api.hasher.Output.chaining_value',
    'output_api.hasher.Output.root_bytes',
    'output_api.hasher.Output.root_hash',
    'output_api.hasher.parent_output',
    'output_api.hasher.ones',
    'output_api.hasher.CvStack.set',
    'output_api.hasher.CvStack.cv_at',
    'output_api.hasher.CvStack.is_row',
    'output_api.hasher.CvStack.clear',
    'output_api.hasher.CvStack.value',
    'output_api.hasher.CvStack.push',
    'output_api.throughput.TreeHasher.compressor',
    'output_api.throughput.TreeHasher.hash_blocks',
    'output_api.throughput.Compressor.impl.platform',
    'output_api.throughput.Compressor.compress_at',
    'output_api.throughput.Compressor.compress_at_16',
    'output_api.Mode.key',
    'output_api.Mode.key_and_flags',
    'output_api.domain.Domain.from_mode',
    'output_api.throughput.hash_blocks',
    'output_api.throughput.hash_many_keyed_one',
)

SIGNATURES = """import Claims
open Aeneas Aeneas.Std Result output_api OutputVerify

#check (@le_bytes_exact :
    ∀ (words : CV), hasher.le_bytes words = ok (leBytesSpec words))

#check (@words_from_le_bytes_32_exact :
    ∀ (bytes : Bytes32), platform.words_from_le_bytes_32 bytes = ok (wordsFromLeSpec bytes))

#check (@le_bytes_words_roundtrip :
    ∀ (w : CV), (do let bs ← hasher.le_bytes w; platform.words_from_le_bytes_32 bs) = ok w)

#check (@words_le_bytes_roundtrip :
    ∀ (b : Bytes32), (do let w ← platform.words_from_le_bytes_32 b; hasher.le_bytes w) = ok b)

#check (@output_chaining_value_exact :
    ∀ [host : OutputHost] (self : hasher.Output) (cv : CV),
      host.compress_in_place self.platform self.input_chaining_value
        self.block self.block_len self.counter self.flags = ok cv →
      hasher.Output.chaining_value self = ok (leBytesSpec cv))

#check (@output_root_bytes_exact :
    ∀ [host : OutputHost] (self : hasher.Output) (cv : CV),
      host.compress_in_place self.platform self.input_chaining_value
        self.block self.block_len 0#u64 (self.flags ||| 8#u8) = ok cv →
      hasher.Output.root_bytes self = ok (leBytesSpec cv))

#check (@output_root_hash_exact :
    ∀ [host : OutputHost] (self : hasher.Output),
      self.counter = 0#u64 →
      ∀ (cv : CV),
        host.compress_in_place self.platform self.input_chaining_value
          self.block self.block_len 0#u64 (self.flags ||| 8#u8) = ok cv →
        hasher.Output.root_hash self = ok (leBytesSpec cv))

#check (@parent_output_exact :
    ∀ (left right : Bytes32) (key : CV) (flags : U8) (plat : platform.Platform),
      hasher.parent_output left right key flags plat =
        ok {
          block := concatBlock left right,
          input_chaining_value := key,
          block_len := 64#u8,
          counter := 0#u64,
          flags := flags ||| 4#u8,
          platform := plat
        })

#check (@ones_exact :
    ∀ (x : U64),
      ∃ r, hasher.ones x = ok r ∧ r.val = popcountAux x.val 64 ∧ r.val ≤ 64)

#check (@cv_stack_clear_exact :
    ∀ (self : hasher.CvStack),
      hasher.CvStack.clear self = ok { self with len := 0#usize })

#check (@cv_stack_value_refuses_oob :
    ∀ (self : hasher.CvStack) (rows : Array Bytes32 8#usize) (i : Usize),
      self.len.val ≤ i.val →
      hasher.CvStack.value self rows i = fail .assertionFailure)

#check (@cv_stack_value_row_exact :
    ∀ (self : hasher.CvStack) (rows : Array Bytes32 8#usize) (i : Usize),
      i.val < self.len.val → i.val < 64 →
      self.wide.bv.getLsbD i.val = true →
      hasher.CvStack.value self rows i =
        ok (rows.val[i.val % 8]'(by have := rows.property; simp; omega)))

#check (@cv_stack_value_cv_exact :
    ∀ (self : hasher.CvStack) (rows : Array Bytes32 8#usize) (i : Usize) (cv : Bytes32),
      i.val < self.len.val → (hi55 : i.val < 55) →
      self.wide.bv.getLsbD i.val = false →
      self.cvs.val[i.val]'(by have := self.cvs.property; simp; omega) = some cv →
      hasher.CvStack.value self rows i = ok cv)

#check (@cv_stack_push_refuses_full :
    ∀ (self : hasher.CvStack) (cv : Bytes32),
      55 ≤ self.len.val →
      hasher.CvStack.push self cv = fail .assertionFailure)

#check (@cv_stack_push_exact :
    ∀ (self : hasher.CvStack) (cv : Bytes32),
      self.len.val < 55 →
      ∃ s', hasher.CvStack.push self cv = ok s' ∧
        s'.len.val = self.len.val + 1 ∧
        (∀ (j : Nat) (hj : j < 55),
          s'.cvs.val[j]'(by have := s'.cvs.property; simp; omega) =
            if j = self.len.val then some cv
            else self.cvs.val[j]'(by have := self.cvs.property; simp; omega)) ∧
        (∀ j : Nat, j < 64 →
          s'.wide.bv.getLsbD j =
            if j = self.len.val then false else self.wide.bv.getLsbD j))

#check (@cv_stack_push_then_value :
    ∀ (self : hasher.CvStack) (rows : Array Bytes32 8#usize) (cv : Bytes32),
      self.len.val < 55 →
      ∃ s', hasher.CvStack.push self cv = ok s' ∧
        hasher.CvStack.value s' rows self.len = ok cv ∧
        ∀ j : Usize, j.val < self.len.val →
          hasher.CvStack.value s' rows j = hasher.CvStack.value self rows j)

#check (@tree_hasher_compressor_exact :
    ∀ (self : throughput.TreeHasher),
      throughput.TreeHasher.compressor self =
        ok { domain := self.domain, platform := self.platform })

#check (@tree_hasher_hash_blocks_exact :
    ∀ [host : OutputHost] (self : throughput.TreeHasher) (input : block.Blocks) (h : Hash),
      host.hash_serial_blocks_on self.platform { input with _borrow := () }
        self.domain.key self.domain.flags = ok h →
      throughput.TreeHasher.hash_blocks self input = ok h)

#check (@compressor_compress_at_exact :
    ∀ [host : OutputHost] (self : throughput.Compressor) (input : Slice U8) (counter : U64)
      (out : Bytes32),
      host.compress_one_at 32#usize input counter self.domain.key self.domain.flags
        self.platform = ok out →
      throughput.Compressor.compress_at self input counter = ok out)

#check (@compressor_compress_at_16_exact :
    ∀ [host : OutputHost] (self : throughput.Compressor) (input : Slice U8) (counter : U64)
      (out : Array U8 16#usize),
      host.compress_one_at 16#usize input counter self.domain.key self.domain.flags
        self.platform = ok out →
      throughput.Compressor.compress_at_16 self input counter = ok out)

#check (@mode_key_exact :
    ∀ [OutputHost] (mode : Mode) (room : Option CV) (key : CV) (flags : U8),
      ModeKeySpec mode key flags →
      ∃ room' : Option CV,
        Mode.key mode room = ok ((key, flags), room'))

#check (@hash_blocks_exact :
    ∀ [host : OutputHost] (mode : Mode) (input : block.Blocks) (plat : platform.Platform)
      (key : CV) (flags : U8) (h : Hash),
      ModeKeySpec mode key flags →
      host.detect = ok plat →
      host.hash_serial_blocks_on plat { input with _borrow := () } key flags = ok h →
      throughput.hash_blocks mode input = ok h)

#check (@hash_many_keyed_one_refuses_len_mismatch :
    ∀ [OutputHost] (keys : Slice Bytes32) (input : Slice U8) (out : Slice Bytes32),
      keys.val.length ≠ out.val.length →
      throughput.hash_many_keyed_one keys input out = fail .panic)

#check (@hash_many_keyed_one_empty :
    ∀ [host : OutputHost] (keys : Slice Bytes32) (input : Slice U8) (out : Slice Bytes32)
      (plat : platform.Platform),
      keys.val.length = 0 → out.val.length = 0 → host.detect = ok plat →
      throughput.hash_many_keyed_one keys input out = ok out)

#check (@hash_many_keyed_one_short_exact :
    ∀ [host : OutputHost] (keys : Slice Bytes32) (input : Slice U8) (out : Slice Bytes32)
      (plat : platform.Platform) (doneCount : Usize) (out1 : Slice Bytes32)
      (spec : Bytes32 → Bytes32),
      (hkl : keys.val.length = out.val.length) → 0 < out.val.length →
      (hshort : input.val.length ≤ 64) →
      host.detect = ok plat →
      host.hash_many_keyed_one_block keys (zeroPad64 input hshort)
        (UScalar.cast .U8 input.len) out plat = ok (doneCount, out1) →
      (hout1_len : out1.val.length = out.val.length) → (hdone_le : doneCount.val ≤ out.val.length) →
      (∀ j (hj : j < doneCount.val), out1.val[j]'(by omega) = spec (keys.val[j]'(by omega))) →
      (∀ k (hk : k < keys.val.length),
        host.compress_one_at 32#usize input 0#u64
          (wordsFromLeSpec (keys.val[k]'hk)) 16#u8 plat = ok (spec (keys.val[k]'hk))) →
      ∃ out', throughput.hash_many_keyed_one keys input out = ok out' ∧
        out'.val.length = out.val.length ∧
        ∀ j (hj : j < out.val.length) (hj' : j < out'.val.length),
          out'.val[j]'hj' = spec (keys.val[j]'(by omega)))

#check (@hash_many_keyed_one_long_exact :
    ∀ [host : OutputHost] (keys : Slice Bytes32) (input : Slice U8) (out : Slice Bytes32)
      (plat : platform.Platform) (turn : platform.Sme2Turn)
      (spec : Bytes32 → Bytes32),
      (hkl : keys.val.length = out.val.length) → 0 < out.val.length →
      64 < input.val.length →
      host.detect = ok plat →
      host.take plat (decide (16384 ≤ input.val.length)) = ok turn →
      (∀ k (hk : k < keys.val.length),
        host.hash_serial_on input (wordsFromLeSpec (keys.val[k]'hk)) 16#u8 turn.platform =
          ok (spec (keys.val[k]'hk))) →
      ∃ out', throughput.hash_many_keyed_one keys input out = ok out' ∧
        out'.val.length = out.val.length ∧
        ∀ j (hj : j < out.val.length) (hj' : j < out'.val.length),
          out'.val[j]'hj' = spec (keys.val[j]'(by omega)))
"""


SUPPORTED_TARGETS = ('aarch64-apple-darwin',)

EXPECTED_PROFILE_DELTA_DEFS = frozenset({
    'hasher.CvStack.is_row',
    'hasher.CvStack.push',
    'hasher.Output.root_hash',
})


def validate_target(target: str) -> str:
    return driver.validate_target(target, SUPPORTED_TARGETS)


def check_axioms(text):
    return driver.check_axioms(text, CLAIMS)


def bind_output(raw_funs: str, prof: str) -> str:
    """Reversible fail-closed binding against raw Aeneas `Funs.lean`: inject
    `variable [OutputHost]` strictly at the single `namespace output_api` anchor."""
    if prof not in ('dev', 'release'):
        raise RuntimeError(f'bind_output: unexpected profile {prof!r}')
    ns_line = f'namespace {NS}\n'
    ns_bound = f'set_option linter.concreteInstances false\n{ns_line}\nvariable [OutputHost]\n'
    if raw_funs.count(ns_line) != 1 or 'variable [OutputHost]' in raw_funs:
        raise RuntimeError(f'bind_output: expected 1 canonical `namespace {NS}` anchor')
    bound = raw_funs.replace(ns_line, ns_bound, 1)
    if bound.replace(ns_bound, ns_line, 1) != raw_funs:
        raise RuntimeError('bind_output: replacement is not reversible against raw Funs.lean')
    return bound


def prepare_generated(raw_dir: Path, gen_api: Path, prof: str):
    shutil.copy2(OUTPUT_DIR / 'Api' / 'TypesExternal.lean', gen_api / 'TypesExternal.lean')
    shutil.copy2(OUTPUT_DIR / 'Api' / 'FunsExternal.lean', gen_api / 'FunsExternal.lean')
    shutil.copy2(raw_dir / 'Types.lean', gen_api / 'Types.lean')
    raw_funs = (raw_dir / 'Funs.lean').read_text()
    (gen_api / 'Funs.lean').write_text(bind_output(raw_funs, prof))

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
        expected_massert_delta={'hasher.Output.root_hash': 1},
        dev_sha256=dev_sha256,
        rel_sha256=rel_sha256,
    )


SPEC = driver.SuiteSpec(
    name='output',
    suite_dir=OUTPUT_DIR,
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
