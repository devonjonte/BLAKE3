"""Extract unmodified blake3-servil-core parallel Merkle-path, remaining public
`Compressor`, `Platform::own_core`, and `TreeHasher::{parent_cv, last_parent_cv}`
APIs with Charon + Aeneas, prove 18 zero-runtime-axiom Lean claims, and replay
the exported proof certificate with leanchecker in both dev and release profiles.

Run from the repository root:
    python3 tools/verify/api/merkle_check.py [OUTPUT_DIR] [TARGET]
"""
from pathlib import Path
import shutil
import sys

if not __debug__:
    raise SystemExit('Proof checks require Python assertions; do not use -O')

ROOT = Path(__file__).resolve().parents[3]
API = ROOT / 'tools' / 'verify' / 'api'
MERKLE_DIR = API / 'merkle'
sys.path.insert(0, str(API))
import certificate
import driver
from driver import AENEAS, CHARON, LEAN, RUST, SPEC_SHA256, ensure_disjoint_from_root, pinned, run, stage_workspace
NS = 'merkle_api'

START_FROM = (
    'crate::ffi_tweak::compress_merkle_paths_on',
    'crate::throughput::MerklePaths::from_nodes',
    'crate::throughput::MerklePaths::from_leaves',
    'crate::throughput::MerklePaths::len',
    'crate::throughput::MerklePaths::is_empty',
    'crate::throughput::MerklePaths::height',
    'crate::throughput::Compressor::compress_many_at',
    'crate::throughput::Compressor::compress_many_32_sequential',
    'crate::throughput::Compressor::compress_chains_16',
    'crate::throughput::Compressor::compress_chains_16_strided',
    'crate::throughput::Compressor::compress_merkle_path_16',
    'crate::throughput::Compressor::compress_merkle_paths_16',
    'crate::platform::Platform::to_own_core',
    'crate::throughput::TreeHasher::parent_cv',
    'crate::throughput::TreeHasher::last_parent_cv',
)

OPAQUE = (
    'crate::ffi_packed::compress_one_at',
    'crate::ffi_packed::compress_many_at_on',
    'crate::ffi_tweak::compress_many_32_seq_on',
    'crate::ffi_tweak::compress_chains_16_on',
    'crate::ffi_tweak::compress_chains_16_strided_on',
    'crate::ffi_tweak::run_merkle_groups',
    'crate::ffi_tweak::compress_merkle_path_on',
    'crate::ffi_tweak::compress_merkle_paths_on::_::call_mut',
    'crate::platform::_::detect',
    'crate::platform::_::drop',
    'crate::throughput::_::turn_if',
    'crate::throughput::aarch64_parent_compress',
)

MODULES = ('MerklePaths', 'Parents', 'Claims')

CLAIMS = (
    'MerkleVerify.compress_merkle_paths_on_empty',
    'MerkleVerify.compress_merkle_paths_on_exact',
    'MerkleVerify.compress_merkle_paths_on_refuses_bad_indices',
    'MerkleVerify.compress_merkle_paths_on_refuses_bad_node_base',
    'MerkleVerify.compress_merkle_paths_on_refuses_bad_leaf_counters',
    'MerkleVerify.compress_merkle_paths_on_refuses_short_stride',
    'MerkleVerify.compress_merkle_paths_on_refuses_short_records',
    'MerkleVerify.compressor_compress_many_at_exact',
    'MerkleVerify.compressor_compress_many_32_sequential_exact',
    'MerkleVerify.compressor_compress_chains_16_exact',
    'MerkleVerify.compressor_compress_chains_16_strided_exact',
    'MerkleVerify.compressor_compress_merkle_path_16_exact',
    'MerkleVerify.merkle_paths_from_nodes_exact',
    'MerkleVerify.merkle_paths_from_leaves_exact',
    'MerkleVerify.compressor_compress_merkle_paths_16_exact',
    'MerkleVerify.platform_to_own_core_exact',
    'MerkleVerify.tree_hasher_parent_cv_exact',
    'MerkleVerify.tree_hasher_parent_cv_refuses_non_siblings',
    'MerkleVerify.tree_hasher_last_parent_cv_exact',
    'MerkleVerify.tree_hasher_last_parent_cv_refuses_non_siblings',
)

DEFINITIONS = (
    'merkle_api.ffi_tweak.compress_merkle_paths_on',
    'merkle_api.throughput.MerklePaths.from_nodes',
    'merkle_api.throughput.MerklePaths.from_leaves',
    'merkle_api.throughput.MerklePaths.len',
    'merkle_api.throughput.MerklePaths.is_empty',
    'merkle_api.throughput.MerklePaths.impl.height',
    'merkle_api.throughput.Compressor.compress_many_at',
    'merkle_api.throughput.Compressor.compress_many_32_sequential',
    'merkle_api.throughput.Compressor.compress_chains_16',
    'merkle_api.throughput.Compressor.compress_chains_16_strided',
    'merkle_api.throughput.Compressor.compress_merkle_path_16',
    'merkle_api.throughput.Compressor.compress_merkle_paths_16',
    'merkle_api.platform.Platform.to_own_core',
    'merkle_api.throughput.TreeHasher.parent_cv',
    'merkle_api.throughput.TreeHasher.last_parent_cv',
)

SIGNATURES = """import Claims
open Aeneas Aeneas.Std Result merkle_api MerkleVerify

#check (@compress_merkle_paths_on_empty :
    ∀ [host : MerkleHost]
      (records : Slice (Array U8 16#usize)) (record_stride height : Usize)
      (indices : Slice U32) (leaf_counters : Option (Slice U64))
      (node_base_counters : Slice U64) (level_stride : U64)
      (key : Array U32 8#usize) (flags : U8)
      (out : Slice (Array U8 16#usize)) (platform : platform.Platform),
      out.val.length = 0 →
      indices.val.length = 0 →
      node_base_counters.val.length = 0 →
      (∀ lc, leaf_counters = some lc → lc.val.length = 0) →
      ffi_tweak.compress_merkle_paths_on records record_stride height indices
        leaf_counters node_base_counters level_stride key flags out platform = ok out)

#check (@compress_merkle_paths_on_exact :
    ∀ [host : MerkleHost] (leafSpec : LeafOracle) (pathSpec : PathOracle)
      (records : Slice (Array U8 16#usize)) (record_stride height : Usize)
      (indices : Slice U32) (leaf_counters : Option (Slice U64))
      (node_base_counters : Slice U64) (level_stride : U64)
      (key : Array U32 8#usize) (flags : U8)
      (out : Slice (Array U8 16#usize)) (platform : platform.Platform),
      indices.val.length = out.val.length →
      node_base_counters.val.length = out.val.length →
      (∀ lc, leaf_counters = some lc → lc.val.length = out.val.length) →
      height.val + 1 ≤ UScalar.max .Usize →
      height.val + 1 ≤ record_stride.val →
      (out.val.length > 0 →
        (out.val.length - 1) * record_stride.val + (height.val + 1) ≤ records.val.length) →
      (out.val.length ≥ 8 →
        record_stride.val * 16 ≤ UScalar.max .Usize ∧ record_stride.val * 16 ≤ UScalar.max .U64) →
      (out.val.length > 0 →
        MerkleGroupsSpec leafSpec pathSpec 16#usize records record_stride
          (if out.val.length ≥ 8 then UScalar.cast .U64 (Usize.wrapping_mul record_stride 16#usize) else 0#u64)
          height indices leaf_counters node_base_counters level_stride key flags) →
      (out.val.length > 0 →
        MerkleGroupsSpec leafSpec pathSpec 8#usize records record_stride
          (if out.val.length ≥ 8 then UScalar.cast .U64 (Usize.wrapping_mul record_stride 16#usize) else 0#u64)
          height indices leaf_counters node_base_counters level_stride key flags) →
      (∀ (a : Array U8 16#usize) (c : U64),
        host.compress_one_at 16#usize (Array.to_slice a) c key flags platform =
          ok (leafSpec a c key flags)) →
      (∀ (leaf : Array U8 16#usize) (sibs : Slice (Array U8 16#usize))
        (idx : U32) (bctr : U64),
        host.compress_merkle_path_on leaf sibs idx bctr level_stride key flags platform =
          ok (pathSpec leaf sibs.val idx bctr level_stride key flags)) →
      ∃ out',
        ffi_tweak.compress_merkle_paths_on records record_stride height indices
          leaf_counters node_base_counters level_stride key flags out platform = ok out' ∧
        out'.val.length = out.val.length ∧
        ∀ j, j < out.val.length →
          out'.val[j]? = laneRoot leafSpec pathSpec records record_stride.val height.val
            indices leaf_counters node_base_counters level_stride key flags j)

#check (@compress_merkle_paths_on_refuses_bad_indices :
    ∀ [host : MerkleHost]
      (records : Slice (Array U8 16#usize)) (record_stride height : Usize)
      (indices : Slice U32) (leaf_counters : Option (Slice U64))
      (node_base_counters : Slice U64) (level_stride : U64)
      (key : Array U32 8#usize) (flags : U8)
      (out : Slice (Array U8 16#usize)) (platform : platform.Platform),
      indices.val.length ≠ out.val.length →
      ffi_tweak.compress_merkle_paths_on records record_stride height indices
        leaf_counters node_base_counters level_stride key flags out platform = fail .panic)

#check (@compress_merkle_paths_on_refuses_bad_node_base :
    ∀ [host : MerkleHost]
      (records : Slice (Array U8 16#usize)) (record_stride height : Usize)
      (indices : Slice U32) (leaf_counters : Option (Slice U64))
      (node_base_counters : Slice U64) (level_stride : U64)
      (key : Array U32 8#usize) (flags : U8)
      (out : Slice (Array U8 16#usize)) (platform : platform.Platform),
      indices.val.length = out.val.length →
      node_base_counters.val.length ≠ out.val.length →
      ffi_tweak.compress_merkle_paths_on records record_stride height indices
        leaf_counters node_base_counters level_stride key flags out platform = fail .panic)

#check (@compress_merkle_paths_on_refuses_bad_leaf_counters :
    ∀ [host : MerkleHost]
      (records : Slice (Array U8 16#usize)) (record_stride height : Usize)
      (indices : Slice U32) (lc : Slice U64)
      (node_base_counters : Slice U64) (level_stride : U64)
      (key : Array U32 8#usize) (flags : U8)
      (out : Slice (Array U8 16#usize)) (platform : platform.Platform),
      indices.val.length = out.val.length →
      node_base_counters.val.length = out.val.length →
      lc.val.length ≠ out.val.length →
      ffi_tweak.compress_merkle_paths_on records record_stride height indices
        (some lc) node_base_counters level_stride key flags out platform = fail .panic)

#check (@compress_merkle_paths_on_refuses_short_stride :
    ∀ [host : MerkleHost]
      (records : Slice (Array U8 16#usize)) (record_stride height : Usize)
      (indices : Slice U32) (leaf_counters : Option (Slice U64))
      (node_base_counters : Slice U64) (level_stride : U64)
      (key : Array U32 8#usize) (flags : U8)
      (out : Slice (Array U8 16#usize)) (platform : platform.Platform),
      0 < out.val.length →
      indices.val.length = out.val.length →
      node_base_counters.val.length = out.val.length →
      (∀ lc, leaf_counters = some lc → lc.val.length = out.val.length) →
      height.val + 1 ≤ UScalar.max .Usize →
      record_stride.val < height.val + 1 →
      ffi_tweak.compress_merkle_paths_on records record_stride height indices
        leaf_counters node_base_counters level_stride key flags out platform = fail .panic)

#check (@compress_merkle_paths_on_refuses_short_records :
    ∀ [host : MerkleHost]
      (records : Slice (Array U8 16#usize)) (record_stride height : Usize)
      (indices : Slice U32) (leaf_counters : Option (Slice U64))
      (node_base_counters : Slice U64) (level_stride : U64)
      (key : Array U32 8#usize) (flags : U8)
      (out : Slice (Array U8 16#usize)) (platform : platform.Platform),
      0 < out.val.length →
      indices.val.length = out.val.length →
      node_base_counters.val.length = out.val.length →
      (∀ lc, leaf_counters = some lc → lc.val.length = out.val.length) →
      height.val + 1 ≤ UScalar.max .Usize →
      height.val + 1 ≤ record_stride.val →
      (out.val.length - 1) * record_stride.val + (height.val + 1) ≤ UScalar.max .Usize →
      records.val.length < (out.val.length - 1) * record_stride.val + (height.val + 1) →
      ffi_tweak.compress_merkle_paths_on records record_stride height indices
        leaf_counters node_base_counters level_stride key flags out platform = fail .panic)

#check (@compressor_compress_many_at_exact :
    ∀ [host : MerkleHost] {N OUT : Usize} (self : throughput.Compressor)
      (inputs : Slice (Array U8 N)) (counters : Slice U64)
      (out : Slice (Array U8 OUT)) (turn : platform.Sme2Turn),
      host.turn_if self (decide (out.len ≥ SME2_SIZED_BATCH)) = ok turn →
      throughput.Compressor.compress_many_at self inputs counters out =
        host.compress_many_at_on inputs counters self.domain.key self.domain.flags out turn.platform)

#check (@compressor_compress_many_32_sequential_exact :
    ∀ [host : MerkleHost] {OUT : Usize} (self : throughput.Compressor)
      (inputs : Slice (Array U8 32#usize)) (start_counter : U64)
      (out : Slice (Array U8 OUT)) (turn : platform.Sme2Turn),
      host.turn_if self (decide (out.len ≥ SME2_SIZED_BATCH)) = ok turn →
      throughput.Compressor.compress_many_32_sequential self inputs start_counter out =
        host.compress_many_32_seq_on inputs start_counter self.domain.key self.domain.flags out turn.platform)

#check (@compressor_compress_chains_16_exact :
    ∀ [host : MerkleHost] (self : throughput.Compressor)
      (init : Slice (Array U8 16#usize)) (base_counters : Slice U64)
      (steps : U32) (out : Slice (Array U8 16#usize)) (turn : platform.Sme2Turn),
      host.turn_if self (decide (out.len ≥ SME2_SIZED_BATCH)) = ok turn →
      throughput.Compressor.compress_chains_16 self init base_counters steps out =
        host.compress_chains_16_on init base_counters steps self.domain.key self.domain.flags out turn.platform)

#check (@compressor_compress_chains_16_strided_exact :
    ∀ [host : MerkleHost] (self : throughput.Compressor)
      (init : Slice (Array U8 16#usize)) (start_counter : U64)
      (lane_stride steps : U32) (out : Slice (Array U8 16#usize)) (turn : platform.Sme2Turn),
      host.turn_if self (decide (out.len ≥ SME2_SIZED_BATCH)) = ok turn →
      throughput.Compressor.compress_chains_16_strided self init start_counter lane_stride steps out =
        host.compress_chains_16_strided_on init start_counter lane_stride steps self.domain.key self.domain.flags out turn.platform)

#check (@compressor_compress_merkle_path_16_exact :
    ∀ [host : MerkleHost] (self : throughput.Compressor)
      (leaf : Array U8 16#usize) (auth_path : Slice (Array U8 16#usize))
      (leaf_index : U32) (base_counter level_stride : U64),
      throughput.Compressor.compress_merkle_path_16 self leaf auth_path leaf_index base_counter level_stride =
        host.compress_merkle_path_on leaf auth_path leaf_index base_counter level_stride
          self.domain.key self.domain.flags self.platform)

#check (@compressor_compress_merkle_paths_16_exact :
    ∀ [host : MerkleHost] (leafSpec : LeafOracle) (pathSpec : PathOracle)
      (self : throughput.Compressor) (paths : throughput.MerklePaths)
      (out : Slice (Array U8 16#usize)) (turn : platform.Sme2Turn),
      host.turn_if self (decide (out.len ≥ SME2_SIZED_BATCH)) = ok turn →
      paths.indices.val.length = out.val.length →
      paths.node_base_counters.val.length = out.val.length →
      (∀ lc, paths.leaf_counters = some lc → lc.val.length = out.val.length) →
      paths.height.val + 1 ≤ UScalar.max .Usize →
      paths.height.val + 1 ≤ paths.record_stride.val →
      (out.val.length > 0 →
        (out.val.length - 1) * paths.record_stride.val + (paths.height.val + 1) ≤ paths.records.val.length) →
      (out.val.length ≥ 8 →
        paths.record_stride.val * 16 ≤ UScalar.max .Usize ∧ paths.record_stride.val * 16 ≤ UScalar.max .U64) →
      (out.val.length > 0 →
        MerkleGroupsSpec leafSpec pathSpec 16#usize paths.records paths.record_stride
          (if out.val.length ≥ 8 then UScalar.cast .U64 (Usize.wrapping_mul paths.record_stride 16#usize) else 0#u64)
          paths.height paths.indices paths.leaf_counters paths.node_base_counters paths.level_stride self.domain.key self.domain.flags) →
      (out.val.length > 0 →
        MerkleGroupsSpec leafSpec pathSpec 8#usize paths.records paths.record_stride
          (if out.val.length ≥ 8 then UScalar.cast .U64 (Usize.wrapping_mul paths.record_stride 16#usize) else 0#u64)
          paths.height paths.indices paths.leaf_counters paths.node_base_counters paths.level_stride self.domain.key self.domain.flags) →
      (∀ (a : Array U8 16#usize) (c : U64),
        host.compress_one_at 16#usize (Array.to_slice a) c self.domain.key self.domain.flags turn.platform =
          ok (leafSpec a c self.domain.key self.domain.flags)) →
      (∀ (leaf : Array U8 16#usize) (sibs : Slice (Array U8 16#usize))
        (idx : U32) (bctr : U64),
        host.compress_merkle_path_on leaf sibs idx bctr paths.level_stride self.domain.key self.domain.flags turn.platform =
          ok (pathSpec leaf sibs.val idx bctr paths.level_stride self.domain.key self.domain.flags)) →
      ∃ out',
        throughput.Compressor.compress_merkle_paths_16 self paths out = ok out' ∧
        out'.val.length = out.val.length ∧
        ∀ j, j < out.val.length →
          out'.val[j]? = laneRoot leafSpec pathSpec paths.records paths.record_stride.val paths.height.val
            paths.indices paths.leaf_counters paths.node_base_counters paths.level_stride self.domain.key self.domain.flags j)

#check (@platform_to_own_core_exact :
    ∀ [MerkleHost] (p : platform.Platform),
      platform.Platform.to_own_core p = ok platform.Platform.NEON)

#check (@tree_hasher_parent_cv_exact :
    ∀ [host : MerkleHost] (self : throughput.TreeHasher)
      (lv rv : Array U8 32#usize) (level index : Nat),
      level + 1 < 255 → index + 1 < 2 ^ 56 → index % 2 = 0 →
      ∀ (out : Array U8 32#usize),
        host.aarch64_parent_compress self.domain.key (self.domain.flags ||| 4#u8) lv rv = ok out →
        throughput.TreeHasher.parent_cv self
          { value := lv, place := packPlace level index }
          { value := rv, place := packPlace level (index + 1) } =
        ok { value := out, place := packPlace (level + 1) (index / 2) })

#check (@tree_hasher_parent_cv_refuses_non_siblings :
    ∀ [MerkleHost] (self : throughput.TreeHasher)
      (left right : throughput.Cv),
      (left.place.val % 2 ≠ 0 ∨ (left.place.val + 1 < 2 ^ 64 ∧ right.place.val ≠ left.place.val + 1)) →
      throughput.TreeHasher.parent_cv self left right = fail .panic)

#check (@tree_hasher_last_parent_cv_exact :
    ∀ [host : MerkleHost] (self : throughput.TreeHasher)
      (lv rv : Array U8 32#usize) (level index : Nat) (rlen : U64),
      level < 54 → (index + 1) * 2 ^ level < 2 ^ 56 → index % 2 = 0 →
      1024 * 2 ^ level + rlen.val < 2 ^ 64 →
      ∀ (out : Array U8 32#usize),
        host.aarch64_parent_compress self.domain.key (self.domain.flags ||| 4#u8) lv rv = ok out →
        throughput.TreeHasher.last_parent_cv self
          { value := lv, place := packPlace level index }
          { value := rv, first_chunk := mkU64 ((index + 1) * 2 ^ level), len := rlen } =
        ok { value := out, first_chunk := mkU64 (index * 2 ^ level), len := mkU64 (1024 * 2 ^ level + rlen.val) })

#check (@tree_hasher_last_parent_cv_refuses_non_siblings :
    ∀ [host : MerkleHost] (self : throughput.TreeHasher)
      (lv : Array U8 32#usize) (level index : Nat) (right : throughput.LastCv),
      level < 54 → (index + 1) * 2 ^ level < 2 ^ 56 →
      (index % 2 ≠ 0 ∨ right.first_chunk.val ≠ (index + 1) * 2 ^ level) →
      throughput.TreeHasher.last_parent_cv self
        { value := lv, place := packPlace level index } right = fail .panic)
"""


def check_axioms(text):
    return driver.check_axioms(text, CLAIMS)


def bind_merkle(raw_funs: str, prof: str) -> str:
    """Reversible fail-closed binding against raw Aeneas `Funs.lean`:
    - Verify Aeneas emitted `public import Api.Types` and `public import Api.FunsExternal`
      as exact lines once each (from `api.llbc`), with no import rewriting needed.
    - Scope `variable [MerkleHost]` at `namespace merkle_api`.
    - Qualify the 6 shadowed `| platform.Platform.` patterns and 2 `=> ok platform.Platform.`
      constructors where a local `platform` variable shadows the `platform` namespace.
    """
    if prof not in ('dev', 'release'):
        raise RuntimeError(f'bind_merkle: unexpected profile {prof!r}')
    lines = raw_funs.splitlines()
    if lines.count('public import Api.Types') != 1:
        raise RuntimeError(f'bind_merkle: expected 1 `public import Api.Types` line, got {lines.count("public import Api.Types")}')
    if lines.count('public import Api.FunsExternal') != 1:
        raise RuntimeError(f'bind_merkle: expected 1 `public import Api.FunsExternal` line, got {lines.count("public import Api.FunsExternal")}')
    ns_line = f'namespace {NS}\n'
    ns_bound = f'set_option linter.concreteInstances false\n{ns_line}\nvariable [MerkleHost]\n'
    p1, q1 = '| platform.Platform.', f'| {NS}.platform.Platform.'
    p2, q2 = '=> ok platform.Platform.', f'=> ok {NS}.platform.Platform.'
    if raw_funs.count(ns_line) != 1 or 'variable [MerkleHost]' in raw_funs:
        raise RuntimeError('bind_merkle: unexpected namespace line')
    if q1 in raw_funs or q2 in raw_funs:
        raise RuntimeError('bind_merkle: target qualified platform strings already present')
    if raw_funs.count(p1) != 6:
        raise RuntimeError(f'bind_merkle: expected 6 `| platform.Platform.` patterns, got {raw_funs.count(p1)}')
    if raw_funs.count(p2) != 2:
        raise RuntimeError(f'bind_merkle: expected 2 `=> ok platform.Platform.` constructors, got {raw_funs.count(p2)}')
    bound = raw_funs.replace(ns_line, ns_bound, 1).replace(p1, q1).replace(p2, q2)
    restored = bound.replace(ns_bound, ns_line, 1).replace(q1, p1).replace(q2, p2)
    if restored != raw_funs:
        raise RuntimeError('bind_merkle: replacement is not reversible against raw Funs.lean')
    return bound


def prepare_generated(raw_dir: Path, gen_api: Path, prof: str):
    shutil.copy2(MERKLE_DIR / 'Api' / 'TypesExternal.lean', gen_api / 'TypesExternal.lean')
    shutil.copy2(MERKLE_DIR / 'Api' / 'FunsExternal.lean', gen_api / 'FunsExternal.lean')
    raw_types = (raw_dir / 'Types.lean').read_text().replace('public import TypesExternal', 'public import Api.TypesExternal')
    raw_funs = (raw_dir / 'Funs.lean').read_text()
    raw_types, raw_funs = certificate.fix_nonzero_trait(raw_types, raw_funs)
    (gen_api / 'Types.lean').write_text(raw_types)
    (gen_api / 'Funs.lean').write_text(bind_merkle(raw_funs, prof))


def check_profile_delta(dev_dir: Path, rel_dir: Path) -> dict:
    assert (dev_dir / 'gen' / 'Api' / 'Types.lean').read_text() == (rel_dir / 'gen' / 'Api' / 'Types.lean').read_text()
    df = (dev_dir / 'gen' / 'Api' / 'Funs.lean').read_text()
    rf = (rel_dir / 'gen' / 'Api' / 'Funs.lean').read_text()
    ops = ('wrapping_add', 'wrapping_sub', 'wrapping_mul', 'wrapping_shl', 'wrapping_shr')
    dw = sum(df.count(w) for w in ops)
    rw = sum(rf.count(w) for w in ops)
    assert rw > dw, (dw, rw)
    return {
        'types_identical': True,
        'dev_massert': df.count('massert '),
        'release_massert': rf.count('massert '),
        'dev_wrapping_ops': dw,
        'release_wrapping_ops': rw,
    }


SPEC = driver.SuiteSpec(
    name='merkle',
    suite_dir=MERKLE_DIR,
    ns=NS,
    start_from=START_FROM,
    opaque=OPAQUE,
    modules=MODULES,
    claims=CLAIMS,
    definitions=DEFINITIONS,
    signatures=SIGNATURES,
    prepare_generated=prepare_generated,
    check_profile_delta=lambda dev, rel, _res: check_profile_delta(dev, rel),
    blake3_spec=None,
    disable_name_check=True,
)


def verify_profile(prof: str, target: str, out_dir: Path, staged_src: Path, env: dict, aeb: Path, leanbin: Path, *, replay: bool = True):
    return driver.verify_profile(SPEC, prof, target, out_dir, staged_src, env, aeb, leanbin, replay=replay)


def main():
    driver.run_main(SPEC)


if __name__ == '__main__':
    main()
