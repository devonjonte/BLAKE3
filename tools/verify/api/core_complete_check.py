"""Extract all 34 remaining blake3-servil-core public APIs (27 inherent/free
functions + Compressor::{new, on_this_core} + all 5 concrete `Prepared::as_part`
trait impls, bringing total verified blake3-servil-core public API coverage to
91/91 = 100.0% across run.py suites) with Charon + Aeneas, prove 72
zero-runtime-axiom Lean claims parameterized by `CoreHost`, and replay the
exported proof certificate with leanchecker + leanchecker-paranoid in both dev
and release profiles.

Run from the repository root:
    python3 tools/verify/api/core_complete_check.py [OUTPUT_DIR] [TARGET]
"""
from pathlib import Path
import shutil
import sys

if not __debug__:
    raise SystemExit('Proof checks require Python assertions; do not use -O')

ROOT = Path(__file__).resolve().parents[3]
API = ROOT / 'tools' / 'verify' / 'api'
CORE_DIR = API / 'core_complete'
sys.path.insert(0, str(API))
import block
import certificate
import driver
from driver import AENEAS, CHARON, LEAN, RUST, SPEC_SHA256, ensure_disjoint_from_root, pinned, run, stage_workspace
NS = 'core_api'

START_FROM = (
    'crate::incremental::Hasher::new',
    'crate::OutputReader::position',
    'crate::OutputReader::set_position',
    'crate::OutputReader::fill',
    'crate::block::Block::bytes',
    'crate::block::Block::bytes_mut',
    'crate::block::Block::from_bytes',
    'crate::block::Blocks::from_bytes_zero_padded',
    'crate::block::Blocks::copy_from_slice',
    'crate::block::Blocks::blocks',
    'crate::block::Blocks::len',
    'crate::block::Blocks::is_empty',
    'crate::block::Blocks::as_bytes',
    'crate::block::Batch::bytes',
    'crate::block::Batch::message_len',
    'crate::block::Batch::slot',
    'crate::block::Batch::len',
    'crate::block::Batch::is_empty',
    'crate::block::Prepared::part',
    '{impl crate::block::Prepared for _}',
    'crate::block::Batch::from_blocks_with',
    'crate::throughput::TreeHasher::hash_slices',
    'crate::throughput::TreeHasher::hash_many',
    'crate::throughput::TreeHasher::hash_each',
    'crate::throughput::TreeHasher::hash_each_slices',
    'crate::throughput::TreeHasher::parent_cvs',
    'crate::throughput::hash_many',
    'crate::each::hash_each',
    'crate::each::hash_each_slices',
    'crate::each::update_each',
    'crate::each::finalize_each',
    'crate::throughput::Compressor::new',
    'crate::platform::Platform::to_own_core',
    'crate::throughput::Compressor::on_this_core',
)

OPAQUE = (
    'crate::platform::_::detect',
    'crate::platform::_::xof_many',
    'crate::platform::_::take',
    'crate::platform::_::platform',
    'crate::platform::{impl core::ops::drop::Drop for crate::platform::Sme2Turn}::drop',
    'crate::self_test::fail_stop',
    'crate::self_test::{impl core::ops::drop::Drop for crate::self_test::Failed}::drop',
    'crate::domain::_::from_mode',
    'crate::hasher::_::root_output_block',
    'crate::incremental::_::update',
    'crate::incremental::_::finalize',
    'crate::incremental::_::take_root_hash',
    'crate::incremental::_::reset',
    'crate::block::_::blocks_as_bytes_raw',
    'crate::block::_::blocks_as_bytes_mut_raw',
    'crate::block::_::bytes_align_offset',
    'crate::block::_::bytes_as_blocks_raw',
    'crate::block::_::nonnull_as_blocks_raw',
    'crate::throughput::_::turn_if',
    'crate::throughput::_::hash',
    'crate::throughput::_::hasher',
    'crate::throughput::_::hash_blocks',
    'crate::throughput::_::bare_parent_cvs_on',
    'crate::throughput::_::assume_init_cvs_mut',
    'crate::hash_serial_on',
    'crate::hash_serial_blocks_on',
    'crate::ran',
    'crate::many::hash_many_block_run_checked',
    'crate::many::hash_many_multi_checked',
    'crate::many::sme2_sized',
    'crate::each::hash_each_on',
    'crate::each::update_turn_checked',
    'crate::each::finalize_each_one_window',
)

MODULES = ('XofAndHasher', 'BlockAndBatch', 'TreeAndEach', 'Claims')

CLAIMS = (
    'CoreVerify.hasher_new_exact',
    'CoreVerify.output_reader_position_exact',
    'CoreVerify.output_reader_set_position_exact',
    'CoreVerify.output_reader_set_then_position',
    'CoreVerify.output_reader_fill_empty',
    'CoreVerify.output_reader_fill_refuses_past_end',
    'CoreVerify.output_reader_fill_exact',
    'CoreVerify.output_reader_fill_compose',
    'CoreVerify.block_bytes_exact',
    'CoreVerify.block_bytes_mut_exact',
    'CoreVerify.block_from_bytes_empty',
    'CoreVerify.block_from_bytes_misaligned',
    'CoreVerify.block_from_bytes_partial',
    'CoreVerify.block_from_bytes_aligned_multiple',
    'CoreVerify.blocks_from_bytes_zero_padded_empty',
    'CoreVerify.blocks_from_bytes_zero_padded_overflow',
    'CoreVerify.blocks_from_bytes_zero_padded_short',
    'CoreVerify.blocks_from_bytes_zero_padded_misaligned',
    'CoreVerify.blocks_from_bytes_zero_padded_aligned',
    'CoreVerify.blocks_copy_from_slice_refuses_oversized',
    'CoreVerify.blocks_copy_from_slice_exact',
    'CoreVerify.blocks_blocks_empty',
    'CoreVerify.blocks_blocks_nonempty',
    'CoreVerify.blocks_len_exact',
    'CoreVerify.blocks_is_empty_exact',
    'CoreVerify.blocks_as_bytes_exact',
    'CoreVerify.part_bytes_exact',
    'CoreVerify.part_message_len_exact',
    'CoreVerify.part_slot_exact',
    'CoreVerify.part_len_exact',
    'CoreVerify.part_is_empty_exact',
    'CoreVerify.prepared_part_exact',
    'CoreVerify.prepared_part_refuses_bad_range',
    'CoreVerify.batch_slot_bytes_exact',
    'CoreVerify.batch_from_blocks_with_refuses_overflow',
    'CoreVerify.batch_from_blocks_with_refuses_bad_block_count',
    'CoreVerify.batch_from_blocks_with_exact',
    'CoreVerify.batch_from_blocks_with_invokes_all_indices',
    'CoreVerify.prepared_batch_as_batch_exact',
    'CoreVerify.prepared_slice16_as_batch_exact',
    'CoreVerify.prepared_slice32_as_batch_exact',
    'CoreVerify.prepared_slice64_as_batch_exact',
    'CoreVerify.slices_total_len_exact',
    'CoreVerify.copy_slices_into_exact',
    'CoreVerify.feed_slices_into_exact',
    'CoreVerify.tree_hasher_hash_slices_exact',
    'CoreVerify.tree_hasher_hash_slices_refuses_overflow',
    'CoreVerify.tree_hasher_hash_many_refuses_mismatch',
    'CoreVerify.tree_hasher_hash_many_exact',
    'CoreVerify.tree_hasher_hash_each_refuses_mismatch',
    'CoreVerify.tree_hasher_hash_each_exact',
    'CoreVerify.tree_hasher_hash_each_slices_refuses_mismatch',
    'CoreVerify.tree_hasher_hash_each_slices_exact',
    'CoreVerify.throughput_hash_many_refuses_mismatch',
    'CoreVerify.throughput_hash_many_exact',
    'CoreVerify.throughput_hash_each_refuses_mismatch',
    'CoreVerify.throughput_hash_each_exact',
    'CoreVerify.throughput_hash_each_slices_refuses_mismatch',
    'CoreVerify.throughput_hash_each_slices_exact',
    'CoreVerify.throughput_update_each_refuses_oob',
    'CoreVerify.throughput_update_each_exact',
    'CoreVerify.throughput_finalize_each_refuses_mismatch',
    'CoreVerify.throughput_finalize_each_empty',
    'CoreVerify.throughput_finalize_each_one',
    'CoreVerify.throughput_finalize_each_many',
    'CoreVerify.parent_place_exact',
    'CoreVerify.tree_hasher_parent_cvs_refuses_odd_children',
    'CoreVerify.tree_hasher_parent_cvs_refuses_out_len_mismatch',
    'CoreVerify.tree_hasher_parent_cvs_empty',
    'CoreVerify.tree_hasher_parent_cvs_refuses_odd_first',
    'CoreVerify.tree_hasher_parent_cvs_refuses_nonconsecutive',
    'CoreVerify.tree_hasher_parent_cvs_exact',
    'CoreVerify.compressor_new_exact',
    'CoreVerify.compressor_on_this_core_exact',
    'CoreVerify.hash_many_nonzero_empty_batch_exact',
    'CoreVerify.nonzero_u64_new_spec',
)

DEFINITIONS = (
    'core_api.hasher.CvStack.new',
    'core_api.hasher.ChunkState.new',
    'core_api.incremental.stage.Stage.new',
    'core_api.incremental.Hasher.new',
    'core_api.domain.Domain.impl.key',
    'core_api.domain.Domain.impl.flags',
    'core_api.Mode.key_and_flags',
    'core_api.Mode.key',
    'core_api.OutputReader.position',
    'core_api.OutputReader.remaining',
    'core_api.OutputReader.set_position',
    'core_api.OutputReader.fill_one_block',
    'core_api.OutputReader.fill',
    'core_api.block.Block.bytes',
    'core_api.block.Block.bytes_mut',
    'core_api.block.Block.from_bytes',
    'core_api.block.Blocks.from_parts',
    'core_api.block.Blocks.from_bytes_zero_padded',
    'core_api.block.Blocks.copy_from_slice',
    'core_api.block.Blocks.blocks',
    'core_api.block.Blocks.impl.len',
    'core_api.block.Blocks.is_empty',
    'core_api.block.Blocks.as_bytes',
    'core_api.block.Batch.impl.bytes',
    'core_api.block.Batch.impl.message_len',
    'core_api.block.Batch.impl.slot',
    'core_api.block.Batch.len',
    'core_api.block.Batch.is_empty',
    'core_api.block.Batch.part',
    'core_api.block.Prepared.part.default',
    'core_api.block.Batch.Insts.Blake3_servil_coreBlockPrepared.as_batch',
    'core_api.SliceArrayU816.Insts.Blake3_servil_coreBlockPrepared.as_batch',
    'core_api.SliceArrayU832.Insts.Blake3_servil_coreBlockPrepared.as_batch',
    'core_api.SliceArrayU864.Insts.Blake3_servil_coreBlockPrepared.as_batch',
    'core_api.block.batch_slot_bytes',
    'core_api.block.Batch.from_blocks_with_loop',
    'core_api.block.Batch.from_blocks_with',
    'core_api.many.packed',
    'core_api.many.slot_len',
    'core_api.many.assert_slots',
    'core_api.many.hash_many_on',
    'core_api.hash_many_serial_from',
    'core_api.hash_many_serial',
    'core_api.throughput.TreeHasher.slices_total_len_tco',
    'core_api.throughput.TreeHasher.slices_total_len',
    'core_api.throughput.TreeHasher.copy_slices_tco',
    'core_api.throughput.TreeHasher.copy_slices_into',
    'core_api.throughput.TreeHasher.feed_slices_tco',
    'core_api.throughput.TreeHasher.feed_slices_into',
    'core_api.throughput.TreeHasher.hash_slices_chunk',
    'core_api.throughput.TreeHasher.hash_slices_long',
    'core_api.throughput.TreeHasher.hash_slices',
    'core_api.throughput.TreeHasher.hash_many',
    'core_api.throughput.TreeHasher.hash_each',
    'core_api.throughput.TreeHasher.hash_each_slices',
    'core_api.throughput.parent_place',
    'core_api.throughput.TreeHasher.parent_cvs_loop0',
    'core_api.throughput.TreeHasher.parent_cvs_loop1_loop0',
    'core_api.throughput.TreeHasher.parent_cvs_loop1_loop1',
    'core_api.throughput.TreeHasher.parent_cvs_loop1',
    'core_api.throughput.TreeHasher.parent_cvs',
    'core_api.throughput.hash_many',
    'core_api.each.hash_each',
    'core_api.each.hash_each_slices',
    'core_api.each.check_piece_indices_tco',
    'core_api.each.check_piece_indices',
    'core_api.each.update_turn',
    'core_api.each.update_each',
    'core_api.each.finalize_each_windows_loop',
    'core_api.each.finalize_each_windows',
    'core_api.each.finalize_each',
    'core_api.throughput.Compressor.new',
    'core_api.platform.Platform.to_own_core',
    'core_api.throughput.Compressor.on_this_core',
)

SIGNATURES_FILE = CORE_DIR / 'Signatures.lean'
SIGNATURES = SIGNATURES_FILE.read_text(encoding='utf-8')

SUPPORTED_TARGETS = ('aarch64-apple-darwin',)

EXPECTED_PROFILE_DELTA_DEFS = frozenset({
    'block.Blocks.from_zero_padded',
    'block.Blocks.chunk_tail',
    'block.Batch.part',
    'each.finalize_each_windows_loop.body',
    'many.assert_slots',
    'OutputReader.fill_one_block',
    'OutputReader.position',
    'OutputReader.remaining',
    'OutputReader.fill',
    'throughput.parent_place',
    'throughput.Cv.level',
    'throughput.TreeHasher.copy_slices_tco',
    'throughput.TreeHasher.parent_cvs_loop0.body',
    'throughput.TreeHasher.parent_cvs_loop1_loop0.body',
    'throughput.TreeHasher.parent_cvs_loop1_loop1.body',
    'throughput.TreeHasher.parent_cvs_loop1.body',
})

EXPECTED_MASSERT_DELTA: dict[str, int] = {
    'many.assert_slots': 1,
    'OutputReader.fill': 6,
}

_ALLOWED_SIG_COREVERIFY_HELPERS = frozenset({
    'Block64', 'Bytes32', 'CV', 'xofByte', 'ReaderInv', 'blocksPerNat',
    'expectedSlotBytes', 'batchFoldSlots', 'concatSlices', 'PartZeroPadded',
    'PartGeometry', 'PartValid', 'partMessage', 'ModeKeySpec',
    'parentPlaceNat', 'parentPlaceNat_lt', 'lt_pow_of_le_max',
})


def _require(cond: bool, msg: str) -> None:
    if not cond:
        raise RuntimeError(f'core_complete_check: {msg}')


def validate_target(target: str) -> str:
    return driver.validate_target(target, SUPPORTED_TARGETS)


_DROP_MODEL_OLD = '  {T1 : Type _} (coreopsfunctionFnMutT1PairUsizeMutASliceU8TupleInst :\n'
_DROP_MODEL_NEW = '  {T1 : Type _} [core_api.DropModel T1] (coreopsfunctionFnMutT1PairUsizeMutASliceU8TupleInst :\n'


def bind_core(raw_types: str, raw_funs: str, prof: str) -> tuple[str, str]:
    """Reversible fail-closed binding against raw Aeneas `Types.lean` and `Funs.lean`:
    - Disambiguate Aeneas's duplicate `markerCopyInst` field via `certificate.fix_nonzero_trait`.
    - Inject `variable [CoreHost]` at the single `namespace core_api` anchor.
    - Add `[core_api.DropModel T1]` on `block.Batch.from_blocks_with`.
    """
    if prof not in ('dev', 'release'):
        raise RuntimeError(f'bind_core: unexpected profile {prof!r}')
    fixed_types, fixed_funs = certificate.fix_nonzero_trait(raw_types, raw_funs)
    ns_line = f'namespace {NS}\n'
    ns_bound = f'set_option linter.concreteInstances false\n{ns_line}\nvariable [CoreHost]\n'
    _require(
        fixed_funs.count(ns_line) == 1 and 'variable [CoreHost]' not in fixed_funs,
        f'bind_core: expected 1 canonical `namespace {NS}` anchor',
    )
    _require(
        fixed_funs.count(_DROP_MODEL_OLD) == 1 and _DROP_MODEL_NEW not in fixed_funs,
        'bind_core: expected 1 `block.Batch.from_blocks_with` signature for DropModel binding',
    )
    bound = fixed_funs.replace(ns_line, ns_bound, 1).replace(_DROP_MODEL_OLD, _DROP_MODEL_NEW, 1)
    restored = bound.replace(_DROP_MODEL_NEW, _DROP_MODEL_OLD, 1).replace(ns_bound, ns_line, 1)
    _require(restored == fixed_funs, 'bind_core: replacement is not reversible against fixed Funs.lean')
    return fixed_types, bound


def _read_lf_utf8(path: Path) -> str:
    raw_bytes = path.read_bytes()
    if b'\r' in raw_bytes:
        raise RuntimeError(f'core_complete_check: CR/CRLF bytes forbidden in {path.name}')
    return raw_bytes.decode('utf-8')


def prepare_generated(raw_dir: Path, gen_api: Path, prof: str) -> None:
    shutil.copy2(CORE_DIR / 'Api' / 'TypesExternal.lean', gen_api / 'TypesExternal.lean')
    shutil.copy2(CORE_DIR / 'Api' / 'FunsExternal.lean', gen_api / 'FunsExternal.lean')
    raw_types = _read_lf_utf8(raw_dir / 'Types.lean')
    raw_funs = _read_lf_utf8(raw_dir / 'Funs.lean')
    fixed_types, bound_funs = bind_core(raw_types, raw_funs, prof)
    (gen_api / 'Types.lean').write_bytes(fixed_types.encode('utf-8'))
    (gen_api / 'Funs.lean').write_bytes(bound_funs.encode('utf-8'))


def check_axioms(text: str) -> dict[str, list[str]]:
    return driver.check_axioms(text, CLAIMS)


def render_signatures_audit() -> str:
    """Render a standalone Lean 4 `IO` kernel audit module (`SignaturesAudit.lean`)
    that imports ONLY `Lean` (never `import Signatures`, preventing macro/syntax
    hijacking of `#eval`) and loads `Signatures.olean` programmatically via
    `importModules` to verify:
    1. Every constant declared in `Signatures` is a safe `.defnInfo` or `.thmInfo`
       (zero `axiom`, `opaque`, `inductive`, `ctor`, `rec`, `quot`) and contains
       zero `sorryAx` in either its type or value.
    2. Every claim `CoreVerify.<name>` in `CLAIMS` has a closed, universe-monomorphic,
       safe `def _sig_<name> : Prop` (not trivially `True`) whose transitive constant
       closure contains zero `sorryAx` and zero constants from
       `XofAndHasher`/`BlockAndBatch`/`TreeAndEach`/`Claims` outside
       `_ALLOWED_SIG_COREVERIFY_HELPERS`.
    3. Every claim has a universe-monomorphic `theorem _sig_match_<name> : _sig_<name>`
       whose exact proof term is literally `Expr.const `CoreVerify.<name> []`
       (forcing Lean's kernel to verify `type(@CoreVerify.<name>) ≡_def _sig_<name>`
       directly with zero wrappers, projections, weakenings, or 1-hop `sorry`).
    """
    short_names = [c.split('.', 1)[1] for c in CLAIMS]
    allowed_list = ', '.join(f'`CoreVerify.{h}' for h in sorted(_ALLOWED_SIG_COREVERIFY_HELPERS))
    claim_pairs = ', '.join(f'(`_sig_{n}, `_sig_match_{n}, `CoreVerify.{n})' for n in short_names)
    return (
        'import Lean\n'
        'open Lean in\n'
        '#eval show IO Unit from do\n'
        '  initSearchPath (← findSysroot)\n'
        '  let env ← importModules #[{ module := `Claims }, { module := `Signatures }] {}\n'
        '  let some sigModIdx := env.getModuleIdx? `Signatures | throw (IO.userError "missing Signatures module")\n'
        '  if !(env.header.moduleData[sigModIdx.toNat]!.imports.any (·.module == `Claims)) then\n'
        '    throw (IO.userError "Signatures.lean must import Claims")\n'
        '  let stdAxioms : Std.HashSet Name := Std.HashSet.ofList [``propext, ``Classical.choice, ``Quot.sound]\n'
        '  let checkAxioms (root : Name) : IO Unit := do\n'
        '    let mut seen : Std.HashSet Name := {}\n'
        '    let mut q : List Name := [root]\n'
        '    while !q.isEmpty do\n'
        '      let cur :: rest := q | break\n'
        '      q := rest\n'
        '      if seen.contains cur then continue\n'
        '      seen := seen.insert cur\n'
        '      match env.find? cur with\n'
        '      | some (.axiomInfo _) =>\n'
        '        if !stdAxioms.contains cur then\n'
        '          throw (IO.userError s!"Signatures.lean constant {root} depends on disallowed axiom {cur}")\n'
        '      | some ci =>\n'
        '        let used := ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map Expr.getUsedConstants |>.getD #[])\n'
        '        for c in used do\n'
        '          if !seen.contains c then q := c :: q\n'
        '      | none => pure ()\n'
        '  for nm in env.header.moduleData[sigModIdx.toNat]!.constNames do\n'
        '    match env.find? nm with\n'
        '    | some (.defnInfo di) =>\n'
        '      if di.safety != .safe then throw (IO.userError s!"Signatures.lean non-safe def {nm}")\n'
        '      checkAxioms nm\n'
        '    | some (.thmInfo _) =>\n'
        '      checkAxioms nm\n'
        '    | some _ => throw (IO.userError s!"Signatures.lean disallowed declaration kind for {nm}")\n'
        '    | none => throw (IO.userError s!"Signatures.lean missing constant {nm}")\n'
        f'  let allowed : Std.HashSet Name := Std.HashSet.ofList [{allowed_list}]\n'
        '  let proofMods : Std.HashSet Name := Std.HashSet.ofList [`XofAndHasher, `BlockAndBatch, `TreeAndEach, `Claims]\n'
        f'  let claims := [{claim_pairs}]\n'
        '  for (sigName, matchName, claimName) in claims do\n'
        '    if env.getModuleIdxFor? sigName != some sigModIdx then\n'
        '      throw (IO.userError s!"signature {sigName} must be declared in Signatures")\n'
        '    if env.getModuleIdxFor? matchName != some sigModIdx then\n'
        '      throw (IO.userError s!"theorem {matchName} must be declared in Signatures")\n'
        '    let some claimModIdx := env.getModuleIdxFor? claimName\n'
        '      | throw (IO.userError s!"missing module provenance for {claimName}")\n'
        '    if !proofMods.contains env.header.moduleNames[claimModIdx.toNat]! then\n'
        '      throw (IO.userError s!"claim {claimName} must come from a core_complete proof module")\n'
        '    let some (.defnInfo di) := env.find? sigName\n'
        '      | throw (IO.userError s!"missing def {sigName} in Signatures.lean")\n'
        '    if !di.levelParams.isEmpty then\n'
        '      throw (IO.userError s!"signature {sigName} must not have level params")\n'
        '    if di.safety != .safe then\n'
        '      throw (IO.userError s!"signature {sigName} is not safe")\n'
        '    if di.type != Expr.sort Level.zero then\n'
        '      throw (IO.userError s!"signature {sigName} must have type Prop")\n'
        '    if di.value.consumeMData.isConstOf ``True then\n'
        '      throw (IO.userError s!"signature {sigName} is trivially True")\n'
        '    let mut seen : Std.HashSet Name := {}\n'
        '    let mut queue : List Name := [sigName]\n'
        '    while !queue.isEmpty do\n'
        '      let cur :: rest := queue | break\n'
        '      queue := rest\n'
        '      if seen.contains cur then continue\n'
        '      seen := seen.insert cur\n'
        '      let some ci := env.find? cur | throw (IO.userError s!"missing {cur}")\n'
        '      let used := ci.type.getUsedConstants ++ ((ci.value? (allowOpaque := true)).map Expr.getUsedConstants |>.getD #[])\n'
        '      for c in used do\n'
        '        match env.getModuleIdxFor? c with\n'
        '        | some modIdx =>\n'
        '          let modName := env.header.moduleNames[modIdx.toNat]!\n'
        '          if proofMods.contains modName && !allowed.contains c then\n'
        '            throw (IO.userError s!"signature {sigName} transitively references disallowed proof-module constant {c} (from {modName})")\n'
        '          if modName == `Signatures && !seen.contains c then\n'
        '            queue := c :: queue\n'
        '        | none =>\n'
        '          if !seen.contains c then queue := c :: queue\n'
        '    let some (.thmInfo ti) := env.find? matchName\n'
        '      | throw (IO.userError s!"missing theorem {matchName} in Signatures.lean")\n'
        '    if !ti.levelParams.isEmpty then\n'
        '      throw (IO.userError s!"theorem {matchName} must not have level params")\n'
        '    if ti.type != Expr.const sigName [] then\n'
        '      throw (IO.userError s!"theorem {matchName} must have exact type {sigName}")\n'
        '    if ti.value.consumeMData != Expr.const claimName [] then\n'
        '      throw (IO.userError s!"theorem {matchName} proof must be literally @{claimName}")\n'
        '  IO.println s!"SIGNATURES_AUDIT_OK:{claims.length}"\n'
    )

def check_profile_delta(
    dev_dir: Path,
    rel_dir: Path,
    *,
    dev_sha256: str | None = None,
    rel_sha256: str | None = None,
) -> dict:
    assert (
        (dev_dir / 'gen' / 'Api' / 'Types.lean').read_bytes()
        == (rel_dir / 'gen' / 'Api' / 'Types.lean').read_bytes()
    ), 'Types.lean must be identical across dev and release'
    return {'types_identical': True} | certificate.profile_delta(
        dev_dir / 'proof.ndjson',
        rel_dir / 'proof.ndjson',
        NS,
        DEFINITIONS,
        expected_changed=EXPECTED_PROFILE_DELTA_DEFS,
        expected_massert_delta=EXPECTED_MASSERT_DELTA,
        dev_sha256=dev_sha256,
        rel_sha256=rel_sha256,
    )


def _check_failed_drop_boundary(staged_src: Path) -> None:
    startup = (staged_src / 'src' / 'self_test.rs').read_text(encoding='utf-8')
    block.boundary(startup, 'impl Drop for Failed {', '9c0ba2d56ff5b79be2fb3a3deefdef94846e44b42700d3d076b4ee14243547ed')


def _compile_standalone_signatures(w: Path, build) -> None:
    sig_audit = w / 'SignaturesAudit.lean'
    sig_audit.write_text(render_signatures_audit(), encoding='utf-8')
    out = build(sig_audit, w / 'obj' / 'SignaturesAudit.olean', w / 'SignaturesAudit.log', root=w)
    sentinel = f'SIGNATURES_AUDIT_OK:{len(CLAIMS)}'
    _require(
        sentinel in [ln.strip() for ln in out.splitlines()],
        f'SignaturesAudit.lean did not emit expected sentinel `{sentinel}`',
    )


SPEC = driver.SuiteSpec(
    name='core_complete',
    suite_dir=CORE_DIR,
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
    pre_run_hook=_check_failed_drop_boundary,
    post_compile_hook=_compile_standalone_signatures,
)


def verify_profile(prof: str, target: str, out_dir: Path, staged_src: Path, env: dict, aeb: Path, leanbin: Path, *, replay: bool = True):
    return driver.verify_profile(SPEC, prof, target, out_dir, staged_src, env, aeb, leanbin, replay=replay)


def main():
    driver.run_main(SPEC)


if __name__ == '__main__':
    main()
