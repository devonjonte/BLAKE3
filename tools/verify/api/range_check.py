"""Extract unmodified blake3-servil-core counter-range & AArch64 sequential-ladder
APIs (`ffi_tweak::{for_non_wrap_u32_segments, run_seq_aarch64_ladder,
compress_tiled_range, compress_counter_range_on}` and
`Compressor::compress_counter_range`) with Charon + Aeneas, prove 7
zero-runtime-axiom Lean claims, and replay the exported proof certificate with
leanchecker in both dev and release profiles.

Run from the repository root:
    python3 tools/verify/api/range_check.py [OUTPUT_DIR] [TARGET]
"""
from pathlib import Path
import shutil
import sys

if not __debug__:
    raise SystemExit('Proof checks require Python assertions; do not use -O')

ROOT = Path(__file__).resolve().parents[3]
API = ROOT / 'tools' / 'verify' / 'api'
RANGE_DIR = API / 'range'
sys.path.insert(0, str(API))
import certificate
import driver
from driver import AENEAS, CHARON, LEAN, RUST, SPEC_SHA256, ensure_disjoint_from_root, pinned, run, stage_workspace
NS = 'range_api'

START_FROM = (
    'crate::ffi_tweak::for_non_wrap_u32_segments',
    'crate::ffi_tweak::run_seq_aarch64_ladder',
    'crate::ffi_tweak::compress_tiled_range',
    'crate::ffi_tweak::compress_counter_range_on',
    'crate::throughput::Compressor::compress_counter_range',
)

OPAQUE = (
    'crate::ffi_packed::compress_one_at',
    'crate::ffi_packed::compress_many_at_on',
    'crate::ffi_tweak::compress_range0_on',
    'crate::ffi_tweak::compress_range16_on',
    'crate::throughput::_::turn_if',
    'crate::platform::_::drop',
    'core::fmt',
    'core::panicking::assert_failed',
)

MODULES = ('Ladder', 'CounterRange', 'Claims')

CLAIMS = (
    'RangeVerify.for_non_wrap_u32_segments_exact',
    'RangeVerify.run_seq_aarch64_ladder_exact',
    'RangeVerify.compress_tiled_range_exact',
    'RangeVerify.compress_counter_range_on_exact',
    'RangeVerify.compress_counter_range_on_refuses_too_long',
    'RangeVerify.compress_counter_range_on_refuses_bad_width',
    'RangeVerify.compressor_compress_counter_range_exact',
)

DEFINITIONS = (
    'range_api.ffi_tweak.for_non_wrap_u32_segments',
    'range_api.ffi_tweak.run_seq_aarch64_ladder',
    'range_api.ffi_tweak.compress_tiled_range',
    'range_api.ffi_tweak.compress_counter_range_on',
    'range_api.throughput.Compressor.compress_counter_range',
)

SIGNATURES = """import Claims
open Aeneas Aeneas.Std Result range_api RangeVerify

#check (@for_non_wrap_u32_segments_exact :
    ∀ {T1 : Type _} {OUT : Usize}
      (fnInst : FnMutWithRow OUT T1 (Usize × U64 × Slice (Std.Array U8 OUT)) Unit)
      (start_counter : U64) (outputs : Slice (Std.Array U8 OUT)) (run_segment : T1)
      (spec : Nat → Std.Array U8 OUT) (Inv : T1 → Prop),
      Inv run_segment →
      (∀ (st : T1) (off : Usize) (cur_ctr : U64) (seg : Slice (Std.Array U8 OUT)),
        Inv st →
        cur_ctr.val = (start_counter.val + off.val) % 2 ^ 64 →
        (∀ i : Nat, i < seg.val.length → (cur_ctr.val + i) / 2 ^ 32 = cur_ctr.val / 2 ^ 32) →
        ∃ (st' : T1) (seg' : Slice (Std.Array U8 OUT)),
          fnInst.call_mut st (off, cur_ctr, seg) = ok ((), st', seg') ∧
          Inv st' ∧ seg'.val.length = seg.val.length ∧
          ∀ i : Nat, (hi : i < seg'.val.length) → seg'.val[i] = spec (off.val + i)) →
      ∃ out' : Slice (Std.Array U8 OUT),
        ffi_tweak.for_non_wrap_u32_segments fnInst start_counter outputs run_segment = ok out' ∧
        out'.val.length = outputs.val.length ∧
        ∀ j : Nat, (hj : j < out'.val.length) → out'.val[j] = spec j)

#check (@run_seq_aarch64_ladder_exact :
    ∀ {T1 T2 T3 : Type _} {OUT : Usize}
      (fn1 : FnMutWithRow OUT T1 (Usize × Usize × Slice (Std.Array U8 OUT)) Bool)
      (fn2 : FnMutWithRow OUT T2 (Usize × Usize × Slice (Std.Array U8 OUT)) Bool)
      (fn3 : FnMutWithRow OUT T3 (Usize × Usize × Slice (Std.Array U8 OUT)) Unit)
      (seg_out : Slice (Std.Array U8 OUT)) (platform : platform.Platform)
      (hybrid_spec : Option (Usize × Usize)) (overlap_tail : Bool)
      (sme2_overlap_min hybrid_overlap_min : Usize)
      (st1 : T1) (st2 : T2) (st3 : T3)
      (spec : Nat → Std.Array U8 OUT) (Inv1 : T1 → Prop) (Inv2 : T2 → Prop) (Inv3 : T3 → Prop),
      (∀ w min_g, hybrid_spec = some (w, min_g) → 11 ≤ w.val) →
      Inv1 st1 → Inv2 st2 → Inv3 st3 →
      (∀ w min_g, hybrid_spec = some (w, min_g) →
        ∀ (st : T1) (off g : Usize) (buf : Slice (Std.Array U8 OUT)),
          Inv1 st → off.val + g.val * w.val ≤ buf.val.length →
          ∃ (ran : Bool) (st' : T1) (buf' : Slice (Std.Array U8 OUT)),
            fn1.call_mut st (off, g, buf) = ok (ran, st', buf') ∧ Inv1 st' ∧
            (if ran then WritesRange spec buf buf' off.val g.val w.val else buf' = buf)) →
      (∀ (st : T2) (off g : Usize) (buf : Slice (Std.Array U8 OUT)),
        Inv2 st → 0 < g.val → off.val + g.val * 16 ≤ buf.val.length →
        ∃ (ran : Bool) (st' : T2) (buf' : Slice (Std.Array U8 OUT)),
          fn2.call_mut st (off, g, buf) = ok (ran, st', buf') ∧ Inv2 st' ∧
          (if ran then WritesRange spec buf buf' off.val g.val 16 else buf' = buf)) →
      (∀ (st : T3) (off g : Usize) (buf : Slice (Std.Array U8 OUT)),
        Inv3 st → 0 < g.val → off.val + g.val * 11 ≤ buf.val.length →
        ∃ (st' : T3) (buf' : Slice (Std.Array U8 OUT)),
          fn3.call_mut st (off, g, buf) = ok ((), st', buf') ∧ Inv3 st' ∧
          WritesRange spec buf buf' off.val g.val 11) →
      ∃ (done : Usize) (out' : Slice (Std.Array U8 OUT)),
        ffi_tweak.run_seq_aarch64_ladder fn1 fn2 fn3 seg_out platform hybrid_spec
          overlap_tail sme2_overlap_min hybrid_overlap_min st1 st2 st3 = ok (done, out') ∧
        out'.val.length = seg_out.val.length ∧
        ∃ (hd : done.val ≤ out'.val.length),
          out'.val.length - done.val < 11 ∧
          (overlap_tail = true → 11 ≤ out'.val.length → out'.val.length - done.val < 4) ∧
          ∀ j : Nat, (hj : j < done.val) → out'.val[j]'(Nat.lt_of_lt_of_le hj hd) = spec j)

#check (@compress_tiled_range_exact :
    ∀ [host : CounterRangeHost] (spec : Spec) (N CHUNK : Usize) {OUT : Usize},
      0 < CHUNK.val →
      ∀ (input : Slice U8), input.val.length = N.val →
      ∀ (start_counter : U64) (key : Array U32 8#usize) (flags : U8)
        (outputs : Slice (Array U8 OUT)) (platform : platform.Platform),
        ManySpec spec N OUT key flags platform →
        ∃ out', ffi_tweak.compress_tiled_range N CHUNK input start_counter key flags outputs platform = ok out' ∧
          out'.val.length = outputs.val.length ∧
          ∀ j, j < outputs.val.length →
            out'.val[j]? = some (spec OUT input.val (ctrAt start_counter j) key flags))

#check (@compress_counter_range_on_exact :
    ∀ [host : CounterRangeHost] (spec : Spec) {OUT : Usize},
      (OUT = 16#usize ∨ OUT = 32#usize) →
      ∀ (input : Slice U8), input.val.length ≤ 64 →
      ∀ (start_counter : U64) (key : Array U32 8#usize) (flags : U8)
        (outputs : Slice (Array U8 OUT)) (platform : platform.Platform),
        (input.val.length = 0 → ∃ out',
          host.compress_range0_on start_counter key flags outputs platform = ok out' ∧
          out'.val.length = outputs.val.length ∧
          ∀ j, j < outputs.val.length → out'.val[j]? = some (spec OUT input.val (ctrAt start_counter j) key flags)) →
        (input.val.length = 16 → ∃ out',
          host.compress_range16_on input start_counter key flags outputs platform = ok out' ∧
          out'.val.length = outputs.val.length ∧
          ∀ j, j < outputs.val.length → out'.val[j]? = some (spec OUT input.val (ctrAt start_counter j) key flags)) →
        (input.val.length = 32 → ManySpec spec 32#usize OUT key flags platform) →
        (input.val.length = 64 → ManySpec spec 64#usize OUT key flags platform) →
        (∀ c : U64, host.compress_one_at OUT input c key flags platform = ok (spec OUT input.val c key flags)) →
        ∃ out', ffi_tweak.compress_counter_range_on input start_counter key flags outputs platform = ok out' ∧
          out'.val.length = outputs.val.length ∧
          ∀ j, j < outputs.val.length →
            out'.val[j]? = some (spec OUT input.val (ctrAt start_counter j) key flags))

#check (@compress_counter_range_on_refuses_too_long :
    ∀ [host : CounterRangeHost] {OUT : Usize},
      (OUT = 16#usize ∨ OUT = 32#usize) →
      ∀ (input : Slice U8), 64 < input.val.length →
      ∀ (start_counter : U64) (key : Array U32 8#usize) (flags : U8)
        (outputs : Slice (Array U8 OUT)) (platform : platform.Platform),
        ffi_tweak.compress_counter_range_on input start_counter key flags outputs platform = fail .panic)

#check (@compress_counter_range_on_refuses_bad_width :
    ∀ [host : CounterRangeHost] {OUT : Usize},
      (OUT ≠ 16#usize ∧ OUT ≠ 32#usize) →
      ∀ (input : Slice U8) (start_counter : U64) (key : Array U32 8#usize) (flags : U8)
        (outputs : Slice (Array U8 OUT)) (platform : platform.Platform),
        ffi_tweak.compress_counter_range_on input start_counter key flags outputs platform = fail .assertionFailure)

#check (@compressor_compress_counter_range_exact :
    ∀ [host : CounterRangeHost] (spec : Spec) {OUT : Usize},
      (OUT = 16#usize ∨ OUT = 32#usize) →
      ∀ (self : throughput.Compressor) (input : Slice U8), input.val.length ≤ 64 →
      ∀ (start_counter : U64) (out : Slice (Array U8 OUT)) (turn : platform.Sme2Turn),
        host.turn_if self (decide (out.len ≥ SME2_SIZED_BATCH)) = ok turn →
        (input.val.length = 0 → ∃ out',
          host.compress_range0_on start_counter self.domain.key self.domain.flags out turn.platform = ok out' ∧
          out'.val.length = out.val.length ∧
          ∀ j, j < out.val.length → out'.val[j]? = some (spec OUT input.val (ctrAt start_counter j) self.domain.key self.domain.flags)) →
        (input.val.length = 16 → ∃ out',
          host.compress_range16_on input start_counter self.domain.key self.domain.flags out turn.platform = ok out' ∧
          out'.val.length = out.val.length ∧
          ∀ j, j < out.val.length → out'.val[j]? = some (spec OUT input.val (ctrAt start_counter j) self.domain.key self.domain.flags)) →
        (input.val.length = 32 → ManySpec spec 32#usize OUT self.domain.key self.domain.flags turn.platform) →
        (input.val.length = 64 → ManySpec spec 64#usize OUT self.domain.key self.domain.flags turn.platform) →
        (∀ c : U64, host.compress_one_at OUT input c self.domain.key self.domain.flags turn.platform =
          ok (spec OUT input.val c self.domain.key self.domain.flags)) →
        ∃ out', throughput.Compressor.compress_counter_range self input start_counter out = ok out' ∧
          out'.val.length = out.val.length ∧
          ∀ j, j < out.val.length →
            out'.val[j]? = some (spec OUT input.val (ctrAt start_counter j) self.domain.key self.domain.flags))
"""


def check_axioms(text):
    return driver.check_axioms(text, CLAIMS)


def bind_range(raw_funs: str) -> str:
    """Reversible fail-closed binding against raw Aeneas `Funs.lean`:
    - Verify Aeneas emitted `public import Api.Types` and `public import Api.FunsExternal`
      exactly once (from `api.llbc`), with no import rewriting needed.
    - Bind only the 6 `core.ops.function.FnMut` callback trait types in
      `for_non_wrap_u32_segments{,_loop,_loop.body}` (3) and `run_seq_aarch64_ladder` (3)
      to `FnMutWithRow OUT`.
    - Qualify the 8 shadowed `| platform.Platform.` patterns inside `run_seq_aarch64_ladder`.
    - Scope `variable [CounterRangeHost]` at `namespace range_api`.
    """
    ns_line = f'namespace {NS}\n'
    ns_bound = f'set_option linter.concreteInstances false\n{ns_line}\nvariable [CounterRangeHost]\n'
    trait, model = 'core.ops.function.FnMut ', 'FnMutWithRow OUT '
    pattern, qualified = '| platform.Platform.', f'| {NS}.platform.Platform.'
    lines = raw_funs.splitlines()
    if lines.count('public import Api.Types') != 1:
        raise RuntimeError(f'bind_range: expected 1 `public import Api.Types` line, got {lines.count("public import Api.Types")}')
    if lines.count('public import Api.FunsExternal') != 1:
        raise RuntimeError(f'bind_range: expected 1 `public import Api.FunsExternal` line, got {lines.count("public import Api.FunsExternal")}')
    if raw_funs.count(ns_line) != 1 or 'variable [CounterRangeHost]' in raw_funs:
        raise RuntimeError('bind_range: unexpected namespace line')
    if model in raw_funs or qualified in raw_funs:
        raise RuntimeError('bind_range: target strings already present')
    if raw_funs.count(trait) != 6:
        raise RuntimeError(f'bind_range: expected 6 FnMut occurrences, got {raw_funs.count(trait)}')
    if raw_funs.count(pattern) != 8:
        raise RuntimeError(f'bind_range: expected 8 platform.Platform patterns, got {raw_funs.count(pattern)}')
    bound = (
        raw_funs
        .replace(ns_line, ns_bound, 1)
        .replace(trait, model)
        .replace(pattern, qualified)
    )
    restored = (
        bound
        .replace(ns_bound, ns_line, 1)
        .replace(model, trait)
        .replace(qualified, pattern)
    )
    if restored != raw_funs:
        raise RuntimeError('bind_range: replacement is not reversible against raw Funs.lean')
    return bound


def prepare_generated(raw_dir: Path, gen_api: Path):
    shutil.copy2(RANGE_DIR / 'Api' / 'FunsExternal.lean', gen_api / 'FunsExternal.lean')
    shutil.copy2(raw_dir / 'Types.lean', gen_api / 'Types.lean')
    raw_funs = (raw_dir / 'Funs.lean').read_text()
    (gen_api / 'Funs.lean').write_text(bind_range(raw_funs))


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
    name='range',
    suite_dir=RANGE_DIR,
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
