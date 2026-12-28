"""Extract unmodified blake3-servil-core counter-range & AArch64 sequential-ladder
APIs (`ffi_tweak::{for_non_wrap_u32_segments, run_seq_aarch64_ladder,
compress_tiled_range, compress_counter_range_on}` and
`Compressor::{compress_counter_range, compress_counter_range_trunc16}`) with
Charon + Aeneas, prove 8 zero-runtime-axiom Lean claims, and replay the exported
proof certificate with leanchecker in both dev and release profiles.

Run from the repository root:
    python3 tools/verify/api/range_check.py [OUTPUT_DIR] [TARGET]
"""
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import time

if not __debug__:
    raise SystemExit('Proof checks require Python assertions; do not use -O')

ROOT = Path(__file__).resolve().parents[3]
API = ROOT / 'tools' / 'verify' / 'api'
RANGE_DIR = API / 'range'
sys.path.insert(0, str(API))
import certificate

RUST = '739adecd444342128b4ef32cbbd8352856cb1651'
CHARON = '0.1.341'
AENEAS = 'nightly-2026.12.12-b89ab1e'
LEAN = '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9'
SPEC_SHA256 = 'ef233d0586e1ba85ea3634be9fefb6721937504579ec50d73b47f300d092fd65'
NS = 'range_api'

START_FROM = (
    'crate::ffi_tweak::for_non_wrap_u32_segments',
    'crate::ffi_tweak::run_seq_aarch64_ladder',
    'crate::ffi_tweak::compress_tiled_range',
    'crate::ffi_tweak::compress_counter_range_on',
    'crate::throughput::Compressor::compress_counter_range',
    'crate::throughput::Compressor::compress_counter_range_trunc16',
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
    'RangeVerify.compressor_compress_counter_range_trunc16_exact',
)

DEFINITIONS = (
    'range_api.ffi_tweak.for_non_wrap_u32_segments',
    'range_api.ffi_tweak.run_seq_aarch64_ladder',
    'range_api.ffi_tweak.compress_tiled_range',
    'range_api.ffi_tweak.compress_counter_range_on',
    'range_api.throughput.Compressor.compress_counter_range',
    'range_api.throughput.Compressor.compress_counter_range_trunc16',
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
    ∀ [host : CounterRangeHost] (spec : Spec) (self : throughput.Compressor)
      (input : Slice U8), input.val.length ≤ 64 →
      ∀ (start_counter : U64) (out : Slice (Array U8 32#usize)) (turn : platform.Sme2Turn),
        host.turn_if self (decide (out.len ≥ SME2_SIZED_BATCH)) = ok turn →
        (input.val.length = 0 → ∃ out',
          host.compress_range0_on start_counter self.domain.key self.domain.flags out turn.platform = ok out' ∧
          out'.val.length = out.val.length ∧
          ∀ j, j < out.val.length → out'.val[j]? = some (spec 32#usize input.val (ctrAt start_counter j) self.domain.key self.domain.flags)) →
        (input.val.length = 16 → ∃ out',
          host.compress_range16_on input start_counter self.domain.key self.domain.flags out turn.platform = ok out' ∧
          out'.val.length = out.val.length ∧
          ∀ j, j < out.val.length → out'.val[j]? = some (spec 32#usize input.val (ctrAt start_counter j) self.domain.key self.domain.flags)) →
        (input.val.length = 32 → ManySpec spec 32#usize 32#usize self.domain.key self.domain.flags turn.platform) →
        (input.val.length = 64 → ManySpec spec 64#usize 32#usize self.domain.key self.domain.flags turn.platform) →
        (∀ c : U64, host.compress_one_at 32#usize input c self.domain.key self.domain.flags turn.platform =
          ok (spec 32#usize input.val c self.domain.key self.domain.flags)) →
        ∃ out', throughput.Compressor.compress_counter_range self input start_counter out = ok out' ∧
          out'.val.length = out.val.length ∧
          ∀ j, j < out.val.length →
            out'.val[j]? = some (spec 32#usize input.val (ctrAt start_counter j) self.domain.key self.domain.flags))

#check (@compressor_compress_counter_range_trunc16_exact :
    ∀ [host : CounterRangeHost] (spec : Spec) (self : throughput.Compressor)
      (input : Slice U8), input.val.length ≤ 64 →
      ∀ (start_counter : U64) (out : Slice (Array U8 16#usize)) (turn : platform.Sme2Turn),
        host.turn_if self (decide (out.len ≥ SME2_SIZED_BATCH)) = ok turn →
        (input.val.length = 0 → ∃ out',
          host.compress_range0_on start_counter self.domain.key self.domain.flags out turn.platform = ok out' ∧
          out'.val.length = out.val.length ∧
          ∀ j, j < out.val.length → out'.val[j]? = some (spec 16#usize input.val (ctrAt start_counter j) self.domain.key self.domain.flags)) →
        (input.val.length = 16 → ∃ out',
          host.compress_range16_on input start_counter self.domain.key self.domain.flags out turn.platform = ok out' ∧
          out'.val.length = out.val.length ∧
          ∀ j, j < out.val.length → out'.val[j]? = some (spec 16#usize input.val (ctrAt start_counter j) self.domain.key self.domain.flags)) →
        (input.val.length = 32 → ManySpec spec 32#usize 16#usize self.domain.key self.domain.flags turn.platform) →
        (input.val.length = 64 → ManySpec spec 64#usize 16#usize self.domain.key self.domain.flags turn.platform) →
        (∀ c : U64, host.compress_one_at 16#usize input c self.domain.key self.domain.flags turn.platform =
          ok (spec 16#usize input.val c self.domain.key self.domain.flags)) →
        ∃ out', throughput.Compressor.compress_counter_range_trunc16 self input start_counter out = ok out' ∧
          out'.val.length = out.val.length ∧
          ∀ j, j < out.val.length →
            out'.val[j]? = some (spec 16#usize input.val (ctrAt start_counter j) self.domain.key self.domain.flags))
"""


def run(cmd, *, cwd=None, env=None, out=None, timeout=None):
    if timeout is not None:
        cmd = ['timeout', '-k', '2s', f'{timeout}s', *cmd]
    p = subprocess.run(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if out:
        Path(out).write_text(p.stdout)
    if p.returncode != 0:
        sys.stderr.write(p.stdout)
        raise SystemExit(p.returncode)
    return p.stdout


def stage_workspace(src_root: Path, dst: Path) -> Path:
    shutil.copytree(
        src_root, dst, symlinks=True,
        ignore=shutil.ignore_patterns('.git', 'target', '.lake', '__pycache__', 'tmp'),
    )
    shutil.copy2(src_root / 'tools' / 'release' / 'Cargo.lock', dst / 'Cargo.lock')
    return dst


def pinned(env, aeb, leanbin):
    assert f'commit-hash: {RUST}' in run(['rustc', '-vV'], env=env)
    assert CHARON in run(['charon', 'version'], env=env)
    assert AENEAS in run(['aeneas', '-version'], env=env)
    assert LEAN in run([str(leanbin / 'lean'), '--version'], env=env)
    spec = ROOT / 'c2sp' / 'BLAKE3' / 'Blake3.lean'
    assert sha256(spec.read_bytes()).hexdigest() == SPEC_SHA256
    assert (aeb / '.lake/build/lib/lean/Aeneas.olean').is_file()


def check_axioms(text):
    seen = {}
    for line in text.splitlines():
        m = re.match(r"'([^']+)' depends on axioms: \[([^\]]*)\]", line)
        if m:
            seen[m.group(1)] = {x.strip() for x in m.group(2).split(',') if x.strip()}
        elif 'does not depend on any axioms' in line:
            seen[line.split("'")[1]] = set()
    missing = [c for c in CLAIMS if c not in seen]
    assert not missing, f'missing #print axioms for: {missing}'
    for c in CLAIMS:
        bad = seen[c] - certificate.AXIOMS
        assert not bad, f'{c} depends on non-standard axioms: {bad}'
    return {c: sorted(seen[c]) for c in CLAIMS}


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


def verify_profile(prof: str, target: str, out_dir: Path, staged_src: Path, env: dict, aeb: Path, leanbin: Path, *, replay: bool = True):
    t0 = time.monotonic()
    w = out_dir / prof
    shutil.rmtree(w, ignore_errors=True)
    for d in ('raw', 'gen/Api', 'obj/Api'):
        (w / d).mkdir(parents=True, exist_ok=True)
    c_env = dict(env, CARGO_TARGET_DIR=str(out_dir / 'cargo-target'))
    charon_cmd = [
        'charon', 'cargo', '--sysroot', 'default', '--preset=aeneas',
        '--dest-file', str(w / 'api.llbc'),
    ]
    for s in START_FROM:
        charon_cmd += ['--start-from', s]
    for o in OPAQUE:
        charon_cmd += ['--opaque', o]
    charon_cmd += ['--', '--lib', '--locked', '--target', target]
    if prof == 'release':
        charon_cmd.append('--release')
    run(charon_cmd, cwd=staged_src, env=c_env, out=w / 'charon.log', timeout=180)
    run([
        'aeneas', '-backend', 'lean', '-namespace', NS, '-split-files',
        '-no-progress-bar', '-emit-json', '-max-heartbeats', '8000000',
        '-max-recdepth', '16000', '-print-error-emitters', '-filter-trait-methods',
        '-dest', str(w / 'raw'), str(w / 'api.llbc'),
    ], cwd=staged_src, env=c_env, out=w / 'aeneas.log', timeout=120)

    prepare_generated(w / 'raw', w / 'gen' / 'Api')

    libs = [str(w / 'obj'), str(aeb / '.lake/build/lib/lean')]
    for pkg in sorted((aeb / '.lake/packages').iterdir()):
        lib = pkg / '.lake/build/lib/lean'
        if lib.is_dir():
            libs.append(str(lib))
    l_env = dict(env, LEAN_PATH=':'.join(libs))

    def compile_lean(src: Path, obj: Path, log: Path, *, root: Path):
        return run([
            str(leanbin / 'lean'), '-s', '192000', '-R', str(root),
            '-Dweak.linter.concreteInstances=false', '-Dweak.linter.style.nameCheck=false',
            '-DwarningAsError=true',
            '-o', str(obj), str(src),
        ], env=l_env, out=log, timeout=120)

    compile_lean(API / 'Checked.lean', w / 'obj' / 'Checked.olean', w / 'Checked.log', root=API)
    for m in ('Types', 'FunsExternal', 'Funs'):
        compile_lean(w / 'gen' / 'Api' / f'{m}.lean', w / 'obj' / 'Api' / f'{m}.olean', w / f'Api.{m}.log', root=w / 'gen')

    axioms = None
    for m in MODULES:
        out = compile_lean(RANGE_DIR / f'{m}.lean', w / 'obj' / f'{m}.olean', w / f'{m}.log', root=RANGE_DIR)
        if m == 'Claims':
            axioms = check_axioms(out)

    sig = w / 'Signatures.lean'
    sig.write_text(SIGNATURES)
    compile_lean(sig, w / 'obj' / 'Signatures.olean', w / 'Signatures.log', root=w)

    rec = {'profile': prof, 'target': target, 'claims': len(CLAIMS), 'axioms': axioms, 'seconds': round(time.monotonic() - t0, 2)}
    if replay:
        ndjson = w / 'proof.ndjson'
        with ndjson.open('wb') as fh:
            p = subprocess.run(
                ['timeout', '-k', '2s', '180s', str(leanbin / 'leanexport'), 'Claims', '--', *CLAIMS],
                env=l_env, stdout=fh, stderr=subprocess.PIPE,
            )
        if p.returncode != 0:
            sys.stderr.write(p.stderr.decode(errors='replace'))
            raise SystemExit(p.returncode)
        digest = sha256(ndjson.read_bytes()).hexdigest()
        rec['certificate'] = certificate.replay(ndjson, digest, CLAIMS, DEFINITIONS)
    print(f'[{target}][range] {prof} passed in {rec["seconds"]}s ({rec.get("certificate", {}).get("sha256", "")[:16]})', flush=True)
    return rec


def ensure_disjoint_from_root(path: Path) -> Path:
    """Resolve `path` and fail closed if it is inside or contains `ROOT`
    (including symlinks and case-insensitive filesystem aliases)."""
    root = ROOT.resolve()
    cand = path.resolve()
    if cand.is_relative_to(root) or root.is_relative_to(cand):
        raise SystemExit(f'work directory {cand} must be disjoint from repository root {root}')
    # Walk existing ancestors using os.path.samefile so case-insensitive macOS
    # paths (e.g. /work/BLAKE3 vs /work/blake3) cannot bypass.
    cur = cand
    while not cur.exists() and cur != cur.parent:
        cur = cur.parent
    if cur.exists():
        for anc in (cur, *cur.parents):
            if anc.samefile(root):
                raise SystemExit(f'work directory {cand} is inside repository root {root}')
        if cur == cand:
            for ranc in (root, *root.parents):
                if cur.samefile(ranc):
                    raise SystemExit(f'work directory {cand} contains repository root {root}')
    return cand


def main():
    if len(sys.argv) > 1:
        out_dir = ensure_disjoint_from_root(Path(sys.argv[1]))
        out_dir.mkdir(parents=True, exist_ok=False)
    else:
        tmp = Path(tempfile.mkdtemp(prefix='blake3-range-verify-'))
        try:
            out_dir = ensure_disjoint_from_root(tmp)
        except SystemExit:
            tmp.rmdir()
            raise
    target = sys.argv[2] if len(sys.argv) > 2 else 'aarch64-apple-darwin'
    aeb = Path(os.environ['AEB']).resolve()
    leanbin = Path(os.environ['LEANBIN']).resolve()
    env = dict(os.environ)
    pinned(env, aeb, leanbin)
    staged = stage_workspace(ROOT, out_dir / 'src')
    res = {p: verify_profile(p, target, out_dir, staged, env, aeb, leanbin, replay=True) for p in ('dev', 'release')}
    delta = check_profile_delta(out_dir / 'dev', out_dir / 'release')
    summary = {'target': target, 'claims': len(CLAIMS), 'definitions': len(DEFINITIONS), 'profile_delta': delta, 'profiles': res}
    (out_dir / 'summary.json').write_text(json.dumps(summary, indent=2) + '\n')
    print(f'[range-verify] PASS: {len(CLAIMS)} claims, {len(DEFINITIONS)} defs replayed on dev+release ({target})')


if __name__ == '__main__':
    main()
