"""Extract 15 unmodified pure-Rust blake3-servil-core APIs (hex encoding, Hash/
HexHash/ContextKey conversions, ChunkState::start_flag, hasher::subtree_len,
Blocks::{from_mut, from_zero_padded}, and Batch::{message_len, len, is_empty,
message_blocks}) with Charon + Aeneas, prove 21 zero-runtime-axiom Lean claims
with zero Host class and zero opaque crate functions, and replay the exported
proof certificate with leanchecker in both dev and release profiles.

Run from the repository root:
    python3 tools/verify/api/hex_check.py [OUTPUT_DIR] [TARGET]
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
HEX_DIR = API / 'hex'
sys.path.insert(0, str(API))
import certificate

RUST = '739adecd444342128b4ef32cbbd8352856cb1651'
CHARON = '0.1.341'
AENEAS = 'nightly-2026.12.12-b89ab1e'
LEAN = '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9'
SPEC_SHA256 = 'ef233d0586e1ba85ea3634be9fefb6721937504579ec50d73b47f300d092fd65'
NS = 'hex_api'

START_FROM = (
    'crate::Hash::to_hex',
    'crate::Hash::from_slice',
    'crate::Hash::as_slice',
    'crate::Hash::from_bytes',
    'crate::Hash::as_bytes',
    'crate::HexHash::as_bytes',
    'crate::ContextKey::as_bytes',
    'crate::hasher::ChunkState::start_flag',
    'crate::hasher::subtree_len',
    'crate::block::Blocks::from_mut',
    'crate::block::Blocks::from_zero_padded',
    'crate::block::Batch::message_len',
    'crate::block::Batch::len',
    'crate::block::Batch::is_empty',
    'crate::block::Batch::message_blocks',
)

OPAQUE: tuple[str, ...] = ()

MODULES = ('HexAndHash', 'SubtreeAndBlocks', 'Claims')

CLAIMS = (
    'HexVerify.to_hex_nibble_exact',
    'HexVerify.hash_to_hex_exact',
    'HexVerify.hash_to_hex_ascii_utf8_safe',
    'HexVerify.hash_to_hex_injective',
    'HexVerify.hash_from_slice_exact',
    'HexVerify.hash_from_slice_refuses_bad_len',
    'HexVerify.hash_from_slice_as_slice_roundtrip',
    'HexVerify.hash_bytes_roundtrip',
    'HexVerify.hex_hash_as_bytes_exact',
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
    'HexVerify.batch_message_blocks_refuses_oob',
    'HexVerify.batch_message_blocks_exact',
)

DEFINITIONS = (
    'hex_api.Hash.to_hex',
    'hex_api.Hash.from_slice',
    'hex_api.Hash.as_slice',
    'hex_api.Hash.from_bytes',
    'hex_api.Hash.as_bytes',
    'hex_api.HexHash.as_bytes',
    'hex_api.ContextKey.as_bytes',
    'hex_api.hasher.ChunkState.start_flag',
    'hex_api.hasher.subtree_len',
    'hex_api.block.blocks_per',
    'hex_api.block.Blocks.from_parts',
    'hex_api.block.Blocks.from_mut',
    'hex_api.block.Blocks.from_zero_padded',
    'hex_api.block.Blocks.from_trusted_slot',
    'hex_api.block.Batch.impl.message_len',
    'hex_api.block.Batch.len',
    'hex_api.block.Batch.is_empty',
    'hex_api.block.Batch.message_blocks',
)

SIGNATURES = """import Claims
open Aeneas Aeneas.Std Result hex_api HexVerify

#check (@to_hex_nibble_exact :
    ∀ (n : U8), n.val < 16 →
      Hash.to_hex.closure.Insts.CoreOpsFunctionFnTupleU8U8.call () n = ok (hexNibble n.val))

#check (@hash_to_hex_exact :
    ∀ (h : Hash),
      ∃ hex : HexHash,
        Hash.to_hex h = ok hex ∧
        ∀ i (hi : i < 32),
          hex.val[2 * i]'(by have := hex_len hex; omega) =
            hexNibble ((h.val[i]'(by have := hash_len h; omega)).val / 16) ∧
          hex.val[2 * i + 1]'(by have := hex_len hex; omega) =
            hexNibble ((h.val[i]'(by have := hash_len h; omega)).val % 16))

#check (@hash_to_hex_ascii_utf8_safe :
    ∀ (h : Hash),
      ∃ hex : HexHash,
        Hash.to_hex h = ok hex ∧
        ∀ j (hj : j < 64),
          isLowerHexByte (hex.val[j]'(by have := hex_len hex; omega)) ∧
          (hex.val[j]'(by have := hex_len hex; omega)).val < 128)

#check (@hash_to_hex_injective :
    ∀ (h1 h2 : Hash) (hex : HexHash),
      Hash.to_hex h1 = ok hex → Hash.to_hex h2 = ok hex → h1 = h2)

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

#check (@hex_hash_as_bytes_exact :
    ∀ (hex : HexHash), HexHash.as_bytes hex = ok hex)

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
      block.Batch.is_empty self = ok (decide (self.blocks.val.length = 0)))

#check (@batch_len_exact :
    ∀ (self : block.Batch),
      ∃ n : Usize, block.Batch.len self = ok n ∧
        n.val = self.blocks.val.length / blocksPerSpec self.message_len.val)

#check (@batch_message_blocks_refuses_oob :
    ∀ (self : block.Batch) (i : Usize),
      self.blocks.val.length < (i.val + 1) * blocksPerSpec self.message_len.val →
      block.Batch.message_blocks self i = fail .panic)

#check (@batch_message_blocks_exact :
    ∀ (self : block.Batch) (i : Usize),
      (i.val + 1) * blocksPerSpec self.message_len.val ≤ self.blocks.val.length →
      TrailingZeroPadded
        (Slice.from ((self.blocks.val.drop (i.val * blocksPerSpec self.message_len.val)).take (blocksPerSpec self.message_len.val)) (by
          have := self.blocks.property; simp; omega))
        self.message_len.val →
      block.Batch.message_blocks self i =
        ok { ptr := expectedBlocksPtr
               (Slice.from (self.blocks.val.drop (i.val * blocksPerSpec self.message_len.val)) (by
                 have := self.blocks.property; simp; omega))
               self.message_len,
             len := self.message_len,
             _borrow := () })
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


SUPPORTED_TARGETS = (
    'aarch64-apple-darwin',
    'x86_64-unknown-linux-gnu',
    'aarch64-unknown-linux-gnu',
    'x86_64-apple-darwin',
)

EXPECTED_PROFILE_DELTA_DEFS = frozenset({
    'block.Blocks.from_mut',
    'block.Blocks.from_zero_padded',
    'block.Blocks.from_trusted_slot',
    'block.Batch.message_blocks',
    'hasher.subtree_len',
    'Hash.to_hex.closure.Insts.CoreOpsFunctionFnTupleU8U8.call',
    'Hash.to_hex_loop.body',
})

_DECL_TOKEN_RE = re.compile(
    r'(?<![A-Za-z0-9_.«])'
    r'(?:def|theorem|lemma|opaque|axiom|structure|inductive|class|instance|abbrev|example|'
    r'mutual|namespace|section|end|import|export|macro|syntax|elab|public|private|protected|'
    r'noncomputable|partial|unsafe|meta|local|scoped|attribute|universe|variable|open|'
    r'set_option|deriving|initialize|builtin_initialize)'
    r'(?![A-Za-z0-9_.»])'
)
_RECORD_FIELD_RE = re.compile(r'^[A-Za-z0-9_]+\s*:=(?!\s*do\b)')


def _is_decl_start(stripped: str) -> bool:
    return stripped.startswith('@[') or bool(_DECL_TOKEN_RE.search(stripped))


def _is_unexpected_body_assign(stripped: str, *, is_record: bool) -> bool:
    if ':=' not in stripped:
        return False
    if is_record:
        return not bool(_RECORD_FIELD_RE.match(stripped))
    if re.search(r':=\s*do\b', stripped):
        return True
    if stripped.startswith('let '):
        return False
    before = stripped.split(':=', 1)[0]
    # Only allow an inline record literal where the `{` before `:=` is still open
    # (so closed implicit binders like `{T : Type} ... :=` fail closed).
    if before.count('{') > before.count('}'):
        return False
    return True


def validate_target(target: str) -> str:
    if target not in SUPPORTED_TARGETS:
        raise SystemExit(
            f'unsupported target {target!r} (supported 64-bit targets: {", ".join(SUPPORTED_TARGETS)})'
        )
    return target


def strip_lean_comments(text: str) -> str:
    """Strip nested `/- ... -/` block comments and `-- ...` line comments while preserving newlines."""
    out = []
    i, n, depth = 0, len(text), 0
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ''
        if depth == 0:
            if ch == '/' and nxt == '-':
                depth = 1
                i += 2
            elif ch == '-' and nxt == '-':
                while i < n and text[i] != '\n':
                    i += 1
            else:
                out.append(ch)
                i += 1
        else:
            if ch == '/' and nxt == '-':
                depth += 1
                i += 2
            elif ch == '-' and nxt == '/':
                depth -= 1
                i += 2
            else:
                if ch == '\n':
                    out.append('\n')
                i += 1
    if depth != 0:
        raise RuntimeError('unterminated Lean block comment')
    return ''.join(out)


def check_axioms(text):
    seen = {}
    for m in re.finditer(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text):
        name = m.group(1)
        assert name not in seen, f'duplicate #print axioms for: {name}'
        seen[name] = {x.strip() for x in m.group(2).split(',') if x.strip()}
    for m in re.finditer(r"'([^']+)' does not depend on any axioms", text):
        name = m.group(1)
        assert name not in seen, f'duplicate #print axioms for: {name}'
        seen[name] = set()
    missing = [c for c in CLAIMS if c not in seen]
    assert not missing, f'missing #print axioms for: {missing}'
    for c in CLAIMS:
        bad = seen[c] - certificate.AXIOMS
        assert not bad, f'{c} depends on non-standard axioms: {bad}'
    return {c: sorted(seen[c]) for c in CLAIMS}


RELEASE_SHIFTS = (
    (
        'def Hash.to_hex.closure.Insts.CoreOpsFunctionFnTupleU8U8.call',
        '  let i2 ← lift (Std.U8.wrapping_shr i1 4#i32)',
        '  let i2 ← lift (Std.U8.wrapping_shr i1 (IScalar.hcast .U32 4#i32))',
    ),
    (
        'def Hash.to_hex_loop.body',
        '    let i1 ← lift (Std.U8.wrapping_shr b 4#i32)',
        '    let i1 ← lift (Std.U8.wrapping_shr b (IScalar.hcast .U32 4#i32))',
    ),
)


def _apply_scoped_shift(text: str, hdr: str, shift: str, cast: str) -> str:
    if cast in text:
        raise RuntimeError(f'bind_hex: release cast already present for `{hdr}`')
    clean_lines = strip_lean_comments(text).splitlines(keepends=True)
    lines = text.splitlines(keepends=True)
    assert len(clean_lines) == len(lines)
    hdr_idxs = [
        i for i, ln in enumerate(clean_lines)
        if ln.startswith(hdr) and (len(ln) == len(hdr) or ln[len(hdr)] in ' \n')
    ]
    if len(hdr_idxs) != 1:
        raise RuntimeError(f'bind_hex: expected 1 `{hdr}` header, got {len(hdr_idxs)}')
    start_i = hdr_idxs[0]
    seen_assign = ':=' in clean_lines[start_i]
    is_record = ':= {' in clean_lines[start_i]
    end_i = start_i + 1
    while end_i < len(lines):
        cln = clean_lines[end_i]
        cs = cln.strip()
        if not cln.startswith('  ') or _is_decl_start(cs):
            break
        if seen_assign and _is_unexpected_body_assign(cs, is_record=is_record):
            break
        if not seen_assign and ':=' in cs:
            seen_assign = True
            if ':= {' in cs:
                is_record = True
        end_i += 1
    pre_c, body_c, post_c = clean_lines[:start_i], clean_lines[start_i:end_i], clean_lines[end_i:]
    shift_nl = shift + '\n'
    shift_s = shift.strip()
    cast_nl = cast + '\n'
    exact_hits = [i for i, ln in enumerate(body_c) if ln == shift_nl and lines[start_i + i] == shift_nl]
    any_body_hits = sum(1 for ln in body_c if shift_s in ln)
    outside_hits = sum(1 for ln in (*pre_c, *post_c) if shift_s in ln)
    if len(exact_hits) != 1 or any_body_hits != 1 or outside_hits != 0:
        raise RuntimeError(
            f'bind_hex: expected 1 canonical shift strictly inside `{hdr}` '
            f'(exact={len(exact_hits)}, body_any={any_body_hits}, outside={outside_hits})'
        )
    lines[start_i + exact_hits[0]] = cast_nl
    return ''.join(lines)


def validate_types(raw_types: str) -> str:
    clean_lines = strip_lean_comments(raw_types).splitlines()
    if clean_lines.count('public import Api.TypesExternal') != 1:
        raise RuntimeError(
            f'validate_types: expected 1 `public import Api.TypesExternal` line in Types.lean, '
            f'got {clean_lines.count("public import Api.TypesExternal")}'
        )
    return raw_types


def bind_hex(raw_funs: str, prof: str) -> str:
    """Reversible fail-closed binding against raw Aeneas `Funs.lean`:
    - Verify Aeneas emitted `public import Api.Types`, `public import Api.FunsExternal`,
      and `namespace hex_api` as exact uncommented lines once each (zero Host injection).
    - On `dev`: return `raw_funs` byte-for-byte unchanged.
    - On `release`: insert `IScalar.hcast .U32 4#i32` on the two `Std.U8.wrapping_shr _ 4#i32`
      shifts strictly inside `Hash.to_hex.closure...call` and `Hash.to_hex_loop.body`,
      and verify exact byte-for-byte reversibility against `raw_funs`.
    """
    clean_lines = strip_lean_comments(raw_funs).splitlines()
    if clean_lines.count('public import Api.Types') != 1:
        raise RuntimeError(f'bind_hex: expected 1 `public import Api.Types` line, got {clean_lines.count("public import Api.Types")}')
    if clean_lines.count('public import Api.FunsExternal') != 1:
        raise RuntimeError(f'bind_hex: expected 1 `public import Api.FunsExternal` line, got {clean_lines.count("public import Api.FunsExternal")}')
    if clean_lines.count(f'namespace {NS}') != 1:
        raise RuntimeError('bind_hex: unexpected namespace line')
    for idx, cln in enumerate(clean_lines, 1):
        if cln.startswith(' ') and _is_decl_start(cln.strip()):
            raise RuntimeError(f'bind_hex: unexpected indented declaration at line {idx}: {cln.strip()!r}')
    if prof == 'dev':
        return raw_funs
    if prof != 'release':
        raise RuntimeError(f'bind_hex: unexpected profile {prof!r}')
    bound = raw_funs
    for hdr, shift, cast in RELEASE_SHIFTS:
        bound = _apply_scoped_shift(bound, hdr, shift, cast)
    restored = bound
    for _, shift, cast in RELEASE_SHIFTS:
        restored = restored.replace(cast + '\n', shift + '\n', 1)
    if restored != raw_funs:
        raise RuntimeError('bind_hex: replacement is not reversible against raw Funs.lean')
    return bound


def prepare_generated(raw_dir: Path, gen_api: Path, prof: str):
    shutil.copy2(HEX_DIR / 'Api' / 'TypesExternal.lean', gen_api / 'TypesExternal.lean')
    shutil.copy2(HEX_DIR / 'Api' / 'FunsExternal.lean', gen_api / 'FunsExternal.lean')
    raw_types = validate_types((raw_dir / 'Types.lean').read_text())
    (gen_api / 'Types.lean').write_text(raw_types)
    raw_funs = (raw_dir / 'Funs.lean').read_text()
    (gen_api / 'Funs.lean').write_text(bind_hex(raw_funs, prof))


def _parse_funs_sections(lean_code: str) -> tuple[list[str], dict[str, str]]:
    """Partition comment-stripped Lean code into `(non_def_lines, defs_by_name)`.

    Captures all `def` forms emitted by Aeneas: plain single-line `def Name`,
    multiline `def\\n  Name`, inline `@[...] def Name`, multiline `@[...]\\ndef Name`,
    and record-closing `}` lines. Every non-blank line is accounted for in either
    `non_def_lines` or one `defs_by_name[name]` entry.
    """
    clean = strip_lean_comments(lean_code)
    lines = clean.splitlines()
    other: list[str] = []
    defs: dict[str, str] = {}
    i, n = 0, len(lines)
    while i < n:
        ln = lines[i]
        s = ln.strip()
        if not s:
            i += 1
            continue
        is_def_attr = (
            not ln.startswith(' ')
            and s.startswith('@[')
            and not s.startswith('@[expose]')
        )
        is_def_line = not ln.startswith(' ') and (s == 'def' or s.startswith('def '))
        if is_def_attr or is_def_line:
            j = i
            if is_def_attr:
                # Advance past single- or multi-line attribute `@[...]` until `]`.
                while j < n and ']' not in lines[j]:
                    j += 1
                if j < n and not re.search(r'\bdef\b', lines[j]):
                    j += 1
                    while j < n and not lines[j].strip():
                        j += 1
                if j >= n or not (lines[j].strip() == 'def' or lines[j].strip().startswith('def ') or re.search(r'\bdef\b', lines[j])):
                    other.extend(x.strip() for x in lines[i:j] if x.strip())
                    i = j
                    continue
            # Advance across the body of this `def` (indented lines + optional closing `}`).
            seen_assign = ':=' in lines[j]
            is_record = ':= {' in lines[j]
            j += 1
            while j < n:
                nxt = lines[j]
                ns = nxt.strip()
                if not ns:
                    j += 1
                    continue
                if nxt == '}':
                    j += 1
                    break
                if nxt.startswith('  ') and not _is_decl_start(ns):
                    if seen_assign and _is_unexpected_body_assign(ns, is_record=is_record):
                        break
                    if not seen_assign and ':=' in ns:
                        seen_assign = True
                        if ':= {' in ns:
                            is_record = True
                    j += 1
                    continue
                break
            block_lines = [x for x in lines[i:j] if x.strip()]
            block = '\n'.join(block_lines)
            m = re.search(r'\bdef\s+([A-Za-z0-9_.]+)\b', block)
            assert m, f'unable to parse def name from block:\n{block[:200]}'
            name = m.group(1)
            assert name not in defs, f'duplicate def {name}'
            defs[name] = block
            i = j
        else:
            other.append(ln)
            i += 1
    return other, defs


def check_profile_delta_texts(dev_types: str, rel_types: str, dev_funs: str, rel_funs: str) -> dict:
    assert dev_types == rel_types, 'Types.lean must be identical across dev and release'
    d_other, d_defs = _parse_funs_sections(dev_funs)
    r_other, r_defs = _parse_funs_sections(rel_funs)
    assert d_other == r_other, f'unexpected non-def diff between dev and release: {d_other!r} != {r_other!r}'
    assert set(d_defs) == set(r_defs), (set(d_defs) ^ set(r_defs))
    changed = {k for k in d_defs if d_defs[k] != r_defs[k]}
    assert changed == EXPECTED_PROFILE_DELTA_DEFS, f'unexpected dev/release delta defs: {sorted(changed)}'
    ops = ('wrapping_add', 'wrapping_sub', 'wrapping_mul', 'wrapping_shl', 'wrapping_shr')
    dw = sum(body.count(w) for body in d_defs.values() for w in ops)
    rw = sum(body.count(w) for body in r_defs.values() for w in ops)
    assert dw == 0 and rw > 0, (dw, rw)
    # Only `block.Blocks.from_trusted_slot` drops its debug-only `massert b1` in release.
    for name in d_defs:
        dm_i = d_defs[name].count('massert ')
        rm_i = r_defs[name].count('massert ')
        if name == 'block.Blocks.from_trusted_slot':
            assert dm_i == 2 and rm_i == 1 and 'massert b1' in d_defs[name] and 'massert b1' not in r_defs[name], (dm_i, rm_i)
        else:
            assert dm_i == rm_i, f'unexpected massert delta in {name}: dev={dm_i}, release={rm_i}'
    dm = sum(body.count('massert ') for body in d_defs.values())
    rm = sum(body.count('massert ') for body in r_defs.values())
    return {
        'types_identical': True,
        'total_defs': len(d_defs),
        'changed_defs': sorted(changed),
        'dev_massert': dm,
        'release_massert': rm,
        'dev_wrapping_ops': dw,
        'release_wrapping_ops': rw,
    }


def check_profile_delta(dev_dir: Path, rel_dir: Path) -> dict:
    return check_profile_delta_texts(
        (dev_dir / 'gen' / 'Api' / 'Types.lean').read_text(),
        (rel_dir / 'gen' / 'Api' / 'Types.lean').read_text(),
        (dev_dir / 'gen' / 'Api' / 'Funs.lean').read_text(),
        (rel_dir / 'gen' / 'Api' / 'Funs.lean').read_text(),
    )


def verify_profile(prof: str, target: str, out_dir: Path, staged_src: Path, env: dict, aeb: Path, leanbin: Path, *, replay: bool = True):
    validate_target(target)
    t0 = time.monotonic()
    w = out_dir / prof
    shutil.rmtree(w, ignore_errors=True)
    for d in ('raw', 'gen/Api', 'obj/Api'):
        (w / d).mkdir(parents=True, exist_ok=True)
    c_env = dict(env, CARGO_TARGET_DIR=str(out_dir / 'cargo-target'), CARGO_NET_OFFLINE='true')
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

    prepare_generated(w / 'raw', w / 'gen' / 'Api', prof)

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
        ], env=l_env, out=log, timeout=180)

    compile_lean(API / 'Checked.lean', w / 'obj' / 'Checked.olean', w / 'Checked.log', root=API)
    compile_lean(w / 'gen' / 'Api' / 'TypesExternal.lean', w / 'obj' / 'Api' / 'TypesExternal.olean', w / 'TypesExternal.log', root=w / 'gen')
    compile_lean(w / 'gen' / 'Api' / 'Types.lean', w / 'obj' / 'Api' / 'Types.olean', w / 'Types.log', root=w / 'gen')
    compile_lean(w / 'gen' / 'Api' / 'FunsExternal.lean', w / 'obj' / 'Api' / 'FunsExternal.olean', w / 'FunsExternal.log', root=w / 'gen')
    compile_lean(w / 'gen' / 'Api' / 'Funs.lean', w / 'obj' / 'Api' / 'Funs.olean', w / 'Funs.log', root=w / 'gen')

    claims_out = ''
    for m in MODULES:
        out = compile_lean(HEX_DIR / f'{m}.lean', w / 'obj' / f'{m}.olean', w / f'{m}.log', root=HEX_DIR)
        if m == 'Claims':
            claims_out = out

    sig = w / 'Signatures.lean'
    sig.write_text(SIGNATURES)
    compile_lean(sig, w / 'obj' / 'Signatures.olean', w / 'Signatures.log', root=w)
    axioms = check_axioms(claims_out)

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
    print(f'[{target}][hex] {prof} passed in {rec["seconds"]}s ({rec.get("certificate", {}).get("sha256", "")[:16]})', flush=True)
    return rec


def ensure_disjoint_from_root(path: Path) -> Path:
    root = ROOT.resolve()
    cand = path.resolve()
    if cand.is_relative_to(root) or root.is_relative_to(cand):
        raise SystemExit(f'work directory {cand} must be disjoint from repository root {root}')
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
    target = validate_target(sys.argv[2] if len(sys.argv) > 2 else 'aarch64-apple-darwin')
    if len(sys.argv) > 1:
        out_dir = ensure_disjoint_from_root(Path(sys.argv[1]))
        out_dir.mkdir(parents=True, exist_ok=False)
    else:
        tmp = Path(tempfile.mkdtemp(prefix='blake3-hex-verify-'))
        try:
            out_dir = ensure_disjoint_from_root(tmp)
        except SystemExit:
            tmp.rmdir()
            raise
    aeb = Path(os.environ['AEB']).resolve()
    leanbin = Path(os.environ['LEANBIN']).resolve()
    env = dict(os.environ)
    pinned(env, aeb, leanbin)
    staged = stage_workspace(ROOT, out_dir / 'src')
    res = {p: verify_profile(p, target, out_dir, staged, env, aeb, leanbin, replay=True) for p in ('dev', 'release')}
    delta = check_profile_delta(out_dir / 'dev', out_dir / 'release')
    summary = {'target': target, 'claims': len(CLAIMS), 'definitions': len(DEFINITIONS), 'profile_delta': delta, 'profiles': res}
    (out_dir / 'summary.json').write_text(json.dumps(summary, indent=2) + '\n')
    print(f'[hex-verify] PASS: {len(CLAIMS)} claims, {len(DEFINITIONS)} defs replayed on dev+release ({target})')


if __name__ == '__main__':
    main()
