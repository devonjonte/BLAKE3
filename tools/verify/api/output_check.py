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
OUTPUT_DIR = API / 'output'
sys.path.insert(0, str(API))
import certificate

RUST = '739adecd444342128b4ef32cbbd8352856cb1651'
CHARON = '0.1.341'
AENEAS = 'nightly-2026.12.12-b89ab1e'
LEAN = '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9'
SPEC_SHA256 = 'ef233d0586e1ba85ea3634be9fefb6721937504579ec50d73b47f300d092fd65'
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
    'crate::throughput::context_key',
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


SUPPORTED_TARGETS = ('aarch64-apple-darwin',)

EXPECTED_PROFILE_DELTA_DEFS = frozenset({
    'hasher.CvStack.is_row',
    'hasher.CvStack.push',
    'hasher.Output.root_hash',
})

_DECL_HEAD_RE = re.compile(
    r'(?<![A-Za-z0-9_.«])'
    r'(?:def|impl_def|theorem|lemma|opaque|axiom|structure|inductive|class|instance|abbrev|example|'
    r'mutual|namespace|section|end|import|export|macro|syntax|elab|'
    r'universe|variable|open|set_option|deriving|initialize|builtin_initialize)'
    r'(?![A-Za-z0-9_.»])'
)
_MODIFIER_RE = re.compile(
    r'(?<![A-Za-z0-9_.«])'
    r'(?:public|private|protected|noncomputable|partial|unsafe|meta|local|scoped|attribute)'
    r'(?![A-Za-z0-9_.»])'
)
_DECL_TOKEN_RE = re.compile(
    r'(?<![A-Za-z0-9_.«])'
    r'(?:def|impl_def|theorem|lemma|opaque|axiom|structure|inductive|class|instance|abbrev|example|'
    r'mutual|namespace|section|end|import|export|macro|syntax|elab|public|private|protected|'
    r'noncomputable|partial|unsafe|meta|local|scoped|attribute|universe|variable|open|'
    r'set_option|deriving|initialize|builtin_initialize)'
    r'(?![A-Za-z0-9_.»])'
)
_IMPORT_TOKEN_RE = re.compile(r'(?<![A-Za-z0-9_.«])import(?![A-Za-z0-9_.»])')
_CANON_IMPORT_RE = re.compile(r'^public import ([A-Za-z0-9_.]+)$')
_DEF_NAME_RE = re.compile(r"\b(?:impl_)?def\s+([A-Za-z0-9_.'«»]+)(?=$|[\s:({\[])")
_EXPECTED_TYPES_IMPORTS = ['Aeneas', 'Api.TypesExternal']
_EXPECTED_FUNS_IMPORTS = ['Aeneas', 'Api.Types', 'Api.FunsExternal']
_ALLOWED_TYPES_PREFIXES = (
    'module',
    'public import ',
    '@[',
    'open ',
    'set_option ',
    f'namespace {NS}',
    f'end {NS}',
    'structure ',
    'inductive ',
    '| ',
    'def ',
    '}',
)
_ALLOWED_TOP_PREFIXES = (
    'module',
    'public import ',
    '@[',
    'open ',
    'set_option ',
    'noncomputable section',
    f'namespace {NS}',
    f'end {NS}',
    'variable [OutputHost]',
    'def',
    'impl_def',
    '}',
)


def _is_decl_start(stripped: str) -> bool:
    return stripped.startswith('@[') or stripped.startswith('#') or bool(_DECL_TOKEN_RE.search(stripped))


def validate_target(target: str) -> str:
    if target not in SUPPORTED_TARGETS:
        raise SystemExit(
            f'unsupported target {target!r} (supported targets: {", ".join(SUPPORTED_TARGETS)})'
        )
    return target


_SCALAR_HASH_RE = re.compile(
    r'(?<![A-Za-z0-9_.])[0-9]+#(?:u(?:8|16|32|64|128|size)|i(?:8|16|32|64|128|size))(?![A-Za-z0-9_])'
)


def _forbid_non_scalar_hash(code_line: str, *, label: str, line_no: int) -> None:
    """Reject any `#` outside Aeneas numeric scalar literals (`0#u8`, `32#usize`, etc.)."""
    if '#' not in code_line:
        return
    stripped_literals = _SCALAR_HASH_RE.sub('', code_line)
    if '#' in stripped_literals:
        raise RuntimeError(f'{label}: unexpected `#` command/token at line {line_no}: {code_line.strip()!r}')


def _consume_attr_bracket(line: str, start_idx: int, depth: int) -> tuple[int, int | None]:
    """Advance attribute bracket depth across `line[start_idx:]`.
    Returns `(new_depth, close_index_or_None)`.
    """
    for idx in range(start_idx, len(line)):
        ch = line[idx]
        if ch == '[':
            depth += 1
        elif ch == ']':
            depth -= 1
            if depth == 0:
                return 0, idx
            if depth < 0:
                raise RuntimeError(f'unbalanced `]` in attribute: {line!r}')
    return depth, None


def _mask_lean(text: str, *, mask_strings: bool) -> str:
    """Offset-preserving Lean lexer masking comments and optionally string interiors.

    Fail-closed against Lean raw strings (`r#"..."#`, `r"..."`), interpolated strings
    (`s!"..."`, `m!"..."`), multiline string literals, and invalid or multiline quoted
    identifiers (`«...»`), none of which Aeneas emits (only single-line `«[A-Za-z0-9_]+»`
    identifiers such as `«end»` are accepted).
    """
    out: list[str] = []
    i, n, depth = 0, len(text), 0
    in_str = False
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ''
        if depth == 0:
            if in_str:
                if ch == '\n':
                    raise RuntimeError('multiline Lean string literal is forbidden')
                if ch == '\\' and i + 1 < n:
                    if nxt == '\n':
                        raise RuntimeError('multiline Lean string literal is forbidden')
                    if mask_strings:
                        out.append(' ')
                        out.append(' ')
                    else:
                        out.append(ch)
                        out.append(nxt)
                    i += 2
                    continue
                if ch == '"':
                    in_str = False
                    out.append(ch)
                elif mask_strings:
                    out.append(' ')
                else:
                    out.append(ch)
                i += 1
            elif ch == '«':
                j = i + 1
                while j < n and text[j] != '»':
                    cj = text[j]
                    if not (
                        ('a' <= cj <= 'z')
                        or ('A' <= cj <= 'Z')
                        or ('0' <= cj <= '9')
                        or cj == '_'
                    ):
                        raise RuntimeError('invalid or multiline Lean quoted identifier is forbidden')
                    j += 1
                if j >= n or j == i + 1:
                    raise RuntimeError('unterminated or empty Lean quoted identifier is forbidden')
                out.append(text[i:j + 1])
                i = j + 1
            elif ch == '»':
                raise RuntimeError('stray closing Lean quoted identifier delimiter is forbidden')
            elif ch == 'r' and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] in "_.'»")):
                k = i + 1
                while k < n and text[k] == '#':
                    k += 1
                if k < n and text[k] == '"':
                    raise RuntimeError('Lean raw string literal is forbidden')
                out.append(ch)
                i += 1
            elif ch in ('s', 'm') and nxt == '!' and i + 2 < n and text[i + 2] == '"' and (
                i == 0 or not (text[i - 1].isalnum() or text[i - 1] in "_.'»")
            ):
                raise RuntimeError('Lean interpolated string literal is forbidden')
            elif ch == '"':
                in_str = True
                out.append(ch)
                i += 1
            elif ch == '/' and nxt == '-':
                depth = 1
                out.append(' ')
                out.append(' ')
                i += 2
            elif ch == '-' and nxt == '-':
                while i < n and text[i] != '\n':
                    out.append(' ')
                    i += 1
            else:
                out.append(ch)
                i += 1
        else:
            if ch == '/' and nxt == '-':
                depth += 1
                out.append(' ')
                out.append(' ')
                i += 2
            elif ch == '-' and nxt == '/':
                depth -= 1
                out.append(' ')
                out.append(' ')
                i += 2
            else:
                out.append('\n' if ch == '\n' else ' ')
                i += 1
    if in_str:
        raise RuntimeError('unterminated Lean string literal')
    if depth != 0:
        raise RuntimeError('unterminated Lean block comment')
    res = ''.join(out)
    assert len(res) == len(text)
    return res


def mask_lean_comments(text: str) -> str:
    """String-aware Lean comment masker preserving exact byte offsets and string literals."""
    return _mask_lean(text, mask_strings=False)


def mask_lean_code(text: str) -> str:
    """Offset-preserving Lean code masker blanking both comments and string-literal interiors."""
    return _mask_lean(text, mask_strings=True)


def strip_lean_comments(text: str) -> str:
    return mask_lean_comments(text)


def _validate_canonical_imports(raw_text: str, code: str, *, label: str) -> list[str]:
    """Require every live `import` token to sit on a unique canonical `public import <Mod>` line."""
    raw_lines = raw_text.splitlines()
    code_lines = code.splitlines()
    assert len(raw_lines) == len(code_lines)
    # Build line index lookup by newline count up to each match offset.
    seen_lines: set[int] = set()
    mods: list[str] = []
    for m in _IMPORT_TOKEN_RE.finditer(code):
        ln_idx = code.count('\n', 0, m.start())
        rln = raw_lines[ln_idx]
        cln = code_lines[ln_idx]
        cm = _CANON_IMPORT_RE.match(cln)
        if not cm or rln != cln:
            raise RuntimeError(f'{label}: non-canonical or split import at line {ln_idx + 1}: {rln!r}')
        if ln_idx in seen_lines:
            raise RuntimeError(f'{label}: multiple `import` tokens on line {ln_idx + 1}: {rln!r}')
        seen_lines.add(ln_idx)
        mod = cm.group(1)
        if mod in mods:
            raise RuntimeError(f'{label}: duplicate import `{mod}` at line {ln_idx + 1}')
        mods.append(mod)
    return mods


def _validate_attr_tail(after_attr: str, *, allow_def: bool, label: str, line_no: int) -> None:
    if not after_attr:
        return
    if after_attr == 'public section':
        return
    if allow_def and (
        after_attr == 'def'
        or after_attr.startswith('def ')
        or after_attr == 'impl_def'
        or after_attr.startswith('impl_def ')
    ):
        heads = _DECL_HEAD_RE.findall(after_attr)
        if len(heads) > 1:
            raise RuntimeError(f'{label}: multiple declarations after attribute at line {line_no}: {after_attr!r}')
        return
    raise RuntimeError(f'{label}: unexpected token after attribute at line {line_no}: {after_attr!r}')


def _validate_funs_lexical_structure(raw_text: str, code: str, *, allow_host_var: bool) -> list[str]:
    if '\t' in code:
        raise RuntimeError('output_check: tab character in live Lean code is forbidden')
    imports = _validate_canonical_imports(raw_text, code, label='output_check')
    raw_lines = raw_text.splitlines()
    code_lines = code.splitlines()
    assert len(raw_lines) == len(code_lines)
    attr_depth = 0
    for idx, (rln, cln) in enumerate(zip(raw_lines, code_lines), 1):
        s = cln.strip()
        if not s:
            continue
        _forbid_non_scalar_hash(cln, label='output_check', line_no=idx)
        leading_ws = len(cln) - len(cln.lstrip(' '))
        if attr_depth > 0:
            if leading_ws == 0 and not s.startswith(']'):
                raise RuntimeError(f'output_check: malformed multiline attribute at line {idx}: {s!r}')
            attr_depth, close_pos = _consume_attr_bracket(s, 0, attr_depth)
            inside = s[:close_pos + 1] if close_pos is not None else s
            if _DECL_HEAD_RE.search(inside):
                raise RuntimeError(f'output_check: unexpected declaration keyword inside attribute at line {idx}: {s!r}')
            if close_pos is not None:
                _validate_attr_tail(s[close_pos + 1:].strip(), allow_def=True, label='output_check', line_no=idx)
            continue
        if leading_ws > 0:
            if _is_decl_start(s):
                raise RuntimeError(f'output_check: unexpected indented declaration/command at line {idx}: {s!r}')
            continue
        if not any(
            s == p if p in ('module', 'noncomputable section', f'namespace {NS}', f'end {NS}', 'variable [OutputHost]', '}')
            else (s == p or s.startswith(p + ' ')) if p in ('def', 'impl_def')
            else s.startswith(p)
            for p in _ALLOWED_TOP_PREFIXES
        ):
            raise RuntimeError(f'output_check: unrecognized top-level Lean syntax at line {idx}: {s!r}')
        if s == 'variable [OutputHost]' and not allow_host_var:
            raise RuntimeError(f'output_check: unexpected `variable [OutputHost]` in raw Funs.lean at line {idx}')
        if s in (f'namespace {NS}', f'end {NS}') and rln != s:
            raise RuntimeError(f'output_check: non-canonical `{s}` line at line {idx}: {rln!r}')
        heads = _DECL_HEAD_RE.findall(s)
        if s.startswith('@['):
            attr_depth, close_pos = _consume_attr_bracket(s, 1, 0)
            if close_pos is not None:
                _validate_attr_tail(s[close_pos + 1:].strip(), allow_def=True, label='output_check', line_no=idx)
            if _DECL_HEAD_RE.findall(s[:close_pos + 1] if close_pos is not None else s):
                raise RuntimeError(f'output_check: unexpected declaration keyword inside attribute at line {idx}: {s!r}')
        elif s in ('module', '}') and heads:
            raise RuntimeError(f'output_check: unexpected declaration token on `{s}` line at line {idx}: {s!r}')
        elif len(heads) > 1:
            raise RuntimeError(f'output_check: multiple declarations on one line at line {idx}: {s!r}')
        if heads and heads[0] in ('def', 'impl_def'):
            kw = heads[0]
            m = re.search(rf"\b{kw}\s+([A-Za-z0-9_.'«»]+)(?=$|[\s:({{\[])", s)
            if m and not re.search(rf"\b{kw} {re.escape(m.group(1))}(?:$|[^A-Za-z0-9_.'«»])", rln):
                raise RuntimeError(f'output_check: non-canonical `{kw}` header spacing/comment at line {idx}: {rln!r}')
    if attr_depth != 0:
        raise RuntimeError('output_check: unterminated `@[...]` attribute')
    return imports


_AXIOM_IDENT = r"[A-Za-z_][A-Za-z0-9_.']*"
_AXIOM_DEP_RE = re.compile(rf"^'([^']+)' depends on axioms: \[({_AXIOM_IDENT}(?:, {_AXIOM_IDENT})*)\]$")
_AXIOM_NONE_RE = re.compile(r"^'([^']+)' does not depend on any axioms$")


def check_axioms(text):
    seen = {}
    claim_set = set(CLAIMS)
    for raw_ln in text.splitlines():
        ln = raw_ln.strip()
        if not ln:
            continue
        m_dep = _AXIOM_DEP_RE.match(ln)
        m_none = _AXIOM_NONE_RE.match(ln)
        if m_dep:
            name = m_dep.group(1)
            assert name in claim_set, f'unexpected #print axioms target: {name}'
            assert name not in seen, f'duplicate #print axioms for: {name}'
            ax_list = m_dep.group(2).split(', ')
            assert len(ax_list) == len(set(ax_list)), f'duplicate axiom in #print axioms list for {name}: {ln!r}'
            seen[name] = set(ax_list)
        elif m_none:
            name = m_none.group(1)
            assert name in claim_set, f'unexpected #print axioms target: {name}'
            assert name not in seen, f'duplicate #print axioms for: {name}'
            seen[name] = set()
        elif 'axiom' in ln.lower() or any(c in ln for c in claim_set):
            raise AssertionError(f'malformed #print axioms line: {ln!r}')
    missing = [c for c in CLAIMS if c not in seen]
    assert not missing, f'missing #print axioms for: {missing}'
    for c in CLAIMS:
        bad = seen[c] - certificate.AXIOMS
        assert not bad, f'{c} depends on non-standard axioms: {bad}'
    return {c: sorted(seen[c]) for c in CLAIMS}


RELEASE_SHIFTS = (
    (
        'hasher.CvStack.is_row',
        '  let i1 ← lift (Std.U64.wrapping_shr self.wide i)',
        '  let i1 ← lift (Std.U64.wrapping_shr self.wide (UScalar.cast .U32 i))',
    ),
    (
        'hasher.CvStack.push',
        '  let i ← lift (Std.U64.wrapping_shl 1#u64 self1.len)',
        '  let i ← lift (Std.U64.wrapping_shl 1#u64 (UScalar.cast .U32 self1.len))',
    ),
)


def _replace_code_spans(raw: str, code: str, old: str, new: str, expected_count: int, label: str) -> str:
    """Replace `old` -> `new` strictly at exact live-code spans verified in `code` (no comments/strings)."""
    spans: list[tuple[int, int]] = []
    pos = 0
    while True:
        idx = code.find(old, pos)
        if idx < 0:
            break
        if raw[idx:idx + len(old)] != old:
            raise RuntimeError(f'bind_output: {label} live-code span mismatch at offset {idx}')
        spans.append((idx, idx + len(old)))
        pos = idx + len(old)
    if len(spans) != expected_count:
        raise RuntimeError(f'bind_output: expected {expected_count} live-code `{old}` ({label}), got {len(spans)}')
    out_parts: list[str] = []
    prev = 0
    for s, e in spans:
        out_parts.append(raw[prev:s])
        out_parts.append(new)
        prev = e
    out_parts.append(raw[prev:])
    return ''.join(out_parts)


def _partition_funs_ordered(raw_text: str, *, allow_host_var: bool) -> list[tuple[str, str | None, str]]:
    """Losslessly partition `Funs.lean` into ordered `(kind, name, exact_raw_slice)` chunks.

    Enforces the narrow fail-closed Aeneas grammar first on code-only text (comments and
    string interiors masked), then groups definitions strictly by column-0 boundaries
    without detaching indented body lines or stripping trailing whitespace.
    """
    code = mask_lean_code(raw_text)
    _validate_funs_lexical_structure(raw_text, code, allow_host_var=allow_host_var)
    raw_lines = raw_text.splitlines(keepends=True)
    code_lines = code.splitlines(keepends=True)
    assert len(raw_lines) == len(code_lines)
    chunks: list[tuple[str, str | None, str]] = []
    seen_defs: set[str] = set()
    other_buf: list[str] = []

    def flush_other() -> None:
        if other_buf:
            chunks.append(('other', None, ''.join(other_buf)))
            other_buf.clear()

    i, n = 0, len(raw_lines)
    while i < n:
        cln = code_lines[i]
        cs = cln.strip()
        is_def_attr = (
            bool(cs)
            and not cln.startswith(' ')
            and cs.startswith('@[')
            and not cs.startswith('@[expose]')
        )
        is_def_line = (
            bool(cs)
            and not cln.startswith(' ')
            and (cs in ('def', 'impl_def') or cs.startswith(('def ', 'impl_def ')))
        )
        if is_def_attr or is_def_line:
            j = i
            if is_def_attr:
                while j < n and ']' not in code_lines[j]:
                    j += 1
                if j >= n:
                    raise RuntimeError('output_check: unterminated attribute before def')
                if not re.search(r'\b(?:impl_)?def\b', code_lines[j]):
                    j += 1
                    while j < n and not code_lines[j].strip():
                        j += 1
                if j >= n or code_lines[j].startswith(' ') or not (
                    code_lines[j].strip() in ('def', 'impl_def')
                    or code_lines[j].strip().startswith(('def ', 'impl_def '))
                    or re.search(r'\b(?:impl_)?def\b', code_lines[j])
                ):
                    raise RuntimeError(f'output_check: attribute at line {i + 1} does not introduce a def')
            j += 1
            while j < n:
                nxt_c = code_lines[j]
                nxt_s = nxt_c.strip()
                if not nxt_s or nxt_c.startswith(' '):
                    j += 1
                    continue
                if nxt_s == '}':
                    j += 1
                    break
                break
            # Keep trailing blank/comment-only lines between definitions in `other`.
            end_j = j
            while end_j > i and not code_lines[end_j - 1].strip():
                end_j -= 1
            def_code = ''.join(code_lines[i:end_j])
            m = _DEF_NAME_RE.search(def_code)
            if not m:
                raise RuntimeError(f'output_check: unable to parse def name at line {i + 1}')
            name = m.group(1)
            if name in seen_defs:
                raise RuntimeError(f'output_check: duplicate def `{name}` at line {i + 1}')
            seen_defs.add(name)
            flush_other()
            chunks.append(('def', name, ''.join(raw_lines[i:end_j])))
            for k in range(end_j, j):
                other_buf.append(raw_lines[k])
            i = j
        else:
            other_buf.append(raw_lines[i])
            i += 1
    flush_other()
    assert ''.join(c for _, _, c in chunks) == raw_text
    return chunks


def _edit_def_chunk(
    chunks: list[tuple[str, str | None, str]],
    target_name: str,
    edits: tuple[tuple[str, str, int, str], ...],
    *,
    forbid_outside: tuple[str, ...] = (),
) -> list[tuple[str, str | None, str]]:
    """Apply live-code span edits strictly inside the single validated def `target_name`."""
    hits = [idx for idx, (kind, name, _) in enumerate(chunks) if kind == 'def' and name == target_name]
    if len(hits) != 1:
        raise RuntimeError(f'bind_output: expected 1 `{target_name}` def, got {len(hits)}')
    t_idx = hits[0]
    for idx, (_, name, raw_chunk) in enumerate(chunks):
        if idx == t_idx:
            continue
        code_chunk = mask_lean_code(raw_chunk)
        for tok in forbid_outside:
            if tok in code_chunk:
                raise RuntimeError(f'bind_output: unexpected `{tok}` outside `{target_name}` (in {name or "non-def"})')
    updated = chunks[t_idx][2]
    for old, new, count, label in edits:
        updated = _replace_code_spans(updated, mask_lean_code(updated), old, new, count, f'{target_name}: {label}')
    out = list(chunks)
    out[t_idx] = ('def', target_name, updated)
    return out


def validate_types(raw_types: str) -> str:
    code = mask_lean_code(raw_types)
    if '\t' in code:
        raise RuntimeError('validate_types: tab character in live Types.lean is forbidden')
    imports = _validate_canonical_imports(raw_types, code, label='validate_types')
    if imports != _EXPECTED_TYPES_IMPORTS:
        raise RuntimeError(f'validate_types: expected imports {_EXPECTED_TYPES_IMPORTS!r}, got {imports!r}')
    raw_lines = raw_types.splitlines()
    code_lines = code.splitlines()
    assert len(raw_lines) == len(code_lines)
    attr_depth = 0
    for idx, (rln, cln) in enumerate(zip(raw_lines, code_lines), 1):
        s = cln.strip()
        if not s:
            continue
        _forbid_non_scalar_hash(cln, label='validate_types', line_no=idx)
        leading_ws = len(cln) - len(cln.lstrip(' '))
        if attr_depth > 0:
            if leading_ws == 0 and not s.startswith(']'):
                raise RuntimeError(f'validate_types: malformed multiline attribute at line {idx}: {s!r}')
            attr_depth, close_pos = _consume_attr_bracket(s, 0, attr_depth)
            inside = s[:close_pos + 1] if close_pos is not None else s
            if _DECL_HEAD_RE.search(inside):
                raise RuntimeError(f'validate_types: unexpected declaration keyword inside attribute at line {idx}: {s!r}')
            if close_pos is not None:
                _validate_attr_tail(s[close_pos + 1:].strip(), allow_def=False, label='validate_types', line_no=idx)
            continue
        if leading_ws > 0:
            if _is_decl_start(s):
                raise RuntimeError(f'validate_types: unexpected indented declaration/command at line {idx}: {s!r}')
            continue
        if not any(
            s == p if p in ('module', f'namespace {NS}', f'end {NS}', '}')
            else s.startswith(p)
            for p in _ALLOWED_TYPES_PREFIXES
        ):
            raise RuntimeError(f'validate_types: unrecognized top-level Lean syntax at line {idx}: {s!r}')
        if s in (f'namespace {NS}', f'end {NS}') and rln != s:
            raise RuntimeError(f'validate_types: non-canonical `{s}` line at line {idx}: {rln!r}')
        heads = _DECL_HEAD_RE.findall(s)
        if s.startswith('@['):
            attr_depth, close_pos = _consume_attr_bracket(s, 1, 0)
            if close_pos is not None:
                _validate_attr_tail(s[close_pos + 1:].strip(), allow_def=False, label='validate_types', line_no=idx)
            if _DECL_HEAD_RE.findall(s[:close_pos + 1] if close_pos is not None else s):
                raise RuntimeError(f'validate_types: unexpected declaration keyword inside attribute at line {idx}: {s!r}')
        elif s.startswith('| ') or s in ('module', '}'):
            if heads:
                raise RuntimeError(f'validate_types: unexpected declaration token on line {idx}: {s!r}')
        elif len(heads) != 1:
            raise RuntimeError(f'validate_types: expected 1 declaration head on line {idx}, got {heads!r}: {s!r}')
    if attr_depth != 0:
        raise RuntimeError('validate_types: unterminated `@[...]` attribute')
    return raw_types


def bind_output(raw_funs: str, prof: str) -> str:
    """Reversible fail-closed live-span binding against raw Aeneas `Funs.lean`."""
    if prof not in ('dev', 'release'):
        raise RuntimeError(f'bind_output: unexpected profile {prof!r}')
    code = mask_lean_code(raw_funs)
    imports = _validate_funs_lexical_structure(raw_funs, code, allow_host_var=False)
    if imports != _EXPECTED_FUNS_IMPORTS:
        raise RuntimeError(f'bind_output: expected imports {_EXPECTED_FUNS_IMPORTS!r}, got {imports!r}')

    raw_lines = raw_funs.splitlines(keepends=True)
    code_lines = code.splitlines(keepends=True)
    assert len(raw_lines) == len(code_lines)

    # Validate single live canonical `namespace output_api` anchor (no trailing comment on line).
    ns_idxs = [i for i, ln in enumerate(code_lines) if ln.strip() == f'namespace {NS}']
    if len(ns_idxs) != 1 or raw_lines[ns_idxs[0]] != f'namespace {NS}\n':
        raise RuntimeError(f'bind_output: expected 1 canonical live `namespace {NS}` anchor, got {len(ns_idxs)}')
    ns_idx = ns_idxs[0]

    if 'variable [OutputHost]' in code:
        raise RuntimeError('bind_output: OutputHost binding already present in live code')

    # 1. Insert OutputHost binding strictly at the validated live namespace line.
    injected_lines = [
        'set_option linter.concreteInstances false\n',
        f'namespace {NS}\n',
        '\n',
        'variable [OutputHost]\n',
    ]
    bound = ''.join(raw_lines[:ns_idx] + injected_lines + raw_lines[ns_idx + 1:])

    # 2. Qualify shadowed `domain` local in `Mode.key_and_flags` (if present), and on release
    #    apply the two scoped shift casts strictly inside their target `def` bodies.
    key_and_flags_edit = (
        '  let a ← domain.Domain.impl.key domain\n  let i ← domain.Domain.impl.flags domain\n',
        '  let a ← output_api.domain.Domain.impl.key domain\n  let i ← output_api.domain.Domain.impl.flags domain\n',
        1,
        'qualify Domain.impl.{key,flags} in Mode.key_and_flags',
    )
    chunks = _partition_funs_ordered(bound, allow_host_var=True)
    has_key_and_flags = any(k == 'def' and n == 'Mode.key_and_flags' for k, n, _ in chunks)
    if has_key_and_flags:
        chunks = _edit_def_chunk(chunks, 'Mode.key_and_flags', (key_and_flags_edit,))
    if prof == 'release':
        for target_name, shift, cast in RELEASE_SHIFTS:
            chunks = _edit_def_chunk(
                chunks,
                target_name,
                ((shift + '\n', cast + '\n', 1, 'release shift cast'),),
                forbid_outside=(shift.strip(),),
            )
    if has_key_and_flags or prof == 'release':
        bound = ''.join(c for _, _, c in chunks)

    # 3. Verify explicit postconditions on live masked code.
    post_code = mask_lean_code(bound)
    _validate_funs_lexical_structure(bound, post_code, allow_host_var=True)
    post_lines = [ln.strip() for ln in post_code.splitlines()]
    if post_lines.count('variable [OutputHost]') != 1:
        raise RuntimeError('bind_output: postcondition failed (variable [OutputHost] count != 1)')
    if prof == 'release':
        if post_code.count('UScalar.cast .U32 ') != len(RELEASE_SHIFTS):
            raise RuntimeError('bind_output: postcondition failed (release shift cast count)')
        for _, shift, _ in RELEASE_SHIFTS:
            if shift.strip() in post_code:
                raise RuntimeError(f'bind_output: postcondition failed (uncast shift still present: {shift.strip()!r})')

    # 4. Verify exact byte-for-byte reversibility strictly on live spans back to raw_funs.
    restored = bound
    if has_key_and_flags or prof == 'release':
        rev_chunks = _partition_funs_ordered(restored, allow_host_var=True)
        if prof == 'release':
            for target_name, shift, cast in RELEASE_SHIFTS:
                rev_chunks = _edit_def_chunk(
                    rev_chunks,
                    target_name,
                    ((cast + '\n', shift + '\n', 1, 'reverse shift'),),
                )
        if has_key_and_flags:
            rev_chunks = _edit_def_chunk(
                rev_chunks,
                'Mode.key_and_flags',
                ((key_and_flags_edit[1], key_and_flags_edit[0], 1, 'reverse Mode.key_and_flags'),),
            )
        restored = ''.join(c for _, _, c in rev_chunks)
    rest_lines = restored.splitlines(keepends=True)
    if rest_lines[ns_idx:ns_idx + len(injected_lines)] != injected_lines:
        raise RuntimeError('bind_output: reverse namespace anchor mismatch')
    restored = ''.join(rest_lines[:ns_idx] + [f'namespace {NS}\n'] + rest_lines[ns_idx + len(injected_lines):])
    if restored != raw_funs:
        raise RuntimeError('bind_output: replacement is not reversible against raw Funs.lean')
    return bound


def prepare_generated(raw_dir: Path, gen_api: Path, prof: str):
    shutil.copy2(OUTPUT_DIR / 'Api' / 'TypesExternal.lean', gen_api / 'TypesExternal.lean')
    shutil.copy2(OUTPUT_DIR / 'Api' / 'FunsExternal.lean', gen_api / 'FunsExternal.lean')
    raw_types = validate_types((raw_dir / 'Types.lean').read_text())
    (gen_api / 'Types.lean').write_text(raw_types)
    raw_funs = (raw_dir / 'Funs.lean').read_text()
    (gen_api / 'Funs.lean').write_text(bind_output(raw_funs, prof))


def _chunk_clean_and_code_lines(raw_chunk: str) -> tuple[list[str], list[str]]:
    """Return parallel non-blank `(comment_masked_lines, code_only_lines)` for a chunk."""
    clean_raw = mask_lean_comments(raw_chunk).splitlines()
    code_raw = mask_lean_code(raw_chunk).splitlines()
    assert len(clean_raw) == len(code_raw)
    clean_out: list[str] = []
    code_out: list[str] = []
    for cln, cdln in zip(clean_raw, code_raw):
        if cln.strip():
            clean_out.append(cln.rstrip())
            code_out.append(cdln.rstrip())
    return clean_out, code_out


# Exact directional dev -> release lowering rules per permitted changed definition.
# Each entry is (old_dev_line, new_rel_line_or_None_for_elided_line).
EXPECTED_DELTA_RULES: dict[str, tuple[tuple[str, str | None], ...]] = {
    'hasher.CvStack.is_row': (
        (
            '  let i1 ← self.wide >>> i',
            '  let i1 ← lift (Std.U64.wrapping_shr self.wide (UScalar.cast .U32 i))',
        ),
    ),
    'hasher.CvStack.push': (
        (
            '  let i ← 1#u64 <<< self1.len',
            '  let i ← lift (Std.U64.wrapping_shl 1#u64 (UScalar.cast .U32 self1.len))',
        ),
        (
            '  let i3 ← self1.len + 1#usize',
            '  let i3 ← lift (Std.Usize.wrapping_add self1.len 1#usize)',
        ),
    ),
    'hasher.Output.root_hash': (
        ('  massert (self.counter = 0#u64)', None),
    ),
}


def _verify_exact_def_delta(
    name: str,
    dev_clean: list[str],
    dev_code: list[str],
    rel_clean: list[str],
    rel_code: list[str],
) -> None:
    rules = EXPECTED_DELTA_RULES[name]
    norm_clean = list(dev_clean)
    norm_code = list(dev_code)
    for dev_line, rel_line in rules:
        # Match strictly in executable live code (both comment-masked and string-masked match).
        dev_hits = [
            idx for idx, (cln, cdln) in enumerate(zip(norm_clean, norm_code))
            if cln == dev_line and cdln == dev_line
        ]
        assert len(dev_hits) == 1, (
            f'delta normalization for {name}: expected 1 exact live dev line {dev_line!r}, got {len(dev_hits)}'
        )
        assert not any(cln == dev_line and cdln == dev_line for cln, cdln in zip(rel_clean, rel_code)), (
            f'delta normalization for {name}: live dev line {dev_line!r} unexpectedly still present in release'
        )
        hit_idx = dev_hits[0]
        if rel_line is None:
            norm_clean.pop(hit_idx)
            norm_code.pop(hit_idx)
        else:
            assert not any(cln == rel_line and cdln == rel_line for cln, cdln in zip(dev_clean, dev_code)), (
                f'delta normalization for {name}: live release line {rel_line!r} unexpectedly present in dev'
            )
            rel_hits = [
                idx for idx, (cln, cdln) in enumerate(zip(rel_clean, rel_code))
                if cln == rel_line and cdln == rel_line
            ]
            assert len(rel_hits) == 1, (
                f'delta normalization for {name}: expected 1 exact live release line {rel_line!r}, got {len(rel_hits)}'
            )
            norm_clean[hit_idx] = rel_line
            norm_code[hit_idx] = rel_line
    assert norm_clean == rel_clean and norm_code == rel_code, (
        f'unexpected residual dev/release diff in {name} after normalizing allowed lowerings:\n'
        f'expected:\n{chr(10).join(norm_clean)}\nactual:\n{chr(10).join(rel_clean)}'
    )


def check_profile_delta_texts(dev_types: str, rel_types: str, dev_funs: str, rel_funs: str) -> dict:
    assert dev_types == rel_types, 'Types.lean must be identical across dev and release'
    d_chunks = _partition_funs_ordered(dev_funs, allow_host_var=True)
    r_chunks = _partition_funs_ordered(rel_funs, allow_host_var=True)
    d_sig = [(k, n) for k, n, _ in d_chunks]
    r_sig = [(k, n) for k, n, _ in r_chunks]
    assert d_sig == r_sig, f'dev/release declaration order or scope differs: {d_sig!r} != {r_sig!r}'
    changed: set[str] = set()
    d_code_bodies: list[str] = []
    r_code_bodies: list[str] = []
    total_defs = 0
    for (dk, dn, draw), (_, _, rraw) in zip(d_chunks, r_chunks):
        d_clean, d_code = _chunk_clean_and_code_lines(draw)
        r_clean, r_code = _chunk_clean_and_code_lines(rraw)
        if dk != 'def':
            assert d_clean == r_clean, f'unexpected non-def diff between dev and release: {d_clean!r} != {r_clean!r}'
            continue
        assert dn is not None
        total_defs += 1
        d_code_bodies.append('\n'.join(d_code))
        r_code_bodies.append('\n'.join(r_code))
        if d_clean != r_clean:
            changed.add(dn)
            assert dn in EXPECTED_PROFILE_DELTA_DEFS, f'unexpected dev/release delta def: {dn}'
            _verify_exact_def_delta(dn, d_clean, d_code, r_clean, r_code)
    assert changed == EXPECTED_PROFILE_DELTA_DEFS, f'unexpected dev/release delta defs: {sorted(changed)}'
    ops = ('wrapping_add', 'wrapping_sub', 'wrapping_mul', 'wrapping_shl', 'wrapping_shr')
    dw = sum(body.count(w) for body in d_code_bodies for w in ops)
    rw = sum(body.count(w) for body in r_code_bodies for w in ops)
    assert dw == 0 and rw == 3, (dw, rw)
    dm = sum(body.count('massert ') for body in d_code_bodies)
    rm = sum(body.count('massert ') for body in r_code_bodies)
    assert dm == rm + 1, (dm, rm)
    return {
        'types_identical': True,
        'total_defs': total_defs,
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
    if prof not in ('dev', 'release'):
        raise ValueError(f'unexpected profile: {prof!r}')
    t0 = time.monotonic()
    w = ensure_disjoint_from_root(out_dir / prof)
    w.mkdir(parents=True, exist_ok=False)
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
        out = compile_lean(OUTPUT_DIR / f'{m}.lean', w / 'obj' / f'{m}.olean', w / f'{m}.log', root=OUTPUT_DIR)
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
    print(f'[{target}][output] {prof} passed in {rec["seconds"]}s ({rec.get("certificate", {}).get("sha256", "")[:16]})', flush=True)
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
        tmp = Path(tempfile.mkdtemp(prefix='blake3-output-verify-'))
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
    print(f'[output-verify] PASS: {len(CLAIMS)} claims, {len(DEFINITIONS)} defs replayed on dev+release ({target})')


if __name__ == '__main__':
    main()
