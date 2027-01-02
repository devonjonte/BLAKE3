"""Thin machine-code checks for the 12 batch-walk leaf FFI wrappers and all
release-archive NEON/SME2 chunk and parent kernels beneath `Walk.Leaves`.

All Rust batch scheduling, NEON plan tables, partial-chunk `ChunkState`
compression, SME2 flat-walk ping-pong reduction, and bounded-stack NEON
fallback are extracted by Charon/Aeneas and proved inside Lean 4
(`Walk/NeonPlan.lean`, `Walk/BatchRows.lean`, `Walk/FlatWalk.lean`,
`Backend.batches`, checked by `leanchecker` + `leanchecker-paranoid`).

This module verifies ONLY the thin native boundary beneath `Walk.Leaves`:
1. All 12 leaf FFI shims (`probe_walk_*`), enforcing 16-byte SP alignment,
   no below-SP stack pointer arguments, full below-SP clobber across every
   call/ret, zero `x18` touches, and exact register/pointer-table/atomic
   contracts against the compiled Mach-O probe object.
2. Every NEON and SME2 chunk/parent kernel invoked by those 12 leaves,
   extracted directly from the unchanged release archive `libblake3_servil_core.rlib`.
"""
import contextlib
import re
import subprocess
from pathlib import Path

from z3 import (
    BitVec, BitVecVal, Concat, Extract, If, Or, Solver, UGE, UGT, ULE, ULT,
    ZeroExt, simplify, unsat,
)

import aarch64 as arm
import prove_hybrid as hybrid
import tweak_leaf
import workers


def probe_source_neon():
    """Rust probe shims appended to `src/ffi_neon_hybrid.rs`."""
    return '''
#[cfg(target_arch = "aarch64")]
#[unsafe(no_mangle)]
pub extern "C" fn probe_walk_sha3_detected() -> bool {
    sha3_detected()
}

#[cfg(target_arch = "aarch64")]
#[unsafe(no_mangle)]
pub extern "C" fn probe_walk_apple_cores() -> bool {
    apple_cores()
}

#[cfg(target_arch = "aarch64")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn probe_walk_compress_blocks(
    cv: &mut CVWords, blocks: *const u8, count: usize, counter: u64, flags: u8, flags_start: u8,
) {
    // Sound: probe caller supplies `count in 1..=16` and `count * 64` readable bytes at `blocks`.
    unsafe { compress_blocks(cv, blocks, count, counter, flags, flags_start) }
}

#[cfg(target_arch = "aarch64")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn probe_walk_neon_chunk_kernel(
    kind: u8, size: usize, chunks: *const [u8; CHUNK_LEN], key: &CVWords,
    counter: u64, packed_flags: u64, out: *mut u8, out_len: usize,
) {
    let k = match kind {
        0 => FamilyKind::WithSha3,
        1 => FamilyKind::Other,
        _ => FamilyKind::Plain,
    };
    // Sound: probe caller supplies `size` chunks and `out_len >= size * OUT_LEN`.
    call_neon_chunk_kernel(
        k, size,
        unsafe { core::slice::from_raw_parts(chunks, size) },
        key, counter, packed_flags,
        unsafe { core::slice::from_raw_parts_mut(out, out_len) },
    );
}

#[cfg(target_arch = "aarch64")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn probe_walk_neon_parent_kernel(
    kind: u8, size: usize, parents: *const [u8; BLOCK_LEN], key: &CVWords,
    packed_flags: u64, out: *mut u8, out_len: usize,
) {
    let k = match kind {
        0 => FamilyKind::WithSha3,
        1 => FamilyKind::Other,
        _ => FamilyKind::Plain,
    };
    // Sound: probe caller supplies `size` parent blocks and `out_len >= size * OUT_LEN`.
    call_neon_parent_kernel(
        k, size,
        unsafe { core::slice::from_raw_parts(parents, size) },
        key, packed_flags,
        unsafe { core::slice::from_raw_parts_mut(out, out_len) },
    );
}

#[cfg(target_arch = "aarch64")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn probe_walk_whole_and_partial_k2(
    first: &[u8; CHUNK_LEN], partial: *const u8, partial_len: usize,
    key: &CVWords, counter: u64, flags: u8, flags_start: u8, flags_end: u8,
    out: *mut u8, out_len: usize,
) {
    // Sound: probe caller supplies `65 <= partial_len <= 1023` and `out_len >= 64`.
    call_whole_and_partial_k2_leaf(
        first,
        unsafe { core::slice::from_raw_parts(partial, partial_len) },
        key, counter, flags, flags_start, flags_end,
        unsafe { core::slice::from_raw_parts_mut(out, out_len) },
    );
}

#[cfg(target_arch = "aarch64")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn probe_walk_neon_partial_q(
    n: usize, chunks: *const [u8; CHUNK_LEN], partial: *const u8, partial_len: usize,
    key: &CVWords, counter: u64, packed_flags: u64, out: *mut u8, out_len: usize,
) {
    // Sound: probe caller supplies `n in 2..=9`, `partial_len in 1..=1023`, `out_len >= (n+1)*32`.
    call_neon_partial_q(
        n,
        unsafe { core::slice::from_raw_parts(chunks, n) },
        unsafe { core::slice::from_raw_parts(partial, partial_len) },
        key, counter, packed_flags,
        unsafe { core::slice::from_raw_parts_mut(out, out_len) },
    );
}
'''


def probe_source_sme2():
    """Rust probe shims appended to `src/ffi_sme2.rs`."""
    return '''
#[cfg(target_arch = "aarch64")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn probe_walk_sme2_packed64(
    run: *const u8, run_len: usize, key: &CVWords, packed_flags: u32,
    full_groups: usize, out: *mut u8, out_len: usize,
) -> bool {
    // Sound: probe caller supplies valid contiguous blocks and output buffer.
    call_sme2_packed64(
        unsafe { core::slice::from_raw_parts(run, run_len) },
        key, packed_flags, full_groups,
        unsafe { core::slice::from_raw_parts_mut(out, out_len) },
    )
}

#[cfg(target_arch = "aarch64")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn probe_walk_sme2_hash16_chunks(
    chunks: *const [u8; CHUNK_LEN], chunks_len: usize, key: &CVWords, counter: u64,
    packed_flags: u32, full_groups: usize, out: *mut u8, out_len: usize,
) -> bool {
    // Sound: probe caller supplies `16 * full_groups <= chunks_len`, `<= 128`, `<= out_len / 32`.
    call_sme2_hash16_chunks(
        unsafe { core::slice::from_raw_parts(chunks, chunks_len) },
        key, counter, packed_flags, full_groups,
        unsafe { core::slice::from_raw_parts_mut(out, out_len) },
    )
}

#[cfg(target_arch = "aarch64")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn probe_walk_sme2_hash16_parents(
    src: *const u8, src_len: usize, key: &CVWords, parent_flags: u32,
    dst: *mut u8, dst_len: usize, groups: usize,
) -> bool {
    // Sound: probe caller supplies `groups * 16 * 64 <= src_len` and `groups * 16 * 32 <= dst_len`.
    call_sme2_hash16_parents(
        unsafe { core::slice::from_raw_parts(src, src_len) },
        key, parent_flags,
        unsafe { core::slice::from_raw_parts_mut(dst, dst_len) },
        groups,
    )
}

#[cfg(target_arch = "aarch64")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn probe_walk_sme2_flat_chunks(
    first: *const [u8; CHUNK_LEN], chunks: *const [u8; CHUNK_LEN], chunks_len: usize,
    key: &CVWords, chunk_counter: u64, chunk_flags: u32,
    table_bytes: *mut u8, table_len: usize, cvs: *mut u8, cvs_len: usize,
    n: usize, lane_groups: usize, plain_groups: usize,
) -> bool {
    let cs = unsafe { core::slice::from_raw_parts(chunks, chunks_len) };
    let first_slice = if first.is_null() { &cs[..0] } else { core::slice::from_ref(unsafe { &*first }) };
    // Sound: probe caller supplies valid chunk, pointer-table, and CV scratch buffers.
    call_sme2_flat_chunks(
        first_slice, cs, key, chunk_counter, chunk_flags,
        unsafe { core::slice::from_raw_parts_mut(table_bytes, table_len) },
        unsafe { core::slice::from_raw_parts_mut(cvs, cvs_len) },
        n, lane_groups, plain_groups,
    )
}

#[cfg(target_arch = "aarch64")]
#[unsafe(no_mangle)]
pub unsafe extern "C" fn probe_walk_sme2_flat_workspace(
    first: *const [u8; CHUNK_LEN], input: *const u8, input_len: usize, ahead: usize,
    key: &CVWords, chunk_counter: u64, flags: u8, keep: usize, out: *mut u8, out_len: usize,
    n: usize, cvs_at: usize, half_at: usize, lane_groups: usize, plain_groups: usize,
) -> usize {
    let first_opt = if first.is_null() { None } else { Some(unsafe { &*first }) };
    // Sound: probe caller supplies valid flat-walk input, layout, and output slice.
    call_sme2_flat_workspace(
        first_opt,
        unsafe { core::slice::from_raw_parts(input, input_len) },
        ahead, key, chunk_counter, flags, keep,
        unsafe { core::slice::from_raw_parts_mut(out, out_len) },
        n, (cvs_at, half_at), lane_groups, plain_groups,
    ).unwrap_or(usize::MAX)
}
'''


def _run(tools, tool, *args):
    return subprocess.check_output([str(tools / tool), *map(str, args)])


class MachOImage:
    """Read-only Mach-O AArch64 object view with exact section bytes, symbol
    VMAs, `__DATA,__const` pointer relocations, and per-function disassembly +
    `(kind, target, addend)` relocations."""

    RO_SECTIONS = (
        ('__TEXT', '__const'),
        ('__TEXT', '__literal16'),
        ('__TEXT', '__literal8'),
        ('__TEXT', '__literal4'),
        ('__DATA', '__const'),
    )

    def __init__(self, tools, path):
        self.tools = Path(tools)
        self.path = Path(path)
        self.symbols = {}
        self.text_syms = set()
        for line in _run(self.tools, 'llvm-nm', '--defined-only', self.path).decode().splitlines():
            parts = line.split()
            if len(parts) == 3:
                addr, kind, name = int(parts[0], 16), parts[1], parts[2]
                self.symbols[name] = addr
                if kind in ('T', 't'):
                    self.text_syms.add(name)
        # Parse Mach-O sections via `--private-headers`.
        self.sections = {}
        priv = _run(self.tools, 'llvm-objdump', '--macho', '--private-headers', self.path).decode().splitlines()
        cur = None
        for line in priv:
            s = line.strip()
            if s == 'Section':
                if cur is not None and 'segname' in cur and 'sectname' in cur:
                    self.sections[(cur['segname'], cur['sectname'])] = (
                        int(cur['addr'], 16), int(cur['size'], 16))
                cur = {}
            elif cur is not None:
                parts = s.split(maxsplit=1)
                if len(parts) == 2 and parts[0] in ('sectname', 'segname', 'addr', 'size'):
                    cur[parts[0]] = parts[1].strip()
                elif s.startswith('Load command'):
                    if 'segname' in cur and 'sectname' in cur:
                        self.sections[(cur['segname'], cur['sectname'])] = (
                            int(cur['addr'], 16), int(cur['size'], 16))
                    cur = None
        if cur is not None and 'segname' in cur and 'sectname' in cur:
            self.sections[(cur['segname'], cur['sectname'])] = (
                int(cur['addr'], 16), int(cur['size'], 16))

        # Dump all read-only data sections into one VMA-addressed byte map.
        self.ro_bytes = {}
        for idx, (seg, sect) in enumerate(self.RO_SECTIONS):
            if (seg, sect) not in self.sections:
                continue
            addr, size = self.sections[(seg, sect)]
            if size == 0:
                continue
            out = self.path.with_suffix(f'.ro{idx}')
            _run(self.tools, 'llvm-objcopy', '--dump-section', f'{seg},{sect}={out}',
                 self.path, out.with_suffix('.copy'))
            raw = out.read_bytes()
            assert len(raw) == size, (seg, sect, len(raw), size)
            for off, b in enumerate(raw):
                self.ro_bytes[addr + off] = b

        # Parse `__DATA,__const` pointer relocations (`UNSIGND`).
        self.ro_ptrs = {}
        if ('__DATA', '__const') in self.sections:
            dc_base, _ = self.sections[('__DATA', '__const')]
            rel_out = _run(self.tools, 'llvm-objdump', '--macho', '-r', self.path).decode()
            in_dc = False
            for line in rel_out.splitlines():
                if line.startswith('Relocation information ('):
                    in_dc = line.startswith('Relocation information (__DATA,__const)')
                    continue
                if not in_dc or line.startswith('address ') or not line.strip():
                    continue
                parts = line.split()
                # format: address pcrel length(2 tokens: ?( 3)) extern type scattered symbol
                off = int(parts[0], 16)
                rtype = parts[5]
                target = parts[-1]
                assert rtype == 'UNSIGND', (line,)
                vma = dc_base + off
                addend = int.from_bytes(bytes(self.ro_bytes[vma + j] for j in range(8)), 'little')
                self.ro_ptrs[vma] = (target, addend)

        self._func_cache = {}
        self._ro_cache = None

    def make_ro_region(self):
        """Build a read-only `Region('rodata', ...)` covering all loaded sections
        and resolving `__DATA,__const` pointer slots to `Ptr('rodata', vma)` or
        `Ptr('fn:' + sym, addend)`."""
        if self._ro_cache is None:
            max_vma = max(self.ro_bytes) + 1
            reg = arm.Region('rodata', max_vma, False, None)
            for vma, b in self.ro_bytes.items():
                reg.bytes[vma] = BitVecVal(b, 8)
            for vma, (target, addend) in self.ro_ptrs.items():
                if target in self.symbols and target not in self.text_syms and (self.symbols[target] + addend) in self.ro_bytes:
                    ptr = arm.Ptr('rodata', self.symbols[target] + addend)
                else:
                    ptr = arm.Ptr('fn:' + target, addend)
                for j in range(8):
                    reg.bytes[vma + j] = (ptr, j)
            self._ro_cache = reg
        return self._ro_cache

    def load_func(self, name):
        """Disassemble one symbol and return `(entry_pc, code, relocs)` where
        `relocs[pc]` is a dict `{kind: (target, addend)}`."""
        if name in self._func_cache:
            return self._func_cache[name]
        dump = _run(self.tools, 'llvm-objdump', '-dr', f'--disassemble-symbols={name}', self.path).decode()
        code, rels = {}, {}
        pending_addend = {}
        for line in dump.splitlines():
            m_rel = re.match(r'\s+([0-9a-f]+):\s+(ARM64_RELOC_\w+)\s+(.+)$', line)
            if m_rel:
                pc = int(m_rel.group(1), 16)
                rkind = m_rel.group(2)
                target = m_rel.group(3).strip()
                if rkind == 'ARM64_RELOC_ADDEND':
                    pending_addend[pc] = int(target, 16)
                else:
                    addend = pending_addend.pop(pc, 0)
                    rels.setdefault(pc, {})[rkind] = (target, addend)
                continue
            m_ins = re.match(r'\s+([0-9a-f]+):\s+[0-9a-f]{8}\s+(\S+)(?:\s+(.*))?$', line)
            if m_ins:
                pc = int(m_ins.group(1), 16)
                op = m_ins.group(2)
                raw_ops = (m_ins.group(3) or '').split(';')[0].strip()
                ops = arm.split_operands(raw_ops) if raw_ops else []
                code[pc] = (op, ops)
        assert not pending_addend, (name, 'dangling ARM64_RELOC_ADDEND', pending_addend)
        assert code, f'no disassembly for {name}'
        res = (min(code), code, rels)
        self._func_cache[name] = res
        return res


# ---------------------------------------------------------------------------
# Sound AArch64 shim executor (with Ptr-bearing 64-bit NEON lanes + atomics)
# ---------------------------------------------------------------------------

ISIZE_MAX = (1 << 63) - 1
MAX_CHUNKS = ISIZE_MAX // 1024
MAX_GROUPS = ISIZE_MAX // 1024

_POISON_CTR = [0]


def _fresh_poison(prefix, bits):
    _POISON_CTR[0] += 1
    return BitVec(f'{prefix}_{_POISON_CTR[0]}', bits)


class _PagePtr:
    """Opaque ADRP page token; may ONLY be consumed by a matching PAGEOFF12
    relocation on the exact same base register."""
    __slots__ = ('target', 'addend')

    def __init__(self, target, addend):
        self.target = target
        self.addend = addend

    def __repr__(self):
        return f'_PagePtr({self.target!r}, {self.addend})'


def _assert_same(a, b, assms, msg):
    if a.eq(b):
        return
    tweak_leaf._assert_same(a, b, assms, msg)


def _assert_ptr(got, region, want_off, assms, msg):
    tweak_leaf._assert_ptr(got, region, want_off, assms, msg)


def _check_abi(m, saved_x, saved_v, sp_top, tag, v64=None):
    for r in saved_x:
        assert not isinstance(m.x[r], _PagePtr), (tag, f'x{r} holds PagePtr on return', m.x[r])
    tweak_leaf._check_abi_preserved(m, saved_x, saved_v, sp_top, tag)
    if v64 is not None:
        for r in range(8, 16):
            if r in v64:
                lo = v64[r][0]
                assert not isinstance(lo, (arm.Ptr, _PagePtr)), (tag, f'd{r} holds pointer on return', lo)
                _assert_same(Extract(31, 0, lo), saved_v[r][0], m.assumptions, f'{tag} v64 d{r}[0]')
                _assert_same(Extract(63, 32, lo), saved_v[r][1], m.assumptions, f'{tag} v64 d{r}[1]')


def _check_call_sp(m, tag, *stack_ptrs):
    return tweak_leaf._check_call_sp(m, tag, *stack_ptrs)


def _clobber_below_sp(m, sp_off):
    tweak_leaf._clobber_below_sp(m, sp_off)


def _forbid_x18(tag, pc, op, ops):
    for tok in ops:
        for t in tok.replace('[', ' ').replace(']', ' ').replace(',', ' ').split():
            assert t not in ('x18', 'w18'), (tag, 'x18 touched', pc, op, ops)


def _resolve_sym_ptr(img, target, addend):
    """Map a relocated symbol + addend to a typed `Ptr` in our memory model."""
    if 'platform8DETECTED' in target:
        assert addend == 0
        return arm.Ptr('detected', 0)
    if 'WORKSPACE_BUSY' in target:
        assert addend == 0
        return arm.Ptr('ws_busy', 0)
    if 'SME2_WORKSPACE' in target:
        return arm.Ptr('ws', addend)
    assert target in img.symbols, ('unexpected external data relocation', target)
    assert target not in img.text_syms, ('unexpected text data relocation', target)
    return arm.Ptr('rodata', img.symbols[target] + addend)


def _v64_get(m, v64, idx):
    """Read 128-bit vector register `idx` as two 64-bit lanes (each either a
    `Ptr` or a 64-bit `BitVec`), falling back to `m.v[idx]` if not in `v64`."""
    if idx in v64:
        return v64[idx]
    lo = Concat(m.v[idx][1], m.v[idx][0])
    hi = Concat(m.v[idx][3], m.v[idx][2])
    return [lo, hi]


def _v64_set(m, v64, idx, lanes2):
    v64[idx] = list(lanes2)
    # Keep `m.v[idx]` in sync for plain BitVecs, and poison `m.v[idx]` with
    # fresh symbolic BitVecs whenever any lane holds a `Ptr` so callee-saved
    # `d8..d15` checks can NEVER falsely pass against a stale `saved_v[idx]`.
    if all(not isinstance(x, arm.Ptr) for x in lanes2):
        m.v[idx][0] = Extract(31, 0, lanes2[0])
        m.v[idx][1] = Extract(63, 32, lanes2[0])
        m.v[idx][2] = Extract(31, 0, lanes2[1])
        m.v[idx][3] = Extract(63, 32, lanes2[1])
    else:
        for k in range(4):
            m.v[idx][k] = _fresh_poison(f'vptr_poison_v{idx}_{k}', 32)


def _clobber_v64_on_call(v64):
    """Apply AAPCS64 call clobbers to `v64`: drop caller-saved `v0..v7`,
    `v16..v31`; preserve low 64 bits (`d8..d15`) and clobber upper 64 bits
    (`v8.d[1]..v15.d[1]`) of callee-saved registers without reverting `m.v`."""
    for r in list(v64):
        if 8 <= r <= 15:
            v64[r] = [v64[r][0], _fresh_poison(f'call_vhi_{r}', 64)]
        else:
            del v64[r]


_VREG_RE = re.compile(r'\b[vqdshb](\d{1,2})\b')


def _extract_vregs(ops):
    out = []
    for tok in ops:
        for m in _VREG_RE.finditer(tok):
            idx = int(m.group(1))
            if 0 <= idx < 32:
                out.append(idx)
    return out


def _parse_base_reg(expr):
    expr = expr.strip()
    assert expr.startswith('[') and ']' in expr, expr
    inside = expr[1:].split(']', 1)[0]
    base_reg = inside.split(',', 1)[0].strip()
    assert base_reg.startswith('x') and base_reg[1:].isdigit(), ('expected xN base', expr)
    return int(base_reg[1:])


def _add_lane64(a, b):
    if isinstance(a, arm.Ptr) and not isinstance(b, arm.Ptr):
        return a + b
    if isinstance(b, arm.Ptr) and not isinstance(a, arm.Ptr):
        return b + a
    assert not isinstance(a, arm.Ptr) and not isinstance(b, arm.Ptr), ('ptr + ptr', a, b)
    return simplify(a + b)


def _parse_addr(m, expr):
    """Parse `[base]` / `[base, #imm]` / `[base, #imm]!` / `[base], #imm`."""
    expr = expr.strip()
    pre = expr.endswith('!')
    if pre:
        expr = expr[:-1].strip()
    assert expr.startswith('[') and ']' in expr, expr
    inside, after = expr[1:].split(']', 1)
    parts = [p.strip() for p in inside.split(',')]
    base_reg = parts[0]
    base = m.x['sp'] if base_reg == 'sp' else m.x[int(base_reg[1:])]
    off = 0
    if len(parts) == 2:
        p1 = parts[1]
        assert p1.startswith('#'), expr
        off = int(p1[1:], 0)
    post = 0
    after = after.strip()
    if after:
        assert after.startswith(','), expr
        p2 = after[1:].strip()
        assert p2.startswith('#'), expr
        post = int(p2[1:], 0)
    addr = base + off if off else base
    if pre:
        if base_reg == 'sp':
            m.x['sp'] = addr
        else:
            m.x[int(base_reg[1:])] = addr
    return addr, base_reg, post


def _apply_post(m, base_reg, post):
    if post:
        if base_reg == 'sp':
            m.x['sp'] = m.x['sp'] + post
        else:
            r = int(base_reg[1:])
            m.x[r] = m.x[r] + post


def _store_q_v64(m, v64, qreg, addr):
    idx = int(qreg[1:])
    lo, hi = _v64_get(m, v64, idx)
    m.store(addr, lo, 8)
    m.store(addr + 8, hi, 8)


def _load_q_v64(m, v64, qreg, addr):
    idx = int(qreg[1:])
    lo = m.load(addr, 8)
    hi = m.load(addr + 8, 8)
    _v64_set(m, v64, idx, [lo, hi])


def _read_ptr_table(m, table_ptr, count):
    """Read `count` 8-byte pointers from `table_ptr`."""
    return [m.load(table_ptr + 8 * i, 8) for i in range(count)]


def _read_bytes(m, ptr, n):
    """Read `n` individual bytes from `ptr`."""
    return [m.load(ptr + i, 1) for i in range(n)]


def exec_shim(img, sym, regions, init_x, assms, call_handler, *,
              stack_args=None, lengths=(), sp_top=16384, max_steps=16000, tag=None,
              busy_init=None):
    """Symbolically execute Mach-O shim `sym` to return.

    Enforces:
    - zero `x18`/`w18` instructions or modifications;
    - 16-byte SP alignment and `stack_ptr >= sp` across EVERY `bl`/`b`/`blr`;
    - full below-SP stack clobber across EVERY call;
    - strict `ADRP` -> matching `PAGEOFF12` base-register relocation tokens;
    - `ws_busy` accessible ONLY via `casab` (Acquire) / `stlrb` (Release);
    - exact `v64`/`m.v` synchronization and AAPCS64 callee-saved preservation.
    """
    tag = tag or sym
    assert 'ws_busy' not in regions, (tag, 'use busy_init=0|1 so ws_busy is atomic-only')
    entry_pc, code, rels = img.load_func(sym)
    all_regions = dict(regions)
    # Lock-window enforcement: when `busy_init` is given, `ws` is ONLY mounted
    # in `m.regions` while `ws_busy` is held (`casab` 0 -> 1 until `stlrb` -> 0).
    ws_locked_region = all_regions.pop('ws', None) if busy_init is not None else None
    stack_extra = 64 if stack_args else 0
    all_regions['stack'] = arm.Region('stack', sp_top + stack_extra, True, None, alignment=16)
    all_regions['rodata'] = img.make_ro_region()
    m, saved_x, saved_v = tweak_leaf._fresh_machine(code, all_regions, sp_top=sp_top)
    m.assumptions.extend(assms)
    m.lengths.update(lengths)
    busy = None if busy_init is None else {
        'val': BitVecVal(busy_init, 8),
        'cas_acquire': 0,
        'stlrb_release': 0,
    }
    m.ws_busy = busy
    for r, val in init_x.items():
        m.x[r] = val
    if stack_args:
        for off, (val, sz) in stack_args.items():
            m.store(m.x['sp'] + off, val, sz)

    v64 = {}
    prfm_count = 0
    pc = entry_pc

    for step_idx in range(max_steps):
        assert pc in code, (tag, 'escaped function code', hex(pc))
        op, ops = code[pc]
        _forbid_x18(tag, pc, op, ops)
        rel = rels.get(pc, {})

        # 1. Relocation-bearing ADRP / PAGEOFF12 instructions
        if op == 'adrp':
            assert set(rel) == {'ARM64_RELOC_PAGE21'}, (tag, pc, op, ops, rel)
            dst = int(ops[0][1:])
            target, addend = rel['ARM64_RELOC_PAGE21']
            m.x[dst] = _PagePtr(target, addend)
            pc += 4
            continue

        if 'ARM64_RELOC_PAGEOFF12' in rel:
            assert set(rel) == {'ARM64_RELOC_PAGEOFF12'}, (tag, pc, op, ops, rel)
            target, addend = rel['ARM64_RELOC_PAGEOFF12']
            if op == 'add':
                base_r = int(ops[1][1:])
            else:
                base_r = _parse_base_reg(', '.join(ops[1:]))
            tok = m.x[base_r]
            assert isinstance(tok, _PagePtr) and tok.target == target and tok.addend == addend, (
                tag, 'PAGEOFF12 base reg mismatch', pc, op, ops, base_r, tok, (target, addend))
            ptr = _resolve_sym_ptr(img, target, addend)
            if op == 'add':
                assert ops[0].startswith('x') and ops[0] != 'xzr' and ops[1].startswith('x') and ops[1] != 'xzr', (
                    tag, 'unhandled PAGEOFF12 add reg', pc, ops)
                dst = int(ops[0][1:])
                m.x[dst] = ptr
            elif op == 'ldr' and ops[0].startswith('q'):
                _load_q_v64(m, v64, ops[0], ptr)
            elif op == 'ldrh':
                assert ops[0].startswith('w') and ops[0] != 'wzr', (
                    tag, 'unhandled PAGEOFF12 ldrh reg', pc, ops)
                dst = int(ops[0][1:])
                m.x[dst] = ZeroExt(48, m.load(ptr, 2))
            elif op == 'ldrb':
                assert ops[0].startswith('w') and ops[0] != 'wzr', (
                    tag, 'unhandled PAGEOFF12 ldrb reg', pc, ops)
                dst = int(ops[0][1:])
                m.x[dst] = ZeroExt(56, m.load(ptr, 1))
            elif op == 'ldr':
                assert ops[0].startswith(('x', 'w')) and ops[0] not in ('xzr', 'wzr'), (
                    tag, 'unhandled PAGEOFF12 ldr reg', pc, ops)
                dst = int(ops[0][1:])
                sz = 4 if ops[0].startswith('w') else 8
                val = m.load(ptr, sz)
                m.x[dst] = ZeroExt(32, val) if sz == 4 else val
            elif op == 'str':
                src = ops[0]
                if src.startswith('q'):
                    _store_q_v64(m, v64, src, ptr)
                else:
                    assert src.startswith(('x', 'w')), (
                        tag, 'unhandled PAGEOFF12 str reg', pc, ops)
                    sz = 4 if src.startswith('w') else 8
                    val = BitVecVal(0, sz * 8) if src in ('wzr', 'xzr') else (
                        Extract(31, 0, m.x[int(src[1:])]) if sz == 4 else m.x[int(src[1:])])
                    m.store(ptr, val, sz)
            else:
                raise AssertionError((tag, 'unhandled PAGEOFF12 op', pc, op, ops, rel))
            pc += 4
            continue

        # 2. Direct / tail / indirect calls
        if 'ARM64_RELOC_BRANCH26' in rel or op in ('bl', 'blr'):
            if 'ARM64_RELOC_BRANCH26' in rel:
                assert set(rel) == {'ARM64_RELOC_BRANCH26'}, (tag, pc, op, ops, rel)
                target, addend = rel['ARM64_RELOC_BRANCH26']
                assert addend == 0, (tag, pc, rel)
            elif op == 'blr':
                assert not rel, (tag, pc, op, ops, rel)
                reg = int(ops[0][1:])
                fn_ptr = m.x[reg]
                assert isinstance(fn_ptr, arm.Ptr) and fn_ptr.region.startswith('fn:') and fn_ptr.offset == 0, (
                    tag, 'invalid blr target', fn_ptr)
                target = fn_ptr.region[3:]
            else:
                raise AssertionError((tag, 'unexpected unrelocated bl', pc, op, ops))

            assert m.x[18].eq(saved_x[18]), (tag, 'x18 clobbered before call', target)
            is_tail = (op == 'b')
            stack_args_check = [(m.x[r], f'x{r}') for r in range(8)]
            sp_off = _check_call_sp(m, f'{tag} -> {target}', *stack_args_check)
            # AAPCS64 has no red zone: bytes below SP are dead immediately at call entry
            # (before `_memcpy`, `_bzero`, or `call_handler` can inspect indirect pointers).
            _clobber_below_sp(m, sp_off)

            # Builtin libc memory helpers (`_memcpy`, `_bzero`)
            if target == '_memcpy':
                assert not is_tail
                dst, src, n = m.x[0], m.x[1], arm.concrete(m.x[2])
                assert n is not None, (tag, 'symbolic memcpy len', m.x[2])
                for j in range(n):
                    m.store(dst + j, m.load(src + j, 1), 1)
                x18_keep, ret_ptr = m.x[18], dst
                arm.clobber(m, keep_x0=False)
                _clobber_v64_on_call(v64)
                _clobber_below_sp(m, sp_off)
                m.x[0] = ret_ptr
                m.x[18] = x18_keep
                m.x[30] = arm.Ptr('code', pc + 4)
                pc += 4
                continue

            if target == '_bzero':
                assert not is_tail
                dst, n = m.x[0], arm.concrete(m.x[1])
                assert n is not None, (tag, 'symbolic bzero len', m.x[1])
                for j in range(n):
                    m.store(dst + j, BitVecVal(0, 8), 1)
                x18_keep = m.x[18]
                arm.clobber(m, keep_x0=False)
                _clobber_v64_on_call(v64)
                _clobber_below_sp(m, sp_off)
                m.x[18] = x18_keep
                m.x[30] = arm.Ptr('code', pc + 4)
                pc += 4
                continue

            # Delegate kernel calls to the caller's contract checker.
            ret_val = call_handler(m, target, is_tail, pc)
            if is_tail:
                _check_abi(m, saved_x, saved_v, sp_top, tag, v64)
                return m, prfm_count
            x18_keep = m.x[18]
            arm.clobber(m, keep_x0=False)
            _clobber_v64_on_call(v64)
            _clobber_below_sp(m, sp_off)
            if ret_val is not None:
                m.x[0] = ret_val
            m.x[18] = x18_keep
            m.x[30] = arm.Ptr('code', pc + 4)
            pc += 4
            continue

        # No unhandled relocations may fall through past ADRP/PAGEOFF12/BRANCH26!
        assert not rel, (tag, 'unhandled relocation', pc, op, ops, rel)

        # 3. Return
        if op == 'ret':
            assert isinstance(m.x[30], arm.Ptr) and m.x[30].region == 'return' and m.x[30].offset == 0, (
                tag, 'unexpected ret target', m.x[30])
            _check_abi(m, saved_x, saved_v, sp_top, tag, v64)
            return m, prfm_count

        # 4. Prefetch (no-op on architectural state; assert valid address form)
        if op == 'prfm':
            prfm_count += 1
            pc += 4
            continue

        # 5. Atomic Acquire CAS / Release store — the ONLY allowed accesses to `ws_busy`!
        if op == 'casab':
            assert busy is not None, (tag, 'unexpected casab without busy_init')
            rs_r, rt_r = int(ops[0][1:]), int(ops[1][1:])
            addr, _, _ = _parse_addr(m, ops[2])
            assert isinstance(addr, arm.Ptr) and addr.region == 'ws_busy' and addr.offset == 0, (tag, 'casab addr', addr)
            old = busy['val']
            expected = Extract(7, 0, m.x[rs_r])
            new_val = Extract(7, 0, m.x[rt_r])
            old_c, exp_c = arm.concrete(old), arm.concrete(expected)
            new_c = arm.concrete(new_val)
            assert old_c is not None and exp_c is not None and new_c is not None, (
                tag, 'symbolic casab', old, expected, new_val)
            if old_c == exp_c:
                busy['val'] = new_val
                if old_c == 0 and new_c == 1 and ws_locked_region is not None:
                    m.regions['ws'] = ws_locked_region
                elif new_c == 0:
                    m.regions.pop('ws', None)
                    if ws_locked_region is not None:
                        ws_locked_region.bytes.clear()
            busy['cas_acquire'] += 1
            m.x[rs_r] = ZeroExt(56, old)
            pc += 4
            continue

        if op == 'stlrb':
            assert busy is not None, (tag, 'unexpected stlrb without busy_init')
            rt_tok = ops[0]
            val = BitVecVal(0, 8) if rt_tok in ('wzr', 'xzr') else Extract(7, 0, m.x[int(rt_tok[1:])])
            val_c = arm.concrete(val)
            assert val_c is not None, (tag, 'symbolic stlrb', val)
            addr, _, _ = _parse_addr(m, ops[1])
            assert isinstance(addr, arm.Ptr) and addr.region == 'ws_busy' and addr.offset == 0, (tag, 'stlrb addr', addr)
            busy['val'] = val
            busy['stlrb_release'] += 1
            if val_c == 0:
                m.regions.pop('ws', None)
                if ws_locked_region is not None:
                    ws_locked_region.bytes.clear()
            pc += 4
            continue

        # 6. Vectorized 64-bit pointer-table / mask SIMD instructions
        if op == 'movi.2d':
            dst = int(ops[0][1:])
            imm = int(ops[1].lstrip('#'), 0)
            _v64_set(m, v64, dst, [BitVecVal(imm, 64), BitVecVal(imm, 64)])
            pc += 4
            continue

        if op == 'dup.2d':
            dst = int(ops[0][1:])
            src = m.x[int(ops[1][1:])]
            _v64_set(m, v64, dst, [src, src])
            pc += 4
            continue

        if op == 'shl.2d':
            dst, src = int(ops[0][1:]), int(ops[1][1:])
            sh = int(ops[2].lstrip('#'), 0)
            lanes = _v64_get(m, v64, src)
            _v64_set(m, v64, dst, [simplify(l << sh) for l in lanes])
            pc += 4
            continue

        if op == 'add.2d':
            dst, s1, s2 = int(ops[0][1:]), int(ops[1][1:]), int(ops[2][1:])
            l1, l2 = _v64_get(m, v64, s1), _v64_get(m, v64, s2)
            _v64_set(m, v64, dst, [_add_lane64(l1[0], l2[0]), _add_lane64(l1[1], l2[1])])
            pc += 4
            continue

        if op == 'cmhs.2d':
            dst, s1, s2 = int(ops[0][1:]), int(ops[1][1:]), int(ops[2][1:])
            l1, l2 = _v64_get(m, v64, s1), _v64_get(m, v64, s2)
            res = [simplify(If(UGE(l1[k], l2[k]), BitVecVal((1 << 64) - 1, 64), BitVecVal(0, 64))) for k in range(2)]
            _v64_set(m, v64, dst, res)
            pc += 4
            continue

        if op == 'xtn.2s':
            dst, src = int(ops[0][1:]), int(ops[1][1:])
            l = _v64_get(m, v64, src)
            lo = Concat(Extract(31, 0, l[1]), Extract(31, 0, l[0]))
            _v64_set(m, v64, dst, [simplify(lo), BitVecVal(0, 64)])
            pc += 4
            continue

        if op == 'fmov' and ops[0].startswith('w') and ops[1].startswith('s'):
            dst, src = int(ops[0][1:]), int(ops[1][1:])
            lo = _v64_get(m, v64, src)[0]
            m.x[dst] = ZeroExt(32, Extract(31, 0, lo))
            pc += 4
            continue

        if op in ('mov.s', 'mov.d'):
            dst = int(ops[0][1:])
            m_lane = re.fullmatch(r'v(\d+)\[(\d+)\]', ops[1])
            assert m_lane, (tag, pc, op, ops)
            sidx, lane = int(m_lane.group(1)), int(m_lane.group(2))
            lanes = _v64_get(m, v64, sidx)
            if op == 'mov.s':
                w = Extract(31, 0, lanes[lane // 2]) if lane % 2 == 0 else Extract(63, 32, lanes[lane // 2])
                m.x[dst] = ZeroExt(32, w)
            else:
                m.x[dst] = lanes[lane]
            pc += 4
            continue

        if op == 'stp' and ops[0].startswith('q') and ops[1].startswith('q'):
            addr, base_reg, post = _parse_addr(m, ', '.join(ops[2:]))
            _store_q_v64(m, v64, ops[0], addr)
            _store_q_v64(m, v64, ops[1], addr + 16)
            _apply_post(m, base_reg, post)
            pc += 4
            continue

        if op == 'str' and ops[0].startswith('q'):
            addr, base_reg, post = _parse_addr(m, ', '.join(ops[1:]))
            _store_q_v64(m, v64, ops[0], addr)
            _apply_post(m, base_reg, post)
            pc += 4
            continue

        if op == 'ldr' and ops[0].startswith('q'):
            addr, base_reg, post = _parse_addr(m, ', '.join(ops[1:]))
            _load_q_v64(m, v64, ops[0], addr)
            _apply_post(m, base_reg, post)
            pc += 4
            continue

        if op == 'orr' and len(ops) == 3 and ops[2].startswith('#') and ops[1].startswith(('x', 'w')) and ops[1] not in ('xzr', 'wzr'):
            src_r = int(ops[1][1:])
            if isinstance(m.x[src_r], arm.Ptr):
                # LLVM emits `orr x10, sp, #8` on a 16-byte-aligned stack pointer.
                # Require 64-bit `x` registers (32-bit `orr wD, wN, #imm` zeroes bits 63..32
                # on AArch64 hardware) AND `(base & imm) == 0` AND `(poff & imm) == 0`.
                assert ops[0].startswith('x') and ops[1].startswith('x') and ops[0] != 'xzr', (
                    tag, 'unsafe non-64-bit ptr orr', pc, op, ops, m.x[src_r])
                dst = int(ops[0][1:])
                imm = int(ops[2][1:], 0)
                p = m.x[src_r]
                reg = m.regions.get(p.region)
                align = reg.alignment if reg is not None else None
                assert align is not None and align > 0 and (align & (align - 1)) == 0, (
                    tag, 'ptr orr on unaligned region', p, align, imm)
                assert (imm & ~(align - 1)) == 0, (tag, 'ptr orr exceeds region alignment', p, align, imm)
                poff = arm.concrete(p.offset) if not isinstance(p.offset, int) else p.offset
                assert poff is not None and (poff & imm) == 0, (tag, 'unsafe ptr orr', p, imm)
                m.x[dst] = p + imm
                pc += 4
                continue

        if op == 'tst' and len(ops) == 2 and ops[1].startswith('#') and ops[0].startswith(('x', 'w')) and ops[0] not in ('xzr', 'wzr'):
            src_r = int(ops[0][1:])
            if isinstance(m.x[src_r], arm.Ptr):
                imm = int(ops[1][1:], 0)
                p = m.x[src_r]
                reg = m.regions.get(p.region)
                align = reg.alignment if reg is not None else None
                assert align is not None and align > 0 and (align & (align - 1)) == 0, (
                    tag, 'ptr tst on unaligned region', p, align, imm)
                assert (imm & ~(align - 1)) == 0, (tag, 'ptr tst exceeds region alignment', p, align, imm)
                poff = arm.concrete(p.offset) if not isinstance(p.offset, int) else p.offset
                assert poff is not None, (tag, 'symbolic ptr tst', p, imm)
                w = 32 if ops[0].startswith('w') else 64
                r = (poff & imm) & ((1 << w) - 1)
                m.nzcv = (bool(r & (1 << (w - 1))), r == 0, False, False)
                pc += 4
                continue

        if op == 'and' and len(ops) == 3 and ops[2].startswith('#') and ops[1].startswith(('x', 'w')) and ops[1] not in ('xzr', 'wzr'):
            src_r = int(ops[1][1:])
            if isinstance(m.x[src_r], arm.Ptr):
                assert ops[0].startswith(('x', 'w')) and ops[0] not in ('xzr', 'wzr'), (
                    tag, 'unhandled dst reg in ptr and', pc, op, ops)
                dst_r = int(ops[0][1:])
                imm = int(ops[2][1:], 0)
                p = m.x[src_r]
                reg = m.regions.get(p.region)
                align = reg.alignment if reg is not None else None
                assert align is not None and align > 0 and (align & (align - 1)) == 0, (
                    tag, 'ptr and on unaligned region', p, align, imm)
                assert (imm & ~(align - 1)) == 0, (tag, 'ptr and exceeds region alignment', p, align, imm)
                poff = arm.concrete(p.offset) if not isinstance(p.offset, int) else p.offset
                assert poff is not None, (tag, 'symbolic ptr and', p, imm)
                res = (poff & imm) & ((1 << 32) - 1) if ops[0].startswith('w') else (poff & imm)
                m.x[dst_r] = BitVecVal(res, 64)
                pc += 4
                continue

        # 7. Standard AArch64 step via `aarch64.py` (with strict `v64` / `_PagePtr` hygiene)
        page_regs = [r_idx for r_idx in range(31) if isinstance(m.x[r_idx], _PagePtr)]
        if page_regs:
            reads_op0 = op in ('str', 'stp', 'strb', 'strh', 'stlr', 'stlrb', 'stlrh',
                               'cbz', 'cbnz', 'tbz', 'tbnz', 'cmp', 'cmn', 'tst', 'br', 'blr')
            page_src_ops = ops if reads_op0 else ops[1:]
            for r_idx in page_regs:
                if any(re.search(rf'\b[xw]{r_idx}\b', tok) for tok in page_src_ops):
                    raise AssertionError((tag, 'arm.step read PagePtr without PAGEOFF12', pc, op, ops, r_idx, m.x[r_idx]))
        vregs_used = _extract_vregs(ops) if v64 else ()
        for vr in vregs_used:
            if vr in v64 and any(isinstance(x, arm.Ptr) for x in v64[vr]):
                dst_match = _VREG_RE.fullmatch(ops[0].split('.')[0]) if ops else None
                is_pure_dst = (
                    dst_match is not None
                    and int(dst_match.group(1)) == vr
                    and op not in ('str', 'stp', 'st1', 'st2', 'st3', 'st4')
                    and not any(vr in _extract_vregs([tok]) for tok in ops[1:])
                )
                if not is_pure_dst:
                    raise AssertionError((tag, 'arm.step reading Ptr-bearing v64 register', pc, op, ops, vr, v64[vr]))
        before_v = {vr: list(m.v[vr][:4]) for vr in v64} if v64 else None
        nxt = arm.step(m, pc, op, ops)
        if before_v:
            for vr in list(v64):
                if not all(m.v[vr][k].eq(before_v[vr][k]) for k in range(4)):
                    del v64[vr]
        pc = pc + 4 if nxt is None else nxt

    raise AssertionError((tag, f'exceeded {max_steps} steps'))


# ---------------------------------------------------------------------------
# All 12 leaf shim verifiers beneath `Walk.Leaves`
# ---------------------------------------------------------------------------

# Exact NEON chunk/parent kernel tables matching `src/ffi_neon_hybrid.rs`.
CHUNK_TABLE = {
    0: {i: f'_blake3_servil_hybrid_k{i}' for i in range(1, 11)},
    1: {1: '_blake3_servil_hybrid_k1', 2: '_blake3_servil_hybrid_k2',
        3: '_blake3_servil_hybrid_k3', 4: '_blake3_servil_hybrid_kn4',
        5: '_blake3_servil_hybrid_kn5'},
    2: {1: '_blake3_servil_hybrid_k1', 2: '_blake3_servil_hybrid_kn2',
        4: '_blake3_servil_hybrid_kn4', 5: '_blake3_servil_hybrid_kn5',
        6: '_blake3_servil_hybrid_kn6', 8: '_blake3_servil_hybrid_kn8',
        9: '_blake3_servil_hybrid_k9', 10: '_blake3_servil_hybrid_k10'},
}

PARENT_TABLE = {
    0: {1: '_blake3_servil_hybrid_k1', 2: '_blake3_servil_hybrid_p2',
        3: '_blake3_servil_hybrid_p3', 4: '_blake3_servil_hybrid_p4',
        5: '_blake3_servil_hybrid_p5', 7: '_blake3_servil_hybrid_p7',
        8: '_blake3_servil_hybrid_p8', 9: '_blake3_servil_hybrid_p9',
        10: '_blake3_servil_hybrid_pn10'},
    1: {1: '_blake3_servil_hybrid_k1', 2: '_blake3_servil_hybrid_p2',
        3: '_blake3_servil_hybrid_p3', 4: '_blake3_servil_hybrid_p4',
        5: '_blake3_servil_hybrid_p5', 7: '_blake3_servil_hybrid_p7',
        8: '_blake3_servil_hybrid_p8', 9: '_blake3_servil_hybrid_p9',
        10: '_blake3_servil_hybrid_pn10'},
    2: {1: '_blake3_servil_hybrid_k1', 2: '_blake3_servil_hybrid_pn2',
        4: '_blake3_servil_hybrid_pn4', 5: '_blake3_servil_hybrid_pn5',
        6: '_blake3_servil_hybrid_pn6', 8: '_blake3_servil_hybrid_p8',
        9: '_blake3_servil_hybrid_p9', 10: '_blake3_servil_hybrid_pn10'},
}


def check_sha3_and_apple(img):
    """Shims 1–2: `sha3_detected()` and `apple_cores()` return booleans cleanly
    with zero writes and preserved ABI."""
    det = BitVec('detected', 16)
    det_reg = arm.Region('detected', 2, False, lambda o: Extract(8 * o + 7, 8 * o, det))
    def no_call(m, target, is_tail, pc):
        raise AssertionError(('unexpected call', target))
    m, _ = exec_shim(img, '_probe_walk_sha3_detected', {'detected': det_reg}, {}, [], no_call)
    _assert_same(Extract(31, 0, m.x[0]), ZeroExt(31, Extract(10, 10, det)), [], 'sha3_detected bit 10')
    m2, _ = exec_shim(img, '_probe_walk_apple_cores', {}, {}, [], no_call)
    _assert_same(Extract(31, 0, m2.x[0]), BitVecVal(1, 32), [], 'apple_cores on Darwin arm64')


def check_compress_blocks(img):
    """Shim 3: `compress_blocks(cv, blocks, count, counter, flags, flags_start)`
    for all symbolic `count` in `1..=16`."""
    count = BitVec('count', 64)
    counter = BitVec('counter', 64)
    flags = BitVec('flags', 8)
    fstart = BitVec('flags_start', 8)
    assms = [UGE(count, 1), ULE(count, 16)]
    called = []
    def on_call(m, target, is_tail, pc):
        assert target == '_blake3_servil_hybrid_c1' and is_tail, (target, is_tail)
        _assert_ptr(m.x[0], 'blocks', 0, m.assumptions, 'compress_blocks x0')
        _assert_same(m.x[1], count, m.assumptions, 'compress_blocks x1')
        _assert_ptr(m.x[2], 'cv', 0, m.assumptions, 'compress_blocks x2')
        _assert_same(m.x[3], counter, m.assumptions, 'compress_blocks x3')
        want_packed = ZeroExt(56, flags) | (ZeroExt(56, fstart) << 8) | BitVecVal(64 << 24, 64)
        _assert_same(m.x[4], want_packed, m.assumptions, 'compress_blocks x4')
        _assert_ptr(m.x[5], 'cv', 0, m.assumptions, 'compress_blocks x5')
        _assert_ptr(m.x[6], 'blocks', (count - 1) * 64, m.assumptions, 'compress_blocks x6')
        called.append(target)
        return None
    init_x = {
        0: arm.Ptr('cv', 0),
        1: arm.Ptr('blocks', 0),
        2: count,
        3: counter,
        4: ZeroExt(56, flags),
        5: ZeroExt(56, fstart),
    }
    exec_shim(img, '_probe_walk_compress_blocks', {}, init_x, assms, on_call, lengths=('count',))
    assert called == ['_blake3_servil_hybrid_c1']


def check_neon_chunk_kernels(img):
    """Shim 4: `call_neon_chunk_kernel` across every valid `(kind, size)` pair."""
    checked = 0
    for kind, table in CHUNK_TABLE.items():
        for size, want_kernel in table.items():
            counter = BitVec('counter', 64)
            pflags = BitVec('pflags', 64)
            out_len = BitVec('out_len', 64)
            assms = [UGE(out_len, size * 32), ULE(out_len, ISIZE_MAX)]
            called = []
            def on_call(m, target, is_tail, pc, want=want_kernel, sz=size):
                assert target == want, (kind, sz, target, want)
                ptrs = _read_ptr_table(m, m.x[0], sz)
                for idx, p in enumerate(ptrs):
                    _assert_ptr(p, 'chunks', idx * 1024, m.assumptions, f'chunk[{kind},{sz}].table[{idx}]')
                _assert_same(m.x[1], BitVecVal(16, 64), m.assumptions, f'chunk[{kind},{sz}] blocks')
                _assert_ptr(m.x[2], 'key', 0, m.assumptions, f'chunk[{kind},{sz}] key')
                _assert_same(m.x[3], counter, m.assumptions, f'chunk[{kind},{sz}] counter')
                _assert_same(m.x[4], pflags, m.assumptions, f'chunk[{kind},{sz}] flags')
                _assert_ptr(m.x[5], 'out', 0, m.assumptions, f'chunk[{kind},{sz}] out')
                called.append(target)
                return None
            init_x = {
                0: BitVecVal(kind, 64), 1: BitVecVal(size, 64),
                2: arm.Ptr('chunks', 0), 3: arm.Ptr('key', 0),
                4: counter, 5: pflags, 6: arm.Ptr('out', 0), 7: out_len,
            }
            exec_shim(img, '_probe_walk_neon_chunk_kernel', {}, init_x, assms, on_call,
                      lengths=('out_len',), tag=f'neon_chunk[{kind},{size}]')
            assert called == [want_kernel]
            checked += 1
    assert checked == 23, checked


def check_neon_parent_kernels(img):
    """Shim 5: `call_neon_parent_kernel` across every valid `(kind, size)` pair."""
    checked = 0
    for kind, table in PARENT_TABLE.items():
        for size, want_kernel in table.items():
            pflags = BitVec('pflags', 64)
            out_len = BitVec('out_len', 64)
            assms = [UGE(out_len, size * 32), ULE(out_len, ISIZE_MAX)]
            called = []
            def on_call(m, target, is_tail, pc, want=want_kernel, sz=size):
                assert target == want, (kind, sz, target, want)
                ptrs = _read_ptr_table(m, m.x[0], sz)
                for idx, p in enumerate(ptrs):
                    _assert_ptr(p, 'parents', idx * 64, m.assumptions, f'parent[{kind},{sz}].table[{idx}]')
                _assert_same(m.x[1], BitVecVal(1, 64), m.assumptions, f'parent[{kind},{sz}] blocks')
                _assert_ptr(m.x[2], 'key', 0, m.assumptions, f'parent[{kind},{sz}] key')
                _assert_same(m.x[3], BitVecVal(0, 64), m.assumptions, f'parent[{kind},{sz}] counter')
                _assert_same(m.x[4], pflags, m.assumptions, f'parent[{kind},{sz}] flags')
                _assert_ptr(m.x[5], 'out', 0, m.assumptions, f'parent[{kind},{sz}] out')
                called.append(target)
                return None
            init_x = {
                0: BitVecVal(kind, 64), 1: BitVecVal(size, 64),
                2: arm.Ptr('parents', 0), 3: arm.Ptr('key', 0),
                4: pflags, 5: arm.Ptr('out', 0), 6: out_len,
            }
            exec_shim(img, '_probe_walk_neon_parent_kernel', {}, init_x, assms, on_call,
                      lengths=('out_len',), tag=f'neon_parent[{kind},{size}]')
            assert called == [want_kernel]
            checked += 1
    assert checked == 26, checked


def check_whole_and_partial_k2(img):
    """Shim 6: `call_whole_and_partial_k2_leaf` covering every tail length
    `rem in 1..=64` (all LLVM small variable-length memcpy/bzero size classes)
    and every partial block count `1..=15` (`65..=1023`)."""
    lens = sorted(
        {64 + r for r in range(1, 65)}
        | {960 + r for r in range(1, 64)}
        | {64 * b + r for b in range(1, 16)
           for r in (1, 2, 3, 4, 7, 8, 15, 16, 31, 32, 62, 63, 64)
           if 64 * b + r <= 1023}
    )
    for plen in lens:
        k2_blocks = plen // 64
        rem = plen - k2_blocks * 64
        if rem == 0:
            k2_blocks -= 1
            rem = 64
        pbytes = [BitVec(f'p_{j}', 8) for j in range(plen)]
        part_reg = arm.Region('partial', plen, False, lambda o, pb=pbytes: pb[o])
        counter = BitVec('counter', 64)
        flags = BitVec('flags', 8)
        fstart = BitVec('fstart', 8)
        fend = BitVec('fend', 8)
        out_len = BitVec('out_len', 64)
        assms = [UGE(out_len, 64), ULE(out_len, ISIZE_MAX)]
        k2_out = [BitVec(f'k2out_{j}', 8) for j in range(64)]
        calls = []

        def on_call(m, target, is_tail, pc, kb=k2_blocks, r=rem, pb=pbytes):
            calls.append(target)
            if target == '_blake3_servil_hybrid_k2':
                ptrs = _read_ptr_table(m, m.x[0], 2)
                _assert_ptr(ptrs[0], 'first', 0, m.assumptions, f'k2[{plen}].table[0]')
                _assert_ptr(ptrs[1], 'partial', 0, m.assumptions, f'k2[{plen}].table[1]')
                _assert_same(m.x[1], BitVecVal(kb, 64), m.assumptions, f'k2[{plen}] blocks')
                _assert_ptr(m.x[2], 'key', 0, m.assumptions, f'k2[{plen}] key')
                _assert_same(m.x[3], counter, m.assumptions, f'k2[{plen}] counter')
                want_f = ZeroExt(56, flags) | (ZeroExt(56, fstart) << 8) | BitVecVal(64 << 24, 64)
                _assert_same(m.x[4], want_f, m.assumptions, f'k2[{plen}] flags')
                for j in range(64):
                    m.store(m.x[5] + j, k2_out[j], 1)
                return None
            if target == '_blake3_servil_hybrid_c1':
                c_idx = sum(1 for c in calls if c == '_blake3_servil_hybrid_c1')
                if c_idx == 1:
                    # Finish first chunk (`16 - k2_blocks` remaining whole blocks) -> out[0..32]
                    _assert_ptr(m.x[0], 'first', kb * 64, m.assumptions, f'k2[{plen}].c1_a blocks_ptr')
                    _assert_same(m.x[1], BitVecVal(16 - kb, 64), m.assumptions, f'k2[{plen}].c1_a count')
                    cv0 = _read_bytes(m, m.x[2], 32)
                    for j in range(32):
                        _assert_same(cv0[j], k2_out[j], m.assumptions, f'k2[{plen}].c1_a cv[{j}]')
                    _assert_same(m.x[3], counter, m.assumptions, f'k2[{plen}].c1_a counter')
                    want_f = ZeroExt(56, flags) | (ZeroExt(56, fend) << 16) | BitVecVal(64 << 24, 64)
                    _assert_same(m.x[4], want_f, m.assumptions, f'k2[{plen}].c1_a flags')
                    _assert_ptr(m.x[5], 'out', 0, m.assumptions, f'k2[{plen}].c1_a out')
                    _assert_ptr(m.x[6], 'first', 15 * 64, m.assumptions, f'k2[{plen}].c1_a last')
                elif c_idx == 2:
                    # Finish partial chunk's last block (1 block, length `rem`, zero-padded) -> out[32..64]
                    assert isinstance(m.x[0], arm.Ptr) and isinstance(m.x[6], arm.Ptr), (plen, m.x[0], m.x[6])
                    assert m.x[0].region == m.x[6].region, (plen, 'c1_b x0/x6 region', m.x[0], m.x[6])
                    _assert_same(arm.as_bv(m.x[0].offset), arm.as_bv(m.x[6].offset), m.assumptions, f'k2[{plen}].c1_b x0 == x6')
                    if r == 64:
                        _assert_ptr(m.x[0], 'partial', kb * 64, m.assumptions, f'k2[{plen}].c1_b x0 exact')
                    _assert_same(m.x[1], BitVecVal(1, 64), m.assumptions, f'k2[{plen}].c1_b count')
                    cv1 = _read_bytes(m, m.x[2], 32)
                    for j in range(32):
                        _assert_same(cv1[j], k2_out[32 + j], m.assumptions, f'k2[{plen}].c1_b cv[{j}]')
                    _assert_same(m.x[3], counter + 1, m.assumptions, f'k2[{plen}].c1_b counter')
                    want_f = ZeroExt(56, flags) | (ZeroExt(56, fend) << 16) | BitVecVal(r << 24, 64)
                    _assert_same(m.x[4], want_f, m.assumptions, f'k2[{plen}].c1_b flags')
                    _assert_ptr(m.x[5], 'out', 32, m.assumptions, f'k2[{plen}].c1_b out')
                    last_b = _read_bytes(m, m.x[6], 64)
                    for j in range(64):
                        want_b = pb[kb * 64 + j] if j < r else BitVecVal(0, 8)
                        _assert_same(last_b[j], want_b, m.assumptions, f'k2[{plen}].c1_b last[{j}]')
                else:
                    raise AssertionError((plen, 'extra c1 call', calls))
                return None
            raise AssertionError((plen, 'unexpected call', target))

        init_x = {
            0: arm.Ptr('first', 0), 1: arm.Ptr('partial', 0), 2: BitVecVal(plen, 64),
            3: arm.Ptr('key', 0), 4: counter,
            5: ZeroExt(56, flags),
            6: ZeroExt(56, fstart),
            7: ZeroExt(56, fend),
        }
        stack_args = {0: (arm.Ptr('out', 0), 8), 8: (out_len, 8)}
        exec_shim(img, '_probe_walk_whole_and_partial_k2', {'partial': part_reg}, init_x, assms,
                  on_call, stack_args=stack_args, lengths=('out_len',), tag=f'k2_leaf[{plen}]')
        assert calls == ['_blake3_servil_hybrid_k2', '_blake3_servil_hybrid_c1', '_blake3_servil_hybrid_c1'], (plen, calls)


def check_neon_partial_q(img, ns=None):
    """Shim 7: `call_neon_partial_q` across all `n in 2..=9`, covering every
    tail length `rem in 1..=64` (both 1-block `1..=64` and multi-block `65..=128`)
    and every block count `1..=16` (`64*b - 1`, `64*b`, `64*b + 1`, `1023`)."""
    sample_lens = sorted(
        set(range(1, 129))
        | {64 * b + r for b in range(2, 16) for r in (-1, 0, 1) if 1 <= 64 * b + r <= 1023}
        | {1023}
    )
    for n in (range(2, 10) if ns is None else ns):
        want_kernel = f'_blake3_servil_hybrid_q{n}'
        for plen in sample_lens:
            blocks = (plen + 63) // 64
            last_len = plen - (blocks - 1) * 64
            pbytes = [BitVec(f'pq_{j}', 8) for j in range(plen)]
            part_reg = arm.Region('partial', plen, False, lambda o, pb=pbytes: pb[o])
            counter = BitVec('counter', 64)
            pflags = BitVec('pflags', 64)
            out_len = BitVec('out_len', 64)
            assms = [UGE(out_len, (n + 1) * 32), ULE(out_len, ISIZE_MAX)]
            called = []
            def on_call(m, target, is_tail, pc, wk=want_kernel, nn=n, bl=blocks, ll=last_len, pb=pbytes, pl=plen):
                assert target == wk, (nn, pl, target, wk)
                ptrs = _read_ptr_table(m, m.x[0], nn + 1)
                for idx in range(nn):
                    _assert_ptr(ptrs[idx], 'chunks', idx * 1024, m.assumptions, f'q{nn}[{pl}].table[{idx}]')
                if ll == 64:
                    _assert_ptr(ptrs[nn], 'partial', 0, m.assumptions, f'q{nn}[{pl}].table[n]')
                else:
                    if isinstance(ptrs[nn], arm.Ptr) and ptrs[nn].region == 'stack':
                        _check_call_sp(m, f'q{nn}[{pl}].table[{nn}]', (ptrs[nn], f'table[{nn}]'))
                    got_pad = _read_bytes(m, ptrs[nn], bl * 64)
                    for j in range(bl * 64):
                        want_b = pb[j] if j < pl else BitVecVal(0, 8)
                        _assert_same(got_pad[j], want_b, m.assumptions, f'q{nn}[{pl}].pad[{j}]')
                _assert_same(m.x[1], BitVecVal(16, 64), m.assumptions, f'q{nn}[{pl}] blocks')
                _assert_ptr(m.x[2], 'key', 0, m.assumptions, f'q{nn}[{pl}] key')
                _assert_same(m.x[3], counter, m.assumptions, f'q{nn}[{pl}] counter')
                _assert_same(m.x[4], pflags, m.assumptions, f'q{nn}[{pl}] flags')
                _assert_ptr(m.x[5], 'out', 0, m.assumptions, f'q{nn}[{pl}] out')
                _assert_same(m.x[6], BitVecVal(bl | (ll << 8), 64), m.assumptions, f'q{nn}[{pl}] partial_arg')
                called.append(target)
                return None
            init_x = {
                0: BitVecVal(n, 64), 1: arm.Ptr('chunks', 0),
                2: arm.Ptr('partial', 0), 3: BitVecVal(plen, 64),
                4: arm.Ptr('key', 0), 5: counter, 6: pflags, 7: arm.Ptr('out', 0),
            }
            exec_shim(img, '_probe_walk_neon_partial_q', {'partial': part_reg}, init_x, assms, on_call,
                      stack_args={0: (out_len, 8)}, lengths=('out_len',), tag=f'q{n}[{plen}]')
            assert called == [want_kernel]


def _flat_layout(n):
    cvs_at = ((8 * n + 4095) // 4096) * 4096 + 1024
    half_at = cvs_at + ((max(32 * n - 2048, 0) + 4095) // 4096) * 4096 + 2048
    lg = 8 * (n // 144)
    pg = (n - 18 * lg) // 16
    return cvs_at, half_at, lg, pg


def check_sme2_packed64(img):
    """Shim 8: `call_sme2_packed64` — symbolic `(run_len, full_groups, flags, tail_rem)`,
    arbitrary AAPCS64 upper 32 bits on `packed_flags: u32`, both accept and decline."""
    for accept_mode in (True, False):
        run_len = BitVec('run_len', 64)
        flags = BitVec('flags', 8)
        tail_rem = BitVec('tail_rem', 4)
        pflags = ZeroExt(24, flags) | (ZeroExt(28, tail_rem) << 12)
        hi32_pf = BitVec('hi32_pf', 32)
        fg = BitVec('full_groups', 64)
        out_len = BitVec('out_len', 64)
        lanes_ret = BitVecVal(16, 64) if accept_mode else BitVec('bad_lanes', 64)
        total_blocks = fg * 16 + ZeroExt(60, tail_rem)
        assms = [
            UGE(fg, 1), ULE(fg, MAX_GROUPS),
            ULE(total_blocks, ISIZE_MAX // 64),
            UGE(run_len, total_blocks * 64), ULE(run_len, ISIZE_MAX),
            UGE(out_len, total_blocks * 32), ULE(out_len, ISIZE_MAX),
        ]
        if not accept_mode:
            assms.append(lanes_ret != BitVecVal(16, 64))
        called = []
        def on_call(m, target, is_tail, pc, lr=lanes_ret, pf=pflags):
            assert target == '_blake3_servil_sme2_packed64', target
            _assert_ptr(m.x[0], 'run', 0, m.assumptions, 'packed64 x0')
            _assert_ptr(m.x[1], 'key', 0, m.assumptions, 'packed64 x1')
            _assert_same(Extract(31, 0, m.x[2]), pf, m.assumptions, 'packed64 x2')
            _assert_ptr(m.x[3], 'out', 0, m.assumptions, 'packed64 x3')
            _assert_same(m.x[4], fg, m.assumptions, 'packed64 x4')
            called.append(target)
            return lr
        init_x = {
            0: arm.Ptr('run', 0), 1: run_len, 2: arm.Ptr('key', 0),
            3: Concat(hi32_pf, pflags), 4: fg,
            5: arm.Ptr('out', 0), 6: out_len,
        }
        m, _ = exec_shim(img, '_probe_walk_sme2_packed64', {}, init_x, assms, on_call,
                         lengths=('run_len', 'full_groups', 'out_len', 'bad_lanes', 'tail_rem'),
                         tag=f'sme2_packed64[{accept_mode}]')
        assert called == ['_blake3_servil_sme2_packed64']
        _assert_same(Extract(7, 0, m.x[0]), BitVecVal(1 if accept_mode else 0, 8), assms, 'packed64 ret')


def check_sme2_hash16_chunks(img):
    """Shim 9: `call_sme2_hash16_chunks` across all `full_groups in 1..=8`, both
    accept and decline, with arbitrary AAPCS64 upper 32 bits on `packed_flags: u32`."""
    for fg in range(1, 9):
        count = 16 * fg
        for accept_mode in (True, False):
            chunks_len = BitVec('chunks_len', 64)
            counter = BitVec('counter', 64)
            pflags = BitVec('pflags', 32)
            hi32_pf = BitVec('hi32_pf', 32)
            out_len = BitVec('out_len', 64)
            lanes_ret = BitVecVal(16, 64) if accept_mode else BitVec('bad_lanes', 64)
            assms = [UGE(chunks_len, count), ULE(chunks_len, MAX_CHUNKS),
                     UGE(out_len, count * 32), ULE(out_len, ISIZE_MAX)]
            if not accept_mode:
                assms.append(lanes_ret != BitVecVal(16, 64))
            called = []
            def on_call(m, target, is_tail, pc, cnt=count, g=fg, lr=lanes_ret):
                assert target == '_blake3_servil_sme2_hash16_chunks_512', target
                ptrs = _read_ptr_table(m, m.x[0], cnt)
                for idx, p in enumerate(ptrs):
                    _assert_ptr(p, 'chunks', idx * 1024, m.assumptions, f'h16c[{g}].table[{idx}]')
                _assert_ptr(m.x[1], 'key', 0, m.assumptions, f'h16c[{g}] key')
                _assert_same(m.x[2], counter, m.assumptions, f'h16c[{g}] counter')
                _assert_same(Extract(31, 0, m.x[3]), pflags, m.assumptions, f'h16c[{g}] flags')
                _assert_ptr(m.x[4], 'out', 0, m.assumptions, f'h16c[{g}] out')
                _assert_same(m.x[5], BitVecVal(g, 64), m.assumptions, f'h16c[{g}] groups')
                called.append(target)
                return lr
            init_x = {
                0: arm.Ptr('chunks', 0), 1: chunks_len, 2: arm.Ptr('key', 0),
                3: counter, 4: Concat(hi32_pf, pflags),
                5: BitVecVal(fg, 64), 6: arm.Ptr('out', 0), 7: out_len,
            }
            m, _ = exec_shim(img, '_probe_walk_sme2_hash16_chunks', {}, init_x, assms, on_call,
                             lengths=('chunks_len', 'out_len', 'bad_lanes'), tag=f'sme2_h16c[{fg},{accept_mode}]')
            assert called == ['_blake3_servil_sme2_hash16_chunks_512']
            _assert_same(Extract(7, 0, m.x[0]), BitVecVal(1 if accept_mode else 0, 8), assms, 'h16c ret')


def check_sme2_hash16_parents(img):
    """Shim 10: `call_sme2_hash16_parents` — symbolic `(src_len, dst_len, groups)`,
    both accept and decline, with arbitrary AAPCS64 upper 32 bits on `parent_flags: u32`."""
    for accept_mode in (True, False):
        src_len = BitVec('src_len', 64)
        dst_len = BitVec('dst_len', 64)
        groups = BitVec('groups', 64)
        pflags = BitVec('pflags', 32)
        hi32_pf = BitVec('hi32_pf', 32)
        lanes_ret = BitVecVal(16, 64) if accept_mode else BitVec('bad_lanes', 64)
        assms = [UGE(groups, 1), ULE(groups, MAX_GROUPS),
                 UGE(src_len, groups * 1024), ULE(src_len, ISIZE_MAX),
                 UGE(dst_len, groups * 512), ULE(dst_len, ISIZE_MAX)]
        if not accept_mode:
            assms.append(lanes_ret != BitVecVal(16, 64))
        called = []
        def on_call(m, target, is_tail, pc, lr=lanes_ret):
            assert target == '_blake3_servil_sme2_hash16_parents_512', target
            _assert_ptr(m.x[0], 'src', 0, m.assumptions, 'h16p src')
            _assert_ptr(m.x[1], 'key', 0, m.assumptions, 'h16p key')
            _assert_same(m.x[2], BitVecVal(0, 64), m.assumptions, 'h16p counter')
            _assert_same(Extract(31, 0, m.x[3]), pflags, m.assumptions, 'h16p flags')
            _assert_ptr(m.x[4], 'dst', 0, m.assumptions, 'h16p dst')
            _assert_same(m.x[5], groups, m.assumptions, 'h16p groups')
            called.append(target)
            return lr
        init_x = {
            0: arm.Ptr('src', 0), 1: src_len, 2: arm.Ptr('key', 0),
            3: Concat(hi32_pf, pflags),
            4: arm.Ptr('dst', 0), 5: dst_len, 6: groups,
        }
        m, _ = exec_shim(img, '_probe_walk_sme2_hash16_parents', {}, init_x, assms, on_call,
                         lengths=('src_len', 'dst_len', 'groups', 'bad_lanes'),
                         tag=f'sme2_h16p[{accept_mode}]')
        assert called == ['_blake3_servil_sme2_hash16_parents_512']
        _assert_same(Extract(7, 0, m.x[0]), BitVecVal(1 if accept_mode else 0, 8), assms, 'h16p ret')


def check_sme2_flat_chunks(img):
    """Shim 11: `call_sme2_flat_chunks` across all 6 flat sizes `n in {32..1024}`,
    both `first=None` and `first=Some(c0)`, plus accept / hybrid-decline / plain-decline."""
    for n in (32, 64, 128, 256, 512, 1024):
        _, _, lg, pg = _flat_layout(n)
        modes = ('accept', 'decline_plain', 'decline_hybrid') if lg > 0 else ('accept', 'decline_plain')
        for has_first in (False, True):
            for mode in modes:
                chunks_len = BitVec('chunks_len', 64)
                counter = BitVec('counter', 64)
                cflags = BitVec('cflags', 32)
                hi32_cf = BitVec('hi32_cf', 32)
                tlen = BitVec('tlen', 64)
                clen = BitVec('clen', 64)
                bad_lanes = BitVec('bad_lanes', 64)
                need_chunks = n - 1 if has_first else n
                assms = [UGE(chunks_len, need_chunks), ULE(chunks_len, MAX_CHUNKS),
                         UGE(tlen, 8 * n), ULE(tlen, ISIZE_MAX),
                         UGE(clen, 32 * n), ULE(clen, ISIZE_MAX),
                         bad_lanes != BitVecVal(16, 64)]
                treg = arm.Region('table', 8 * n, True, None, alignment=8)
                calls = []
                def on_call(m, target, is_tail, pc, nn=n, lgg=lg, pgg=pg, hf=has_first, md=mode):
                    calls.append(target)
                    done = 18 * lgg
                    if target == '_blake3_servil_sme2x2_hash_chunks_512':
                        _assert_ptr(m.x[0], 'table', 0, m.assumptions, f'fc[{nn}].x2 table')
                        ptrs = _read_ptr_table(m, m.x[0], nn)
                        for idx, p in enumerate(ptrs):
                            if hf and idx == 0:
                                _assert_ptr(p, 'first', 0, m.assumptions, f'fc[{nn}].table[0]')
                            else:
                                off = (idx - 1) * 1024 if hf else idx * 1024
                                _assert_ptr(p, 'chunks', off, m.assumptions, f'fc[{nn}].table[{idx}]')
                        _assert_ptr(m.x[1], 'key', 0, m.assumptions, f'fc[{nn}].x2 key')
                        _assert_same(m.x[2], counter, m.assumptions, f'fc[{nn}].x2 counter')
                        _assert_same(Extract(31, 0, m.x[3]), cflags, m.assumptions, f'fc[{nn}].x2 flags')
                        _assert_ptr(m.x[4], 'cvs', 0, m.assumptions, f'fc[{nn}].x2 cvs')
                        _assert_same(m.x[5], BitVecVal(lgg, 64), m.assumptions, f'fc[{nn}].x2 groups')
                        return bad_lanes if md == 'decline_hybrid' else BitVecVal(16, 64)
                    if target == '_blake3_servil_sme2_hash16_chunks_512':
                        _assert_ptr(m.x[0], 'table', 8 * done, m.assumptions, f'fc[{nn}].h16 table')
                        if lgg == 0:
                            ptrs = _read_ptr_table(m, m.x[0], nn)
                            for idx, p in enumerate(ptrs):
                                if hf and idx == 0:
                                    _assert_ptr(p, 'first', 0, m.assumptions, f'fc[{nn}].table[0]')
                                else:
                                    off = (idx - 1) * 1024 if hf else idx * 1024
                                    _assert_ptr(p, 'chunks', off, m.assumptions, f'fc[{nn}].table[{idx}]')
                        _assert_ptr(m.x[1], 'key', 0, m.assumptions, f'fc[{nn}].h16 key')
                        _assert_same(m.x[2], counter + done, m.assumptions, f'fc[{nn}].h16 counter')
                        _assert_same(Extract(31, 0, m.x[3]), cflags, m.assumptions, f'fc[{nn}].h16 flags')
                        _assert_ptr(m.x[4], 'cvs', done * 32, m.assumptions, f'fc[{nn}].h16 cvs')
                        _assert_same(m.x[5], BitVecVal(pgg, 64), m.assumptions, f'fc[{nn}].h16 groups')
                        return bad_lanes if md == 'decline_plain' else BitVecVal(16, 64)
                    raise AssertionError((nn, 'unexpected call', target))
                init_x = {
                    0: arm.Ptr('first', 0) if has_first else BitVecVal(0, 64),
                    1: arm.Ptr('chunks', 0), 2: chunks_len, 3: arm.Ptr('key', 0),
                    4: counter, 5: Concat(hi32_cf, cflags),
                    6: arm.Ptr('table', 0), 7: tlen,
                }
                stack_args = {
                    0: (arm.Ptr('cvs', 0), 8), 8: (clen, 8),
                    16: (BitVecVal(n, 64), 8), 24: (BitVecVal(lg, 64), 8), 32: (BitVecVal(pg, 64), 8),
                }
                m, _ = exec_shim(img, '_probe_walk_sme2_flat_chunks', {'table': treg}, init_x, assms,
                                 on_call, stack_args=stack_args, lengths=('chunks_len', 'tlen', 'clen', 'bad_lanes'),
                                 tag=f'fc[{n},{has_first},{mode}]')
                want_calls = (['_blake3_servil_sme2x2_hash_chunks_512'] if mode == 'decline_hybrid'
                              else (['_blake3_servil_sme2x2_hash_chunks_512', '_blake3_servil_sme2_hash16_chunks_512']
                                    if lg > 0 else ['_blake3_servil_sme2_hash16_chunks_512']))
                assert calls == want_calls, (n, mode, calls, want_calls)
                _assert_same(Extract(7, 0, m.x[0]), BitVecVal(1 if mode == 'accept' else 0, 8), assms, 'fc ret')


_WS_CONFIGS = tuple(
    (n, keep)
    for n in (32, 64, 128, 256, 512, 1024)
    for keep in (1, 2, 128)
    if keep < n
)


def check_sme2_flat_workspace(img, configs=None):
    """Shim 12: `call_sme2_flat_workspace` — enforces exclusive Acquire/Release
    atomic access to `WORKSPACE_BUSY` (`casab` / `stlrb` only), verifies
    contended CAS (`None` -> `usize::MAX`, zero writes), acquired accept
    (returns `keep`, exact `out` bytes, `cas_acquire == 1`, `stlrb_release == 1`),
    and decline at EVERY kernel call site (`sme2x2`, `h16c`, and EVERY `h16p`
    parent-reduction stage -> zero writes to `out`, `stlrb_release == 1`,
    returns `usize::MAX`)."""
    if configs is None:
        configs = _WS_CONFIGS
    none_ret = BitVecVal((1 << 64) - 1, 64)
    for n, keep in configs:
        cvs_at, half_at, lg, pg = _flat_layout(n)
        full_events = []
        if lg > 0:
            full_events.append(('x2', 0, lg))
        full_events.append(('h16c', 18 * lg, pg))
        cnt, src_cvs = n, True
        while cnt > keep:
            parents = cnt // 2
            full_events.append(('h16p', (parents + 15) // 16, src_cvs))
            cnt, src_cvs = parents, not src_cvs

        for has_first in (False, True):
            modes = ['contended', 'accept'] + [('decline_at', k) for k in range(len(full_events))]
            for mode in modes:
                in_bytes = (n - 1) * 1024 if has_first else n * 1024
                ahead = 256 if (n == 32 and mode == 'accept' and not has_first) else 0
                counter = BitVec('counter', 64)
                flags = BitVec('flags', 8)
                out_len = BitVec('out_len', 64)
                bad_lanes = BitVec('bad_lanes', 64)
                assms = [UGE(out_len, keep * 32), ULE(out_len, ISIZE_MAX), bad_lanes != BitVecVal(16, 64)]
                ws_reg = arm.Region('ws', 65536, True, None, alignment=4096)
                out_reg = arm.Region('out', keep * 32, True, None)
                decline_idx = mode[1] if isinstance(mode, tuple) else None
                final_sym = [BitVec(f'fin_{j}', 8) for j in range(keep * 32)]
                seen = []

                def on_call(m, target, is_tail, pc, nn=n, lgg=lg, pgg=pg, ca=cvs_at, ha=half_at,
                            hf=has_first, md=mode, di=decline_idx, kp=keep, we=full_events, fs=final_sym):
                    assert md != 'contended', 'contended workspace called a kernel'
                    # Verify WORKSPACE_BUSY was acquired via `casab` and is held (=1) during EVERY kernel call!
                    assert m.ws_busy['cas_acquire'] == 1 and m.ws_busy['stlrb_release'] == 0, m.ws_busy
                    _assert_same(m.ws_busy['val'], BitVecVal(1, 8), m.assumptions, 'busy held')
                    call_idx = len(seen)
                    seen.append(target)
                    want_cf = ZeroExt(24, flags) | BitVecVal((1 << 8) | (2 << 16), 32)
                    ret_lanes = bad_lanes if di == call_idx else BitVecVal(16, 64)
                    if target == '_blake3_servil_sme2x2_hash_chunks_512':
                        assert we[call_idx][0] == 'x2', (nn, kp, call_idx, we[call_idx])
                        _assert_ptr(m.x[0], 'ws', 0, m.assumptions, 'ws.x2 table')
                        ptrs = _read_ptr_table(m, m.x[0], nn)
                        for p_i, p in enumerate(ptrs):
                            if hf and p_i == 0:
                                _assert_ptr(p, 'first', 0, m.assumptions, f'ws[{nn}].table[0]')
                            else:
                                _assert_ptr(p, 'input', ((p_i - 1) if hf else p_i) * 1024, m.assumptions, f'ws[{nn}].table[{p_i}]')
                        _assert_ptr(m.x[1], 'key', 0, m.assumptions, 'ws.x2 key')
                        _assert_same(m.x[2], counter, m.assumptions, 'ws.x2 ctr')
                        _assert_same(Extract(31, 0, m.x[3]), want_cf, m.assumptions, 'ws.x2 flags')
                        _assert_ptr(m.x[4], 'ws', ca, m.assumptions, 'ws.x2 cvs')
                        _assert_same(m.x[5], BitVecVal(lgg, 64), m.assumptions, 'ws.x2 groups')
                        return ret_lanes
                    if target == '_blake3_servil_sme2_hash16_chunks_512':
                        assert we[call_idx][0] == 'h16c', (nn, kp, call_idx, we[call_idx])
                        done = 18 * lgg
                        _assert_ptr(m.x[0], 'ws', 8 * done, m.assumptions, 'ws.h16c table')
                        if lgg == 0:
                            ptrs = _read_ptr_table(m, m.x[0], nn)
                            for p_i, p in enumerate(ptrs):
                                if hf and p_i == 0:
                                    _assert_ptr(p, 'first', 0, m.assumptions, f'ws[{nn}].table[0]')
                                else:
                                    _assert_ptr(p, 'input', ((p_i - 1) if hf else p_i) * 1024, m.assumptions, f'ws[{nn}].table[{p_i}]')
                        _assert_ptr(m.x[1], 'key', 0, m.assumptions, 'ws.h16c key')
                        _assert_same(m.x[2], counter + done, m.assumptions, 'ws.h16c ctr')
                        _assert_same(Extract(31, 0, m.x[3]), want_cf, m.assumptions, 'ws.h16c flags')
                        _assert_ptr(m.x[4], 'ws', ca + 32 * done, m.assumptions, 'ws.h16c cvs')
                        _assert_same(m.x[5], BitVecVal(pgg, 64), m.assumptions, 'ws.h16c groups')
                        return ret_lanes
                    if target == '_blake3_servil_sme2_hash16_parents_512':
                        ev_kind, ev_g, ev_src_cvs = we[call_idx]
                        assert ev_kind == 'h16p', (nn, kp, call_idx, we[call_idx])
                        src_off = ca if ev_src_cvs else ha
                        dst_off = ha if ev_src_cvs else ca
                        _assert_ptr(m.x[0], 'ws', src_off, m.assumptions, f'ws.p[{call_idx}] src')
                        _assert_ptr(m.x[1], 'key', 0, m.assumptions, f'ws.p[{call_idx}] key')
                        _assert_same(m.x[2], BitVecVal(0, 64), m.assumptions, f'ws.p[{call_idx}] ctr')
                        _assert_same(Extract(31, 0, m.x[3]), ZeroExt(24, flags | BitVecVal(4, 8)),
                                     m.assumptions, f'ws.p[{call_idx}] flags')
                        _assert_ptr(m.x[4], 'ws', dst_off, m.assumptions, f'ws.p[{call_idx}] dst')
                        _assert_same(m.x[5], BitVecVal(ev_g, 64), m.assumptions, f'ws.p[{call_idx}] groups')
                        if di is None and call_idx == len(we) - 1:
                            for j in range(kp * 32):
                                m.store(arm.Ptr('ws', dst_off + j), fs[j], 1)
                        return ret_lanes
                    raise AssertionError((nn, kp, 'unexpected ws call', target))

                init_x = {
                    0: arm.Ptr('first', 0) if has_first else BitVecVal(0, 64),
                    1: arm.Ptr('input', 0), 2: BitVecVal(in_bytes, 64), 3: BitVecVal(ahead, 64),
                    4: arm.Ptr('key', 0), 5: counter, 6: ZeroExt(56, flags),
                    7: BitVecVal(keep, 64),
                }
                stack_args = {
                    0: (arm.Ptr('out', 0), 8), 8: (out_len, 8),
                    16: (BitVecVal(n, 64), 8), 24: (BitVecVal(cvs_at, 64), 8),
                    32: (BitVecVal(half_at, 64), 8), 40: (BitVecVal(lg, 64), 8),
                    48: (BitVecVal(pg, 64), 8),
                }
                m, prfms = exec_shim(
                    img, '_probe_walk_sme2_flat_workspace',
                    {'ws': ws_reg, 'out': out_reg},
                    init_x, assms, on_call, stack_args=stack_args, lengths=('out_len', 'bad_lanes'),
                    tag=f'ws[{n},{keep},{has_first},{mode}]',
                    busy_init=1 if mode == 'contended' else 0,
                )
                if mode == 'contended':
                    assert seen == [] and not out_reg.bytes and not ws_reg.bytes
                    assert m.ws_busy['cas_acquire'] == 1 and m.ws_busy['stlrb_release'] == 0, m.ws_busy
                    _assert_same(m.ws_busy['val'], BitVecVal(1, 8), assms, 'contended busy unchanged')
                    _assert_same(m.x[0], none_ret, assms, 'contended ret None (usize::MAX)')
                elif decline_idx is not None:
                    assert len(seen) == decline_idx + 1 and not out_reg.bytes, (n, keep, mode, seen)
                    assert m.ws_busy['cas_acquire'] == 1 and m.ws_busy['stlrb_release'] == 1, m.ws_busy
                    _assert_same(m.ws_busy['val'], BitVecVal(0, 8), assms, 'decline released busy')
                    _assert_same(m.x[0], none_ret, assms, 'decline ret None (usize::MAX)')
                else:
                    assert len(seen) == len(full_events)
                    assert m.ws_busy['cas_acquire'] == 1 and m.ws_busy['stlrb_release'] == 1, m.ws_busy
                    _assert_same(m.ws_busy['val'], BitVecVal(0, 8), assms, 'accept released busy')
                    _assert_same(m.x[0], BitVecVal(keep, 64), assms, 'accept ret keep')
                    for j in range(keep * 32):
                        _assert_same(out_reg.bytes[j], final_sym[j], assms, f'ws.out[{j}]')
                    if ahead == 256:
                        assert prfms == 2, (prfms,)


def _leaf_shim_tasks():
    """Partition all 12 leaf shim checks into heaviest-first picklable tasks."""
    ws_big = [cfg for cfg in reversed(_WS_CONFIGS) if cfg[0] >= 256]
    ws_small = [cfg for cfg in _WS_CONFIGS if cfg[0] < 256]
    return (
        [('k2',)]
        + [('ws', [cfg]) for cfg in ws_big]
        + [('pq', n) for n in range(9, 1, -1)]
        + [('fc',), ('ws', ws_small), ('misc',)]
    )


def _run_leaf_shim_task(item):
    """Picklable worker entry point for `check_all_leaf_shims`."""
    img, task = item
    kind = task[0]
    if kind == 'ws':
        check_sme2_flat_workspace(img, configs=task[1])
    elif kind == 'fc':
        check_sme2_flat_chunks(img)
    elif kind == 'pq':
        check_neon_partial_q(img, ns=[task[1]])
    elif kind == 'k2':
        check_whole_and_partial_k2(img)
    elif kind == 'misc':
        check_sha3_and_apple(img)
        check_compress_blocks(img)
        check_neon_chunk_kernels(img)
        check_neon_parent_kernels(img)
        check_sme2_packed64(img)
        check_sme2_hash16_chunks(img)
        check_sme2_hash16_parents(img)
    else:
        raise ValueError(f'unknown leaf shim task: {task!r}')
    return task


def check_all_leaf_shims(shim_obj, jobs=1):
    """Run all 12 compiled leaf shim verifiers against Mach-O probe object `shim_obj`.

    When `jobs > 1`, dispatches independent shim and `(n, keep)` / `n` tasks
    across `workers.each` (constructing the Mach-O image once in the parent so
    no worker races on `.ro*` dump files or re-disassembles shared symbols).
    """
    img = MachOImage(shim_obj.tools, shim_obj.path)
    tasks = _leaf_shim_tasks()
    if jobs > 1:
        for sym in ('_probe_walk_sme2_flat_workspace',
                    '_probe_walk_neon_partial_q'):
            img.load_func(sym)
        assert img._ro_cache is None
        done = list(workers.each(_run_leaf_shim_task, [(img, t) for t in tasks], jobs))
        assert len(done) == len(tasks)
    else:
        for task in tasks:
            _run_leaf_shim_task((img, task))


def prove_c1_contiguous_inplace(image, count, entry='_blake3_servil_hybrid_c1', end='_blake3_servil_hybrid_k1_end'):
    """Prove release-archive `_blake3_servil_hybrid_c1` in-place (`out == key`)
    with contiguous blocks (`last == blocks + (count - 1) * 64`) for any
    `count in 1..=16`, matching `compress_blocks` (`check_compress_blocks`)."""
    assert 1 <= count <= 16, count
    blk = hybrid.byte_symbols('blk', 64 * count)
    key = hybrid.byte_symbols('key', 32)
    regions = {
        'blocks': arm.Region('blocks', 64 * count, False, lambda o: blk[o]),
        'key': arm.Region('key', 32, True, lambda o: key[o]),
    }
    s = hybrid.Setup(image, entry, end, regions)
    counter = BitVec('counter', 64)
    flags, start, fend, last_len = (BitVec(n, 8) for n in ('flags', 'start', 'end', 'last_len'))
    args = hybrid.c1_args(
        arm.Ptr('blocks', 0), BitVecVal(count, 64),
        arm.Ptr('blocks', (count - 1) * 64), last_len,
        arm.Ptr('key', 0), counter, flags, start, fend,
        arm.Ptr('key', 0),
    )
    s.m.x.update(enumerate(args))
    s.run_and_check_abi()
    program = hybrid.c1.PROGRAMS[count - 1]
    cv = hybrid.c1_value(program, blk[:64 * (count - 1)], blk[64 * (count - 1):],
                         key, counter, flags, start, fend, last_len)
    out = s.m.regions['key']
    if any(i not in out.bytes for i in range(32)):
        raise arm.Unproved('c1_inplace: output not wholly written')
    got = hybrid.spec.words([out.bytes[i] for i in range(32)])
    for i in range(8):
        if not hybrid.same(got[i], cv[i]):
            raise arm.Unproved(f'c1_inplace(count={count}): word {i} differs from spec')
    return s.m.steps, program


# ---------------------------------------------------------------------------
# Release-archive NEON + SME2 kernel proofs beneath `Walk.Leaves`
# ---------------------------------------------------------------------------

# NEON chunk kernels (16 blocks; `k2` and `kn2` are already proved in `chunk_call.py`).
NEON_CHUNK_SPECS = [
    ('_blake3_servil_hybrid_k1', '_blake3_servil_hybrid_k1_end', 1),
    ('_blake3_servil_hybrid_k3', '_blake3_servil_hybrid_k3_end', 3),
    ('_blake3_servil_hybrid_k4', '_blake3_servil_hybrid_k4_end', 4),
    ('_blake3_servil_hybrid_k5', '_blake3_servil_hybrid_k5_end', 5),
    ('_blake3_servil_hybrid_k6', '_blake3_servil_hybrid_k6_end', 6),
    ('_blake3_servil_hybrid_k7', '_blake3_servil_hybrid_k7_end', 7),
    ('_blake3_servil_hybrid_k8', '_blake3_servil_hybrid_k8_end', 8),
    ('_blake3_servil_hybrid_k9', '_blake3_servil_hybrid_k9_end', 9),
    ('_blake3_servil_hybrid_k10', '_blake3_servil_hybrid_k10_end', 10),
    ('_blake3_servil_hybrid_kn4', '_blake3_servil_hybrid_kn4_end', 4),
    ('_blake3_servil_hybrid_kn5', '_blake3_servil_hybrid_kn5_end', 5),
    ('_blake3_servil_hybrid_kn6', '_blake3_servil_hybrid_kn6_end', 6),
    ('_blake3_servil_hybrid_kn8', '_blake3_servil_hybrid_kn8_end', 8),
]

# NEON parent kernels (1 block, counter=0).
NEON_PARENT_SPECS = [
    ('_blake3_servil_hybrid_k1', '_blake3_servil_hybrid_k1_end', 1),
    ('_blake3_servil_hybrid_p2', '_blake3_servil_hybrid_p2_end', 2),
    ('_blake3_servil_hybrid_p3', '_blake3_servil_hybrid_p3_end', 3),
    ('_blake3_servil_hybrid_p4', '_blake3_servil_hybrid_p4_end', 4),
    ('_blake3_servil_hybrid_p5', '_blake3_servil_hybrid_p5_end', 5),
    ('_blake3_servil_hybrid_p7', '_blake3_servil_hybrid_p7_end', 7),
    ('_blake3_servil_hybrid_p8', '_blake3_servil_hybrid_p8_end', 8),
    ('_blake3_servil_hybrid_p9', '_blake3_servil_hybrid_p9_end', 9),
    ('_blake3_servil_hybrid_pn2', '_blake3_servil_hybrid_pn2_end', 2),
    ('_blake3_servil_hybrid_pn4', '_blake3_servil_hybrid_pn4_end', 4),
    ('_blake3_servil_hybrid_pn5', '_blake3_servil_hybrid_pn5_end', 5),
    ('_blake3_servil_hybrid_pn6', '_blake3_servil_hybrid_pn6_end', 6),
    ('_blake3_servil_hybrid_pn10', '_blake3_servil_hybrid_pn10_end', 10),
]

# NEON partial-chunk kernels (`q2..q9` at every partial block count `1..=16`).
NEON_PARTIAL_SPECS = [
    (f'_blake3_servil_hybrid_q{n}', f'_blake3_servil_hybrid_q{n}_end', n)
    for n in range(2, 10)
]

# Required SME2 release-archive symbols.
SME2_ENTRIES = [
    '_blake3_servil_sme2_hash16_chunks_512',
    '_blake3_servil_sme2_hash16_messages_512',
    '_blake3_servil_sme2_hash16_parents_512',
    '_blake3_servil_sme2_text_end',
    '_blake3_servil_sme2x2_hash_chunks_512',
    '_blake3_servil_sme2_packed64',
    '_blake3_servil_sme2_packed64_end',
]


def _sme2_image_for_range(kernel_obj, start_sym, stop_sym):
    """Build a `hybrid.Image` from Mach-O release `kernel_obj` with unprefixed
    symbol names so `prove_sme2`, `prove_block_loop`, and `prove_hybrid_loop`
    verify the exact release-archive machine code."""
    img = kernel_obj.kernel(start_sym, stop_sym)
    start, end = kernel_obj.all_symbols[start_sym], kernel_obj.all_symbols[stop_sym]
    syms = {}
    for sym, addr in kernel_obj.all_symbols.items():
        if start <= addr <= end:
            syms[sym] = addr
            if sym.startswith('_'):
                syms[sym[1:]] = addr
    return hybrid.Image(syms, img.text, img.code, img.image)


def build_sme2_images(kernel_obj):
    """Extract the three release-archive SME2 images (`sme2`, `sme2x2`, `packed64`)."""
    sme2_img = _sme2_image_for_range(
        kernel_obj, '_blake3_servil_sme2_hash16_chunks_512', '_blake3_servil_sme2_text_end')
    # Next text symbol after `_blake3_servil_sme2x2_hash_chunks_512` bounds the hybrid kernel.
    x2_start = kernel_obj.all_symbols['_blake3_servil_sme2x2_hash_chunks_512']
    after = sorted((addr, sym) for sym, addr in kernel_obj.symbols.items() if addr > x2_start)
    assert after, 'no symbol after _blake3_servil_sme2x2_hash_chunks_512'
    x2_stop_sym = after[0][1]
    x2_img = _sme2_image_for_range(kernel_obj, '_blake3_servil_sme2x2_hash_chunks_512', x2_stop_sym)
    p64_img = kernel_obj.kernel('_blake3_servil_sme2_packed64', '_blake3_servil_sme2_packed64_end')
    return sme2_img, x2_img, p64_img


def _check_svl_refusal(image, entry_name, stop_name, start_name, init_fn):
    """Verify an SME2 kernel declines cleanly on every non-512-bit SVL (`4, 8, 32, 64`)."""
    import sme
    for bad_svl in (4, 8, 32, 64):
        s = hybrid.Setup(image, entry_name, stop_name, {
            'out': arm.Region('out', 0, True, None),
        }, start_name=start_name)
        s.m.svl = bad_svl
        init_fn(s.m)
        old = sme.LANES
        sme.LANES = bad_svl
        try:
            s.run_and_check_abi()
        finally:
            sme.LANES = old
        assert not s.m.regions['out'].bytes, (entry_name, f'SVL={bad_svl} wrote output')
        assert hybrid.same(s.m.x[0], BitVecVal(bad_svl, 64)), (entry_name, f'SVL={bad_svl} ret', s.m.x[0])
        assert not s.m.streaming and s.m.za is None, (entry_name, f'SVL={bad_svl} left SME active')


@contextlib.contextmanager
def _with_image_hooks():
    """Let `prove_sme2`, `prove_block_loop`, and `prove_hybrid_loop` consume a
    Mach-O release-archive `hybrid.Image` directly without editing those modules."""
    import prove_sme2 as ps
    old_syms, old_end, old_init = arm.symbols, ps.text_end, ps.HybridSetup.__init__
    arm.symbols = lambda obj: obj.symbols if hasattr(obj, 'symbols') else old_syms(obj)
    ps.text_end = lambda obj: (max(obj.code) + 4) if isinstance(obj, hybrid.Image) else old_end(obj)
    def _hybrid_init(self, obj, regions):
        if isinstance(obj, hybrid.Image):
            stop_name = max((addr, name) for name, addr in obj.symbols.items())[1]
            hybrid.Setup.__init__(self, obj, 'blake3_servil_sme2x2_hash_chunks_512', stop_name, regions)
        else:
            old_init(self, obj, regions)
    ps.HybridSetup.__init__ = _hybrid_init
    try:
        yield
    finally:
        arm.symbols, ps.text_end, ps.HybridSetup.__init__ = old_syms, old_end, old_init


def prove_sme2_chunks_release(sme2_img, llvm_objdump=None):
    """Inductive proof of release-archive `blake3_servil_sme2_hash16_chunks_512`
    over arbitrary group counts and all 16 blocks + `SVL != 16` refusal."""
    if llvm_objdump:
        arm.LLVM_OBJDUMP = llvm_objdump
    import prove_block_loop as pbl
    import prove_sme2 as ps
    # Locate block-loop head/exit directly from the release-archive image.
    m_start = sme2_img.symbols['blake3_servil_sme2_hash16_messages_512']
    m_end = sme2_img.symbols['blake3_servil_sme2_hash16_parents_512']
    head_exit = None
    for addr, (mnem, ops) in sorted(sme2_img.code.items()):
        if m_start <= addr < m_end and mnem == 'cbz' and ops[0] == 'x6':
            head_exit = (addr + 4, int(ops[1].split()[0], 16))
            break
    assert head_exit is not None, 'could not locate SME2 block loop bounds'
    pbl.HEAD, pbl.EXIT = head_exit
    _check_svl_refusal(
        sme2_img, 'blake3_servil_sme2_hash16_chunks_512', 'blake3_servil_sme2_text_end',
        'blake3_servil_sme2_hash16_chunks_512',
        lambda m: (m.x.__setitem__(0, arm.Ptr('in', 0)), m.x.__setitem__(1, arm.Ptr('key', 0)),
                   m.x.__setitem__(2, BitVec('ctr', 64)), m.x.__setitem__(3, BitVec('flg', 64)),
                   m.x.__setitem__(4, arm.Ptr('out', 0)), m.x.__setitem__(5, BitVec('g', 64))),
    )
    old_bounds = pbl._bounds
    pbl._bounds = lambda obj=None: head_exit
    try:
        with _with_image_hooks():
            ps.prove_chunks(sme2_img, 1, 0, 0)
            return pbl.prove_every(sme2_img, chunks=True)
    finally:
        pbl._bounds = old_bounds


def prove_sme2_parents_release(sme2_img, llvm_objdump=None):
    """Inductive proof of release-archive `blake3_servil_sme2_hash16_parents_512`
    over arbitrary group counts + `SVL != 16` refusal."""
    if llvm_objdump:
        arm.LLVM_OBJDUMP = llvm_objdump
    import prove_sme2 as ps
    _check_svl_refusal(
        sme2_img, 'blake3_servil_sme2_hash16_parents_512', 'blake3_servil_sme2_text_end',
        'blake3_servil_sme2_hash16_chunks_512',
        lambda m: (m.x.__setitem__(0, arm.Ptr('pairs', 0)), m.x.__setitem__(1, arm.Ptr('key', 0)),
                   m.x.__setitem__(2, BitVec('ctr', 64)), m.x.__setitem__(3, BitVec('flg', 64)),
                   m.x.__setitem__(4, arm.Ptr('out', 0)), m.x.__setitem__(5, BitVec('g', 64))),
    )
    with _with_image_hooks():
        ps.prove_parents(sme2_img, 1)
        return ps.prove_parents_every(sme2_img)


def prove_sme2x2_release(x2_img, llvm_objdump=None):
    """Inductive proof of release-archive `blake3_servil_sme2x2_hash_chunks_512`
    over arbitrary group counts and all 16 blocks + `SVL != 16` refusal."""
    if llvm_objdump:
        arm.LLVM_OBJDUMP = llvm_objdump
    import prove_hybrid_loop as phl
    # Locate the hybrid block-loop back-edge (`b.lo <head>` with the largest span,
    # distinct from the small ZA init loop) directly from `x2_img`.
    back_edges = [
        (addr - target, target, addr + 4)
        for addr, (mnem, ops) in sorted(x2_img.code.items())
        if mnem in ('b.lo', 'b.cc') and (target := int(ops[0].split()[0], 16)) < addr
    ]
    assert back_edges, 'could not locate sme2x2 block loop bounds'
    _, head, exit_pc = max(back_edges)
    phl.HEAD, phl.EXIT = head, exit_pc
    stop_sym = max((a, s) for s, a in x2_img.symbols.items())[1]
    _check_svl_refusal(
        x2_img, 'blake3_servil_sme2x2_hash_chunks_512', stop_sym,
        'blake3_servil_sme2x2_hash_chunks_512',
        lambda m: (m.x.__setitem__(0, arm.Ptr('in', 0)), m.x.__setitem__(1, arm.Ptr('key', 0)),
                   m.x.__setitem__(2, BitVec('ctr', 64)), m.x.__setitem__(3, BitVec('flg', 64)),
                   m.x.__setitem__(4, arm.Ptr('out', 0)), m.x.__setitem__(5, BitVec('g', 64))),
    )
    old_bounds = phl._bounds
    phl._bounds = lambda obj=None: (head, exit_pc)
    try:
        with _with_image_hooks():
            gen_a, s1_a, _ = phl.half_a(x2_img)
            gen_b, _, _ = phl.half_b(x2_img, gen_a, s1_a)
            phl.prove_one_group(x2_img, gen_a, gen_b)
            return phl.prove_every(x2_img, gen_a, gen_b)
    finally:
        phl._bounds = old_bounds


def prove_sme2_packed64_release(p64_img, tail_rem, llvm_objdump=None):
    """Prove release-archive `_blake3_servil_sme2_packed64`:
    - `tail_rem == 0`: inductive proof over ALL `groups in 0..=max_groups` + `SVL != 16` refusal!
    - `tail_rem in 1..=15`: overlapping tail proof (`groups == 1` and `groups == 2`)!"""
    if llvm_objdump:
        arm.LLVM_OBJDUMP = llvm_objdump
    import prove_packed_aarch64 as ppa
    name, stop = '_blake3_servil_sme2_packed64', '_blake3_servil_sme2_packed64_end'
    if tail_rem == 0:
        from z3 import Array, BitVecSort, Select
        import induction, lean_spec as spec, sme
        max_groups = ((1 << 63) - 1) // (16 * 64)
        in_arr = Array('in_p64', BitVecSort(64), BitVecSort(8))
        key_b = hybrid.byte_symbols('key', 32)
        key_words = [simplify(w) for w in spec.words(key_b)]
        flags = BitVec('flags', 8)
        f32 = ZeroExt(24, flags)
        bl = BitVecVal(64, 32)
        ctr0 = BitVecVal(0, 64)

        def make_setup(g_bv, concrete_groups=None, svl=16):
            in_sz = 0 if concrete_groups == 0 else (16 * 64 * concrete_groups if concrete_groups else g_bv * 1024)
            out_sz = 0 if concrete_groups == 0 else (16 * 32 * concrete_groups if concrete_groups else g_bv * 512)
            def _empty(o):
                raise arm.Unproved('read from empty region at groups=0')
            regions = {
                'input': arm.Region('input', in_sz, False, _empty if concrete_groups == 0 else (lambda o: Select(in_arr, arm.as_bv(o)))),
                'key': arm.Region('key', 32, False, lambda o: key_b[o]),
                'out': arm.Region('out', out_sz, True, None),
            }
            if concrete_groups is None:
                regions['input'].symbolic_initial = True
            s = hybrid.Setup(p64_img, name, stop, regions)
            s.m.svl = svl
            s.m.x[0] = arm.Ptr('input', 0)
            s.m.x[1] = arm.Ptr('key', 0)
            s.m.x[2] = Concat(BitVec('hi32_x2', 32), ZeroExt(24, flags))
            s.m.x[3] = arm.Ptr('out', 0)
            s.m.x[4] = g_bv
            return s

        s0 = make_setup(BitVecVal(0, 64), concrete_groups=0)
        s0.run_and_check_abi()
        assert not s0.m.regions['out'].bytes and hybrid.same(s0.m.x[0], BitVecVal(16, 64))
        assert not s0.m.streaming and s0.m.za is None

        for bad_svl in (4, 8, 32, 64):
            gs = BitVec(f'g_svl{bad_svl}', 64)
            sb = make_setup(gs, svl=bad_svl)
            sb.m.lengths.add(f'g_svl{bad_svl}')
            sb.m.assumptions.append(ULE(gs, max_groups))
            old = sme.LANES
            sme.LANES = bad_svl
            try:
                sb.run_and_check_abi()
            finally:
                sme.LANES = old
            assert not sb.m.regions['out'].bytes and hybrid.same(sb.m.x[0], BitVecVal(bad_svl, 64))
            assert not sb.m.streaming and sb.m.za is None

        def check_group(endm, kval):
            out = endm.regions['out']
            k_bv = BitVecVal(kval, 64) if isinstance(kval, int) else kval
            keys = set()
            for lane in range(16):
                idx = k_bv * 16 + lane
                raw = [Select(in_arr, idx * 64 + j) for j in range(64)]
                want = spec.compress(key_words, spec.words(raw), ctr0, bl, f32)[:8]
                offs = [arm.key(idx * 32 + j) for j in range(32)]
                keys.update(offs)
                assert all(o in out.bytes for o in offs)
                got = spec.words([out.bytes[o] for o in offs])
                assert all(hybrid.same(got[wi], want[wi]) for wi in range(8))
            assert set(out.bytes) == keys

        s1 = make_setup(BitVecVal(1, 64), concrete_groups=1)
        s1.run_and_check_abi()
        check_group(s1.m, 0)
        assert hybrid.same(s1.m.x[0], BitVecVal(16, 64))
        assert not s1.m.streaming and s1.m.za is None

        from z3 import Lambda, substitute
        g, k = BitVec('len_g', 64), BitVec('len_k', 64)
        sg = make_setup(g)
        sg.m.lengths = {'len_g', 'len_k'}
        sg.m.assumptions = [UGE(g, 2), ULE(g, max_groups)]
        head = tweak_leaf._find_group_head(p64_img, name)
        s0_loop = induction.run_to(sg.m, sg.entry, head)
        assert not s0_loop.regions['out'].bytes, (name, 'wrote output before group loop')
        s1_loop = induction.run_to(induction.snapshot(s0_loop), head, head)
        check_group(s1_loop, 0)
        gen = induction.Generalized(s0_loop, s1_loop, k)
        idx_bv = BitVec('pipe_idx', 64)
        shifted_in = Lambda([idx_bv], Select(in_arr, idx_bv + 1024 * k))
        in_name = in_arr.decl().name()
        if getattr(gen, 'za', None) is not None:
            for tile, rows in enumerate(s0_loop.za):
                for row, values in enumerate(rows):
                    for lane, value in enumerate(values):
                        if in_name in arm.term_symbols(value):
                            gen.za[tile][row][lane] = simplify(substitute(value, (in_arr, shifted_in)))
        for reg, lanes in s0_loop.v.items():
            for lane, value in enumerate(lanes):
                if in_name in arm.term_symbols(value):
                    gen.v[reg][lane] = simplify(substitute(value, (in_arr, shifted_in)))
        bad = induction.mismatches(s0_loop, gen, BitVecVal(0, 64))
        assert not bad, (name, 'initial state differs from loop invariant', bad)

        def check_step(endm, how):
            check_group(endm, k)
            if how == 'return':
                assert arm.holds(endm, g == k + 1), (name, 'exited before last group')
                assert arm.concrete(endm.x[0]) == 16 and not endm.streaming and endm.za is None
                hybrid.check_abi(endm)

        kinds = induction.loop_step(gen, s0_loop, k, list(s0_loop.assumptions) + [ULT(k, g)], head, check_step)
        assert kinds['head'] >= 1 and kinds['return'] >= 1, kinds
        return f'inductive 0..={max_groups} groups + SVL!=16'

    steps1 = ppa.prove_sme2_kernel(p64_img, name, 64, 1, trunc16=False, tweak=False, lpg=16, tail_rem=tail_rem)
    steps2 = ppa.prove_sme2_kernel(p64_img, name, 64, 2, trunc16=False, tweak=False, lpg=16, tail_rem=tail_rem)
    return f'tail_rem={tail_rem}: g1={steps1}, g2={steps2}'
