"""Replay terms only, using this local script, Lean and an independently chosen digest.

    python3 -I -B certificate.py proof.ndjson REVIEWED_POLICY.json dev|release

Does NOT run Cargo, Lean elaboration or scripts from the proof's directory.
This checks a particular proof, not its source correspondence or a binary.
"""
from array import array
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
import sys

_API_DIR = str(Path(__file__).resolve().parent)
if _API_DIR not in sys.path:
    sys.path.insert(0, _API_DIR)
import proc

LEAN = '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9'
AXIOMS = {'Classical.choice', 'Quot.sound', 'propext'}


# Additional path policy for the two suites with the full serial caller.
# All suites also require every name in the supplied policy.
PROOF_PATHS = {
    'Entry.derive': ('Entry.equivalent', 'Entry.context', 'Blake3.derive_key'),
    'Entry.equivalent': ('Entry.receiver', 'Entry.hash_with', 'actual_api.Hash.as_bytes', 'Entry.output'),
    'Entry.context': ('Entry.regular', 'Serial.from_platform', 'Serial.route', 'Backend.serial', 'Walk.hash',
                      'actual_api.ContextKey.new', 'Blake3.blake3', 'Blake3.DERIVE_KEY_CONTEXT'),
    'Entry.hash_with': ('Entry.mode', 'OneBlock.load', 'OneBlock.scratch', 'Entry.cold',
                        'actual_api.convenience.hash_with', 'Blake3.DERIVE_KEY_MATERIAL'),
    'Entry.receiver': ('Entry.prepare', 'Entry.mode', 'OneBlock.setup', 'HashAll.hash', 'Backend.serial',
                       'actual_api.throughput.TreeHasher.hash'),
    'Entry.window': ('OneBlock.derive', 'Entry.context', 'actual_api.throughput.Compressor.compress_at',
                     'Blake3.derive_key'),
}
# Require actual use of the publication and compression results. Unused
# theorems about the same operations would also be exportable. Both
# architectures must use the verified programs.
SCHEDULE = ('ChunkProgram.checked', 'ChunkProgram.run_standard', 'ChunkProgram.run', 'ChunkProgram.leading')
# Both families run the same startup code.
STARTUP_PATHS = {
    'Launch.reused': ('Launch.inspected',),
    'Launch.first': ('Launch.inspected', 'Launch.begin_step', 'Launch.record_step', 'Launch.replace'),
    'Launch.concurrent': ('Launch.inspected', 'actual_api.self_test.fail_stop'),
    'Launch.too_early': ('Launch.premature', 'actual_api.convenience.hash'),
    'Launch.long': ('Launch.invoke', 'Launch.first', 'Launch.published', 'Launch.deliver_at', 'Launch.after',
                    'Entry.plain', 'Entry.hash_with', 'Blake3.hash',
                    'actual_api.convenience.hash', 'actual_api.convenience.hash_with'),
}
ARM_PATHS = STARTUP_PATHS | {
    'Launch.short': ('Launch.invoke', 'Launch.first', 'Launch.published',
                     'Serial.plain_short', 'Serial.keyed_short', 'Entry.with_from',
                     'actual_api.convenience.hash', 'actual_api.convenience.hash_with'),
    'Serial.plain_short': ('Serial.short', 'Blake3.hash'),
    'Serial.keyed_short': ('Serial.short', 'Blake3.keyed_hash'),
    'Serial.derive_short': ('Serial.short', 'Entry.context_from', 'Entry.with_from', 'Blake3.derive_key'),
    'Serial.short': ('Serial.local_turn', 'ChunkKernel.ordinary', 'ChunkKernel.calls_iff'),
    'HashAll.one_plain': ('ChunkKernel.unrolled', 'ChunkKernel.one', 'ChunkKernel.calls_iff'),
    'ChunkKernel.calls_iff': ('ChunkProgram.unique', 'ChunkKernel.agreement'),
    'ChunkKernel.agreement': SCHEDULE,
}
STARTUP_CODE_PATHS = {
    'Launch.invoke': tuple('actual_api.' + n for n in (
        'initialize', 'self_test.ensure', 'platform.is_initialized', 'platform.try_begin_init_loop.body',
        'self_test.run_checks', 'self_test.fail_stop', 'platform.Platform.record_loop.body', 'platform.with_platform',
        'core.sync.atomic.AtomicU16Align2U16.compare_exchange_weak', 'Hash.as_bytes')),
    'actual_api.platform.Platform.detect': ('actual_api.platform.not_initialized',
        'actual_api.platform.Platform.from_code', 'actual_api.core.sync.atomic.AtomicU16Align2U16.load'),
}
ARM_CODE_PATHS = STARTUP_CODE_PATHS | {
    'actual_api.convenience.hash': ('actual_api.platform.Platform.detect', 'actual_api.hash_serial_cold'),
}
KERNELS = 'actual_api.tree.PlatformKernels.Insts.Blake3_servil_coreTreeKernels.'
WALK = ('actual_api.hash_serial_on', 'actual_api.tree.hash', 'actual_api.tree.hash_tree',
        'actual_api.tree.root_children', 'actual_api.tree.wide', KERNELS + 'chunk_root', KERNELS + 'parent_root')
CONTEXT = ('actual_api.domain.Domain.from_mode',
           'actual_api.platform.words_from_le_bytes_32')
CODE_PATHS = {
    'Entry.prepare': CONTEXT + ('actual_api.throughput.TreeHasher.new',
                                'actual_api.throughput.TreeHasher.on_this_core'),
    'actual_api.convenience.hash_with': CONTEXT + WALK + (
        'actual_api.Mode.key', 'actual_api.Mode.key_and_flags', 'actual_api.hash_serial_cold',
        'actual_api.core.mem.maybe_uninit.MaybeUninit.write'),
    'actual_api.ContextKey.new': WALK + ('actual_api.core.str.Str.as_bytes', 'actual_api.hash_serial',
                                         'actual_api.hash_serial_from', 'actual_api.DERIVE_KEY_CONTEXT'),
    'actual_api.throughput.TreeHasher.hash': WALK + ('actual_api.throughput.TreeHasher.turn',
                                                    'actual_api.platform.Sme2Turn.impl.platform'),
}


# The Arm startup monitor returns its digest as specification bytes. This
# conversion of one translated `U8` is the only model definition that an
# execution may name, and only there. Its own body is still searched.
RESULT_BYTE = ('Launch.invoke', 'Walk.byte')


def require_paths(names, declarations, bodies, edges, paths, *, code):
    count = 0
    for root, targets in paths.items():
        assert declarations[root] == ('def' if code else 'thm'), root
        missing = set(targets)
        assert missing and root not in missing and len(missing) == len(targets)
        stack = [bodies[root][1]] if code else list(bodies[root])
        seen = {-1}
        while stack and (missing or code):
            i = stack.pop()
            if i in seen:
                continue
            seen.add(i)
            if i >= 0:
                stack.extend(edges[3*i:3*i+3])
                continue
            name = names[-2-i]
            if code:
                # A proof may use C2SP, a witness, or a theorem. An operation
                # must reach its callees without following any theorem bodies.
                if declarations.get(name) != 'def':
                    continue
                assert (root, name) == RESULT_BYTE or not name.startswith(
                    ('Blake3.', 'Walk.', 'ChunkProgram.', 'ChunkKernel.', 'Stream.Chunk.')), (root, name)
                assert name not in ('Entry.output', 'Entry.domainOf', 'OneBlock.exampleHost'), (root, name)
                if root == 'actual_api.throughput.TreeHasher.hash':
                    assert name not in CONTEXT, f'repeated hash calls key setup: {name}'
                stack.append(bodies[name][1])
            else:
                stack.extend(bodies.get(name, ()))
            missing.discard(name)
        assert not missing, f'{root}: missing dependency paths to {sorted(missing)}'
        count += len(targets)
    return count


def is_arm_entry(claims, definitions):
    """Whether the Arm64 entry paths apply."""
    shared = STARTUP_PATHS.keys() | {'Launch.short'}  # includes Launch.long
    return 'ChunkKernel.Calls' in definitions or bool((ARM_PATHS.keys() - shared) & set(claims))


def inspect(path, claims, definitions):
    names = {0: ''}
    declarations = {}
    arm = is_arm_entry(claims, definitions)
    entry = arm or bool(PROOF_PATHS.keys() & set(claims)) or 'Entry.prepare' in definitions
    bodies = {}
    # At most three outgoing expression edges; -1 empty and -2-i name i.
    edges = array('i')

    def add(kind, item):
        name = names[item['name']]
        assert name and name not in declarations
        assert not item.get('isUnsafe', False) and item.get('safety', 'safe') == 'safe', name
        if kind == 'opaque':
            assert name.startswith(('Aeneas.Std.', 'System.Platform.', 'String.Internal.', 'Lean.')), name
        declarations[name] = kind
        if entry and kind in ('def', 'thm', 'opaque', 'types', 'ctors'):
            bodies[name] = (item['type'], item.get('value', -1))

    with path.open('rb') as stream:
        meta = json.loads(next(stream))['meta']
        assert meta['lean'] == {'version': '4.36.0', 'githash': LEAN}
        assert meta['format']['version'] == '3.1.0'
        for line in stream:
            row = json.loads(line)
            if 'in' in row:
                t = row.get('str') or row['num']
                assert row['in'] not in names
                names[row['in']] = (names[t['pre']]+'.'+str(t.get('str', t.get('i')))).lstrip('.')
            elif 'ie' in row:
                if not entry:
                    continue
                assert row.pop('ie') * 3 == len(edges)
                (tag, e), = row.items()
                a = b = c = -1
                if tag == 'app':
                    a, b = e['fn'], e['arg']
                elif tag == 'const':
                    a = -2 - e['name']
                elif tag == 'proj':
                    a, b = e['struct'], -2 - e['typeName']
                elif tag in ('lam', 'forallE', 'letE'):
                    a, b, c = e['type'], e['body'], e.get('value', -1)
                else:
                    assert tag in ('strVal', 'natVal', 'sort', 'bvar'), tag
                edges.extend((a, b, c))
            elif 'il' not in row:
                (kind, item), = row.items()
                if kind == 'inductive':
                    for part in ('types', 'ctors', 'recs'):
                        for declaration in item[part]:
                            add(part, declaration)
                else:
                    assert kind in ('def', 'thm', 'opaque', 'axiom', 'quot')
                    add(kind, item)
    assert {n for n,k in declarations.items() if k == 'axiom'} == AXIOMS
    assert not {'sorryAx', 'Lean.ofReduceBool', 'Lean.ofReduceNat'} & declarations.keys()
    assert claims and definitions, 'require theorem and definition names'
    for n in claims:
        assert declarations.get(n) == 'thm', n
    for n in definitions:
        assert declarations.get(n) == 'def', n
    result = dict(lean=meta['lean'], declarations=len(declarations), axioms=sorted(AXIOMS),
                  claims=list(claims), definitions=sorted(set(definitions)))
    if entry:
        paths, code = PROOF_PATHS.copy(), CODE_PATHS.copy()
        if arm:
            paths.update(ARM_PATHS)
            code.update(ARM_CODE_PATHS)
        assert paths.keys() <= set(claims) and code.keys() <= set(definitions)
        graph = names, declarations, bodies, edges
        result.update(proof_paths=require_paths(*graph, paths, code=False),
                      execution_paths=require_paths(*graph, code, code=True))
    return result


def replay(path, expected, claims, definitions):
    if not __debug__:
        raise SystemExit('require assertions')
    assert path.is_file() and 0 < path.stat().st_size < 512*1024*1024
    assert sha256(path.read_bytes()).hexdigest() == expected, 'wrong proof digest'
    result = inspect(path, claims, definitions)
    tools = Path(os.environ['LEANBIN']).resolve()
    env = os.environ.copy()
    for name in ('LEAN_PATH', 'LEAN_SRC_PATH', 'LEAN_SYSROOT'):
        env.pop(name, None)
    checkers = {}
    for name, limit in (('leanchecker', 120), ('leanchecker-paranoid', 180)):
        tool = tools / name
        msg = proc.check_output_bounded([tool, '--from-export', path.resolve()],
                                        timeout=limit, env=env, stderr=subprocess.STDOUT, text=True)
        assert msg.strip() == 'Lean default kernel accepts the solution', (name, msg[-1000:])
        assert sha256(path.read_bytes()).hexdigest() == expected, 'export changed during replay'
        checkers[name] = sha256(tool.read_bytes()).hexdigest()
    return result | dict(sha256=expected, size=path.stat().st_size, kernel=checkers['leanchecker'], checkers=checkers)


_WRAPPING_OPS = frozenset({
    'wrapping_add', 'wrapping_sub', 'wrapping_mul', 'wrapping_shl', 'wrapping_shr',
})
_MASSERT_NAME = (('str', 'Aeneas'), ('str', 'Std'), ('str', 'massert'))


def _parse_dotted_name(dotted: str) -> tuple[tuple[str, str], ...]:
    """Convert an ordinary dot-separated Lean name string to a structured Name tuple."""
    assert isinstance(dotted, str) and dotted, f'empty dotted name: {dotted!r}'
    parts = dotted.split('.')
    assert all(parts), f'malformed dotted name (empty component): {dotted!r}'
    return tuple(('str', part) for part in parts)


def _format_name(nt: tuple[tuple[str, str | int], ...]) -> str:
    return '.'.join(str(v) for _, v in nt)


def _enc_name(nt: tuple[tuple[str, str | int], ...]) -> bytes:
    return json.dumps(nt, separators=(',', ':')).encode('utf-8')


def _is_wrapping_const(nt: tuple[tuple[str, str | int], ...]) -> bool:
    return (
        len(nt) == 4
        and nt[0] == ('str', 'Aeneas')
        and nt[1] == ('str', 'Std')
        and nt[2][0] == 'str'
        and nt[3][0] == 'str'
        and nt[3][1] in _WRAPPING_OPS
    )


def _load_export_decls(
    path: Path,
    *,
    expected_sha256: str | None = None,
) -> tuple[
    dict[tuple[tuple[str, str | int], ...], tuple[str, str, int, int]],
    dict[tuple[tuple[str, str | int], ...], frozenset[tuple[tuple[str, str | int], ...]]],
]:
    """Load every declaration from a Lean 4 `leanexport` (format 3.1.0) NDJSON export.

    Returns `(decls, direct_deps)` keyed by structured Lean `Name` tuples
    `tuple[('str', s) | ('num', i), ...]`:
      - `decls[name] = (kind, canonical_sha256, massert_count, wrapping_count)`
      - `direct_deps[name] = frozenset` of structured `const` names referenced by
        `name`'s type/value expressions (used for transitive-closure comparison).

    Equivalence contract: two declarations hash identically iff their kind,
    structured name, ordered `levelParams`, semantic metadata (`all`, `safety`,
    inductive/ctor/rec parameters), and kernel expression trees are structurally
    identical modulo alpha-renaming of bound-variable pretty names (`lam`,
    `forallE`, `letE` use de Bruijn indices; `binderInfo` and `nondep` ARE
    included). Lean's `def.hints` (unfolding-order height heuristic, which
    ripples automatically to any unchanged caller of a changed callee) is
    excluded so unchanged callers are not spuriously flagged. Zero Lean source
    lexing is performed.
    """
    raw = Path(path).read_bytes()
    if expected_sha256 is not None:
        assert sha256(raw).hexdigest() == expected_sha256, f'{path}: digest changed after replay'
    lines = raw.splitlines()
    assert lines, f'{path}: empty export'
    meta = json.loads(lines[0])['meta']
    assert meta['lean'] == {'version': '4.36.0', 'githash': LEAN}
    assert meta['format']['version'] == '3.1.0'

    names: dict[int, tuple[tuple[str, str | int], ...]] = {0: ()}
    levels: list[bytes] = [b'zero']
    # Each expr entry is `(digest_bytes, massert_count, wrapping_count, const_name_ids)`.
    exprs: list[tuple[bytes, int, int, frozenset[int]]] = []
    decls: dict[tuple[tuple[str, str | int], ...], tuple[str, str, int, int]] = {}
    direct_deps: dict[tuple[tuple[str, str | int], ...], frozenset[tuple[tuple[str, str | int], ...]]] = {}

    def record(nt, kind: str, digest_hex: str, mc: int, wc: int, dep_ids: frozenset[int]) -> None:
        assert nt and nt not in decls, f'duplicate declaration identity: {nt!r}'
        decls[nt] = (kind, digest_hex, mc, wc)
        direct_deps[nt] = frozenset(names[i] for i in dep_ids)

    def hash_lparams(lps) -> bytes:
        return json.dumps([names[lp] for lp in lps], separators=(',', ':')).encode('utf-8')

    for line in lines[1:]:
        row = json.loads(line)
        if 'in' in row:
            nid = row['in']
            assert nid not in names
            if 'str' in row:
                t = row['str']
                names[nid] = names[t['pre']] + (('str', t['str']),)
            elif 'num' in row:
                t = row['num']
                names[nid] = names[t['pre']] + (('num', t['i']),)
            else:
                raise AssertionError(f'unknown name entry: {row!r}')
        elif 'il' in row:
            idx = row.pop('il')
            assert idx == len(levels), (idx, len(levels))
            (tag, lv), = row.items()
            if tag == 'succ':
                levels.append(sha256(b'succ:' + levels[lv]).digest())
            elif tag in ('max', 'imax'):
                levels.append(sha256(tag.encode('ascii') + b':' + levels[lv[0]] + levels[lv[1]]).digest())
            elif tag == 'param':
                levels.append(sha256(b'param:' + _enc_name(names[lv])).digest())
            else:
                raise AssertionError(f'unknown level tag: {tag}')
        elif 'ie' in row:
            idx = row.pop('ie')
            assert idx == len(exprs), (idx, len(exprs))
            (tag, e), = row.items()
            h = sha256()
            h.update(tag.encode('ascii') + b':')
            mc = wc = 0
            deps: frozenset[int] = frozenset()
            if tag == 'const':
                cid = e['name']
                cnt = names[cid]
                h.update(_enc_name(cnt))
                us = e['us']
                h.update(f':{len(us)}:'.encode('ascii'))
                for u in us:
                    h.update(levels[u])
                mc = int(cnt == _MASSERT_NAME)
                wc = int(_is_wrapping_const(cnt))
                deps = frozenset((cid,))
            elif tag == 'app':
                fd, fm, fw, fdep = exprs[e['fn']]
                ad, am, aw, adep = exprs[e['arg']]
                h.update(fd + ad)
                mc, wc, deps = fm + am, fw + aw, fdep | adep
            elif tag in ('lam', 'forallE'):
                td, tm, tw, tdep = exprs[e['type']]
                bd, bm, bw, bdep = exprs[e['body']]
                bi = e['binderInfo']
                h.update(json.dumps(bi, separators=(',', ':')).encode('utf-8') + b':' + td + bd)
                mc, wc, deps = tm + bm, tw + bw, tdep | bdep
            elif tag == 'letE':
                td, tm, tw, tdep = exprs[e['type']]
                vd, vm, vw, vdep = exprs[e['value']]
                bd, bm, bw, bdep = exprs[e['body']]
                nondep = e['nondep']
                assert isinstance(nondep, bool), nondep
                h.update((b'1' if nondep else b'0') + td + vd + bd)
                mc, wc, deps = tm + vm + bm, tw + vw + bw, tdep | vdep | bdep
            elif tag == 'proj':
                sd, sm, sw, sdep = exprs[e['struct']]
                tnt = names[e['typeName']]
                h.update(_enc_name(tnt) + f":{e['idx']}:".encode('ascii') + sd)
                mc, wc, deps = sm, sw, sdep | frozenset((e['typeName'],))
            elif tag == 'sort':
                h.update(levels[e])
            elif tag == 'bvar':
                h.update(str(e).encode('ascii'))
            elif tag in ('natVal', 'strVal'):
                h.update(json.dumps(e, separators=(',', ':')).encode('utf-8'))
            else:
                raise AssertionError(f'unknown expr tag: {tag}')
            exprs.append((h.digest(), mc, wc, deps))
        else:
            (kind, item), = row.items()
            if kind == 'def':
                nt = names[item['name']]
                td, _, _, tdep = exprs[item['type']]
                vd, vm, vw, vdep = exprs[item['value']]
                h = sha256(b'def:' + _enc_name(nt) + hash_lparams(item['levelParams']))
                meta_d = {
                    'all': [names[x] for x in item.get('all', ())],
                    'safety': item.get('safety'),
                }
                h.update(json.dumps(meta_d, sort_keys=True, separators=(',', ':')).encode('utf-8'))
                h.update(td + vd)
                record(nt, 'def', h.hexdigest(), vm, vw, tdep | vdep)
            elif kind == 'inductive':
                for part in ('types', 'ctors', 'recs'):
                    for d in item[part]:
                        nt = names[d['name']]
                        td, _, _, tdep = exprs[d['type']]
                        dep = set(tdep)
                        h = sha256(f'inductive.{part}:'.encode('ascii') + _enc_name(nt) + hash_lparams(d['levelParams']))
                        norm = {}
                        for k, v in sorted(d.items()):
                            if k in ('name', 'levelParams', 'type'):
                                continue
                            if k in ('all', 'ctors'):
                                norm[k] = [names[x] for x in v]
                            elif k == 'induct':
                                norm[k] = names[v]
                            elif k == 'rules':
                                rlist = []
                                for r in v:
                                    rd, _, _, rdep = exprs[r['rhs']]
                                    dep.update(rdep)
                                    rlist.append({'ctor': names[r['ctor']], 'nfields': r['nfields'], 'rhs': rd.hex()})
                                norm[k] = rlist
                            else:
                                norm[k] = v
                        h.update(json.dumps(norm, sort_keys=True, separators=(',', ':')).encode('utf-8'))
                        h.update(td)
                        record(nt, f'inductive.{part}', h.hexdigest(), 0, 0, frozenset(dep))
            elif kind in ('thm', 'opaque', 'axiom', 'quot'):
                nt = names[item['name']]
                td, _, _, tdep = exprs[item['type']]
                dep = set(tdep)
                h = sha256(f'{kind}:'.encode('ascii') + _enc_name(nt) + hash_lparams(item.get('levelParams', ())))
                norm = {}
                for k, v in sorted(item.items()):
                    if k in ('name', 'levelParams', 'type'):
                        continue
                    if k == 'value':
                        vd, _, _, vdep = exprs[v]
                        dep.update(vdep)
                        norm['value'] = vd.hex()
                    elif k == 'all':
                        norm['all'] = [names[x] for x in v]
                    else:
                        norm[k] = v
                h.update(json.dumps(norm, sort_keys=True, separators=(',', ':')).encode('utf-8'))
                h.update(td)
                record(nt, kind, h.hexdigest(), 0, 0, frozenset(dep))
            else:
                raise AssertionError(f'unknown declaration kind: {kind}')
    return decls, direct_deps


def _is_expected_def_aux_thm(
    nt: tuple[tuple[str, str | int], ...],
    kind: str,
    expected_set: set[tuple[tuple[str, str], ...]],
) -> bool:
    """True iff `nt` is a Lean-elaborated auxiliary theorem (`eq_def`, `eq_<n>`,
    `_proof_<n>`) nested directly under an explicitly allowlisted changed `def`."""
    if kind != 'thm' or len(nt) < 2 or nt[:-1] not in expected_set:
        return False
    tag, leaf = nt[-1]
    if tag != 'str' or not isinstance(leaf, str):
        return False
    return (
        leaf == 'eq_def'
        or (leaf.startswith('_proof_') and leaf[7:].isascii() and leaf[7:].isdigit())
        or (leaf.startswith('eq_') and leaf[3:].isascii() and leaf[3:].isdigit())
    )


def profile_delta(
    dev_ndjson: Path,
    rel_ndjson: Path,
    namespace: str,
    definitions,
    *,
    expected_changed,
    expected_massert_delta: dict[str, int] | None = None,
    require_dev_zero_wrapping: bool = True,
    dev_sha256: str | None = None,
    rel_sha256: str | None = None,
) -> dict:
    """Compare `dev` and `release` Lean 4 kernel certificates on exported ASTs.

    Verifies directly on the replay-verified `proof.ndjson` exports (zero Lean
    source lexing):
    - exact SHA-256 binding when `dev_sha256`/`rel_sha256` are supplied,
    - identical exported declaration inventories under `namespace` (all kinds:
      `def`, `inductive.*`, `opaque`, `axiom`, `thm`, `quot`), with every
      required `definitions` entry present as a `def`,
    - every non-`def` declaration under `namespace` is alpha-structurally
      identical across `dev` and `release`,
    - every `def` under `namespace` outside `expected_changed` AND every
      declaration in its transitive dependency closure (across the full export)
      is alpha-structurally identical across `dev` and `release`,
    - every `def` in `expected_changed` actually differs between `dev` and
      `release`,
    - resolved `Aeneas.Std.*.wrapping_*` kernel constant occurrences prove
      `release` compiled with wrapping arithmetic (`dev=0, rel>0` when
      `require_dev_zero_wrapping=True`, else `rel > dev`), and
    - per-definition `Aeneas.Std.massert` occurrences match
      `expected_massert_delta` (unknown keys rejected).
    """
    dev_decls, dev_deps = _load_export_decls(dev_ndjson, expected_sha256=dev_sha256)
    rel_decls, rel_deps = _load_export_decls(rel_ndjson, expected_sha256=rel_sha256)

    ns_head = ('str', namespace)
    dev_ns = {nt: v for nt, v in dev_decls.items() if nt and nt[0] == ns_head}
    rel_ns = {nt: v for nt, v in rel_decls.items() if nt and nt[0] == ns_head}

    dev_defs = {nt: v for nt, v in dev_ns.items() if v[0] == 'def'}
    rel_defs = {nt: v for nt, v in rel_ns.items() if v[0] == 'def'}
    assert set(dev_defs) == set(rel_defs), f'namespace declaration inventory mismatch (def): {sorted(set(dev_defs) ^ set(rel_defs))}'

    req_defs = {_parse_dotted_name(d) for d in definitions}
    missing = sorted(_format_name(nt) for nt in (req_defs - set(dev_defs)))
    assert not missing, f'definitions missing from {namespace} export: {missing}'

    def norm_ns(d: str) -> tuple[tuple[str, str], ...]:
        nt = _parse_dotted_name(d)
        return nt if nt and nt[0] == ns_head else (ns_head,) + nt

    expected_set = {norm_ns(d) for d in expected_changed}
    unknown_exp = sorted(_format_name(nt) for nt in (expected_set - set(dev_defs)))
    assert not unknown_exp, f'expected_changed names not in {namespace} defs: {unknown_exp}'

    # Every declaration under `namespace` must match in inventory and kind across dev and
    # release, except Lean-elaborated auxiliary theorems (`_proof_<n>`, `eq_def`, `eq_<n>`)
    # directly nested under an explicitly allowlisted changed `def`.
    dev_only = [nt for nt in set(dev_ns) - set(rel_ns) if not _is_expected_def_aux_thm(nt, dev_ns[nt][0], expected_set)]
    rel_only = [nt for nt in set(rel_ns) - set(dev_ns) if not _is_expected_def_aux_thm(nt, rel_ns[nt][0], expected_set)]
    assert not dev_only and not rel_only, (
        f'namespace declaration inventory mismatch: {sorted(dev_only + rel_only)}'
    )

    # Every non-def declaration under `namespace` (other than auxiliary `thm`s under
    # allowlisted changed `def`s) must be alpha-structurally identical across dev and release.
    for nt, dv in dev_ns.items():
        if dv[0] != 'def':
            if _is_expected_def_aux_thm(nt, dv[0], expected_set):
                if nt in rel_ns:
                    assert _is_expected_def_aux_thm(nt, rel_ns[nt][0], expected_set), (
                        f'unexpected non-def kind mismatch in {_format_name(nt)}: dev={dv[0]}, rel={rel_ns[nt][0]}'
                    )
                continue
            rv = rel_ns[nt]
            assert dv[0] == rv[0] and dv[1] == rv[1], f'unexpected non-def delta in {_format_name(nt)} ({dv[0]})'

    changed = {nt for nt in dev_defs if dev_defs[nt][1] != rel_defs[nt][1]}
    assert changed == expected_set, (
        f'unexpected dev/release delta defs: '
        f'{sorted(_format_name(n) for n in changed)} != {sorted(_format_name(n) for n in expected_set)}'
    )

    # Transitive closure check: every declaration outside `expected_set` reachable from any
    # unchanged namespace `def` must exist in both exports with identical alpha-structural fingerprint.
    seen: set[tuple[tuple[str, str | int], ...]] = set()
    stack = [nt for nt in dev_defs if nt not in expected_set]
    while stack:
        cur = stack.pop()
        if cur in seen or cur in expected_set:
            continue
        seen.add(cur)
        assert cur in dev_decls and cur in rel_decls, f'transitive dependency missing: {_format_name(cur)}'
        dk, dh, _, _ = dev_decls[cur]
        rk, rh, _, _ = rel_decls[cur]
        assert dk == rk and dh == rh, f'transitive dependency changed between dev and release: {_format_name(cur)}'
        stack.extend(dev_deps.get(cur, ()))

    dw = sum(v[3] for v in dev_defs.values())
    rw = sum(v[3] for v in rel_defs.values())
    if require_dev_zero_wrapping:
        assert dw == 0 and rw > 0, f'wrapping op check failed: dev={dw}, release={rw}'
    else:
        assert rw > dw, f'wrapping op check failed: dev={dw}, release={rw}'

    exp_m: dict[tuple[tuple[str, str], ...], int] = {}
    for k, v in (expected_massert_delta or {}).items():
        nnt = norm_ns(k)
        assert nnt not in exp_m, f'duplicate normalized expected_massert_delta key: {_format_name(nnt)}'
        exp_m[nnt] = v
    unknown_m = sorted(_format_name(nt) for nt in (set(exp_m) - set(dev_defs)))
    assert not unknown_m, f'unknown expected_massert_delta keys: {unknown_m}'
    for nt in sorted(dev_defs):
        dm_i, rm_i = dev_defs[nt][2], rel_defs[nt][2]
        want_drop = exp_m.get(nt, 0)
        assert dm_i - rm_i == want_drop, (
            f'unexpected massert delta in {_format_name(nt)}: dev={dm_i}, release={rm_i} (expected drop {want_drop})'
        )
    dm = sum(v[2] for v in dev_defs.values())
    rm = sum(v[2] for v in rel_defs.values())
    return {
        'total_defs': len(dev_defs),
        'changed_defs': sorted(_format_name(nt[1:]) for nt in changed),
        'dev_massert': dm,
        'release_massert': rm,
        'dev_wrapping_ops': dw,
        'release_wrapping_ops': rw,
    }


def load_kernel_exports(
    path: Path,
) -> tuple[dict[tuple[str | int, ...], frozenset[tuple[str | int, ...]]], dict[tuple[str | int, ...], frozenset[tuple[str | int, ...]]]]:
    """Read a `lean4export` 3.1.0 NDJSON stream and return `(defs, thms)` mapping
    exact structured Lean name tuples (`tuple[str | int, ...]`, never `'.'.join`) to:
    - `defs[nm]`: constants referenced in a `safety == 'safe'` `def`'s value `Expr`,
    - `thms[nm]`: constants referenced in a `thm`'s type `Expr`.
    Raises `RuntimeError` on malformed metadata, unknown/multi-key tags, `bool`-as-`int`
    IDs, duplicate declarations (across `def`/`thm`/`opaque`/`axiom`/`inductive`/`quot`),
    non-safe `def`s, or dangling indices.
    """
    names: dict[int, tuple[str | int, ...]] = {0: ()}
    expr_consts: dict[int, frozenset[int]] = {}
    defs: dict[tuple[str | int, ...], frozenset[tuple[str | int, ...]]] = {}
    thms: dict[tuple[str | int, ...], frozenset[tuple[str | int, ...]]] = {}
    seen_decls: set[tuple[str | int, ...]] = set()
    saw_meta = False

    def req(cond: bool, msg: str) -> None:
        if not cond:
            raise RuntimeError(f'load_kernel_exports: {msg}')

    def req_dict(obj: object, label: str, lineno: int) -> dict:
        req(isinstance(obj, dict), f'malformed {label} payload at {path}:{lineno}')
        return obj  # type: ignore[return-value]

    def req_name_id(obj: object, label: str, lineno: int) -> int:
        req(type(obj) is int and obj in names, f'invalid {label} name id `{obj!r}` at {path}:{lineno}')
        return obj  # type: ignore[return-value]

    def req_expr_id(obj: object, label: str, lineno: int) -> int:
        req(type(obj) is int and obj in expr_consts, f'invalid {label} expr id `{obj!r}` at {path}:{lineno}')
        return obj  # type: ignore[return-value]

    def reg_decl(nid: object, label: str, lineno: int) -> tuple[str | int, ...]:
        i = req_name_id(nid, label, lineno)
        nm = names[i]
        req(bool(nm) and nm not in seen_decls, f'duplicate or empty declaration `{nm!r}` at {path}:{lineno}')
        seen_decls.add(nm)
        return nm

    with Path(path).open('r', encoding='utf-8') as fh:
        for lineno, raw in enumerate(fh, 1):
            line = raw.strip()
            if not line:
                continue
            try:
                rec = json.loads(line)
            except json.JSONDecodeError as exc:
                raise RuntimeError(f'load_kernel_exports: invalid JSON at {path}:{lineno}: {exc}') from exc
            req(isinstance(rec, dict) and bool(rec), f'malformed NDJSON record at {path}:{lineno}')

            if not saw_meta:
                req(len(rec) == 1 and 'meta' in rec, f'first record must be unique `meta` header at {path}:{lineno}')
                meta = req_dict(rec['meta'], 'meta', lineno)
                exp, fmt = meta.get('exporter'), meta.get('format')
                req(
                    isinstance(exp, dict) and exp.get('name') == 'lean4export',
                    f'unexpected lean4export exporter metadata {exp!r} in {path}',
                )
                req(
                    isinstance(fmt, dict) and fmt.get('version') == '3.1.0',
                    f'unsupported lean4export format version {fmt!r} in {path} (expected 3.1.0)',
                )
                saw_meta = True
                continue

            if 'in' in rec:
                req(len(rec) == 2, f'malformed `in` record keys {sorted(rec)!r} at {path}:{lineno}')
                idx = rec['in']
                req(type(idx) is int and idx > 0 and idx not in names, f'invalid name index `{idx!r}` at {path}:{lineno}')
                if 'str' in rec:
                    srec = req_dict(rec['str'], 'str name', lineno)
                    pre, seg = srec.get('pre'), srec.get('str')
                    req(type(pre) is int and pre in names and type(seg) is str, f'malformed str name at {path}:{lineno}')
                    names[idx] = names[pre] + (seg,)
                elif 'num' in rec:
                    nrec = req_dict(rec['num'], 'num name', lineno)
                    pre, seg = nrec.get('pre'), nrec.get('i')
                    req(type(pre) is int and pre in names and type(seg) is int, f'malformed num name at {path}:{lineno}')
                    names[idx] = names[pre] + (seg,)
                else:
                    raise RuntimeError(f'load_kernel_exports: unknown name record {sorted(rec)!r} at {path}:{lineno}')
            elif 'il' in rec:
                req(
                    len(rec) == 2 and any(k in rec for k in ('succ', 'max', 'imax', 'param')),
                    f'malformed `il` record keys {sorted(rec)!r} at {path}:{lineno}',
                )
                req(type(rec['il']) is int and rec['il'] >= 0, f'invalid level index `{rec["il"]!r}` at {path}:{lineno}')
            elif 'ie' in rec:
                req(len(rec) == 2, f'malformed `ie` record keys {sorted(rec)!r} at {path}:{lineno}')
                ie = rec['ie']
                req(type(ie) is int and ie >= 0 and ie not in expr_consts, f'invalid expr index `{ie!r}` at {path}:{lineno}')
                if 'const' in rec:
                    c = req_dict(rec['const'], 'const', lineno)
                    cid = req_name_id(c.get('name'), 'const', lineno)
                    expr_consts[ie] = frozenset((cid,))
                elif 'app' in rec:
                    a = req_dict(rec['app'], 'app', lineno)
                    expr_consts[ie] = expr_consts[req_expr_id(a.get('fn'), 'app.fn', lineno)] | expr_consts[req_expr_id(a.get('arg'), 'app.arg', lineno)]
                elif 'forallE' in rec or 'lam' in rec:
                    k = 'forallE' if 'forallE' in rec else 'lam'
                    b = req_dict(rec[k], k, lineno)
                    expr_consts[ie] = expr_consts[req_expr_id(b.get('type'), f'{k}.type', lineno)] | expr_consts[req_expr_id(b.get('body'), f'{k}.body', lineno)]
                elif 'letE' in rec:
                    b = req_dict(rec['letE'], 'letE', lineno)
                    expr_consts[ie] = (
                        expr_consts[req_expr_id(b.get('type'), 'letE.type', lineno)]
                        | expr_consts[req_expr_id(b.get('value'), 'letE.value', lineno)]
                        | expr_consts[req_expr_id(b.get('body'), 'letE.body', lineno)]
                    )
                elif 'proj' in rec:
                    p = req_dict(rec['proj'], 'proj', lineno)
                    tid = req_name_id(p.get('typeName'), 'proj.typeName', lineno)
                    sid = req_expr_id(p.get('struct'), 'proj.struct', lineno)
                    expr_consts[ie] = expr_consts[sid] | frozenset((tid,))
                elif any(k in rec for k in ('bvar', 'sort', 'natVal', 'strVal')):
                    expr_consts[ie] = frozenset()
                else:
                    raise RuntimeError(f'load_kernel_exports: unknown expr record {sorted(rec)!r} at {path}:{lineno}')
            else:
                req(len(rec) == 1, f'malformed multi-key declaration record {sorted(rec)!r} at {path}:{lineno}')
                (tag, payload), = rec.items()
                if tag in ('def', 'thm', 'opaque', 'axiom'):
                    d = req_dict(payload, tag, lineno)
                    nm = reg_decl(d.get('name'), tag, lineno)
                    if tag == 'def':
                        req(d.get('safety') == 'safe', f'non-safe def `{nm!r}` (safety={d.get("safety")!r}) in {path}')
                        val_ie = req_expr_id(d.get('value'), f'def `{nm!r}` value', lineno)
                        defs[nm] = frozenset(names[cid] for cid in expr_consts[val_ie])
                    elif tag == 'thm':
                        ty_ie = req_expr_id(d.get('type'), f'thm `{nm!r}` type', lineno)
                        thms[nm] = frozenset(names[cid] for cid in expr_consts[ty_ie])
                elif tag == 'inductive':
                    ind = req_dict(payload, 'inductive', lineno)
                    for part in ('types', 'ctors', 'recs'):
                        items = ind.get(part)
                        req(isinstance(items, list), f'malformed inductive.{part} at {path}:{lineno}')
                        for entry in items:
                            ed = req_dict(entry, f'inductive.{part}', lineno)
                            reg_decl(ed.get('name'), f'inductive.{part}', lineno)
                elif tag == 'quot':
                    qd = req_dict(payload, 'quot', lineno)
                    reg_decl(qd.get('name'), 'quot', lineno)
                else:
                    raise RuntimeError(f'load_kernel_exports: unknown top-level record tag `{tag}` at {path}:{lineno}')
    req(saw_meta, f'missing meta header in {path}')
    return defs, thms


def fix_nonzero_trait(types_text: str, funs_text: str) -> tuple[str, str]:
    """Disambiguate Aeneas 0.1.341's duplicate `markerCopyInst` field emitted
    for stdlib `core::num::nonzero::ZeroablePrimitive` (two `Copy` supertraits).
    Strictly exact-match and reversible."""
    t_old = (
        '  markerCopyInst : core.marker.Copy Self\n'
        '  markerCopyInst : core.marker.Copy Self_NonZeroInner\n'
    )
    t_new = (
        '  markerCopyInst : core.marker.Copy Self\n'
        '  innerCopyInst : core.marker.Copy Self_NonZeroInner\n'
    )
    f_old = (
        '  markerCopyInst := core.marker.CopyU64\n'
        '  markerCopyInst := core.num.niche_types.NonZeroU64Inner.Insts.CoreMarkerCopy\n'
    )
    f_new = (
        '  markerCopyInst := core.marker.CopyU64\n'
        '  innerCopyInst := core.num.niche_types.NonZeroU64Inner.Insts.CoreMarkerCopy\n'
    )
    if t_old in types_text:
        if types_text.count(t_old) != 1 or t_new in types_text:
            raise RuntimeError('fix_nonzero_trait: unexpected ZeroablePrimitive layout in Types.lean')
        types_new = types_text.replace(t_old, t_new, 1)
        if types_new.replace(t_new, t_old, 1) != types_text:
            raise RuntimeError('fix_nonzero_trait: Types.lean transform not reversible')
        types_text = types_new
    if f_old in funs_text:
        if funs_text.count(f_old) != 1 or f_new in funs_text:
            raise RuntimeError('fix_nonzero_trait: unexpected ZeroablePrimitive impl in Funs.lean')
        funs_new = funs_text.replace(f_old, f_new, 1)
        if funs_new.replace(f_new, f_old, 1) != funs_text:
            raise RuntimeError('fix_nonzero_trait: Funs.lean transform not reversible')
        funs_text = funs_new
    if 'core.num.nonzero.NonZero.new' in funs_text:
        nz_guarded = (
            'def throughput.nonzero_u64\n'
            '  (v : Std.U64) :\n'
            '  Result (core.num.nonzero.NonZero Std.U64\n'
            '    core.num.niche_types.NonZeroU64Inner)\n'
            '  := do\n'
            '  massert (v != 0#u64)\n'
            '  let o ←\n'
            '    core.num.nonzero.NonZero.new\n'
            '      U64.Insts.CoreNumNonzeroZeroablePrimitiveNonZeroU64Inner v\n'
        )
        if funs_text.count('core.num.nonzero.NonZero.new') != 1 or funs_text.count(nz_guarded) != 1:
            raise RuntimeError('fix_nonzero_trait: NonZero.new must appear solely inside guarded throughput.nonzero_u64')
    return types_text, funs_text


def from_policy(path, policy, profile):
    """Exact export and required declarations from the user's reviewed policy.

    The digest commits to the types, bodies and their dependencies as well
    as the names. A new export needs a new review even if all names match.
    """
    if not __debug__:
        sys.exit('require assertions')
    assert policy['format'] == 1 and set(policy['axioms']) == AXIOMS
    assert set(policy['exports']) == {'dev', 'release'}
    assert policy['exports']['dev']['sha256'] != policy['exports']['release']['sha256']
    selected = policy['exports'][profile]
    assert path.stat().st_size == selected['size']
    return replay(path, selected['sha256'], policy['claims'], policy['definitions'])


if __name__ == '__main__':
    if len(sys.argv) != 4 or sys.argv[3] not in ('dev','release'):
        sys.exit(__doc__)
    result = from_policy(Path(sys.argv[1]), json.loads(Path(sys.argv[2]).read_bytes()), sys.argv[3])
    print('Accepted Lean terms only:', result['sha256'], result['claims'])
