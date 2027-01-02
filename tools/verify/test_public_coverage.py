"""Tests for the 100% public API formal verification coverage gate (`tools/verify/api/check_public_coverage.py`)."""
from __future__ import annotations

import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

VERIFY = Path(__file__).resolve().parent
API = VERIFY / 'api'
ROOT = VERIFY.parents[1]
if str(API) not in sys.path:
    sys.path.insert(0, str(API))

import check_public_coverage as cpc  # noqa: E402


def _minimal_rustdoc_json() -> dict:
    return {
        'format_version': 61,
        'root': 0,
        'paths': {
            '1': {'crate_id': 0, 'path': ['blake3_servil_core', 'hello'], 'kind': 'function'},
            '2': {'crate_id': 0, 'path': ['blake3_servil_core', 'Widget'], 'kind': 'struct'},
            '3': {'crate_id': 0, 'path': ['blake3_servil_core', 'Prepared'], 'kind': 'trait'},
            '77': {'crate_id': 2, 'path': ['blake3_servil_version', 'BUILD_VERSION'], 'kind': 'constant'},
            '80': {'crate_id': 1, 'path': ['core', 'option', 'Option'], 'kind': 'enum'},
        },
        'index': {
            '0': {'id': 0, 'crate_id': 0, 'name': 'demo', 'attrs': [], 'inner': {'module': {'items': [1, 2, 3, 4, 9, 14]}}},
            '1': {'id': 1, 'crate_id': 0, 'name': 'hello', 'attrs': [], 'inner': {'function': {'has_body': True, 'sig': {'inputs': [], 'output': None}}}},
            '2': {'id': 2, 'crate_id': 0, 'name': 'Widget', 'attrs': [], 'inner': {'struct': {'impls': [5, 7]}}},
            '3': {'id': 3, 'crate_id': 0, 'name': 'Prepared', 'attrs': [], 'inner': {'trait': {'items': [8], 'implementations': [6, 15, 16]}}},
            '4': {'id': 4, 'crate_id': 0, 'name': '__private', 'attrs': [{'other': '#[doc(hidden)]'}], 'inner': {'module': {'items': [10]}}},
            '5': {'id': 5, 'crate_id': 0, 'name': None, 'attrs': [], 'span': {'filename': 'src/convenience.rs'}, 'inner': {'impl': {'trait': None, 'for': {'resolved_path': {'id': 2, 'path': 'Widget'}}, 'items': [11]}}},
            '6': {'id': 6, 'crate_id': 0, 'name': None, 'attrs': [], 'span': {'filename': 'src/block.rs'}, 'inner': {'impl': {'trait': {'id': 3, 'path': 'Prepared'}, 'for': {'slice': {'array': {'len': '16', 'type': {'primitive': 'u8'}}}}, 'items': [12]}}},
            '7': {'id': 7, 'crate_id': 0, 'name': None, 'attrs': [], 'inner': {'impl': {'trait': {'id': 99, 'path': 'Clone'}, 'for': {'resolved_path': {'id': 2, 'path': 'Widget'}}, 'items': [13]}}},
            '8': {'id': 8, 'crate_id': 0, 'name': 'as_batch', 'attrs': [], 'inner': {'function': {'has_body': False, 'sig': {'inputs': [], 'output': None}}}},
            '9': {'id': 9, 'crate_id': 0, 'name': None, 'attrs': [], 'inner': {'use': {'id': 1, 'name': 'hello_alias', 'is_glob': False}}},
            '10': {'id': 10, 'crate_id': 0, 'name': 'hidden_internal', 'attrs': [], 'inner': {'function': {}}},
            '11': {'id': 11, 'crate_id': 0, 'name': 'len', 'attrs': [], 'inner': {'function': {'has_body': True, 'sig': {'inputs': [], 'output': None}}}},
            '12': {'id': 12, 'crate_id': 0, 'name': 'as_batch', 'attrs': [], 'inner': {'function': {'has_body': True, 'sig': {'inputs': [], 'output': None}}}},
            '13': {'id': 13, 'crate_id': 0, 'name': 'clone', 'attrs': [], 'inner': {'function': {'has_body': True, 'sig': {'inputs': [], 'output': None}}}},
            '14': {'id': 14, 'crate_id': 0, 'name': None, 'attrs': [], 'inner': {'use': {'id': 77, 'name': 'BUILD_VERSION', 'is_glob': False}}},
            '15': {'id': 15, 'crate_id': 0, 'name': None, 'attrs': [], 'inner': {'impl': {'trait': {'id': 3, 'path': 'Prepared'}, 'for': {'resolved_path': {'id': 80, 'path': 'Option', 'args': {'angle_bracketed': {'args': [{'type': {'primitive': 'u8'}}], 'constraints': []}}}}, 'items': [12]}}},
            '16': {'id': 16, 'crate_id': 0, 'name': None, 'attrs': [], 'inner': {'impl': {'trait': {'id': 3, 'path': 'Prepared'}, 'for': {'resolved_path': {'id': 80, 'path': 'Option', 'args': {'angle_bracketed': {'args': [{'type': {'primitive': 'u16'}}], 'constraints': []}}}}, 'items': [12]}}},
            '99': {'id': 99, 'crate_id': 1, 'name': 'Clone', 'attrs': [], 'inner': {'trait': {'items': []}}},
        },
    }


def _write_ndjson(path: Path, lines: list[dict]) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text('\n'.join(json.dumps(x) for x in lines) + '\n', encoding='utf-8')


class PublicCoverageGateTests(unittest.TestCase):
    def test_real_repo_passes_100_percent_and_cli_json(self):
        res = cpc.check_all(ROOT)
        self.assertEqual(res['total_public_items'], 92)
        self.assertEqual(res['public_functions_and_methods'], 88)
        self.assertEqual(res['concrete_trait_impls'], 4)
        self.assertEqual(res['coverage_pct'], 100.0)
        self.assertEqual(len(res['by_suite']), 10)
        self.assertFalse(res['rustdoc_json_checked'])
        self.assertFalse(res['kernel_exports_checked'])
        proc = subprocess.run(
            [sys.executable, '-W', 'error', '-I', '-B', str(API / 'check_public_coverage.py'), '--json'],
            cwd=ROOT,
            capture_output=True,
            text=True,
            check=True,
        )
        cli_res = json.loads(proc.stdout)
        self.assertEqual(cli_res, res)
        help_proc = subprocess.run(
            [sys.executable, '-W', 'error', '-I', '-B', str(API / 'check_public_coverage.py'), '--help'],
            cwd=ROOT,
            capture_output=True,
            text=True,
            check=True,
        )
        self.assertIn('--run-rustdoc', help_proc.stdout)

    def test_check_all_rustdoc_json_cli_and_prepare_expanded(self):
        # `_prepare_expanded_for_rustdoc` preserves leading inner attrs before inserting macro stubs.
        prep = cpc._prepare_expanded_for_rustdoc('#![no_std]\n//! doc\npub fn f() {}\n')
        self.assertTrue(prep.startswith('#![feature('))
        self.assertLess(prep.index('#![no_std]'), prep.index('macro_rules! asm'))
        self.assertLess(prep.index('macro_rules! global_asm'), prep.index('pub fn f()'))

        # `check_all` via `--rustdoc-json` rejects missing/stale items and cross-profile path mismatch.
        doc = _minimal_rustdoc_json()
        with tempfile.TemporaryDirectory() as td:
            jpath = Path(td) / 'doc.json'
            jpath.write_text(json.dumps(doc), encoding='utf-8')
            with self.assertRaisesRegex(RuntimeError, r'rustdoc JSON .* public API mismatch'):
                cpc.check_all(ROOT, rustdoc_json=jpath)
            # CLI `--rustdoc-json` exits non-zero on mismatch.
            bad_cli = subprocess.run(
                [sys.executable, '-I', '-B', str(API / 'check_public_coverage.py'), '--rustdoc-json', str(jpath)],
                cwd=ROOT,
                capture_output=True,
                text=True,
            )
            self.assertNotEqual(bad_cli.returncode, 0)

    def test_suite_backing_manifest_and_opacity(self):
        base_item = 'method:OutputReader::position'
        base = cpc.PUBLIC_API_COVERAGE[base_item]
        bad_variants = [
            ('inactive suite', cpc.CoverageEntry('not_a_suite', base.charon_root, base.lean_def, base.lean_symbol, base.claims), r'not scheduled'),
            ('missing root', cpc.CoverageEntry(base.suite, 'crate::OutputReader::missing_fn', 'core_api.OutputReader.missing_fn', 'OutputReader.missing_fn', base.claims), r'not in core_complete START_FROM'),
            ('missing lean_def', cpc.CoverageEntry(base.suite, base.charon_root, 'core_api.OutputReader.nonexistent', base.lean_symbol, base.claims), r'does not correspond'),
            ('missing claim', cpc.CoverageEntry(base.suite, base.charon_root, base.lean_def, base.lean_symbol, ('CoreVerify.nonexistent_claim',)), r'not in core_complete CLAIMS'),
            ('wrong lean_symbol', cpc.CoverageEntry(base.suite, base.charon_root, base.lean_def, 'OutputReader.fill', ('CoreVerify.output_reader_position_exact',)), r'lean_symbol.*does not correspond'),
        ]
        for label, entry, pat in bad_variants:
            with self.subTest(variant=label):
                with self.assertRaisesRegex(RuntimeError, pat):
                    cpc.verify_suite_backing(ROOT, coverage={base_item: entry})

        # Defining-path mismatch against `charon_root` fails closed.
        with self.assertRaisesRegex(RuntimeError, r'defining path .* does not match charon_root'):
            cpc.verify_suite_backing(
                ROOT,
                coverage={base_item: base},
                defining_paths={base_item: 'crate::wrong::OutputReader::position'},
            )

        # AArch64 opacity check reads `block.CUTS`.
        import block as blk_mod
        orig_cuts = blk_mod.CUTS
        try:
            blk_mod.CUTS = list(orig_cuts) + ['initialize']
            with self.assertRaisesRegex(RuntimeError, r'matched by OPAQUE/CUTS'):
                cpc.verify_suite_backing(
                    ROOT,
                    coverage={'fn:initialize': cpc.PUBLIC_API_COVERAGE['fn:initialize']},
                )
        finally:
            blk_mod.CUTS = orig_cuts

        # Charon `_` wildcard opacity + relocated impl container module matching.
        self.assertTrue(cpc._charon_pattern_matches('crate::platform::_::detect', 'crate::platform::Platform::detect'))
        self.assertFalse(cpc._charon_pattern_matches('crate::platform::_::detect', 'crate::OutputReader::position'))
        self.assertTrue(
            cpc._charon_pattern_matches(
                'crate::relocated',
                'crate::OutputReader::position',
                item='method:OutputReader::position',
                impl_mod_paths={'crate::relocated'},
            )
        )
        import core_complete_check as cc_mod
        orig_opaque = cc_mod.OPAQUE
        try:
            cc_mod.OPAQUE = list(orig_opaque) + ['crate::_::position']
            with self.assertRaisesRegex(RuntimeError, r'matched by OPAQUE/CUTS.*crate::_::position'):
                cpc.verify_suite_backing(ROOT, coverage={base_item: base})
        finally:
            cc_mod.OPAQUE = orig_opaque

    def test_rustdoc_json_extractor_positive_and_negative_cases(self):
        self.assertTrue(cpc._is_doc_hidden([{'other': '#[doc(hidden)]'}]))
        self.assertTrue(cpc._is_doc_hidden([{'other': '#[doc(inline, hidden)]'}]))
        self.assertFalse(cpc._is_doc_hidden([{'other': '#[doc(alias = "hidden")]'}]))

        doc = _minimal_rustdoc_json()
        scopes: dict[str, set[str]] = {}
        items = cpc.extract_rustdoc_public_api(doc, impl_scopes_out=scopes)
        self.assertEqual(
            items,
            {
                'fn:hello': 'crate::hello',
                'fn:hello_alias': 'crate::hello',
                'method:Widget::len': 'crate::Widget::len',
                'trait_method:Prepared::as_batch': 'crate::Prepared::as_batch',
                'trait_impl:Prepared::as_batch for [[u8; 16]]': '{impl crate::Prepared for _}',
                'trait_impl:Prepared::as_batch for Option<u8>': '{impl crate::Prepared for _}',
                'trait_impl:Prepared::as_batch for Option<u16>': '{impl crate::Prepared for _}',
            },
        )
        self.assertEqual(scopes['method:Widget::len'], {'crate::convenience'})
        self.assertEqual(scopes['trait_impl:Prepared::as_batch for [[u8; 16]]'], {'crate::block'})

        # External function re-export (`core::mem::take`) surfaces as a callable via `paths`.
        ext_fn = json.loads(json.dumps(doc))
        ext_fn['paths']['88'] = {'crate_id': 3, 'path': ['core', 'mem', 'take'], 'kind': 'function'}
        ext_fn['index']['89'] = {'id': 89, 'crate_id': 0, 'name': None, 'attrs': [], 'inner': {'use': {'id': 88, 'name': 'take', 'is_glob': False}}}
        ext_fn['index']['0']['inner']['module']['items'].append(89)
        self.assertEqual(cpc.extract_rustdoc_public_api(ext_fn)['fn:take'], 'core::mem::take')

        # Reject bool format_version, non-hidden __private, unexpected #[doc(hidden)] module,
        # public type_alias, unknown type encoding, dangling child ID, glob re-exports,
        # missing has_body on free fn, and duplicate impl bindings.
        with self.assertRaises(RuntimeError):
            cpc.extract_rustdoc_public_api(dict(doc, format_version=True))
        bad_priv = json.loads(json.dumps(doc))
        bad_priv['index']['4']['attrs'] = [{'other': '#[doc(alias = "hidden")]'}]
        with self.assertRaisesRegex(RuntimeError, r'__private must be #\[doc\(hidden\)\]'):
            cpc.extract_rustdoc_public_api(bad_priv)
        bad_hidden = json.loads(json.dumps(doc))
        bad_hidden['index']['4']['name'] = 'other_hidden'
        with self.assertRaisesRegex(RuntimeError, r'unexpected #\[doc\(hidden\)\] public module'):
            cpc.extract_rustdoc_public_api(bad_hidden)
        bad_alias = json.loads(json.dumps(doc))
        bad_alias['index']['90'] = {'id': 90, 'crate_id': 0, 'name': 'WidgetAlias', 'attrs': [], 'inner': {'type_alias': {'type': {'resolved_path': {'id': 2, 'path': 'Widget'}}}}}
        bad_alias['index']['0']['inner']['module']['items'].append(90)
        with self.assertRaisesRegex(RuntimeError, r'unmapped public type alias'):
            cpc.extract_rustdoc_public_api(bad_alias)
        bad_ty = json.loads(json.dumps(doc))
        bad_ty['index']['6']['inner']['impl']['for'] = {'exotic_future_type': {}}
        with self.assertRaisesRegex(RuntimeError, r'unsupported rustdoc type encoding'):
            cpc.extract_rustdoc_public_api(bad_ty)
        bad_child = json.loads(json.dumps(doc))
        bad_child['index']['0']['inner']['module']['items'].append(9999)
        with self.assertRaisesRegex(RuntimeError, r'dangling rustdoc module child id'):
            cpc.extract_rustdoc_public_api(bad_child)
        bad_glob = json.loads(json.dumps(doc))
        bad_glob['index']['9']['inner']['use']['is_glob'] = True
        with self.assertRaisesRegex(RuntimeError, r'glob re-export.*is forbidden'):
            cpc.extract_rustdoc_public_api(bad_glob)
        bad_fn_body = json.loads(json.dumps(doc))
        bad_fn_body['index']['1']['inner']['function']['has_body'] = False
        with self.assertRaisesRegex(RuntimeError, r'has_body=False'):
            cpc.extract_rustdoc_public_api(bad_fn_body)
        dup_impl = json.loads(json.dumps(doc))
        dup_impl['index']['18'] = json.loads(json.dumps(dup_impl['index']['6']))
        dup_impl['index']['18']['id'] = 18
        dup_impl['index']['3']['inner']['trait']['implementations'].append(18)
        with self.assertRaisesRegex(RuntimeError, r'duplicate or conflicting public binding'):
            cpc.extract_rustdoc_public_api(dup_impl)

    def test_rustdoc_reachability_gat_and_foreign_impl_checks(self):
        # Unnameable crate_id == 0 type reachable via: (1) struct field, (2) trait GAT generic bound,
        # and (3) foreign-type stdlib trait impl (`impl TryFrom<Widget> for u32 { type Error = Private; }`).
        base = _minimal_rustdoc_json()
        base['paths']['200'] = {'crate_id': 0, 'path': ['blake3_servil_core', 'priv_mod', 'Private'], 'kind': 'struct'}
        base['index']['200'] = {'id': 200, 'crate_id': 0, 'name': 'Private', 'attrs': [], 'inner': {'struct': {'impls': []}}}

        # 1. Public struct field exposing unnameable local type
        f_doc = json.loads(json.dumps(base))
        f_doc['index']['201'] = {'id': 201, 'crate_id': 0, 'name': 'f', 'attrs': [], 'inner': {'struct_field': {'resolved_path': {'id': 200, 'path': 'Private'}}}}
        f_doc['index']['2']['inner']['struct']['kind'] = {'plain': {'fields': [201]}}
        with self.assertRaisesRegex(RuntimeError, r'unnameable local type'):
            cpc.extract_rustdoc_public_api(f_doc)

        # 2. Trait GAT generic bound referencing unnameable local trait
        g_doc = json.loads(json.dumps(base))
        g_doc['paths']['202'] = {'crate_id': 0, 'path': ['blake3_servil_core', 'priv_mod', 'Marker'], 'kind': 'trait'}
        g_doc['index']['202'] = {'id': 202, 'crate_id': 0, 'name': 'Marker', 'attrs': [], 'inner': {'trait': {'items': []}}}
        g_doc['index']['203'] = {
            'id': 203, 'crate_id': 0, 'name': 'Out', 'attrs': [],
            'inner': {'assoc_type': {
                'generics': {'params': [{'name': 'T', 'kind': {'type': {'bounds': [{'trait_bound': {'trait': {'id': 202, 'path': 'Marker'}}}]}}}], 'where_predicates': []},
                'bounds': [], 'type': None,
            }},
        }
        g_doc['index']['3']['inner']['trait']['items'].append(203)
        with self.assertRaisesRegex(RuntimeError, r'unnameable local type'):
            cpc.extract_rustdoc_public_api(g_doc)

        # 3. Foreign-type stdlib trait impl exposing unnameable local Error type
        r_doc = json.loads(json.dumps(base))
        r_doc['index']['204'] = {'id': 204, 'crate_id': 0, 'name': 'Error', 'attrs': [], 'inner': {'assoc_type': {'type': {'resolved_path': {'id': 200, 'path': 'Private'}}, 'bounds': []}}}
        r_doc['index']['205'] = {
            'id': 205, 'crate_id': 0, 'name': None, 'attrs': [],
            'inner': {'impl': {
                'trait': {'id': 99, 'path': 'TryFrom'},
                'for': {'primitive': 'u32'},
                'items': [204],
            }},
        }
        with self.assertRaisesRegex(RuntimeError, r'unnameable local type'):
            cpc.extract_rustdoc_public_api(r_doc)

    def test_expanded_ast_dyn_and_asm_includes_checks(self):
        # 1. Valid `rustc -Z unpretty=ast-tree,expanded` dump: TraitObject inside an Impl's
        # `items: [...]` fn param is allowed, while TraitObject in an Impl header or TyAlias fails closed.
        valid_tree = (
            "Crate {\n"
            "    items: [\n"
            "        Item {\n"
            "            kind: Impl(\n"
            "                Impl {\n"
            "                    self_ty: Ty { kind: Path },\n"
            "                    items: [\n"
            "                        AssocItem {\n"
            "                            kind: Fn(\n"
            "                                Ty {\n"
            "                                    kind: TraitObject(\n"
            "                                    ),\n"
            "                                },\n"
            "                            ),\n"
            "                        },\n"
            "                    ],\n"
            "                },\n"
            "            ),\n"
            "        },\n"
            "    ],\n"
            "}\n"
        )
        cpc._assert_ast_tree_no_dyn_impl(valid_tree, profile='x86_64-unknown-linux-gnu/release')

        bad_trees = [
            ('impl_header_dyn', valid_tree.replace("self_ty: Ty { kind: Path },", "self_ty: Ty {\n                        kind: TraitObject(\n                        ),\n                    },", 1)),
            ('top_ty_alias_dyn', (
                "Crate {\n"
                "    items: [\n"
                "        Item { kind: Impl(\n            Impl {\n                items: [],\n            },\n        ) },\n"
                "        Item {\n"
                "            kind: TyAlias(\n"
                "                TyAlias {\n"
                "                    ty: Some(Ty {\n"
                "                        kind: TraitObject(\n"
                "                        ),\n"
                "                    }),\n"
                "                },\n"
                "            ),\n"
                "        },\n"
                "    ],\n"
                "}\n"
            )),
            ('assoc_ty_alias_dyn', valid_tree.replace(
                "kind: Fn(",
                "kind: Type(\n                            TyAlias {\n                                kind: TraitObject(",
                1,
            )),
            ('nested_impl_in_items_dyn', valid_tree.replace(
                "kind: Fn(",
                "kind: Fn(\n                                Impl {\n                                    self_ty: Ty {\n                                        kind: TraitObject(\n                                        ),\n                                    },\n                                    items: [],\n                                },\n                                (",
                1,
            )),
            ('nested_impl_inside_ty_alias_dyn', (
                "Crate {\n"
                "    items: [\n"
                "        TyAlias {\n"
                "            Impl {\n"
                "                items: [\n"
                "                    kind: TraitObject(\n"
                "                ],\n"
                "            },\n"
                "        },\n"
                "    ],\n"
                "}\n"
            )),
        ]
        for label, tree in bad_trees:
            with self.subTest(ast_case=label):
                with self.assertRaisesRegex(RuntimeError, r'unsupported trait-object'):
                    cpc._assert_ast_tree_no_dyn_impl(tree, profile='x86_64-unknown-linux-gnu/release')

        # Non-Crate output, blank-line-protected scope, truncated AST, and missing canary MUST fail closed.
        with self.assertRaisesRegex(RuntimeError, r'does not start with `Crate \{`'):
            cpc._assert_ast_tree_no_dyn_impl('not an ast tree\n', profile='test/dev')
        with self.assertRaisesRegex(RuntimeError, r'ast-tree canary failed'):
            cpc._assert_ast_tree_no_dyn_impl('Crate {\n    items: [],\n}\n', profile='test/dev')
        with self.assertRaisesRegex(RuntimeError, r'truncated or unclosed'):
            cpc._assert_ast_tree_no_dyn_impl(valid_tree.rstrip().rsplit('\n', 1)[0] + '\n', profile='test/dev')
        blank_inside_impl = valid_tree.replace(
            "self_ty: Ty { kind: Path },",
            "\n                    self_ty: Ty {\n                        kind: TraitObject(\n                        ),\n                    },",
            1,
        )
        with self.assertRaisesRegex(RuntimeError, r'unsupported trait-object'):
            cpc._assert_ast_tree_no_dyn_impl(blank_inside_impl, profile='test/dev')
        # Helper edge cases (`_split_top_level_commas` empty/trailing-comma/arrows, `_strip_generics` whitespace).
        self.assertEqual(cpc._split_top_level_commas(''), [])
        self.assertEqual(cpc._split_top_level_commas('a, '), ['a'])
        self.assertEqual(cpc._split_top_level_commas('fn(A) -> B, C'), ['fn(A) -> B', 'C'])
        self.assertEqual(cpc._strip_generics("Foo <'a>"), 'Foo')

        with tempfile.TemporaryDirectory() as td:
            tdir = Path(td)
            asm_f = tdir / 'x86_64-unknown-linux-gnu' / 'release' / 'build' / 'pkg' / 'out' / 'asm_includes.rs'
            asm_f.parent.mkdir(parents=True)
            asm_f.write_text(
                'core::arch::global_asm!(include_str!(concat!(env!("OUT_DIR"), "/k.s")), options(raw));\n',
                encoding='utf-8',
            )
            cpc._verify_generated_asm_includes(tdir, 'x86_64-unknown-linux-gnu')
            asm_f.write_text('pub fn injected() {}\n', encoding='utf-8')
            with self.assertRaisesRegex(RuntimeError, r'unexpected non-global_asm line'):
                cpc._verify_generated_asm_includes(tdir, 'x86_64-unknown-linux-gnu')

    def test_kernel_export_verification(self):
        entry = cpc.PUBLIC_API_COVERAGE['fn:initialize']
        def_parts = entry.lean_def.split('.')

        def make_ndjson(*, def_kind='def', safety='safe', ref_def=True, fmt_ver='3.1.0'):
            lines = [{'meta': {'exporter': {'name': 'lean4export'}, 'format': {'version': fmt_ver}}}]
            name_ids: dict[tuple[str, ...], int] = {(): 0}
            next_n = 1

            def intern(parts: list[str]) -> int:
                nonlocal next_n
                cur = ()
                for p in parts:
                    nxt = cur + (p,)
                    if nxt not in name_ids:
                        name_ids[nxt] = next_n
                        lines.append({'in': next_n, 'str': {'pre': name_ids[cur], 'str': p}})
                        next_n += 1
                    cur = nxt
                return name_ids[cur]

            did = intern(def_parts)
            tids = [intern(c.split('.')) for c in entry.claims]
            lines.append({'ie': 0, 'sort': 0})
            lines.append({'ie': 1, 'const': {'name': did, 'us': []}})
            decl = {'name': did, 'type': 0, 'levelParams': []}
            if def_kind == 'def':
                decl['value'] = 0
                decl['safety'] = safety
            lines.append({def_kind: decl})
            for tid in tids:
                lines.append({'thm': {'name': tid, 'type': 1 if ref_def else 0, 'value': 0, 'levelParams': []}})
            return lines

        with tempfile.TemporaryDirectory() as td:
            pout = Path(td)
            for prof in ('dev', 'release'):
                _write_ndjson(pout / entry.suite / prof / 'proof.ndjson', make_ndjson())
            cpc._verify_kernel_exports(pout, {'fn:initialize': entry})

            for label, kwargs, pat in [
                ('opaque_def', {'def_kind': 'opaque'}, r'opaque/axiom/non-def'),
                ('axiom_def', {'def_kind': 'axiom'}, r'opaque/axiom/non-def'),
                ('unsafe_def', {'def_kind': 'def', 'safety': 'unsafe'}, r'opaque/axiom/non-def|non-safe'),
                ('unreferenced_def', {'ref_def': False}, r'none of claims .* reference exact kernel'),
                ('wrong_format_version', {'fmt_ver': '2.0.0'}, r'unsupported lean4export'),
            ]:
                with self.subTest(kernel=label):
                    _write_ndjson(pout / entry.suite / 'release' / 'proof.ndjson', make_ndjson(**kwargs))
                    with self.assertRaisesRegex(RuntimeError, pat):
                        cpc._verify_kernel_exports(pout, {'fn:initialize': entry})

            # Strict `certificate.load_kernel_exports` adversarial NDJSON rejection:
            import certificate as cert_mod
            bad_streams = [
                ('unknown_top_tag', [
                    {'meta': {'exporter': {'name': 'lean4export'}, 'format': {'version': '3.1.0'}}},
                    {'bogus': {}},
                ], r'unknown top-level record tag'),
                ('inductive_def_collision', [
                    {'meta': {'exporter': {'name': 'lean4export'}, 'format': {'version': '3.1.0'}}},
                    {'in': 1, 'str': {'pre': 0, 'str': 'Foo'}},
                    {'ie': 0, 'sort': 0},
                    {'inductive': {'types': [{'name': 1}], 'ctors': [], 'recs': []}},
                    {'def': {'name': 1, 'safety': 'safe', 'value': 0}},
                ], r'duplicate or empty declaration'),
                ('multi_key_il_smuggle', [
                    {'meta': {'exporter': {'name': 'lean4export'}, 'format': {'version': '3.1.0'}}},
                    {'in': 1, 'str': {'pre': 0, 'str': 'Foo'}},
                    {'il': 1, 'opaque': {'name': 1, 'type': 0}},
                ], r'malformed `il` record keys'),
                ('multi_key_decl_smuggle', [
                    {'meta': {'exporter': {'name': 'lean4export'}, 'format': {'version': '3.1.0'}}},
                    {'in': 1, 'str': {'pre': 0, 'str': 'Foo'}},
                    {'ie': 0, 'sort': 0},
                    {'def': {'name': 1, 'safety': 'safe', 'value': 0}, 'axiom': {'name': 1, 'type': 0}},
                ], r'malformed multi-key declaration'),
                ('bool_as_int_pre', [
                    {'meta': {'exporter': {'name': 'lean4export'}, 'format': {'version': '3.1.0'}}},
                    {'in': 1, 'str': {'pre': False, 'str': 'Foo'}},
                ], r'malformed str name'),
                ('bool_as_int_const', [
                    {'meta': {'exporter': {'name': 'lean4export'}, 'format': {'version': '3.1.0'}}},
                    {'in': 1, 'str': {'pre': 0, 'str': 'Foo'}},
                    {'ie': 0, 'const': {'name': True}},
                ], r'invalid const name id'),
                ('duplicate_meta', [
                    {'meta': {'exporter': {'name': 'lean4export'}, 'format': {'version': '3.1.0'}}},
                    {'meta': {'exporter': {'name': 'lean4export'}, 'format': {'version': '3.1.0'}}},
                ], r'unknown top-level record tag'),
                ('malformed_payload_runtime_error', [
                    {'meta': {'exporter': {'name': 'lean4export'}, 'format': {'version': '3.1.0'}}},
                    {'in': 1, 'str': []},
                ], r'malformed str name payload'),
            ]
            for blabel, brecs, bpat in bad_streams:
                with self.subTest(bad_ndjson=blabel):
                    bp = pout / f'bad_{blabel}.ndjson'
                    _write_ndjson(bp, brecs)
                    with self.assertRaisesRegex(RuntimeError, bpat):
                        cert_mod.load_kernel_exports(bp)

        # Special kernel branches: delegated `method:throughput::Batch::part` and `trait_method:throughput::Prepared::as_batch`.
        part_entry = cpc.PUBLIC_API_COVERAGE['method:throughput::Batch::part']
        as_part_entry = cpc.PUBLIC_API_COVERAGE['trait_method:throughput::Prepared::as_batch']

        def make_special_ndjson(*, include_part_body_ref=True, omit_one_prepared=False):
            lines = [{'meta': {'exporter': {'name': 'lean4export'}, 'format': {'version': '3.1.0'}}}]
            name_ids: dict[tuple[str, ...], int] = {(): 0}
            next_n = 1

            def intern(parts: tuple[str, ...] | list[str]) -> int:
                nonlocal next_n
                cur = ()
                for p in parts:
                    nxt = cur + (p,)
                    if nxt not in name_ids:
                        name_ids[nxt] = next_n
                        lines.append({'in': next_n, 'str': {'pre': name_ids[cur], 'str': p}})
                        next_n += 1
                    cur = nxt
                return name_ids[cur]

            lines.append({'ie': 0, 'sort': 0})
            part_def = intern(part_entry.lean_def.split('.'))
            deleg_def = intern((cpc._SUITE_LEAN_PREFIX[part_entry.suite],) + tuple(part_entry.lean_symbol.split('.')))
            lines.append({'ie': 1, 'const': {'name': part_def, 'us': []}})
            lines.append({'ie': 2, 'const': {'name': deleg_def, 'us': []}})
            lines.append({'def': {'name': part_def, 'type': 0, 'value': 0, 'safety': 'safe', 'levelParams': []}})
            lines.append({'def': {'name': deleg_def, 'type': 0, 'value': 1 if include_part_body_ref else 0, 'safety': 'safe', 'levelParams': []}})
            for c in part_entry.claims:
                cid = intern(c.split('.'))
                lines.append({'thm': {'name': cid, 'type': 2, 'value': 0, 'levelParams': []}})

            cts = sorted(cpc._PREPARED_AS_PART_CONCRETE_TUPLES)
            if omit_one_prepared:
                cts = [c for c in cts if 'SliceArrayU864' not in c]
            first_ct_expr = 0
            for idx_ct, ct in enumerate(cts):
                ct_id = intern(ct)
                lines.append({'def': {'name': ct_id, 'type': 0, 'value': 0, 'safety': 'safe', 'levelParams': []}})
                if idx_ct == 0:
                    lines.append({'ie': 3, 'const': {'name': ct_id, 'us': []}})
                    first_ct_expr = 3
            for c in as_part_entry.claims:
                cid = intern(c.split('.'))
                lines.append({'thm': {'name': cid, 'type': first_ct_expr, 'value': 0, 'levelParams': []}})
            return lines

        with tempfile.TemporaryDirectory() as td:
            pout = Path(td)
            for sname in {part_entry.suite, as_part_entry.suite}:
                for prof in ('dev', 'release'):
                    _write_ndjson(pout / sname / prof / 'proof.ndjson', make_special_ndjson())
            cpc._verify_kernel_exports(
                pout,
                {
                    'method:throughput::Batch::part': part_entry,
                    'trait_method:throughput::Prepared::as_batch': as_part_entry,
                },
            )
            _write_ndjson(pout / part_entry.suite / 'release' / 'proof.ndjson', make_special_ndjson(include_part_body_ref=False))
            with self.assertRaisesRegex(RuntimeError, r'reference exact kernel'):
                cpc._verify_kernel_exports(pout, {'method:throughput::Batch::part': part_entry})
            _write_ndjson(pout / as_part_entry.suite / 'release' / 'proof.ndjson', make_special_ndjson(omit_one_prepared=True))
            with self.assertRaisesRegex(RuntimeError, r'concrete Prepared impl .* missing as `def`'):
                cpc._verify_kernel_exports(pout, {'trait_method:throughput::Prepared::as_batch': as_part_entry})

    def test_fail_closed_rustdoc_and_cli_guards(self):
        # 1. Fail-closed rustdoc guards.
        # 1a. Empty `paths` table fails closed by default (`require_paths=True`).
        doc_empty_paths = _minimal_rustdoc_json()
        doc_empty_paths['paths'] = {}
        with self.assertRaisesRegex(RuntimeError, r'empty paths table'):
            cpc.extract_rustdoc_public_api(doc_empty_paths)

        # 3b. Missing `sig` on public function or function_pointer fails closed.
        doc_nosig = _minimal_rustdoc_json()
        del doc_nosig['index']['1']['inner']['function']['sig']
        with self.assertRaisesRegex(RuntimeError, r'missing/malformed rustdoc fn sig'):
            cpc.extract_rustdoc_public_api(doc_nosig)
        doc_nofpsig = _minimal_rustdoc_json()
        doc_nofpsig['index']['1']['inner']['function']['sig'] = {
            'inputs': [('f', {'function_pointer': {'sig': None, 'generic_params': []}})],
            'output': None,
        }
        with self.assertRaisesRegex(RuntimeError, r'missing/malformed function_pointer sig'):
            cpc.extract_rustdoc_public_api(doc_nofpsig)

        # 3c. Unknown rustdoc Type variant in a trait impl's `for` type raises RuntimeError (never swallowed by probe).
        doc_badty = _minimal_rustdoc_json()
        doc_badty['index']['200'] = {
            'id': 200, 'crate_id': 0, 'name': None, 'attrs': [],
            'inner': {'impl': {'trait': {'id': 99, 'path': 'Clone'}, 'for': {'future_unknown_variant': {}}, 'items': []}},
        }
        with self.assertRaisesRegex(RuntimeError, r'unsupported rustdoc Type `future_unknown_variant`'):
            cpc.extract_rustdoc_public_api(doc_badty)

        # 3d. Genuinely unnameable local type in a trait impl's `for` type is still cleanly skipped by probe.
        doc_priv_for = _minimal_rustdoc_json()
        doc_priv_for['index']['201'] = {'id': 201, 'crate_id': 0, 'name': 'LocalOnly', 'attrs': [], 'inner': {'struct': {}}}
        doc_priv_for['paths']['201'] = {'crate_id': 0, 'path': ['blake3_servil_core', 'LocalOnly'], 'kind': 'struct'}
        doc_priv_for['index']['202'] = {
            'id': 202, 'crate_id': 0, 'name': None, 'attrs': [],
            'inner': {'impl': {'trait': {'id': 99, 'path': 'Clone'}, 'for': {'resolved_path': {'id': 201, 'path': 'LocalOnly'}}, 'items': []}},
        }
        self.assertIn('fn:hello', cpc.extract_rustdoc_public_api(doc_priv_for))

        # 1e. `_is_doc_hidden` ignores `#[doc(hidden)]` inside string arguments of other attributes.
        self.assertFalse(cpc._is_doc_hidden(['#[deprecated(note = "#[doc(hidden)]")]']))
        self.assertFalse(cpc._is_doc_hidden([{'other': '#[cfg_attr(all(), doc = "#[doc(hidden)]")]'}]))
        self.assertTrue(cpc._is_doc_hidden(['#[doc(inline, hidden)]']))

        # 4. CLI & profile runner fail-closed guards + multi-profile defining-path mismatch.
        with tempfile.TemporaryDirectory() as td:
            jpath = Path(td) / 'doc.json'
            jpath.write_text(json.dumps(_minimal_rustdoc_json()), encoding='utf-8')
            with self.assertRaisesRegex(RuntimeError, r'mutually exclusive'):
                cpc.check_all(ROOT, rustdoc_json=jpath, run_rustdoc=True)

        with mock.patch.object(cpc, 'run_rustdoc_json_profiles', return_value={}):
            with self.assertRaisesRegex(RuntimeError, r'empty rustdoc profile map'):
                cpc.check_all(ROOT, run_rustdoc=True)

        # Multi-profile defining-path mismatch fails closed.
        doc_a = _minimal_rustdoc_json()
        doc_b = _minimal_rustdoc_json()
        doc_b['paths']['1']['path'] = ['blake3_servil_core', 'alt_mod', 'hello']
        cov_keys = set(cpc.extract_rustdoc_public_api(doc_a).keys())
        stub_entry = cpc.PUBLIC_API_COVERAGE['fn:initialize']
        fake_cov = {k: stub_entry for k in cov_keys}
        with mock.patch.object(cpc, 'run_rustdoc_json_profiles', return_value={'prof_a': doc_a, 'prof_b': doc_b}):
            with self.assertRaisesRegex(RuntimeError, r'defining-path mismatch across rustdoc JSON profiles'):
                cpc.check_all(ROOT, run_rustdoc=True, coverage=fake_cov)

        # Env scrubbing in `run_rustdoc_json_profiles` removes all RUSTFLAGS/RUSTDOCFLAGS variants.
        captured_envs: list[dict[str, str]] = []

        class _StopAfterWhich(Exception):
            pass

        def fake_run(cmd, *args, **kwargs):
            captured_envs.append(dict(kwargs.get('env') or {}))
            raise _StopAfterWhich()

        poison = {
            'RUSTFLAGS': '-C opt-level=0',
            'CARGO_ENCODED_RUSTFLAGS': '-C\x1fopt-level=0',
            'CARGO_BUILD_RUSTFLAGS': '--cfg bad_build',
            'CARGO_BUILD_RUSTDOCFLAGS': '--cfg bad_build_doc',
            'RUSTDOCFLAGS': '--cfg bad',
            'CARGO_ENCODED_RUSTDOCFLAGS': '--cfg\x1fbad',
            'CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_RUSTFLAGS': '-C target-cpu=native',
            'CARGO_TARGET_AARCH64_APPLE_DARWIN_RUSTDOCFLAGS': '--cfg bad2',
            'CARGO_PROFILE_DEV_DEBUG_ASSERTIONS': 'false',
            'RUSTC': '/bin/false',
            'RUSTDOC': '/bin/false',
            'RUSTC_WRAPPER': '/bin/false',
            'RUSTC_WORKSPACE_WRAPPER': '/bin/false',
            'CARGO_BUILD_RUSTC': '/bin/false',
        }
        with mock.patch.dict(os.environ, poison, clear=False), mock.patch.object(cpc.subprocess, 'run', side_effect=fake_run):
            with self.assertRaises(_StopAfterWhich):
                cpc.run_rustdoc_json_profiles(ROOT, targets=('aarch64-apple-darwin',))
        self.assertEqual(len(captured_envs), 1)
        for k in poison:
            self.assertNotIn(k, captured_envs[0])


if __name__ == '__main__':
    unittest.main()
