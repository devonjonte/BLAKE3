#!/usr/bin/env python3
"""Unit tests for tools/stack_budget.py."""

import json
from pathlib import Path
import unittest

import stack_budget


def _make_entries(items: list[tuple[int, str]]) -> str:
    return json.dumps([
        {
            "FileSummary": {"File": "probe"},
            "StackSizes": [
                {"Entry": {"Functions": [sym], "Size": sz}} for sz, sym in items
            ],
        }
    ])


class StackBudgetTests(unittest.TestCase):
    def test_parses_json_and_passes_under_caps(self) -> None:
        sample = _make_entries([
            (0x2000, "blake3_servil_core::tree::hash_tree"),
            (0x1000, "<blake3_servil_core::incremental::Hasher>::finalize (.llvm.11097525931525558011)"),
            (0x800, "blake3_servil_multithreaded::lanes::run_work"),
            (0x400, "b3sum::main"),
        ])
        entries = stack_budget.parse_llvm_readobj_stack_sizes_json(sample)
        self.assertEqual(len(entries), 4)
        max_by_bucket, violations, budgeted = stack_budget.check_entries(entries)
        self.assertEqual(violations, [])
        self.assertEqual(budgeted, 3)
        self.assertEqual(max_by_bucket["core"][0], 0x2000)
        self.assertEqual(max_by_bucket["core::Hasher"][0], 0x1000)
        self.assertEqual(max_by_bucket["threads"][0], 0x800)

    def test_fails_when_threads_exceeds_16k(self) -> None:
        sample = _make_entries([(0x4001, "blake3_servil_multithreaded::lanes::too_big")])
        entries = stack_budget.parse_llvm_readobj_stack_sizes_json(sample)
        _, violations, _ = stack_budget.check_entries(entries)
        self.assertEqual(len(violations), 1)
        self.assertIn("threads:", violations[0])
        self.assertIn("16385 B > 16384 B", violations[0])

    def test_fails_when_hasher_non_update_methods_or_nested_closures_exceed_32k(self) -> None:
        for sym in (
            "<blake3_servil_core::incremental::Hasher>::finalize (.llvm.11097525931525558011)",
            "<blake3_servil_core::incremental::Hasher>::finalize_xof.cold",
            "<blake3_servil_core::incremental::Hasher>::finalize::{closure#0}",
            "<&mut blake3_servil_core::incremental::Hasher as std::io::Write>::flush",
            "core::ops::function::FnOnce::call_once::<<blake3_servil_core::incremental::Hasher>::finalize::{closure#0}, ()>",
            "<&mut <blake3_servil_core::incremental::Hasher>::finalize::{closure#0} as core::ops::function::FnMut<()>>::call_mut",
            "blake3_servil_core::convenience::Hasher::finalize::h0000000000000000 (.cold)",
            "blake3_servil_core::incremental::Hasher::finalize::{{closure}}::h0123456789abcdef",
            "blake3_servil_core::convenience::Hasher::finalize",
            "blake3_servil_core::convenience::Hasher::finalize_xof",
        ):
            _, violations, _ = stack_budget.check_entries([(32 * 1024 + 8, sym)])
            self.assertEqual(len(violations), 1, sym)
            self.assertIn("core::Hasher:", violations[0], sym)

    def test_hasher_update_methods_take_core_cap(self) -> None:
        for sym in (
            "<blake3_servil_core::incremental::Hasher>::update (.llvm.11097525931525558011)",
            "blake3_servil_core::incremental::Hasher::update_reader::h0000000000000000",
            "blake3_servil_core::incremental::Hasher::update::{{closure}}::h0123456789abcdef",
            "<blake3_servil_core::incremental::Hasher>::update_with_join",
            "blake3_servil_core::convenience::Hasher::update_rayon",
        ):
            self.assertEqual(
                stack_budget.classify_symbol(sym),
                ("core", stack_budget.CAP_CORE_B3SUM),
                sym,
            )

    def test_fails_when_core_exceeds_128k(self) -> None:
        for sym in (
            "<blake3_servil_core::OutputReader>::fill",
            "<blake3_servil_core[4edb22372a9d6ceb]::OutputReader>::fill",
        ):
            _, violations, _ = stack_budget.check_entries([(143_496, sym)])
            self.assertEqual(len(violations), 1, sym)
            self.assertIn("core:", violations[0])

    def test_foreign_receivers_inlined_generics_closures_and_tightest_cap(self) -> None:
        cases = [
            ("<[u8; 32] as core::convert::From<blake3_servil_core::Hash>>::from", ("core", stack_budget.CAP_CORE_B3SUM)),
            ("<alloc::io::util::Take<blake3_servil_core::OutputReader> as alloc::read::Read>::read_buf", ("core", stack_budget.CAP_CORE_B3SUM)),
            ("<core::pin::Pin<&mut blake3_servil_multithreaded::pipeline::RoomFut> as core::future::Future>::poll", ("threads", stack_budget.CAP_THREADS)),
            ("<std::thread::local::LocalKey<core::cell::RefCell<blake3_servil_multithreaded::lanes::Scratch>>>::with::<blake3_servil_multithreaded::lanes::with_scratch<usize, [blake3_servil_core::throughput::Cv; 2]>::{closure#0}, [blake3_servil_core::throughput::Cv; 2]>", ("threads", stack_budget.CAP_THREADS)),
            ("std::sys::backtrace::__rust_begin_short_backtrace::<blake3_servil_multithreaded::lanes::initialize::{closure#3}, ()>", ("threads", stack_budget.CAP_THREADS)),
            ("core::mem::drop::<(blake3_servil_multithreaded::lanes::foo::{closure#0}, usize)>", ("threads", stack_budget.CAP_THREADS)),
            ("core::mem::drop::<[blake3_servil_core::work; 2]>", ("core", stack_budget.CAP_CORE_B3SUM)),
            ("<&mut blake3_servil_multithreaded::lanes::foo::{closure#0} as core::ops::function::FnMut<((),)>>::call_mut", ("threads", stack_budget.CAP_THREADS)),
            # Looser shipped crate (`core`, 128 KiB) BEFORE tighter (`threads`, 16 KiB) must select `threads`.
            ("core::mem::swap::<(blake3_servil_core::Hash, blake3_servil_multithreaded::lanes::Scratch)>", ("threads", stack_budget.CAP_THREADS)),
            ("<blake3_servil_core::OutputReader as blake3_servil_multithreaded::SomeTrait>::work", ("threads", stack_budget.CAP_THREADS)),
            ("core::mem::swap::<i64>", None),
            # Undemangled non-shipped symbol safely ignored (returns None).
            ("_ZN4core3mem4swap17h0123456789abcdefE", None),
        ]
        for sym, expected in cases:
            self.assertEqual(stack_budget.classify_symbol(sym), expected, sym)

    def test_handles_commas_multi_functions_and_empty_functions_entry(self) -> None:
        sample = json.dumps([
            {"FileSummary": {"File": "no_stack_sizes_section"}},
            {
                "FileSummary": {"File": "probe"},
                "StackSizes": [
                    {"Entry": {"Functions": [], "Size": 16}},
                    {
                        "Entry": {
                            "Functions": [
                                "core::mem::swap::<(usize, blake3_servil_multithreaded::lanes::Scratch)>",
                                "blake3_servil_core::tree::small",
                            ],
                            "Size": 0x5000,
                        }
                    },
                ],
            },
        ])
        entries = stack_budget.parse_llvm_readobj_stack_sizes_json(sample)
        self.assertEqual(len(entries), 2)
        _, violations, budgeted = stack_budget.check_entries(entries)
        self.assertEqual(budgeted, 2)
        self.assertEqual(len(violations), 1)
        self.assertIn("threads:", violations[0])

    def test_classifies_pipeline_as_threads_and_tree_hasher_as_core(self) -> None:
        for sym in (
            "<blake3_servil_multithreaded::pipeline::Pipeline<usize, (), blake3_servil_core::block::Batch>>::poll_message",
            "<blake3_servil_multithreaded::pipeline::Pipeline<u32, (), blake3_servil_core::block::Batch> as core::ops::drop::Drop>::drop",
        ):
            self.assertEqual(stack_budget.classify_symbol(sym), ("threads", stack_budget.CAP_THREADS), sym)
        self.assertEqual(
            stack_budget.classify_symbol("<blake3_servil_core::throughput::TreeHasher>::hash_each"),
            ("core", stack_budget.CAP_CORE_B3SUM),
        )

    def test_evaluate_exit_codes_and_fail_closed_on_undemangled_or_malformed_json(self) -> None:
        base_items = [
            (0x20, "main"),
            (0x200, "<blake3_servil_core::OutputReader>::fill"),
            (0x300, "<blake3_servil_core::incremental::Hasher>::finalize"),
            (0x400, "blake3_servil_multithreaded::lanes::run_work"),
        ]
        code, headline, details = stack_budget.evaluate_stack_sizes(_make_entries(base_items))
        self.assertEqual(code, 0, headline)
        self.assertIn("3/4 symbols budgeted", headline)
        self.assertEqual(details, [])

        for bucket, idx in (("core", 1), ("core::Hasher", 2), ("threads", 3)):
            dropped = list(base_items)
            dropped[idx] = (0x20, "unrelated_fn")
            code, headline, _ = stack_budget.evaluate_stack_sizes(_make_entries(dropped))
            self.assertEqual(code, 1, f"missing {bucket} must fail")
            self.assertIn(bucket, headline)

        for bucket, idx, oversize in (
            ("core", 1, stack_budget.CAP_CORE_B3SUM + 8),
            ("core::Hasher", 2, stack_budget.CAP_HASHER + 8),
            ("threads", 3, stack_budget.CAP_THREADS + 8),
        ):
            inflated = list(base_items)
            inflated[idx] = (oversize, inflated[idx][1])
            code, headline, details = stack_budget.evaluate_stack_sizes(_make_entries(inflated))
            self.assertEqual(code, 1, f"over-cap {bucket} must fail")
            self.assertIn("FAILED", headline)
            self.assertEqual(len(details), 1)
            self.assertIn(f"{bucket}:", details[0])

        # Fail closed on undemangled shipped symbols and unbalanced '<'.
        for bad_sym in (
            "_RNvCsdKSb5PDnG5P_18blake3_servil_coreNtB5_12OutputReader4fill",
            "_ZN18blake3_servil_core4treeE",
            "<blake3_servil_core::OutputReader::fill",
        ):
            code, headline, _ = stack_budget.evaluate_stack_sizes(_make_entries([(0x20, bad_sym)]))
            self.assertEqual(code, 1, bad_sym)
            self.assertIn("failed to parse shipped symbol", headline, bad_sym)

        # Fail closed on every malformed llvm-readobj JSON schema variant.
        for bad_json in (
            "StackSizes [ not json ]",
            json.dumps({"not": "a list"}),
            json.dumps(["not-an-object"]),
            json.dumps([{"StackSizes": {"wrong": "type"}}]),
            json.dumps([{"StackSizes": 42}]),
            json.dumps([{"StackSizes": [{"NotEntry": {}}]}]),
            json.dumps([{"StackSizes": [{"Entry": {"Size": -1, "Functions": ["a"]}}]}]),
            json.dumps([{"StackSizes": [{"Entry": {"Size": True, "Functions": ["a"]}}]}]),
            json.dumps([{"StackSizes": [{"Entry": {"Size": "16", "Functions": ["a"]}}]}]),
            json.dumps([{"StackSizes": [{"Entry": {"Size": 16, "Functions": "not-a-list"}}]}]),
            json.dumps([{"StackSizes": [{"Entry": {"Size": 16, "Functions": [123]}}]}]),
        ):
            code, headline, _ = stack_budget.evaluate_stack_sizes(bad_json)
            self.assertEqual(code, 1, bad_json)
            self.assertIn("failed to parse stack sizes", headline, bad_json)

    def test_probe_wrappers_suffixes_and_required_presence(self) -> None:
        cases = [
            ("stack_budget_probe::probe_threads_pipeline_owned", ("threads", stack_budget.CAP_THREADS)),
            ("stack_budget_probe::probe_threads_pipeline_cancel::{closure#0}", ("threads", stack_budget.CAP_THREADS)),
            ("core::future::poll::<stack_budget_probe::probe_threads_pipeline_owned::{{closure}}>", ("threads", stack_budget.CAP_THREADS)),
            ("stack_budget_probe::probe_threads_initialize (.llvm.42)", ("threads", stack_budget.CAP_THREADS)),
            ("stack_budget_probe::probe_core_batch_prepare.part.0", ("core", stack_budget.CAP_CORE_B3SUM)),
            ("stack_budget_probe::probe_core_hasher_finalize::h0123456789abcdef (.cold)", ("core::Hasher", stack_budget.CAP_HASHER)),
            ("stack_budget_probe::probe_core_hasher_update (.llvm.7).cold.1", ("core", stack_budget.CAP_CORE_B3SUM)),
            ("stack_budget_probe::probe_threads_one_shot", ("threads", stack_budget.CAP_THREADS)),
            ("stack_budget_probe::probe_threads_update_mt", ("threads", stack_budget.CAP_THREADS)),
            ("stack_budget_probe::main", None),
        ]
        for sym, expected in cases:
            self.assertEqual(stack_budget.classify_symbol(sym), expected, sym)

        # Direct wrapper presence MUST strip LLVM clone/cold/part/hash suffixes.
        self.assertEqual(
            stack_budget._direct_probe_wrapper("stack_budget_probe::probe_core_hasher_finalize::h0123456789abcdef (.llvm.9).cold.1"),
            "probe_core_hasher_finalize",
        )
        self.assertEqual(
            stack_budget._direct_probe_wrapper("stack_budget_probe::probe_core_batch_prepare.part.0"),
            "probe_core_batch_prepare",
        )

        base_items = [
            (0x200, "<blake3_servil_core::OutputReader>::fill"),
            (0x300, "<blake3_servil_core::incremental::Hasher>::finalize"),
            (0x400, "blake3_servil_multithreaded::lanes::run_work"),
            (0x400, "stack_budget_probe::probe_threads_pipeline_rooms (.llvm.42)"),
            (0x100, "stack_budget_probe::probe_threads_pipeline_owned::{closure#0}"),
            (0x100, "core::future::poll::<stack_budget_probe::probe_threads_pipeline_owned::{{closure}}>"),
        ]
        code, headline, _ = stack_budget.evaluate_stack_sizes(
            _make_entries(base_items),
            required_wrappers=("probe_threads_pipeline_rooms", "probe_threads_pipeline_owned"),
        )
        self.assertEqual(code, 1)
        self.assertIn("probe_threads_pipeline_owned", headline)
        ok_items = base_items + [(0x200, "stack_budget_probe::probe_threads_pipeline_owned (.cold)")]
        code, headline, _ = stack_budget.evaluate_stack_sizes(
            _make_entries(ok_items),
            required_wrappers=("probe_threads_pipeline_rooms", "probe_threads_pipeline_owned"),
        )
        self.assertEqual(code, 0, headline)

    def test_collect_build_artifacts_uses_cargo_json_only(self) -> None:
        lines = [
            "non-json banner",
            json.dumps({
                "reason": "compiler-artifact",
                "target": {"name": "blake3_servil_core", "kind": ["lib"]},
                "filenames": ["/tmp/target/release/deps/libblake3_servil_core-aaa.rlib", "/tmp/target/release/deps/libblake3_servil_core-aaa.rmeta"],
            }),
            json.dumps({
                "reason": "compiler-artifact",
                "target": {"name": "blake3_servil_multithreaded", "kind": ["lib"]},
                "filenames": ["/tmp/target/release/deps/libblake3_servil_multithreaded-bbb.rlib"],
            }),
            json.dumps({
                "reason": "compiler-artifact",
                "target": {"name": "stack_budget_probe", "kind": ["example"]},
                "executable": "/tmp/target/release/examples/stack_budget_probe",
                "filenames": ["/tmp/target/release/examples/stack_budget_probe"],
            }),
            json.dumps({"reason": "build-finished", "success": True}),
        ]
        got = stack_budget.collect_build_artifacts("\n".join(lines))
        self.assertEqual(
            got,
            [
                Path("/tmp/target/release/examples/stack_budget_probe"),
                Path("/tmp/target/release/deps/libblake3_servil_core-aaa.rlib"),
                Path("/tmp/target/release/deps/libblake3_servil_multithreaded-bbb.rlib"),
            ],
        )


if __name__ == "__main__":
    unittest.main()
