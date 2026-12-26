#!/usr/bin/env python3
"""Unit tests for tools/gen_packed_x86.py rolled 64-byte AVX-512 kernels."""
import io
import unittest
from contextlib import redirect_stdout
from pathlib import Path

import gen_packed_x86 as gen


class TestGenPackedX86(unittest.TestCase):
    def test_avx512_tweak64_and_xof_many32_use_rolled_7_round_loops(self):
        for fn, name in (
            (lambda: gen.emit_avx512("blake3_servil_avx512_packed_tweak64", 64, tweak=True), "packed_tweak64"),
            (lambda: gen.emit_avx512_x32("blake3_servil_avx512_packed_tweak64_x32", 64, tweak=True), "packed_tweak64_x32"),
            (lambda: gen.emit_avx512_xof_many32("blake3_servil_xof_many32_avx512"), "xof_many32_avx512"),
        ):
            asm = fn()
            self.assertIn("dec r11d", asm, f"{name} should use a rolled 7-round loop")
            self.assertLess(len(asm.splitlines()), 750, f"{name} should stay compact (<750 lines)")

    def test_avx2_tweak64_and_xof_many_use_rolled_7_round_loops(self):
        for fn, name in (
            (lambda: gen.emit_avx2("blake3_servil_avx2_packed_tweak64", 64, tweak=True), "avx2_packed_tweak64"),
            (lambda: gen.emit_avx2_xof_many("blake3_servil_xof_many_avx2"), "xof_many_avx2"),
        ):
            asm = fn()
            self.assertIn("lea r10, [rip + .Lsched_avx2_64]", asm, f"{name} should load AVX2 round schedule")
            self.assertIn("cmp byte ptr [r10], 0xff", asm, f"{name} should use a rolled 7-round loop")
            self.assertLess(len(asm.splitlines()), 450, f"{name} should stay compact (<450 lines)")

    def test_checked_in_asm_matches_generator(self):
        buf = io.StringIO()
        with redirect_stdout(buf):
            gen.main()
        asm = Path(__file__).resolve().parent.parent / "c" / "blake3_packed_x86-64_unix.S"
        self.assertEqual(buf.getvalue(), asm.read_text())


if __name__ == "__main__":
    unittest.main()
