#!/usr/bin/env python3
"""Unit tests for tools/gen_x86.py compact rolled AVX-512 partial kernels."""
import unittest
from pathlib import Path

import gen_x86 as gen


class TestGenX86(unittest.TestCase):
    def test_avx512_8_and_16_partial_kernels_are_rolled(self):
        for isa in ("avx512_8", "avx512_16"):
            k = gen.Kernel(isa)
            k.body(f"blake3_servil_partial_{isa}")
            stripped = [l.strip() for l in k.lines]
            self.assertEqual(stripped.count("dec al"), 1, f"{isa} should use a rolled 7-round loop")
            self.assertLess(len(stripped), 320, f"{isa} should stay compact (<320 lines)")

    def test_checked_in_asm_matches_generator(self):
        asm = Path(__file__).resolve().parent.parent / "c" / "blake3_partial_x86-64_unix.S"
        self.assertEqual("\n".join(gen.unix()) + "\n", asm.read_text())


if __name__ == "__main__":
    unittest.main()
