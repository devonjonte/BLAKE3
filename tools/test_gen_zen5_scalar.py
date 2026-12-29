#!/usr/bin/env python3
"""Unit tests for tools/gen_zen5_scalar.py compact rolled Zen 5 kernel."""
from contextlib import redirect_stdout
import io
from pathlib import Path
import unittest

import gen_zen5_scalar as gen


class TestGenZen5Scalar(unittest.TestCase):
    def test_zen5_scalar_is_rolled_and_rodata_free(self):
        lines = [line.strip() for line in gen.kernel_zen5_scalar_run()]
        self.assertEqual(lines.count("vpermd zmm1, zmm0, zmm1"), 1, "expected single rolled 7-round body")
        self.assertEqual(lines.count("vzeroupper"), 1, "expected vzeroupper before epilogue")
        self.assertIn("mov rbp, rsp", lines, "expected canonical Win64 SEH frame setup")
        self.assertFalse(any("rip" in line for line in lines), "expected zero .rodata RIP-relative loads")
        self.assertLess(len(lines), 320, "zen5_scalar_run should stay compact")

    def test_checked_in_asm_matches_generator(self):
        buf = io.StringIO()
        with redirect_stdout(buf):
            gen.main()
        asm = Path(__file__).resolve().parent.parent / "c" / "blake3_zen5_scalar_x86-64_unix.S"
        self.assertEqual(buf.getvalue(), asm.read_text())


if __name__ == "__main__":
    unittest.main()
