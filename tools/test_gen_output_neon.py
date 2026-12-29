#!/usr/bin/env python3
"""Unit tests for tools/gen_output_neon.py rolled 7-round NEON output8 kernel."""
import io
import sys
import unittest
from contextlib import redirect_stdout
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import gen_output_neon as gen


class TestGenOutputNeon(unittest.TestCase):
    def test_neon_output8_uses_rolled_7_round_loop_and_adr_schedule(self):
        asm = gen.emit_kernel("blake3_servil_neon_output8")
        self.assertIn("adr x4, L_blake3_servil_neon_output8_sched", asm)
        self.assertIn("mov w3, #7", asm)
        self.assertIn("subs w3, w3, #1", asm)
        self.assertIn("L_blake3_servil_neon_output8_sched:", asm)
        self.assertEqual(gen.FRAME, 704)
        self.assertLess(len(asm.splitlines()), 800, "rolled neon_output8 should stay compact (<800 lines)")

    def test_checked_in_asm_matches_generator(self):
        buf = io.StringIO()
        with redirect_stdout(buf):
            gen.main()
        asm = Path(__file__).resolve().parent.parent / "c" / "blake3_output_neon_aarch64.S"
        self.assertEqual(buf.getvalue(), asm.read_text())


if __name__ == "__main__":
    unittest.main()
