"""Unit tests & planted-fault controls for tools/verify/thumb.py (#616)."""

import unittest
from z3 import BitVecVal, simplify

import thumb
from thumb import Machine, Ptr, Region, Unproved


def _machine():
    regions = {
        "cv": Region("cv", 32, False, lambda o: BitVecVal((o + 1) & 0xFF, 8), align=4),
        "block": Region("block", 64, False, lambda o: BitVecVal((o * 7 + 3) & 0xFF, 8), align=1),
        "out": Region("out", 64, True, None, align=4),
        "stack": Region("stack", 256, True, None, align=8),
        "return": Region("return", 0, False, None, align=4),
    }
    return Machine({}, regions)


class ThumbVerifierTests(unittest.TestCase):
    def test_unaligned_word_load_from_byte_aligned_block_rejected(self):
        m = _machine()
        m.r["r1"] = Ptr("block", 0)
        with self.assertRaisesRegex(Unproved, "unaligned 4-byte read"):
            thumb.step(m, 0, 4, "ldr.w", ["r0", "[r1, #0]"])

    def test_unaligned_offset_word_load_rejected(self):
        m = _machine()
        m.r["r0"] = Ptr("cv", 0)
        with self.assertRaisesRegex(Unproved, "unaligned 4-byte read"):
            thumb.step(m, 0, 4, "ldr.w", ["r2", "[r0, #2]"])

    def test_byte_load_from_block_allowed(self):
        m = _machine()
        m.r["r1"] = Ptr("block", 0)
        thumb.step(m, 0, 4, "ldrb.w", ["r4", "[r1, #3]"])
        self.assertEqual(simplify(m.r["r4"]).as_long(), (3 * 7 + 3) & 0xFF)

    def test_oob_write_rejected(self):
        m = _machine()
        m.r["r3"] = Ptr("out", 0)
        m.r["r0"] = BitVecVal(0x12345678, 32)
        with self.assertRaisesRegex(Unproved, "outside out"):
            thumb.step(m, 0, 4, "str.w", ["r0", "[r3, #64]"])

    def test_read_only_write_rejected(self):
        m = _machine()
        m.r["r0"] = Ptr("cv", 0)
        m.r["r1"] = BitVecVal(0, 32)
        with self.assertRaisesRegex(Unproved, "read-only"):
            thumb.step(m, 0, 4, "str.w", ["r1", "[r0, #0]"])

    def test_movw_movt_ror_orr_lsl_semantics(self):
        m = _machine()
        thumb.step(m, 0, 4, "movw", ["r8", "#0xe667"])
        thumb.step(m, 4, 4, "movt", ["r8", "#0x6a09"])
        self.assertEqual(simplify(m.r["r8"]).as_long(), 0x6A09E667)

        thumb.step(m, 8, 4, "ror.w", ["r8", "r8", "#16"])
        self.assertEqual(simplify(m.r["r8"]).as_long(), 0xE6676A09)

        m.r["r4"] = BitVecVal(0x12, 32)
        m.r["r5"] = BitVecVal(0x34, 32)
        thumb.step(m, 12, 4, "orr.w", ["r4", "r4", "r5", "lsl #8"])
        self.assertEqual(simplify(m.r["r4"]).as_long(), 0x3412)

    def test_pop_pc_requires_return_ptr(self):
        m = _machine()
        m.r["lr"] = BitVecVal(0xdeadbeef, 32)
        thumb.step(m, 0, 4, "push.w", ["{r4, lr}"])
        with self.assertRaisesRegex(Unproved, "non-return target"):
            thumb.step(m, 4, 4, "pop.w", ["{r4, pc}"])

    def test_unmodelled_instruction_rejected(self):
        m = _machine()
        with self.assertRaisesRegex(Unproved, "unmodelled instruction"):
            thumb.step(m, 0, 4, "mul.w", ["r0", "r1", "r2"])

    def test_ldr_pc_control_transfer_rejected(self):
        m = _machine()
        m.r["r0"] = Ptr("cv", 0)
        with self.assertRaisesRegex(Unproved, "disallowed special register"):
            thumb.step(m, 0, 4, "ldr.w", ["pc", "[r0, #0]"])

    def test_access_below_active_sp_rejected(self):
        m = _machine()
        m.r["r4"] = BitVecVal(0x11223344, 32)
        with self.assertRaisesRegex(Unproved, "below active stack pointer"):
            thumb.step(m, 0, 4, "str.w", ["r4", "[sp, #-4]"])

    def test_disassembly_halfword_gap_rejected(self):
        # 16-bit instruction at 0x0 (width 2) followed by a skipped halfword at 0x2
        # before the next instruction at 0x4 must fail exact width verification.
        bad_mid = "   0: bf00          nop\n   4: e92d 4ff0     push.w {r4, r5}\n"
        with self.assertRaisesRegex(Unproved, "disassembly gap"):
            thumb.parse_disassembly(bad_mid, 0, 8)
        bad_end = "   0: bf00          nop\n"
        with self.assertRaisesRegex(Unproved, "disassembly ended at"):
            thumb.parse_disassembly(bad_end, 0, 4)


if __name__ == "__main__":
    unittest.main()
