"""Prove the Arm Cortex-M Tier 2 scalar kernel c/blake3_scalar_thumbv8m.S
equal to BLAKE3's compression function, for every input, counter,
block length, and flags (#616).

    python3 tools/verify/prove_thumb.py

Assembles c/blake3_scalar_thumbv8m.S for thumbv8m.main-none-eabi, disassembles
the exact ELF instructions, and runs them symbolically (thumb.py). Checks:
  - all 16 output words equal BLAKE3's Lean specification (lean_spec.py);
  - every memory access stays inside contracted buffers and stack frame;
  - every 4-byte load/store is strictly 4-byte aligned (and `block` is marked
    align=1 so any unaligned word load fails, proving CCR.UNALIGN_TRP=1 safety);
  - 32-bit AAPCS calling convention preserved (sp restored and 8-byte aligned;
    r4-r11 unchanged; returned via pop {r4-r11, pc} to original lr).
"""

import os
import sys
import time

sys.path.insert(0, os.path.dirname(__file__))
from z3 import BitVec, Concat, Extract, Solver, ZeroExt, unsat

import lean_spec as spec
import thumb
from thumb import Machine, Ptr, Region, Unproved

ROOT_DIR = os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
STACK = 1 << 12  # 4 KiB stack (8-byte aligned)


def same(a, b):
    import canon
    if a.eq(b):
        return True
    if canon.canon(a) == canon.canon(b):
        return True
    s = Solver()
    s.set("timeout", 120_000)
    s.add(a != b)
    return s.check() == unsat


def prove_compress16(obj):
    syms = thumb.symbols(obj)
    for name in ("blake3_servil_compress16_thumbv8m", "blake3_servil_compress16_thumbv8m_end"):
        if name not in syms:
            raise Unproved(f"symbol {name} not found in assembled kernel")
    entry = syms["blake3_servil_compress16_thumbv8m"]
    stop = syms["blake3_servil_compress16_thumbv8m_end"]
    if not entry < stop:
        raise Unproved(f"kernel end ({stop:#x}) is not after entry ({entry:#x})")
    code = thumb.disassemble(obj, entry, stop)
    if not code:
        raise Unproved("no instructions disassembled")

    cv_bytes = [BitVec(f"cv{i}", 8) for i in range(32)]
    block_bytes = [BitVec(f"in{i}", 8) for i in range(64)]
    counter = BitVec("counter", 64)
    block_len = BitVec("block_len", 8)
    flags = BitVec("flags", 8)

    # meta = [counter_lo, counter_hi, block_len, flags] as 16 little-endian bytes.
    meta_words = [
        Extract(31, 0, counter),
        Extract(63, 32, counter),
        ZeroExt(24, block_len),
        ZeroExt(24, flags),
    ]
    meta_bytes = []
    for w in meta_words:
        for b in range(4):
            meta_bytes.append(Extract(8 * b + 7, 8 * b, w))

    regions = {
        "cv": Region("cv", 32, False, lambda o: cv_bytes[o], align=4),
        # align=1 enforces that the kernel NEVER performs 4-byte loads on `block`,
        # proving full CCR.UNALIGN_TRP=1 compatibility on Cortex-M!
        "block": Region("block", 64, False, lambda o: block_bytes[o], align=1),
        "meta": Region("meta", 16, False, lambda o: meta_bytes[o], align=4),
        "out": Region("out", 64, True, None, align=4),
        "stack": Region("stack", STACK, True, None, align=8),
        "return": Region("return", 0, False, None, align=4),
    }
    m = Machine(code, regions)

    saved = {}
    for i in range(4, 12):
        v = BitVec(f"r{i}_in", 32)
        m.r[f"r{i}"] = v
        saved[f"r{i}"] = v
    m.r["r12"] = BitVec("r12_in", 32)
    sp0 = m.r["sp"]
    assert sp0.offset % 8 == 0

    m.r["r0"] = Ptr("cv", 0)
    m.r["r1"] = Ptr("block", 0)
    m.r["r2"] = Ptr("meta", 0)
    m.r["r3"] = Ptr("out", 0)

    thumb.run(m, entry)

    # Calling convention: sp restored (and 8-byte aligned), r4..r11 unchanged.
    if not (isinstance(m.r["sp"], Ptr) and m.r["sp"].region == "stack" and m.r["sp"].offset == sp0.offset):
        raise Unproved(f"sp not restored: {m.r['sp']!r} vs {sp0!r}")
    for name, val in saved.items():
        if not same(m.r[name], val):
            raise Unproved(f"callee-saved {name} changed")

    # All 16 output words must equal BLAKE3's Lean specification.
    got = spec.words([regions["out"].read_byte(i) for i in range(64)])
    want = spec.compress(
        spec.words(cv_bytes),
        spec.words(block_bytes),
        counter,
        ZeroExt(24, block_len),
        ZeroExt(24, flags),
    )
    for i, (g, w) in enumerate(zip(got, want)):
        if not same(g, w):
            raise Unproved(f"output word {i} differs from BLAKE3 Lean specification")
    return len(code)


def main():
    t0 = time.time()
    obj = thumb.assemble(os.path.join(ROOT_DIR, "c/blake3_scalar_thumbv8m.S"))
    n = prove_compress16(obj)
    print(f"prove_thumb: compress16 proved ({n} instructions, {time.time() - t0:.1f}s)")


if __name__ == "__main__":
    main()
