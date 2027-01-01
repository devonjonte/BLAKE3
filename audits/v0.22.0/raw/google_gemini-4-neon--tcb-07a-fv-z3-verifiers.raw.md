### Audit Summary (`tcb-07a-fv-z3-verifiers`)

Reviewed all 6 files in this delta partition (`tools/verify/check_mir_drops.py`, `tools/verify/prove_hybrid_loop.py`, `tools/verify/prove_packed_aarch64.py`, `tools/verify/prove_packed_x86.py`, `tools/verify/prove_thumb.py`, `tools/verify/prove_x86.py`). Found **2 confirmed verification-TCB soundness/modeling gaps** and no defects in `check_mir_drops.py`, `prove_packed_aarch64.py`, `prove_packed_x86.py`, or `prove_x86.py`.

---

### Finding 1: `half_b` checks only `out` length and fails to prove chunk 16's stored CV is not overwritten in passes 9–15

- **Location:** `tools/verify/prove_hybrid_loop.py:227-237`
- **Primary-source quote:**
  ```python
        if not last and len(e.regions["out"].bytes) != len(mk.regions["out"].bytes):
            raise Unproved("a pass of half B before pass 15 writes the output")
        if last:
            if not aarch64.holds(e, e.x[9] == 64):
                raise Unproved("pass 15 did not clamp x9 to 64")
            if len(e.regions["out"].bytes) != 32 + len(mk.regions["out"].bytes):
                raise Unproved("pass 15 writes the output beyond chunk 17's chaining value")
            got = stored(e, 32 * 17)
            if got is None:
                raise Unproved("pass 15 leaves chunk 17's chaining value unstored")
            pbl.compare(e, got, c, "chunk 17's chaining value, stored at pass 15")
  ```
- **Details & concrete trigger:**
  In `half_b`, `mk = gen.machine(s9, k)` inherits `s9.regions["out"].bytes`, which already contains the 32 bytes of chunk 16's chaining value written during pass 8 (at offsets `32 * 16 .. 32 * 16 + 31`, which is why line 232 checks `32 + len(mk.regions["out"].bytes)` rather than `32`). `induction.mismatches` does not verify `out`, and lines 227 and 232 only compare `len(e.regions["out"].bytes)` against `len(mk.regions["out"].bytes)` (for `not last`) and `32 + len(mk.regions["out"].bytes)` (for `last`).
  - **Trigger:** A faulty store in passes 9–14 or in the newly added pass 15 store path that overwrites any of offsets `512..543` (chunk 16's slot in `out`) leaves `len(e.regions["out"].bytes)` unchanged (`32 == 32` for passes 9–14; `64 == 32 + 32` for pass 15 once chunk 17 is stored to `544..575`) and leaves `stored(e, 32 * 17) == c` true. Because `summary()` (lines 322–327) unconditionally writes the clean `c16` to `out + 32 * 16`, `prove_one_group` and `prove_every` assume chunk 16's stored CV survived passes 9–15 intact, so the corruption passes the verifier undetected.
- **Severity:** **Medium** (Verification TCB soundness gap in the inductive loop proof; does not by itself imply a bug in the currently cross-checked assembly).
- **Recommended minimal fix:**
  Verify exact key sets and byte-for-byte preservation of pre-existing entries in `mk.regions["out"].bytes` using `z3.eq` (not Python `==` on Z3 ASTs):
  ```python
        from z3 import eq as z3_eq
        prev_out = mk.regions["out"].bytes
        cur_out = e.regions["out"].bytes
        if not last:
            if cur_out.keys() != prev_out.keys() or any(not z3_eq(cur_out[o], v) for o, v in prev_out.items()):
                raise Unproved("a pass of half B before pass 15 writes the output")
        if last:
            if not aarch64.holds(e, e.x[9] == 64):
                raise Unproved("pass 15 did not clamp x9 to 64")
            c17_offs = set(range(32 * 17, 32 * 17 + 32))
            if (not set(prev_out).isdisjoint(c17_offs)
                    or set(cur_out) != set(prev_out) | c17_offs
                    or any(not z3_eq(cur_out[o], v) for o, v in prev_out.items())):
                raise Unproved("pass 15 writes the output beyond chunk 17's chaining value")
  ```

---

### Finding 2: `prove_compress4_mve` aliases `r3` (`hi_out`) to `Ptr("cv4", 128)` instead of a distinct region

- **Location:** `tools/verify/prove_thumb.py:195-199`
- **Primary-source quote:**
  ```python
    m.r["r0"] = Ptr("cv4", 0)
    m.r["r1"] = Ptr("msg4", 0)
    m.r["r2"] = Ptr("meta4", 0)
    if active_words == 16:
        m.r["r3"] = Ptr("cv4", 128) if out_words == 16 else BitVecVal(0, 32)
  ```
- **Details & concrete trigger:**
  After folding `blake3_servil_compress4_xof_mve` into `blake3_servil_compress4_mve`, the upper 8 output words are written through the 4th pointer parameter `r3` (copied to `r12`, e.g. line 311 `vstrw.32 q0, [r12, #0]`) rather than hardcoded `[r0, #128]`. Passing `Ptr("cv4", 128)` aliases `r3` into the same `"cv4"` region as `r0`:
  - **Trigger 1:** If any upper-half store mistakenly retains `[r0, #128 + k]` instead of `[r12, #k]`, `prove_compress4_mve` still passes because `Ptr("cv4", 0) + 128 == Ptr("cv4", 128)`. Any caller passing a disjoint `hi_out` buffer would suffer an out-of-bounds write past `cv4` and leave `hi_out` uninitialized.
  - **Trigger 2:** A negative-offset load or store relative to `r3`/`r12` (e.g., `[r12, #-16]`) silently accesses `cv4[112..127]` instead of tripping the simulator's lower-bound check on `hi_out`.
- **Severity:** **Low** (Verification TCB modeling gap: proves only the aliased layout `hi_out == cv4 + 128`, not the general 4-argument ABI with an independent `hi_out` buffer).
- **Recommended minimal fix:**
  Keep `"cv4"` at 128 bytes, allocate a separate `Region("hi_out", 128, True, None, align=4)` when `active_words == 16 and out_words == 16`, pass `m.r["r3"] = Ptr("hi_out", 0)`, and read the upper 8 output words from `regions["hi_out"]`.