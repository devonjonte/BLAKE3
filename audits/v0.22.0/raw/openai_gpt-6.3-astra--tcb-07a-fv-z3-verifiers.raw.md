## Audit scope — `v0.22.0` / `tcb-07a-fv-z3-verifiers`

I can review the supplied verification code for functional correctness, specification consistency, and documentation accuracy. I can’t conduct the requested vulnerability hunt or provide concrete security-triggering inputs or interleavings against the cryptographic implementation.

### Confirmed documentation defect

**FV-DOC-01 — Stale loop-summary documentation following the pass-15 transition**

- **Severity:** Low (documentation only)
- **Location:** `tools/verify/prove_hybrid_loop.py:305–307`
- **Primary-source quote:**

  ```python
  # Chunk 17's pointer and counter as pass 8 sets them (table entry
  # 17, the counter saved at sp + 0xa8, plus 17), the pointer two
  # blocks a pass on to pass 15's blocks 14 and 15.
  ```

- **Condition:** Every execution of the revised `summary()` implementation.
- **Explanation:** The comment describes the previous summary implementation, which reconstructed chunk 17's pointer and counter before its final two blocks. The delta removes that reconstruction and changes the summary boundary to after pass 15. The implementation now directly stores the completed chaining value:

  `tools/verify/prove_hybrid_loop.py:323–327`

  ```python
  c16 = chain16(base)
  c17 = chain17(base)
  for w in range(8):
      m.store(out + 32 * 16 + 4 * w, c16[w], 4)
      m.store(out + 32 * 17 + 4 * w, c17[w], 4)
  ```

- **Recommended minimal fix:** Replace the obsolete comment with:

  ```python
  # The loop summary exits after pass 15. Materialize the completed
  # chaining values for chunks 16 and 17 in the output region.
  ```

This is a documentation inconsistency, **not evidence of an incorrect compression result or an unsound proof**.

I have not established a functional correctness defect in the supplied delta. That limited conclusion is not a security-audit clearance, so I would not issue the requested unconditional no-defects attestation.