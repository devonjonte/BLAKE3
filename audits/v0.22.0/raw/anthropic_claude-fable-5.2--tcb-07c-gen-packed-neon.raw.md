**No confirmed defects in this delta partition.**

I traced every changed entry stub, frame layout, counter path and output path in the generator by hand and found no functional, ABI or memory-bounds error. Three low-severity items and three FV-coverage questions need follow-up outside this partition. Line numbers below are approximate, derived from hunk headers.

## What I checked and found correct

- **`emit_kernel` unification (packed / packed_tweak / seq32):**
  - The seq32 argument shuffle reads each source register before overwriting it.
  - Bit 9 is cleared on the `packed_tweak32` entry and set only by the seq32 stub.
  - `x6` is saved to `F_SEQ_CTR` before `w6` is reused for IV setup.
  - The 912-byte frame is 16-aligned with no overlapping slots.
  - The seq path keeps the old semantics (32-bit wrapping `t_lo`, constant `t_hi`) and lays out `v12`/`v13` and `F_DSPILL` the same way as the pointer path.
- **`emit_neon_tweak_chain16_pair`:**
  - The strided counter synthesis matches the removed kernel (`base + lane*stride`, group base advanced by `11*stride`, 32-bit wrap).
  - The strided increment reuses `dup v30.2d, #1` as `.4s` lanes `[1,0,1,0]`, which correctly bumps only `t_lo`.
- **`emit_neon_xof0_pair`:** the deferred NEON key XOR of raw `s[8..15]` equals the old scalar XOR, and the bit-9 dispatch happens before the range0-only folds.
- **x3/x2 SHA3 kernels:**
  - The dup layout makes 64-bit `xar` equal a 32-bit rotate-xor.
  - Both 8-cycle message permutations match the BLAKE3 permutation.
  - `m[15]` is only ever used as the second message word of a G, so the stack slot is always loaded first.
  - Callee-saved `x19`–`x26` and `d8`–`d15` are restored, `x18` is untouched, and the output de-interleave is correct.
- **Shared-body layout:** all shared code sits after the later entry label, so each `[sym, sym_end)` range is self-contained.

## Low-severity items (not confirmed defects)

1. **Read-only data in `.text` (Low; higher if an execute-only target is supported).**
   - Where: `emit_neon_x3_sha3_one_block`, ≈L2224–2284 and the function tail.
   - Quote: `adr x5, L_x3s_sched`, `ldrb {t}, [x5, #{mx_off}]`, and `L.append("    .byte " + ...)` emitted after `ret`.
   - Trigger: on an execute-only text mapping (OpenBSD/arm64 default, or lld `--execute-only`), the first 3-lane SHA3 batch faults on the `ldrb`.
   - Context: every other kernel in this file builds its constants with `movk`. I cannot see whether `build.rs` gates such targets out.
   - Fix: move the table to `.rodata` / `__TEXT,__const` with `adrp`+`add`, or build it on the stack.

2. **NULL pointer as mode selector weakens fail-stop behaviour (Low, hardening).**
   - Where: `emit_neon_tweak_chain16_pair`, `e(f"cbz x29, {strided_ctr_lbl}")`.
   - Trigger: calling the non-strided `…tweak_chain16` entry with `counters == NULL`. This used to fault; it now silently synthesises counters from uninitialised `C_BASE`/`C_STRIDE` stack slots.
   - Likewise, `packed_tweak{n}` with NULL now silently hashes with counter 0.
   - This is not reachable from slice-derived pointers; I could not see the Rust wrappers.
   - Fix: add `cbz x5, <brk stub>` at the non-strided chain16 entry, and assert non-null in the `PackedTweak` wrapper.

3. **Housekeeping (informational).**
   - `.arch armv8.2-a+sha3` is never scoped back; the x2 kernel only assembles because it is emitted after x3.
   - The header comment in `main()` still advertises `Packed<16/32/64>` although those symbols are gone, and omits the SHA3 kernels.
   - The x2 docstring does not state the FEAT_SHA3 caller precondition.

## FV-coverage questions I could not answer from this diff

- **Driver repointing.** The `blake3_servil_neon_p11_packed{16,32,64}` symbols were removed. Confirm the Z3 drivers now cover the `x5 == 0` branch of `packed_tweak{n}` and the bit-9 branch, starting from the entry stubs rather than the shared body label.
- **New side condition.** `counters ≠ NULL` is now load-bearing for the tweak contracts. Confirm it appears as an explicit hypothesis in the scorecard, not as an implicit pointer-model assumption.
- **SHA3 kernels.** Confirm the two new kernels are among the 13 drivers (the ISA model needs `xar`), or are listed as unverified. Also confirm the extractor does not decode the 112 table bytes inside `[x3_name, x3_name_end)` as instructions.

## Limits of this review

The unchanged parts of the file were not visible: loop-label placement in `emit_kernel`, the chain16 scalar counter loads, `interleave`, and `SCHEDULE`. I assumed they behave as the surrounding context implies. Big-endian AArch64 is assumed to be gated out, as the existing kernels already require.