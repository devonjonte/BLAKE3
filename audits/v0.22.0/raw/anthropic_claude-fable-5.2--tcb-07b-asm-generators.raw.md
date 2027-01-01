# Delta audit: `tcb-07b-asm-generators`, v0.21.0 → `72a02504`

**Verdict: no confirmed correctness, memory-safety, ABI or timing defect is visible in this partition.** One Low contract-drift item is confirmed. Six items could not be closed from this diff alone, because they depend on callers, prover drivers or generator helpers that are not shown; I list them with the trigger that would make each one real.

Line numbers are post-image, derived from the hunk headers.

## Confirmed defect

### L-1 (Low): generator contract still claims "zero branches" for `compress16a`

- **Where:** `tools/gen_thumb_scalar.py:6` (unchanged docstring): "Three straight-line Thumb-2 functions (zero branches, strictly 4-byte aligned …".
- **Contradicted by:** `tools/gen_thumb_scalar.py:177`, `bne.w .L_compress16a_has_out`, and `:192`, `beq.w .L_compress16a_done`.
- **Trigger:** any reader or tool that treats the module docstring as the kernel's contract, for example a straight-line-only extractor. The emitted `.S` header was corrected ("Straight-line rounds …"); the generator docstring was not.
- **Impact:** none functionally. Both branches test the public `out == NULL` selector, so there is no timing concern.
- **Fix:** change the docstring to "straight-line rounds; `compress16a` has two public-selector branches on `out == NULL`", and correct the function count.

## Checked and found correct

- **`gen_zen5_scalar.py` (new, fully visible).** I hand-checked the whole kernel:
  - The permute vector built from immediates equals `MSG_PERMUTATION`.
  - Column and diagonal register/slot mappings match BLAKE3 G.
  - The double-buffer round loop feeds round r with P^r(m).
  - Flag sequencing is right: start on the first block only, `last_flags` on `last` only, including the case `prefix_blocks == 0`.
  - Frame slots do not overlap; `rbx`, `rbp`, `r12`–`r15` are saved and restored; `vzeroupper` is on the only path that touches vectors.
  - There are no data-dependent branches or addresses.
- **`gen_mve.py`.** `r12` is caller-saved and captured before `r3` is reused. The high half is stored before `cv4` is overwritten. `r12` is a legal `vstrw` base.
- **`gen_thumb_scalar.py`.** `r1` and `lr` are dead where they are reused. In-place mode writes only `cv[0..8]`.
- **`gen_output_sme2.py` and `gen_sme2_hybrid.py`.** The `csel` flag selection matches the old first/mid/last logic. The block-15 clamp of `x9` to 0 keeps the pipelined preload inside the chunk, as the old code did by not preloading.
- **`gen_packed_x86.py`.**
  - Moving the counter load and `add r9` into the out-of-line block is equivalent to the old placement.
  - The temporaries used there are dead at that point.
  - The x32 frame is still a multiple of 64.
  - The XOF/range dispatch tests bit 9 before any state is modified.
- **`gen_packed_sme2.py`.** Selector polarity is right in all three pairs. The tail-store loop writes exactly lanes `overlap..15`. `and w2, w2, #0xfff` is encodable and sits before the shared entry label.
- **`gen_neon_hybrid.py`.** `csel …, eq` polarity is right at all four sites (`:264`, `:431/434`, `:573`, `:1180`). `PARENT_ALIASES` agrees with the `parent_alias=` arguments. Label and `_end` layout is consistent.

## Not confirmable from this partition

Ranked by impact if the trigger holds.

1. **NEON parent entry points may have dropped out of proof coverage.**
   - `p2, p3, p4, p5, p7, p9, pn2, pn4, pn5, pn6, pn10` are no longer keys of `build()`; they exist only as stubs (`:1085–1087`) into the `k*` bodies.
   - If the Z3 driver or the completeness gate enumerates `build().keys()`, or starts at `{name}:`, only the `x16 = 1` path is proven and the gate still passes.
   - To close: confirm the driver starts at each `blake3_servil_hybrid_p*` label with `x16` unconstrained and a spec of counter = `x3` for every lane.

2. **NEON: one `cmp x16, #0` feeds every later `csel`.**
   - The compare is at `:1143`; its flags must survive all hidden prologue code up to the last consumer, and `x16` must not be used as scratch before it.
   - Trigger: any flag-setting instruction or `x16` scratch use in that hidden span would give parents per-slot counters (wrong root hashes) or chunks a constant counter.
   - To close: assert in the generator that no flag-writing instruction is emitted between the `cmp` and the last `csel`.

3. **MVE `blake3_servil_compress4_mve` now reads `r3`, and the linker cannot catch a stale caller.**
   - `:110` is `mov r12, r3`; `:137` is `vstrw.32 q0, [r12, #…]`.
   - Trigger: any remaining 3-argument declaration or call leaves `r3` as garbage, giving eight 16-byte stores through a wild pointer.
   - To close: grep every extern and call site for this symbol for an explicit `out_hi4` or `NULL`.

4. **x86 `*_xof0` symbols kept their names but changed meaning.**
   - `:1652` and `:1845` are `test ecx, 512`. Without bit `0x200` the kernel now writes 32 bytes per lane instead of 64.
   - Trigger: a stale XOF caller gets a half-filled buffer with wrong output. A caller that sets bit 9 on a range buffer gets an out-of-bounds write of 32 bytes per lane.
   - To close: check every caller's flag construction.

5. **SME2 pairs keep new registers live across hidden helpers.**
   - `x5`, `x6`, `w17`, `w9` and `w11` must now survive hidden helper code: `emit_tpidr2_and_za_save`, `emit_scalar_col_hoist`, and the hidden load/round emitters. Only `x5` is evidenced by the old code.
   - The old `chain16` computed steps into `x9` for the early check and again into `x6` after the hoists, so `x6` liveness across the prologue is new (`:493`, `:502`).
   - The `packed64` tail (`:302–308`) also assumes at least one full group and that `x0` equals the end of the full groups at loop exit.
   - To close: confirm the helpers' scratch sets, and that the Z3 driver covers tail values 1–15 with at least one group.

6. **Mach-O cross-symbol branches.**
   - The new stubs branch to assembler-local `L_…` labels in the next global symbol's range.
   - Trigger: if any of these `.S` files carries `.subsections_via_symbols`, dead-stripping or atom reordering breaks the branch silently.
   - To close: confirm the directive is absent.

## Hardening notes on the Zen 5 kernel

- **Secret residue.** After return, `[rsp+0..128)` holds two permutations of the last message block and `[rsp+128..144)` holds `s8..s11`. `xmm1`, `rcx`, `rdx` and `rsi` also keep message and state words; `vzeroupper` at `:209` clears only the upper halves. If the project has a zeroisation policy for keyed or derive-key paths, this kernel does not meet it.
- **Double fetch.** Round 0 reads the caller's buffer directly (`:46`, `:58`), while rounds 1–6 use the snapshot taken at `:172`. This is harmless for `&[u8]`; under a concurrently modified mmap the result is a hash of no single snapshot.
- **`last` precondition.** `last` must point to 64 readable bytes (`:172`). The Rust wrapper must pad; passing a short tail pointer would over-read by up to 63 bytes.