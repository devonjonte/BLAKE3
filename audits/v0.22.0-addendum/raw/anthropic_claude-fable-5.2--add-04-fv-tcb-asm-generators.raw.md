# Delta audit: `add-04-fv-tcb-asm-generators` (`72a02504…` → `ab30e086…`)

## Verdict

**No confirmed Critical, High or Medium defects in this delta partition.** I confirmed three Low defects in the TCB's statements and scorecard, and one Low portability hazard in the NEON generator. There is also one cross-partition ABI obligation I could not confirm from this diff; it is High if violated and should block sign-off until checked.

Line numbers are derived from hunk headers and are approximate (±2). I read the diff only; nothing was executed.

---

## Confirmed defects

### C-1 (Low): stale claim count in the top-level guarantee header
- **Where:** `tools/verify/api/Guarantee.lean:12-13` — "AArch64 entry suite (`tools/verify/api/check.py`, 141 claims)".
- **Conflict:** `docs/verification-scorecard.md:35`, same commit — "| `aarch64` | `tools/verify/api/check.py` | 22 | 138 | 68 |".
- **Trigger:** read the two files side by side. The line was added in this delta with the pre-delta number; three `DeriveKeyWith` claims were removed.
- **Related wording drift:** the same header (≈line 23) still says the `MachineChecked` premises are "mechanically checked against compiled release machine code", while the scorecard was deliberately downgraded to "Checkable … (`--arm-chunk`, CI)".
- **Fix:** drop the literal count from the Lean comment, or have `scorecard.py` fail when it disagrees. Align the `MachineChecked` wording with the scorecard's "checkable under `--arm-chunk`".

### C-2 (Low): new "specification claims" are `rfl` restatements, and `_eq_c2sp` never mentions the C2SP entry point
- **Where:** `spec/lean/Theorems.lean:48-55` and `:60-66`; counted at `docs/verification-scorecard.md:25` (25 → 26).
- **Quotes:**
  - "theorem domain_fromMode_plain : Domain.fromMode .plain = { key := Blake3.IV, flags := 0 } := rfl" (likewise `_keyed`, `_deriveKey`). These are the three match arms of `Domain.fromMode` in `Blake3ServilCore.lean:56-62`, copied verbatim.
  - "theorem treeHasher_deriveKey_eq_c2sp … = Blake3.blake3 (Blake3.wordsLE (Blake3.blake3 Blake3.IV Blake3.DERIVE_KEY_CONTEXT context OUT_LEN) 0 8) Blake3.DERIVE_KEY_MATERIAL material OUT_LEN := rfl".
- **Problem:** the right-hand side is a hand-expanded copy of the model's own definitions, not `Blake3.derive_key`. `Guarantee.lean` does use `Blake3.derive_key (bytes ctx.val) (bytes x.val) 32`, so the function exists. The docstring says "End-to-end key-derivation composition … equals C2SP BLAKE3 key derivation", but the theorem would still check if `Blake3.derive_key` were defined differently.
- **Trigger:** change `c2sp` `Blake3.derive_key` (for example its context-key word conversion). `AxiomCheck.lean` stays green and the count stays 26.
- **Impact:** the standalone spec layer gains one claim while carrying no more content than the three `rfl` theorems it replaced.
- **Fix:** state the theorem as `(TreeHasher.new (.deriveKey (contextKey context))).hash material = Blake3.derive_key context material OUT_LEN`. Remove the three `domain_fromMode_*` lines from `AxiomCheck.lean`, or stop counting them as claims.

### C-3 (Low): `scorecard.py` hard-codes an unverified CI assertion and fails open on a label mismatch
- **Where:** `tools/verify/scorecard.py:795-811`.
- **Quotes:**
  - "f'(`--arm-chunk`, enabled in CI). The remaining **{other_suites}** suites '" and the total row "`tools/verify/api/run.py --suite all --arm-chunk`". Both are string literals; nothing reads the CI config.
  - "if any(row['driver'].endswith('/' + f.split(' ')[0]) for f in l2['active_guarantee_families'])".
- **Trigger:** (a) remove `--arm-chunk` from the CI job: the scorecard still says "enabled in CI" and lists 5 premises as machine-checkable. (b) Change a family label's format: `family_claims` silently becomes 0 and the page reports "0/475" instead of failing.
- **Fix:** derive the `--arm-chunk` statement from the recorded run data or workflow file. Raise if any active family matches no suite row.

### C-4 (Low, portability): NEON schedule table is emitted in the executable section and read with `ldrb`
- **Where:** `tools/gen_output_neon.py:261-266` and `:294-297`.
- **Quotes:** "e(f"adr x4, {sched_lbl}")" / "e(f"ldrb w{r}, [x4, #{base + k}]")" and, after `ret`, "L.append(".p2align 4")" / "L.append("    .byte " + ", ".join(str(16 * w) for w in row))".
- **Trigger:** any AArch64 target that maps text execute-only (OpenBSD/arm64 does by default; hardened or kernel XOM configurations). The first call faults on the first `ldrb`.
- **Not modelled:** the Z3 driver models the object bytes, not page permissions, so the proof cannot see this.
- **Fix:** emit the table in `.rodata` / `__TEXT,__const` and address it with `adrp`+`add`. If it stays inline on Mach-O, wrap it in `.data_region` / `.end_data_region`.

---

## Unconfirmed, must verify before release

### U-1 (High if violated): `tweak_chain16` keeps its symbol names but changes its ABI, and nothing mechanical ties the Rust call site to the new encoding

**What the diff shows**
- `tools/gen_packed_x86.py:5253-5259`: the old `_strided*` symbols are deleted. The names `blake3_servil_avx512_tweak_chain16{,_x32}` and `blake3_servil_avx2_tweak_chain16` are reused for the unified kernel.
- Docstring ≈2247-2253: bit 31 of `ecx` now selects the mode. Strided is "`rcx = flags_u8 | (steps_u23 << 8) | (stride_u32 << 32)`"; per-lane counters is "`rcx = flags_u8 | 0x80000000 | (steps_u32 << 32)`".
- Prologue ≈2278-2286 (AVX2 ≈2622-2631): "mov eax, ecx / shr eax, 8 / test ecx, 0x80000000 / jz steps_ok / … / test eax, eax / jz done".
- `tools/verify/prove_packed_x86.py:102`: the harness was updated in lockstep — "BitVecVal(0x80000000 | (steps << 32), 64)".

**Why it is outside the proof boundary.** The ABI is encoded by fiat in the Python harness. The only x86 Lean suite is `x86_scalar` (2 claims). No machine-checked artifact in this partition therefore covers the Rust-side packing of `rcx`.

**Triggers to rule out in the Rust FFI partition**
1. **Silent no-op.** A per-lane-counter caller still passing the old `flags | steps << 32` has `ecx = flags`, so bit 31 is clear. The kernel takes the strided path, computes `steps = ecx >> 8 = 0`, and hits `jz done`. It returns without writing `out` and without a link error. Because the strided symbols were deleted, stale strided callers fail at link time; stale counter-mode callers do not.
2. **Wild read.** The strided step field shrank from 24 to 23 bits. A strided caller with `2^23 ≤ steps < 2^24` sets bit 31. The kernel then treats `r9` (`start_ctr`, caller-influenced) as `*const u64` and reads `8·W·groups` bytes from that address. It also takes `steps` from the stride field.

**Minimal fix**
- Make a stale caller fail at link time: rename the unified symbol, or export two thin entry labels that set or clear the tag themselves.
- Add a Rust `debug_assert!`/guard that strided `steps < 1 << 23`.
- Add a known-answer test at `steps = 1 << 23` that routes through counter mode.

### U-2: NEON rolled rounds enlarge the live and clobber set
- **Where:** `tools/gen_output_neon.py:87, 220-221, 261-262`.
- **What changed:** the loop now clobbers `x3`, `x4`, `x5`, `x7`, `x8`, `x11`–`x14`. It also requires `x9` and `x10` (set once before `loop_lbl`) to survive every outer iteration.
- **ABI status:** all are caller-saved under AAPCS64, and `x18` is untouched.
- **To confirm:** the kernel takes no argument in `x3`–`x5` or `x7`, the unshown loop body never uses `x9`/`x10` as scratch, and the Z3 driver runs at least two outer iterations.

### U-3: `tools/api.py:46` drops `Lent` from the lifecycle set and adds `ScopedPipeline`
Confirm `Lent` is really gone from the public `threads` API. If it still exists, it has lost its mandatory lifecycle test.

---

## Reviewed with no defect found

**`gen_packed_x86.py` unified kernels**
- Frame layouts do not overlap: AVX-512 `F_K01` ends at 1920 = `F_THI_A`, and `F_CTRPTR`+8 = 2120 ≤ 2176; AVX2 `F_K01` ends at 896 = `F_ZER`, and 936 ≤ 960.
- `F_THI` directly follows `F_CUR`, as the AVX2 deinterleave requires.
- `.cfi_remember_state` / `.cfi_restore_state` correctly cover the out-of-line blocks, and the `done` label sees CFA = rsp+8.
- `r13d` zero-extends before the bit-63 tag is OR-ed in.
- The 64-bit carry logic in `c_step` is correct for both vector widths.
- The frame is under 4 KiB, so no stack probe is needed.
- New branches depend only on the public mode tag; there is no key-dependent timing.
- Hygiene note: the 16-lane AVX-512 chain16 was register-only ("Zero stack spills") and now leaves broadcast key words and hoisted columns on the stack unwiped. The x32 and AVX2 variants already did this.

**`prove_hybrid_loop.py`**
- Both changes are strictly more conservative: a wider havoc set, and structural `z3.eq` frame checks instead of length checks.
- Optional tightening: assert that the 32 new keys are exactly `32*17 … 32*17+31`.

**`prove_thumb.py`**
- The disjoint `hi_out` region subsumes the old `r3 == r0 + 128` layout, since adjacent is a special case of non-overlapping.
- It does not cover an overlapping `hi_out`; document that as a caller side condition.

**`Blake3ServilCore.lean` / `Guarantee.lean` statements**
- `Mode` now has three constructors, and `TweakWidth` narrows the contract to Rust's real domain (uniform 16/32/64).
- The new existential `∃ ck, ContextKey.new ctx = ok ck ∧ …` is not vacuous.
- Removing the `DeriveKey` context-length hypothesis is consistent with the 32-byte `ContextKey`.

**Scorecard arithmetic**
- The totals check: 475 claims, 285 controls, and 138 + 337 = 475.
- Release approvers should note what the new text discloses: the premise ledger covers only 138 of 475 claims, and the other 337 rest on suite-local `Runtime`/`Host` contracts that are not aggregated anywhere.

**`tools/api.py` `check_page`** — the new heading match is stricter and fails closed.