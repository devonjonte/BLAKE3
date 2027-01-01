# Audit result: partition `tcb-07a-fv-z3-verifiers`, v0.21.0 → `72a0250`

**No confirmed runtime defect (memory-safety or miscomputation) is demonstrable from this delta partition.** The diff contains only verifier harnesses, with no assembly, Rust or CI config. I did find five TCB defects where a harness proves less than its label or the unified ABI implies; each becomes a real bug only if a call site in another partition steps outside the proven domain. One further item (N-1) is a possible unsoundness I could not settle from the diff.

Line numbers are new-side, computed from the hunk headers.

## Confirmed TCB / proof-coverage defects

### F-1 — SME2 tail lanes are sampled, and `groups == 0` is excluded by the harness (Medium)

- **Where:** `tools/verify/prove_packed_aarch64.py:40`, `:64`, `:1072-1074`
- **Quotes:**
  - `n = lpg * groups + (tail_rem if groups > 0 else 0)`
  - `m.x[2] = ... | (tail_rem << 12)`
  - `for groups in (1, 2): for tail_rem in (1, 5, 8, 15):`
- **Gap:** only `blake3_servil_sme2_packed64` is covered, at 4 of 15 tail values, and never with `groups == 0`. The harness itself assumes the kernel ignores the tail when `groups == 0`, but no case checks that.
- **Trigger:** any caller passing `x4 = 0` with `x2[15:12] = n` for 1 ≤ n ≤ 15 lanes, or 16g + {2,3,4,6,7,9..14} lanes. If the tail is an overlapped or rewound final group, `groups == 0` reads and writes before `input`/`out`.
- **Fix:** enumerate `tail_rem in range(1, 16)`. Add `groups = 0` cases that assert either correct output or zero writes. Confirm the Rust dispatcher never emits an unproven pair.

### F-2 — Symbol-completeness gate is NEON-only and name-level (Medium)

- **Where:** `tools/verify/prove_packed_aarch64.py:1287-1295`
- **Quote:** `exported_neon = {sym for sym in aarch64.symbols(neon_obj) ...}`
- **Gap 1, no gate elsewhere:** there is no equivalent for `sme2_obj`, `prove_packed_x86.py`, `prove_x86.py` or `prove_thumb.py`. This same delta drops proof rows for these symbols:
  - `blake3_servil_compress8_w64a_thumbv8m` and `blake3_servil_compress4_xof_mve`
  - `blake3_servil_avx512_packed*` and `blake3_servil_avx2_packed*`
  - `blake3_servil_avx512_tweak_range0*` and `blake3_servil_avx2_tweak_range0`
  
  If any of these is still assembled and linked, it is now silently unproven.
- **Gap 2, modes not tracked:** a name counts as proved once any mode is proved. Under the merged "NULL counters means no tweak" ABI, these have no NULL-counters case:
  - `blake3_servil_neon_x4_packed_tweak{16,32,64}` (`:1088`, `True` only)
  - `blake3_servil_avx2_packed_tweak*_p9` (`prove_packed_x86.py:676`, `True` only)
- **Gap 3, mode bits:** `prove_packed_x86.py:169` never exercises `0x200 | 0x100` on the merged `*_xof0` symbols.
- **Gap 4, vacuity and filter:** the gate passes if `exported_neon` is empty, exempts any symbol ending in `_end`, and is skipped under `new_only` / `r3_only`.
- **Fix:** apply the gate to every object. Key it on `(symbol, mode)`. Require a non-empty export set. Derive end markers from the proved names rather than a suffix filter.

### F-3 — New MVE `r3` destination is proven only at `r3 == r0 + 128` (Low–Medium)

- **Where:** `tools/verify/prove_thumb.py:199`
- **Quote:** `m.r["r3"] = Ptr("cv4", 128) if out_words == 16 else BitVecVal(0, 32)`
- **Gap:** this instance cannot distinguish a kernel that honours `r3` from one that still hard-codes `[r0, #128]`, which was the old XOF ABI. The planted-fault control mutates the stored value, not the address.
- **Trigger:** a caller passing a separate XOF buffer, or one overlapping `cv4[0..128]` or `msg4`.
- **Fix:** add a case with a disjoint 128-byte `xof_out` region, and a control that mutates the base register.

### F-4 — Hybrid-loop group theorems are now pass-through identities (Low–Medium)

- **Where:** `tools/verify/prove_hybrid_loop.py:314`, `:327`, `:368`, `:370`, `:428`
- **Quotes:**
  - `pbl.compare(e, got, tab[l], f"output {l}")`
  - `want = chains(l, base)`
- **Gap:** `summary()` injects `chains` into `v0..7` and stores `c17` itself. The checks at `:368`, `:370` and `:428` then compare the output to those same symbols. "Every output its chunk's chaining value" therefore rests entirely on the unmechanised composition of `half_a` and `half_b`.
- **Lost cross-check:** the delta deletes the explicit `c = counter + 18 * kv + l` and `flags | end` terms from `prove_every`. Per-group counter binding now depends only on `summary()`'s entry check.
- **Fix:** mechanise the composition by binding `chains` to the pass lemmas, or record it as a named open assumption in `docs/verification-scorecard.md`.

### F-5 — MIR Drop audit does not establish the configuration it claims (Low)

- **Where:** `tools/verify/check_mir_drops.py:118`, `:122`, `:92`, `:27-30`
- **Declared config is never checked:** `for idx, (target, extra_flags, _) in enumerate(specs)` discards the `(arch, os, mve)` tuple. Nothing shows the "MVE=True" row actually selected MVE in `build/target.rs`; both thumbv8m rows could compile identical MIR and pass.
- **Rustflags are overridden:** `env["RUSTFLAGS"] = f"-D warnings {extra_flags}"` makes Cargo ignore `[build]` and `[target.*]` rustflags from `.cargo/config.toml`. The audited cfg can differ from the shipped one.
- **Narrow build:** `--release --lib` with default features only. Drop impls behind a feature, `debug_assertions`, another crate, or drop glue of foreign types are not seen.
- **Allowlist is by name:** `(file, type)` only, so a rewritten `Sme2Turn::drop` body still passes.
- **Fix:** assert the resolved cfg per row. Merge rather than replace rustflags. Add a feature matrix. Pin a body hash or line span.

## Needs confirmation outside this diff

- **N-1 — possible under-approximation in `summary()`** (`prove_hybrid_loop.py:305-312`), Medium if confirmed.
  - The delta deletes the post-loop assignments of `x27`, `x28` and `INT`. The comment describing them ("Chunk 17's pointer and counter as pass 8 sets them…") is left behind.
  - Only `x7` and `x9` are explicitly havoc'd.
  - If `changes(gen_a, gen_b)` does not put `x27`, `x28` and `INT` in `xs`, the summarised machine keeps their loop-entry values, which is unsound.
  - Check that `set(INT) | {27, 28} <= set(xs)`, or havoc them explicitly.
- **N-2 — SHA3 one-block kernels** (`prove_neon_x2_sha3_one_block`, `prove_neon_x3_sha3_one_block`): proven only with counter 0, bits 8–15 and 24–63 of the flags word zero (so no `0x100` truncation), and disjoint regions. Rust callers must never route truncated-output or nonzero-counter work to them.
- **N-3 — `prove_zen5_scalar_run`** (`prove_x86.py:448-449`, `:466`):
  - `last == NULL` is proven only with `last_len = last_flags = 0`.
  - `prefix_blocks` is a concrete value ≤ 16, with no inductive loop proof.
  - Arguments use SysV registers; Windows needs `extern "sysv64"` at the call site.

## Checked and found sound

- `flags | end if last else flags` parses as intended.
- Every path through pass 15 is classified as last or not-last, and must end at `EXIT` or `HEAD` accordingly.
- The MIR regexes fail closed on zero, extra, generic, closure or malformed `drop` headers.
- The mutation control in `prove_thumb.py` ends in an explicit `raise`, so it survives `python3 -O`.
- The `work()` and pre-assembly changes in `prove_x86.py` fix real crashes for tuple arguments and `root32`.