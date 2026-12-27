# Standalone Lean 4 API Specification for `blake3-servil-core`

This directory contains a standalone, Mathlib-free, Aeneas-free Lean 4 specification of the public cryptographic API of `blake3-servil-core` (`0.21.0+`), built directly on [`c2sp/BLAKE3/Blake3.lean`](../../c2sp/BLAKE3/Blake3.lean).

## Purpose (#371)

Downstream formally verified Rust crates (such as `blincs-verified`, `git-bolt`, and `b3sum`) call `blake3-servil-core` as their verified cryptographic backend. Importing `Blake3ServilCore.lean` gives downstream proofs a single versioned, executable, kernel-checkable contract for:

- `Mode` (`Plain`, `Keyed`, `DeriveKey`, `DeriveKeyWith`) and `throughput::context_key`
- `throughput::Compressor`: `compress_at`, `compress_at_trunc16`, `compress_many_at{,_trunc16}`, `compress_many_32_sequential{,_trunc16}`, `compress_counter_range{,_trunc16}`, `compress_chains_16{,_strided}_trunc16`, `compress_merkle_path{,s}_trunc16`
- `throughput::TreeHasher`: `hash`, `hash_slices`, `hash_many`, `hash_many_keyed_one`, `compressor`, `hasher`, `left_len`
- `convenience::Hasher` and `OutputReader`: `update`, `finalize`, `finalize_xof`, `position`, `set_position`, `fill`
- Scheduling transparency of `.on_this_core()` across `Compressor`, `TreeHasher`, and `Hasher`
- `CoreApiContract`: an abstract downstream interface structure with a constructive satisfiability witness (`spec_satisfies_contract`)

## Files

| File | Role |
|---|---|
| `Blake3ServilCore.lean` | Normative Lean 4 specification anchored to `c2sp/BLAKE3/Blake3.lean` + downstream `CoreApiContract` |
| `Theorems.lean` | 25+ machine-checked theorems including single-block XOF equivalence (`compressAt_eq_xof_for_counter_lt_2_58`), chain composition, streaming chunk-partition invariance, `.on_this_core()` transparency, and `spec_satisfies_contract` |
| `AxiomCheck.lean` | Strict axiom audit (`[propext, Classical.choice, Quot.sound]` only; zero `sorryAx`, zero `Lean.ofReduceBool`) |
| `Tests.lean` | Executable conformance runner verifying exact `23` official lengths (`n <= 4096`) x 4 modes in `test_vectors/test_vectors.json` plus all `Compressor`, `TreeHasher`, `Hasher`, and `OutputReader` helpers |
| `check.py` | Fail-closed checker (`lean -DwarningAsError=true` + `leanchecker` + exact claim inventory axiom audit + mandatory `leanexport`/`leanchecker-paranoid` replay + `Tests.lean`) |
| `test_check.py` | Planted-fault negative test suite proving `check.py` rejects `sorryAx`, `Lean.ofReduceBool` (`native_decide`), duplicate/omitted/unrecognized claims, missing replay binaries, CI bypass attempts, and empty/corrupted vector files |

## Running

```sh
python3 spec/lean/check.py
python3 -m unittest spec/lean/test_check.py
```

Uses Lean 4.36.0 (`LEAN_BIN` / `LEANCHECKER_BIN`, auto-detecting `~/.cache/blake3-servil-api-verify/lean-4.36.0/bin/` or `PATH`).
