# Delta-08 audit (CI / supply-chain / docs), `v0.21.0` → `72a02504`

**Result: no Critical, High or Medium defects confirmed in this partition. Four Low defects are confirmed from the diff, and five risks need files outside this diff to settle.**

I worked only from the diff text; nothing was executed. Line numbers are new-side positions computed from the hunk headers.

## Confirmed defects

### 1. SME2 fail-stop negative control now accepts any abort — Low
- **Where:** `.github/workflows/ci.yml:598-600`. The only remaining assertion is `test "$rc" -eq 134`; the delta deletes `grep -q "self-test failed: case 2,"` and `grep -q "(platform SME2)"`.
- **Trigger:** any SIGABRT in the QEMU guest passes the step. Examples: an unrelated panic under `panic=abort`, a self-test failure on a different case, or the fault being caught on the NEON path because SME2 was never selected.
- **Effect:** the control no longer shows that the SME2 kernel failed case 2. A regression that stops selecting SME2 at SVL=512 would stay green.
- **Caveat:** the top of this step is outside the hunk, so I cannot see whether a paired fault-free run exists.
- **Fix:** keep the zero-I/O production path, but restore specificity in the test. Either pair it with the same command minus the planted fault (must exit 0) plus a test-only assertion that the active platform is SME2, or expose the failing case and platform through a `cfg(test)` hook.

### 2. CHANGELOG omits every breaking change in the range — Low
- **Where:** `CHANGELOG.md:1-30`. The heading is `# blake3-servil 0.21.0+dev, against blake3-servil 0.21.0` and the only section is `## Faster`.
- **Evidence the range is breaking:** the CI-enforced listing in `docs/core-api.md` and the CI renames show these changes:
  - the crate `blake3-servil` is renamed `blake3-servil-multithreaded`;
  - `Hasher::new(mode, length_hint)` becomes `Hasher::new(mode)`;
  - `Hash::to_hex`, `Hash::from_hex`, `HexHash`, `HexError`, and `Display`/`FromStr` on `Hash` are removed;
  - `Cv::unset` is removed;
  - `finalize_each` and `parent_cvs` change signature;
  - every `Compressor::*_trunc16` method is renamed or folded into a const-generic `OUT`.
- **Also unrecorded:** the new behavioural contract in README (explicit initialization panics, concurrent `initialize()` fail-stops, no `catch_unwind` support) and the removal of fail-stop diagnostics.
- **Trigger:** a user upgrading from 0.21.0 with `blake3-servil = …` or `Hasher::new(mode, None)` gets resolution and compile failures with no changelog guidance.
- **Fix:** add `## Changed` / `## Removed` entries and correct the crate name in the heading before the version stamp.

### 3. README still describes the old version-stamp format — Low
- **Where:** `README.md:114-115`: "The 40 hex digits after `+` in the crate version identify its parent". This is an unchanged context line, but the delta edited the sentence directly above it.
- **Contradiction:** the stamp is now `+b3-` followed by 52 base-32 characters, as in `0.21.0+b3-bcd9g9mgqs46jd7a562vmtgwztdn6hf5tzf1qprmzmjv2bm2y6ph` in the CHANGELOG.
- **Trigger:** a user following "Install" to check provenance looks for a 40-hex Git ID that does not exist.
- **Related:** the delta also deleted the comment "(and reads the version up to the "+" today)". The snippet `version = "=<X.Y.Z+hash>"` now implies Cargo enforces the stamp; as far as I know Cargo ignores build metadata in version requirements, so only `rev` pins the code.
- **Fix:** describe the `b3-` stamp and restore the caveat that `rev` is the pin.

### 4. Dangling reference link in the API overview — Low (cosmetic)
- **Where:** `docs/core-api.md:5`: "implementation of the [BLAKE3] cryptographic hash function".
- **Why it dangles:** no `[BLAKE3]: …` definition exists in the preamble, and everything after `## Crate root` must equal the generated listing byte for byte. It looks like a rustdoc intra-doc link copied from `src/lib.rs`.
- **Trigger:** the page renders a literal `[BLAKE3]`; the new `check_page` in `tools/api.py` does not catch it.
- **Fix:** write `[BLAKE3](https://c2sp.org/BLAKE3)`.

## Unconfirmed risks (need files outside this diff)

1. **`RELEASE_ANY_COMMIT: "1"` in release packaging** (`.github/workflows/release-artifacts.yml:138-140`).
   - The packaging job now skips the script's own commit check and relies on a different job, `verify-tag`; it already passes `--no-verify`.
   - Check in `tools/crates-release.sh` what the variable disables beyond the parent/stamp check.
   - Check that this job checks out the immutable SHA that `verify-tag` validated, not a tag name re-resolved later.
   - If either fails, this is High: unverified tree contents could be packaged into published crates.

2. **Scope classifier now emits raw filenames** (`.github/workflows/ci.yml:67-72`).
   - `-z` with `os.fsdecode` correctly closes the quoted-path misclassification.
   - Before, Git C-quoted unusual names; now a name containing a newline reaches the script intact.
   - If `emit()` or any `print` interpolates a path into `$GITHUB_OUTPUT` or stdout, a fork PR could inject `core_isa=false` and skip gated jobs.
   - Check that paths never reach outputs or logs unsanitised.

3. **README proof claim lost its qualifiers** (`README.md`, "How it is checked").
   - The new text says Lean proofs "check `blake3-servil-core`'s public Rust entry points … in both `dev` and `release` builds".
   - The deleted text limited this to "parts of" the Rust, named Arm64 macOS as the proved target, and said "x86-64 Aeneas source suites were retired per #748".
   - The CI step name still says "Arm64 Darwin chunk handoff, x86-64 Linux chunk kernels".
   - If the 14 suites are still extracted for AArch64 only, x86-64 `cfg` Rust dispatch is outside the proofs and the README overclaims. The CHANGELOG's own `hash_multithreaded` "on x86-64" re-route is an example of such code changing in this release.
   - The claim that Z3 checks kernels "against our Lean 4 formalization" likewise needs a machine-checked link between the Z3 harness spec and `c2sp/BLAKE3/`. Otherwise that link is trusted and belongs in the scorecard's assumptions.

4. **Crash-only build step may not exercise `panic=abort`** (`.github/workflows/ci.yml:181-185`).
   - The first build passes no `-C panic=abort`; it tests abort only if the workspace release profile sets it.
   - Make both legs explicit.

5. **`BLAKE3_EMULATED=1` added to both Intel SDE legs.**
   - These legs are the only CI coverage of the AVX-512-only, AVX2-only and SSE4.1-only selection paths.
   - Enumerate every reader of that variable and confirm only timing and seccomp tests are skipped.

## Reviewed, no defect found

- `-p` renames across `ci.yml`.
- `core_prefixes` additions (`spec/`, `version/`).
- RISC-V `_aborts_fail_stop` filter.
- gcc12 seccomp exclusion.
- `docs.yml` redirect stubs (old deep links under `blake3_servil/` will 404).
- `tools/api.py` `check_page`.
- `tools/check-waker-order.py` shim.
- `tools/dependency_policy.py`: the `vet` manifest-path fix and the `arrayvec` → `hex` controls.
- Supply-chain `config.toml`: removal of the `blake3` and `cc` exemptions.
- `tools/stack_budget.py` renames.