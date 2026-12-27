# How we check BLAKE3-Servil

BLAKE3-Servil computes standard BLAKE3 hashes, and it computes them fast. Much of the speed comes from hand-written assembly, where one wrong rotation, or one byte read past the end of a buffer, can hide behind a great many passing tests.

So we check the machine code itself. We assemble the kernels and use the Z3 solver to compare the resulting instructions with a specification of BLAKE3 written in Lean. The proofs check that the hash is right, that every read and write stays inside the caller's buffers, and that no branch or memory address depends on secret input. Then we plant bugs in the kernels and make sure the proofs reject each one. We rely on a check once we have seen it catch a real mistake.

The Rust around the kernels is tested against fixed golden test vectors, not an oracle implementation. At startup the library hashes known inputs, and it aborts if an answer is wrong. Hand it a buffer that is too short, and it panics before it returns a wrong hash.

## Run the tests

Building and testing the library takes only Rust and [cargo-nextest](https://nexte.st).

```sh
cargo nextest run --release --lib --tests
cargo nextest run --release --manifest-path threads/Cargo.toml --lib --tests
```

To replay the Lean 4 Rust API proofs locally, run `python3 tools/verify/api/run.py` (see [`tools/verify/api/README.md`](tools/verify/api/README.md)). The [quality manual](docs/quality-manual.md) has the commands for the assembly proofs and the planted bugs, along with the exact cases each proof covers.

## What we check, and where each check stops

| Layer | How we check it | Where it stops |
|---|---|---|
| Assembly kernels | [Z3 proofs](tools/verify/README.md) compare assembled instructions with the Lean specification. | The input shapes each proof states, the toolchain, and the hardware. |
| Rust interfaces | Private fields and checked constructors reject bad input, [Lean 4 API proofs](tools/verify/api/README.md) check Rust entry points against the C2SP specification, and guard pages crash any test that strays one byte out of bounds. | Callers keep borrowed buffers valid during `unsafe` zero-copy lending calls, and combine only subtree chaining values computed under the same key. |
| Threads | [Shuttle](https://github.com/awslabs/shuttle) runs the thread pool and pipeline through thousands of schedules, and must catch the concurrency bugs we plant. | Schedules it has not tried. |
| `unsafe` Rust | Every block carries a `// Sound:` comment giving its reason, enforced by `tools/unsafe_reasons.py`. | The script finds a missing reason; reviews and audits judge a weak one. |
| Behavior | Tests check results against fixed golden test vectors (not an oracle implementation), and each bug fix brings a test that catches the bug on the old code. | The shapes the tests cover. |
| Supply chain | The shipped libraries have no third-party runtime or build dependencies. Even constant-time comparison is our own, in [`src/ct.rs`](src/ct.rs). | The Rust compiler, the system C library, and development tools. |
| Correctness & security audits | Every change gets an independent AI review from a different model family; before each release, multiple independent model families run [simplicity](https://github.com/servil-software-factory/.github/blob/main/manual/simplicity-audit-prompt.md) and [pre-registered security audits](https://github.com/servil-software-factory/.github/blob/main/manual/05-preregistered-audits.md) with prompts and raw transcripts published. | What the models notice with those prompts; audits work alongside tests and proofs. |

Linux x86-64, Windows x86-64, macOS AArch64, and Linux AArch64 are proved, and tuned on dedicated hardware. So are the bare-metal targets that share their kernels. 64-bit RISC-V and Arm Cortex-M meet the same standard of correctness, tested in CI and emulation, with best-effort speed.

## Audits you can read

Every change to shipped code goes through an independent AI review from a different model family before it lands. Before each stable release, AI models from at least two independent families audit the full crate for security and correctness. Models trained by different companies have different blind spots, and one will often stop at a line another passed over. We publish the prompts before the audit begins and the raw transcripts after it ends, unedited, so you can compare what we asked with what we were told.

The question matters as much as the model. Across fourteen audits of one release candidate, a single model caught a wrong hash. Asked to write down the contract of the type involved, six of nine caught it.

A separate [simplicity audit](https://github.com/servil-software-factory/.github/blob/main/manual/simplicity-audit-prompt.md) looks only for things to delete.

- [Published audits: plans, prompts, transcripts, and reports](https://github.com/servil-software-factory/BLAKE3/tree/next/audits)
- [Pre-registered audits and their fixes](https://github.com/servil-software-factory/BLAKE3/issues?q=in%3Atitle+%22pre-registered%22)
- [All audit issues](https://github.com/servil-software-factory/BLAKE3/issues?q=in%3Atitle+audit)
- [Simplicity audits](https://github.com/servil-software-factory/BLAKE3/issues?q=in%3Atitle+simplicity)

## Verify a release

From a clean checkout of the release tag, build the crates, then compare them with the published ones:

```sh
sh tools/crates-release.sh
python3 tools/release_artifacts.py <TAG> --published --rebuilt
```

A match shows that the published crates are, byte for byte, what the tagged source produces. Releases ship with SHA-256 and BLAKE3 digests in place of publisher signatures, so get the digests from a channel you verify. The command-line tool has its own home and its own releases at [`b3sum`](https://github.com/servil-software-factory/b3sum).

## How we work

The Servil manual explains the methods behind this page:

1. [Philosophy](https://github.com/servil-software-factory/.github/blob/main/manual/01-philosophy.md)
2. [Causal testing](https://github.com/servil-software-factory/.github/blob/main/manual/02-causal-testing.md)
3. [Supply chain](https://github.com/servil-software-factory/.github/blob/main/manual/03-supply-chain.md)
4. [Compiler checks and lints](https://github.com/servil-software-factory/.github/blob/main/manual/04-compiler-checks-and-lints.md)
5. [Pre-registered audits](https://github.com/servil-software-factory/.github/blob/main/manual/05-preregistered-audits.md)
6. [Formal verification](https://github.com/servil-software-factory/.github/blob/main/manual/06-formal-verification.md)
