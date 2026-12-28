# Denim Repository Guide

This folder (`docs/`) explains how this repository is laid out and how to work in it. It is written for humans who want to read the codebase, fix a bug, add a test, or contribute a feature.

If you are looking for the language overview, see [README.md](../README.md). The language specification, design principles and roadmap are not public yet.

## Guides in this folder

- [compiler.md](compiler.md) - how the compiler pipeline works, what each crate owns, and the trusted-core boundary
- [std.md](std.md) - how the standard library in `std/` is written, embedded, capability-checked, and extended
- [tests.md](tests.md) - how unit tests, the file corpus, e2e suites, C ports, and tidy checks work
- [tools.md](tools.md) - how to use `tools/codemap` and the scripts in `scripts/`

## Top-level layout

```text
denim/
  compiler/   The Denim compiler, split into 10 Rust crates in pipeline order
  docs/       Contributor and architecture guides (you are here)
  scripts/    Python and shell helpers (release packaging, corpus runs, port benchmarks)
  std/        Built-in standard library packages written in Denim (.den)
  tests/      File-based language tests (run/, reject/), C ports, and test data
  tools/      Developer tools built in this workspace (codemap)
  Cargo.toml  Rust workspace manifest and lint rules
  README.md   High-level introduction to Denim
  CONTRIBUTING.md  Rules for changes and pull requests
```

## Prerequisites and first build

You need:

- A recent Rust toolchain (see `rust-version` in [Cargo.toml](../Cargo.toml); edition 2024)
- `clang` (used by `denim build` / `denim run` and the sanitizer test suites to compile generated C11)
- Python 3 (only needed for the helpers in `scripts/`)

Build the compiler and run a program:

```sh
cargo build --release
./target/release/denim run hello.den
```

Build the workspace navigation tool `codemap`:

```sh
cargo build --release -p codemap
./target/release/codemap
```

Run `denim help` to see all compiler subcommands (`new`, `run`, `build`, `test`, `check`, `report`, `fix`, `fmt`, `update`, `version`).

## How to contribute

Read [CONTRIBUTING.md](../CONTRIBUTING.md) for the rules and the checks to run. To find your way in:

1. Start in [compiler.md](compiler.md) to find which crate or folder owns the behavior you want to change.
2. Use `codemap --find <name>` or `codemap <file>` to locate functions and types. See [tools.md](tools.md).
3. See [tests.md](tests.md) for where each kind of test goes.

## House rules to know early

- No `unsafe` Rust in the compiler (`#![forbid(unsafe_code)]` is enforced workspace-wide in [Cargo.toml](../Cargo.toml)).
- Clippy warnings and functions over 200 lines (`clippy::too_many_lines`) are denied.
- No new external Rust crate dependencies are added to [Cargo.toml](../Cargo.toml) without a maintainer's approval.
- Formatting is enforced for both Rust (`cargo fmt`) and Denim source under `std/`, `tests/run/`, `tests/ports/`, and `tests/packages/` (`denim fmt`).
- Generated C11 must compile cleanly under `-std=c11 -Wall -Wextra -Werror -pedantic -fno-strict-aliasing` and pass AddressSanitizer and UndefinedBehaviorSanitizer.
- Keep the trusted core (`compiler/check/`, `compiler/certify/`, and `compiler/lower/src/delete_checks.rs`) minimal and easy to audit. See [compiler.md](compiler.md) for details.
