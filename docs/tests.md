# Testing Guide

Denim tests the compiler at five levels: crate unit tests, a file-based language corpus, end-to-end CLI tests, real-world C port parity tests, and workspace hygiene ("tidy") checks.

For how the compiler stages work, see [compiler.md](compiler.md). For contributor setup and the full verification gate, see [README.md](README.md).

## The five test layers

### 1. Crate unit tests

Every compiler crate (`compiler/*/src/tests*`) and `tools/codemap` has focused Rust unit tests for its own stage:

- `denim-syntax`: lexer, parser, precedence, error recovery, recursion depth, formatter
- `denim-sema`: type checking, mutability, const eval, enums, switch exhaustiveness, diagnostics
- `denim-mir`: HIR-to-MIR CFG lowering and explicit check emission
- `denim-check`: ownership, moves, views/loans, aliasing, ghost rules
- `denim-certify`: linear certificate verification and soundness checks
- `denim-prove`: abstract domain, loop invariants, summaries, soundness, proof store
- `denim-lower`: LIFO drops, overwrite drops, check deletion, ghost erasure
- `denim-cgen`: C11 code generation, leak checks, runtime traps

Run one crate's tests with:

```sh
cargo test -p denim-sema
```

### 2. File-based corpus (`tests/run/` and `tests/reject/`)

Small standalone `.den` programs live in `tests/run/` (programs that must compile and run or trap) and `tests/reject/` (programs that must fail compilation). They are executed by `compiler/driver/tests/corpus.rs`.

Each file declares its expected outcome in top-of-file comments:

For `tests/run/*.den`:

```text
// expect: hello           (one line per expected stdout line; exit code 0)
// expect-empty            (expects empty stdout and exit code 0)
// trap: file.den:12       (expects non-zero exit with trap at file.den:12)
// trap-contains: bounds   (optional extra substring check on trap stderr)
```

For `tests/reject/*.den`:

```text
// error-line: 7           (1-based line of the first diagnostic)
// error-contains: cannot  (expected substring in the rendered first diagnostic)
```

What the corpus soundness gate checks on every `tests/run/*.den`:

1. Compiles the program twice: once with the prover disabled and once with the prover enabled.
2. Compiles both generated C files with `clang` under `-std=c11 -Wall -Wextra -Werror -pedantic -fno-strict-aliasing -fsanitize=undefined,address -fno-omit-frame-pointer -DDENIM_CHECK_LEAKS`.
3. Runs both binaries and verifies that both produce the exact same stdout/exit/trap behavior with zero AddressSanitizer, UndefinedBehaviorSanitizer, or leak errors.

Filter the corpus by filename substring while iterating:

```sh
DENIM_CORPUS=switch cargo test -p denim-driver --test corpus
```

Unset `DENIM_CORPUS` to run the whole corpus.

### 3. End-to-end CLI tests (`compiler/driver/tests/e2e/`)

Tests that invoke the actual `denim` binary live in `compiler/driver/tests/e2e/`, split into one file per topic:

- `alloc.rs` - `with Alloc`, `Alloc.none`, arenas
- `cli.rs` - CLI subcommands, flags, `fmt`, `--emit-c`, run cache
- `contracts.rs` - type rules, struct/element/loop asserts under sanitizers
- `diagnostics.rs` - diagnostic layout, file paths, hints
- `error_sets.rs` - `Result`, inferred error sets, `?` wrapping
- `fix.rs` - `denim fix` rewrites
- `floats.rs` - `f32`/`f64` literals, printing, `parse_f64`
- `generics.rs` - generic functions/types, concepts, inference
- `language.rs` - core language semantics under sanitizers
- `lockfile_checks.rs` - `package.lock` and `[checks]` manifest policy
- `packages.rs` - multi-package layouts, manifests, `allow` authority
- `reports.rs` - `denim report` and prover output snapshots
- `requirements.rs` - function boundary requirements and aliasing
- `run_and_traps.rs` - exit codes, output ordering, trap formatting
- `test_blocks.rs` - `test` blocks and `denim test`

Put new end-to-end tests in the matching topic module rather than creating a new milestone-named file. Run a single test by name:

```sh
cargo test -p denim-driver --test e2e <test_name>
```

### 4. Real-world C ports (`tests/ports/`)

`tests/ports/` holds Denim ports of real C libraries beside their original C sources:

- `tests/ports/jsmn/` - JSON tokenizer (`jsmn.den` alongside `jsmn.h`)
- `tests/ports/puff/` - raw deflate decompressor (`puff.den` alongside `puff.c` / `puff.h`)

`compiler/driver/tests/ports_e2e.rs` compiles both the C reference and the Denim port (under ASan/UBSan and leak checks) and checks output parity on shared test vectors. Shared test fixtures live in `tests/data/`.

Run the port tests:

```sh
cargo test -p denim-driver --test ports_e2e
```

To benchmark the ports against C, see `scripts/bench_ports.py` in [tools.md](tools.md).

### 5. Packages (`tests/packages/`)

`tests/packages/bare_bones_proof/` shows that a package outside `std/` needs nothing from the compiler: it holds a ring buffer, a bump allocator and a binding to zlib. A test in `compiler/driver/tests/e2e/packages.rs` builds a program that uses it, in debug, release and under ASan/UBSan.

### 6. Workspace hygiene (`compiler/driver/tests/tidy.rs`)

`tidy.rs` enforces repo-wide health checks automatically as part of `cargo test`:

- `tidy_cargo_fmt_check` - checks `cargo fmt --all -- --check`
- `tidy_c_runtime` - compiles the C runtime (`compiler/cgen/runtime/*.h`) with clang `-std=c11 -Wall -Wextra -Werror -pedantic`
- `tidy_denim_fmt_check` - checks `denim fmt --check` on `std/`, `tests/run/`, `tests/ports/`, and `tests/packages/`
- `tidy_no_pending_snapshots` - fails if leftover `insta` `.pending-snap` or `.snap.new` files exist
- `tidy_no_compiled_binaries` - fails if stray ELF/Mach-O/PE binaries were left in the repo outside `target/`
- `tidy_trusted_core_report` - checks and reports line counts for the trusted core and assumption sources
- `tidy_std_unproved_error` - verifies that every `std/` package compiles with zero unproved runtime checks

Run tidy checks directly:

```sh
cargo test -p denim-driver --test tidy
```

## Where should my new test go?

- Testing an internal parser, type checker, MIR, prover, or C-emission detail -> add a unit test in that crate (`compiler/<crate>/src/tests*`).
- Testing a small self-contained `.den` program that should run, trap, or be rejected -> add a `.den` file in `tests/run/` or `tests/reject/`.
- Testing CLI flags, multi-file packages, `denim report`, `denim fix`, or `denim test` -> add a test in the matching topic file under `compiler/driver/tests/e2e/`.

## Fast loop vs full gate

While working on a change, run only what you touched:

```sh
cargo test -p <crate>
DENIM_CORPUS=<name> cargo test -p denim-driver --test corpus
cargo test -p denim-driver --test e2e <test_name>
```

Before finishing, run the full workspace gate:

```sh
cargo fmt --all -- --check
./target/release/codemap --check
cargo clippy --workspace --all-targets -- -D warnings
cargo test --workspace -q
```

If an `insta` snapshot test produces `.pending-snap` or `.snap.new` files, review and accept or delete them before running `tidy`.

## Related docs

- [README.md](README.md) - repository overview and contributor quickstart
- [compiler.md](compiler.md) - compiler stages and crate map
- [std.md](std.md) - standard library proof rules and `tidy_std_unproved_error`
- [tools.md](tools.md) - `codemap` and `bench_ports.py`
