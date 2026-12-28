# Contributing to Denim

Thanks for helping. This page has the rules a change is reviewed against. For how the repository is laid out, start with [docs/README.md](docs/README.md).

## Before you start

- For a bug, open an issue with the smallest `.den` program that shows it, the output of `denim version`, and your system.
- For a change to the language, `std/` or the CLI, open an issue first. The language is kept small on purpose, and many ideas have already been weighed.
- Small fixes, tests and documentation can go straight to a pull request.

The design documents (principles, specification and plan) are not public yet. Some comments and messages name them, such as `principles.md` or `spec/checks.md`. If you need what one of them says, ask in an issue.

## Setup

You need a recent Rust toolchain (see `rust-version` in [Cargo.toml](Cargo.toml)) and `clang`.

```sh
cargo build --release
cargo build --release -p codemap
./target/release/denim run hello.den
```

`codemap` finds code in the compiler: `./target/release/codemap --find <name>` prints where a function, type or constant is defined. See [docs/tools.md](docs/tools.md).

## Making a change

- Keep a pull request to one topic.
- Add tests for what is now accepted and for what is now rejected. [docs/tests.md](docs/tests.md) says where each kind goes.
- Removing or renaming anything users write (syntax, a built-in, a `std` function, type, field or method) ships with its `denim fix` rewrite in the same change, and a test that the rewrite turns the old form into the new one.
- New external crates in `Cargo.toml` need a maintainer's approval first.
- Leave the version in `Cargo.toml` alone. Maintainers set it at release.

## Code style

- Write code a newcomer can follow on first read: plain names, one idea per function, and comments that say why.
- Prefer flat, plain code over helper layers that hide data flow.
- One file, one job. Keep tests beside their topic.
- Functions stay at or under 200 lines. A test that needs more may carry `#[allow(clippy::too_many_lines)]`.
- One idea, one implementation. Before adding a check or a helper, look for the code that already answers the same question and extend it.
- Replaced means deleted. When a new rule replaces old code, delete the old code in the same change.
- Nothing hidden. Every allocation, copy and runtime check the compiler adds must be visible in the source the user wrote or named in a message.
- Write documentation, comments and messages in plain words that can be typed on a normal keyboard.

## Compiler rules

### Rust

- No `unsafe` code, and no Clippy warnings. Both are enforced for the whole workspace.
- The parser is tested to a nesting depth of 256 in debug builds. Keep large `ExprKind`, `StmtKind` and `TypeKind` variants boxed, and move heavy parser helpers into `#[inline(never)]` functions, so stack frames stay small.

### The trusted core

The trusted core is `compiler/check/`, `compiler/certify/` and `compiler/lower/src/delete_checks.rs`. A mistake there can make Denim accept an unsafe program, so it is kept small enough to audit.

- It states facts: what failed and where. Fix lines, example code and longer wording are built in `compiler/driver/src/report/`.
- Its comments are the maintainer's review notes. Please don't add, edit or remove them, except in test files. Explain your code in the pull request instead.

### Language and type checking

- `[..]T` and `string` are the only containers the compiler knows. Every other container or algorithm, `Map` and `Set` included, is written in Denim under `std/` or in a package. Don't add a compiler type, method or statement for one. If Denim can't express it, propose a general feature that any user type could use.
- Runtime checks must match constant evaluation. For example, `<<` on a non-wrapping integer traps on overflow in both, while `wN` types wrap.
- Unused locals are hints, not errors. An ignored `Result` is an error.
- `switch` supports nested and comma-separated patterns, reports missing cases, and rejects duplicate or unreachable ones.

### MIR and generated C

- MIR is the boundary between the compiler and its backend. Keep C details, such as C types, headers and name mangling, out of MIR and every stage before `cgen`.
- Every runtime check is its own `MirStmt::Check`, placed before the operation it guards.
- C names keep to their prefixes: `denim_rt_` for the runtime and generated container types, `denim_fn_` for functions and methods, `denim_ty_` for structs and enums, and `denim_c_` for top-level constants.
- Generated C must compile cleanly with `-std=c11 -Wall -Wextra -Werror -pedantic -fno-strict-aliasing -fsanitize=undefined,address -fno-omit-frame-pointer`. In particular:
  - Mark trap helpers `_Noreturn`, and emit `denim_rt_trap` only when it is called.
  - Initialize every C local, and include `<stddef.h>` when `NULL` is used.
  - Leave out locals that are only written, doubled parentheses in `if` comparisons, and unused labels.

## Testing

While working, run only what your change touches:

```sh
cargo test -p <crate>
DENIM_CORPUS=<name> cargo test -p denim-driver --test corpus
cargo test -p denim-driver --test e2e <test_name>
```

Before opening a pull request, run the full set once:

```sh
cargo fmt --all -- --check
./target/release/codemap --check
cargo clippy --workspace --all-targets -- -D warnings
cargo test --workspace -q
```

Put an end-to-end test in the file for its topic under `compiler/driver/tests/e2e/`, and remove leftover `.pending-snap` files after snapshot tests.

## License

Unless you say otherwise, any contribution you submit for inclusion is licensed under both [MIT](LICENSE-MIT) and [Apache License 2.0](LICENSE-APACHE), with no extra terms.
