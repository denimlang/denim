# Tools and Scripts

This guide covers the developer tools in `tools/`, helper scripts in `scripts/`, and useful debugging flags on the `denim` CLI.

For how these fit into the compiler and test workflow, see [compiler.md](compiler.md), [tests.md](tests.md), and [README.md](README.md).

## `tools/codemap`

`codemap` is a small Rust CLI in this workspace that reads the compiler's own Rust source (via `syn`) and prints a live map of crates, files, doc summaries, and item locations. Use it to explore the compiler without opening huge files or grepping blindly.

Build or rebuild the release binary (especially after editing `tools/codemap/`):

```sh
cargo build --release -p codemap
```

The four modes:

```sh
./target/release/codemap                     # whole workspace overview grouped by crate
./target/release/codemap compiler/mir/src/ir/mod.rs   # item signatures without bodies
./target/release/codemap --find <name>       # exact item definition with file and line range
./target/release/codemap --check             # check that .rs files have a top //! doc line
```

Notes on `codemap`:

- Passing a single file to `codemap <file>` is usually more useful than passing a whole crate directory.
- Under `codemap --check`, files inside the trusted core (`compiler/check/`, `compiler/certify/`, `compiler/lower/src/delete_checks.rs`) carry one `//!` line each, and other comments there are the maintainer's; see [CONTRIBUTING.md](../CONTRIBUTING.md).

## `scripts/`

### `scripts/bench_ports.py`

Benchmarks the Denim ports in `tests/ports/` (`jsmn` and `puff`) directly against their original C implementations (`jsmn.h`, `puff.c`). It generates deterministic ~1 MiB inputs, compiles both C and Denim (`denim build --emit-c`) with `clang` at each requested optimization level, checks that both print identical checksums, and reports median time per iteration.

Commands:

```sh
python3 scripts/bench_ports.py                                # all ports, -O0 and -O2
python3 scripts/bench_ports.py --port puff --opt -O2 -O3 --runs 7
python3 scripts/bench_ports.py --denim ./target/release/denim
```

### `scripts/build_toolchain.py`

Assembles the C toolchain that ships with Denim, for one host, from pinned official archives (llvm-mingw, an LLVM release for `dsymutil`, and the musl and compiler-rt sources that Linux programs are built with). It writes `target/toolchain/<host>/` and keeps the downloads in `target/toolchain/downloads/`. macOS hosts can only be assembled on macOS.

```sh
python3 scripts/build_toolchain.py --host macos-arm64
```

### `scripts/package_release.py`

Packs a built `denim` and that toolchain into `target/release-archives/`: a `.zip` for Windows hosts, a `.tar.xz` for the others.

```sh
cargo build --release -p denim-driver
python3 scripts/package_release.py --host macos-arm64 --denim target/release/denim
```

The `denim` of another host is cross-built with `cargo build --release -p denim-driver --target <triple>`, after `rustup target add <triple>`:

- Linux: `x86_64-unknown-linux-musl` and `aarch64-unknown-linux-musl`, with `CARGO_TARGET_<TRIPLE>_LINKER=rust-lld`. No C toolchain is needed, and the program runs on any Linux.
- Windows: `x86_64-pc-windows-gnullvm` and `aarch64-pc-windows-gnullvm`, with `<arch>-w64-mingw32-clang` of the whole llvm-mingw release as the linker (the trimmed toolchain lacks two libraries Rust asks for) and `RUSTFLAGS="-C target-feature=+crt-static"`.
- macOS: `aarch64-apple-darwin` and `x86_64-apple-darwin`, on a Mac.

### `scripts/smoke_test.py`

Run on the archive's own host: unpacks it into a temporary folder and checks, with an empty `PATH`, `build`, `run`, `test`, a trap with its call stack, a program that calls C, `denim cc` (one-step, `-c` then link, `-shared` error), and `--target` cross-builds (built, not run).

```sh
python3 scripts/smoke_test.py target/release-archives/denim-<version>-<host>.tar.xz
```

### `scripts/test_cc_projects.py`

Downloads pinned zlib and sqlite3 sources, checks their SHA-256, builds both with `denim cc` (including zlib via its own Makefile with `CC="denim cc"` on macOS/Linux), and runs a test program for each. Supports `--targets` to cross-build all four Windows and Linux targets on one host and `--run-dir` to run the resulting binaries on another host.

```sh
python3 scripts/test_cc_projects.py --archive target/release-archives/denim-<version>-<host>.tar.xz
```

## Which C compiler `denim` runs

In this order:

1. `DENIM_CC`, if set: a `clang` or `gcc` of your choice, as a name or a path. The other tools still come from `PATH`.
2. `libexec/denim-cc` beside the real `denim` program (a link to `denim` is followed), as in a release archive. Its linker, `dsymutil` and symbolizer are used too, never ones from `PATH`. Pure Denim and standard C programs need no host SDK on Windows, Linux or macOS (only Apple frameworks on macOS still use `SDKROOT` or `xcrun`). Target runtimes and import libraries are compiled from `lib/` into `<cache>/denim/rt/` on first use.
3. `clang` on `PATH`, which is what `cargo test` uses.

`-v` shows the commands that ran.

## `denim cc`

`denim cc` runs the bundled clang as a C compiler with Denim's bundled headers, linker and target runtime, passing through clang's own flags in order (including `-x c -` from stdin and `@file` response files) so `CC="denim cc"` works in Makefiles.

- `denim cc file.c -o app` compiles and links in one step; `-c`, `-S`, `-E`, `-fsyntax-only`, `-M`, `-MM`, `--version`, `--help` and `-print-*` skip link flags.
- `denim cc --target <name>` (or `--target=<name>`) cross-compiles for `linux-x86_64`, `linux-arm64`, `windows-x86_64`, `windows-arm64`, `macos-x86_64` and `macos-arm64`.
- `-lm`, `-lpthread` and `-ldl` link on Linux, Windows and macOS; unsupported modes such as `-shared`, C++ and Apple frameworks fail with a plain error naming the flag.
- Without a bundle, `denim cc` invokes `DENIM_CC` or `clang` from `PATH` with the arguments unchanged. Run `denim help cc` for Denim's help (`denim cc --help` goes to clang).

## Useful `denim` CLI flags for compiler work

When debugging compiler behavior, `denim` includes several built-in inspection options (see `denim help <command>` for full details):

- `-v` / `--verbose` - prints each compiler stage and its timing to stderr
- `--profile` - prints an aggregated per-stage timing breakdown
- `denim build --emit-c <file.den>` - writes out the generated C11 so you can inspect `cgen` output directly
- `denim build --target linux-x86_64 <file.den>` (or `linux-arm64`) - builds a static Linux program; needs the bundled toolchain
- `denim build --target windows-x86_64 <file.den>` (or `windows-arm64`) - builds a Windows `.exe`; without the bundled toolchain, put a `clang` with mingw-w64, such as llvm-mingw's, first on `PATH`. With `--emit-c` it shows the Windows C
- `denim report <path>` - prints checks that could not be proved statically, with source excerpts and fix hints. Its first line counts the program's own `unsafe` apart from the `unsafe` of std that it reaches
- `denim report --effects <path>` - for each function of the program and its packages, what it allocates, which capabilities it touches and what it may trap on, through the functions it calls. It may list more than a run does, and writes `unknown` where it cannot follow a call
- `denim review <path>` - lists what a person has to read before trusting a program: its `unsafe` code, the facts assumed about C and the authority granted in `package.toml`. std is left out
- `denim fmt <path>` - formats `.den` source files
- `denim fix <path>` - applies safe automatic rewrites
- `denim check --json <path>` - structured diagnostics (and `--hover`, `--definition`, `--complete`, `--actions` for editor tooling)
  - Each entry of `checks` has `cond`: the source text of the condition when it checks an `assert` of a type, such as `"i <= items.len"`, else `null`. One entry per assert and place; an assert joined with `&&` has one per part, each with the whole text.

## Related docs

- [README.md](README.md) - repository overview and contributor quickstart
- [compiler.md](compiler.md) - compiler stages and crate map
- [std.md](std.md) - standard library layout
- [tests.md](tests.md) - running unit, corpus, e2e, port, and tidy tests
