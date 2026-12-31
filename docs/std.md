# Standard Library (`std/`)

The Denim standard library lives in `std/`, written in Denim itself and bundled directly into the compiler binary.

For the exported types and functions of a package, read its source, `std/<pkg>/<pkg>.den`. For the compiler stages that load and compile `std/`, see [compiler.md](compiler.md).

## Package layout

Each standard library package has its own folder under `std/` with a matching `.den` file:

| Package | Path | Role |
|---|---|---|
| `std.core` | `std/core/core.den` | Prelude loaded automatically (core helpers and traits/concepts) |
| `std.cli` | `std/cli/cli.den` | Command-line argument parsing |
| `std.fmt` | `std/fmt/fmt.den` | `fmt.Writer` and custom formatting support |
| `std.fs` | `std/fs/fs.den` | Filesystem operations and directory iteration |
| `std.io` | `std/io/io.den` | Readers, writers, buffered I/O, and I/O errors |
| `std.math` | `std/math/math.den` | Checked and saturating integer math |
| `std.mem` | `std/mem/mem.den` | Allocators (`heap`, `none`, arenas, buffers, limits) |
| `std.os` | `std/os/os.den` | OS environment, platform info (`os.Kind`), exit |
| `std.path` | `std/path/path.den` | Path manipulation and joining |
| `std.proc` | `std/proc/proc.den` | Child process spawning and pipes |
| `std.rand` | `std/rand/rand.den` | Pseudo-random numbers, and random bytes from the system (`rand.fill`) |
| `std.sim` | `std/sim/sim.den` | Deterministic simulation hooks (`--sim`) |
| `std.strings` | `std/strings/strings.den` | String utilities and numeric parsing (`parse_f64`, etc.) |
| `std.utf8` | `std/utf8/utf8.den` | UTF-8 validation, rune decoding and cuts between characters |

`<pkg>.den` also holds the package's documentation: a `//` block starting on line 1, followed by a blank line. Editors show it, as Markdown, when hovering the package name, and go-to-definition on that name opens the file. Without the blank line the comment belongs to the declaration below it. The same rule covers user packages (`src/<package name>.den`); headers in other files are notes on that file only.

Users import any package other than `std.core` with `use std.<pkg>` (for example, `use std.fs`). `std.core` is loaded automatically.

## How `std/` is wired into the compiler

Standard library sources are embedded at compile time rather than read from disk at runtime:

1. Registry (`compiler/sema/src/std_lib.rs`): `StdPkg` lists all built-in packages, their C symbol prefixes (`std_fs`, `std_io`, ...), their display file names, and embeds each `.den` file using `include_str!`. It also defines compiler-provided value intrinsics such as `mem.heap` and `mem.none`.
2. Loading and type checking (`compiler/sema/src/checker/std_pkgs.rs`): when user code writes `use std.<pkg>`, `sema` parses and checks the embedded `.den` source on demand and caches its exports.
3. Target-specific files: `StdPkg::sources` and the tidy suite support optional per-target files (`_<os>` such as `_windows`, `_posix`, `_macos`, `_linux`) alongside `<pkg>.den`.

## Pure Denim vs runtime intrinsics

Most standard library code is plain Denim (for example `std/path/path.den`, `std/cli/cli.den`, `std/utf8/utf8.den`). When a package needs OS calls, allocator hooks, or low-level hardware operations, it delegates to an internal `__rt_*` intrinsic:

- Intrinsic names start with `__rt_` (for example `__rt_fs_dir_next` in `std/fs/fs.den`, for simulated disks, or `__rt_int_checked_add` in `std/math/math.den`).
- Only `std/` packages may call `__rt_*` intrinsics; user code cannot call them directly.
- Each intrinsic is type-checked in `compiler/sema/src/checker/std_pkgs.rs` (using `StdIntrinsic` in `compiler/sema/src/types.rs`).
- Code generation maps each intrinsic to C11 in `compiler/cgen/src/emit/std_rt.rs`, backed by runtime C helpers in `compiler/cgen/runtime/*.h`.

## OS calls through facts files

`std.io`, `std.os`, `std.fs` and `std.proc` call the system from Denim. The C functions are declared in `std/<pkg>/*.facts`, one file for each target or shared C library, listed as `StdCLib` in `compiler/sema/src/std_lib.rs`, and picked with `switch target.os`. A name may be declared in only one facts file of a package.

What is still an intrinsic there, and why:

- `__rt_os_args`, on macOS and Linux: only the program's `main` is given the arguments. On Windows `os.args` reads the UTF-16 command line instead, since `main` gets it in the system's code page.
- `__rt_os_exit`: an `extern fn` cannot be `never`, and the checkers know this call ends the program.
- `__rt_stream_write`, `__rt_stream_read` and `__rt_stream_close`, for streams of `std.sim` only, which live in the program's own C. A stream that is dropped without `close` is also still closed by C (`denim_rt_stream_drop_raw`).

- The `__rt_fs_*` intrinsics, for simulated disks of `std.sim` only, which live in the program's own C. `__rt_fs_temp_dir` is also how `std.fs` asks whether such a disk stands in.

Calls that need a structure, a macro, a flag value or a C variable go through small functions in `std/<pkg>/*.h`. `std/wtf8.den` is part of `std.os`, `std.fs` and `std.proc` alike, each with its own private copy.

`std.os` is checked while `std.core` loads, because `target.os` needs `os.Kind`, so it cannot use `std.mem` or the functions of `std.core`.

## Capabilities (authority)

Denim tracks six gated OS capabilities per package in `compiler/sema/src/checker/authority.rs`:

- `fs:read`
- `fs:write`
- `net`
- `proc`
- `vars`
- `random`

In your own top-level program, calling `std.fs` or `std.proc` works without ceremony. In a library dependency, `sema` infers which capabilities the package reaches (directly or transitively through `std` intrinsics) and fails the build if the parent manifest's `allow = [...]` list does not grant them.

## Proofs are required in `std/`

The standard library is held to the strictest proof bar. The test `tidy_std_unproved_error` in `compiler/driver/tests/tidy.rs` checks every `std/` package with unproved checks treated as errors. Any runtime check you introduce inside `std/` must be proved away by the compiler, or that tidy test will fail.

## How to add or edit `std/` code

### Adding a pure Denim function to an existing package

1. Edit `std/<pkg>/<pkg>.den`.
2. Format it: `./target/release/denim fmt std/<pkg>/<pkg>.den` (or use the debug binary).
3. Add tests (in `tests/run/` or `compiler/driver/tests/e2e/`) and run `cargo test -p denim-driver --test tidy tidy_std_unproved_error` to confirm all checks in `std/` remain proved.

### Adding a new `__rt_*` intrinsic or a new `std` package

1. If adding a new package, create `std/<pkg>/<pkg>.den` and register it in `StdPkg` inside `compiler/sema/src/std_lib.rs`.
2. If adding an intrinsic, add a `StdIntrinsic` variant in `compiler/sema/src/types.rs`, type-check it in `compiler/sema/src/checker/std_pkgs.rs`, map any gated capability in `compiler/sema/src/checker/authority.rs`, and emit its C11 implementation in `compiler/cgen/src/emit/std_rt.rs` (plus a part in `compiler/cgen/runtime/*.h`, picked in `compiler/cgen/src/print/runtime_*.rs`, if it needs C helper code).
3. Run the full test suite.

## Related docs

- [README.md](README.md) - repository tour and contributor quickstart
- [compiler.md](compiler.md) - full compiler pipeline
- [tests.md](tests.md) - testing `std/` and running `tidy_std_unproved_error`
- [tools.md](tools.md) - `codemap` and the helper scripts
