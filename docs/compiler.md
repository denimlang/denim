# Compiler Architecture

This guide explains how `compiler/` turns `.den` source files into fast, checked C11 binaries. It also acts as a map to the rest of the repository docs:

- [Repository overview and contributor quickstart](README.md)
- [Standard library layout and intrinsics](std.md)
- [Tests, file corpus, C ports, and tidy checks](tests.md)
- [Tools (`codemap`) and helper scripts](tools.md)

## The pipeline at a glance

Denim compiles source code through a straight sequence of Rust crates. Each stage has one clear job and passes an explicit data structure to the next:

```text
  .den source files
        |
        v
  1. syntax      Lexing, parsing, AST, source formatting, diagnostic rendering
        |
        v  AST (SourceFile)
  2. sema        Name resolution, types, generics, capabilities, std loading
        |
        v  Typed HIR (HirModule)
  3. mir         Lowering HIR to a control-flow graph with explicit runtime checks
        |
        v  MIR (MirModule)
  4. check       [Trusted core] Ownership, views/loans, ghost rules, struct/element rules
        |
        v
  5. prove       [Untrusted] Abstract interpretation that finds proofs for checks
        |
        v  Proof certificates
  6. certify     [Trusted core] Re-verifies every proof certificate independently
        |
        v  Verified proofs
  7. lower       Deletes certified checks, inserts drops/ARC, erases dead ghosts
        |
        v  Lowered MIR
  8. cgen        Builds a safe C11 AST and prints strict ISO C11 + runtime helpers
        |
        v  .c file
  C compiler     clang / gcc compiles C11 to a native executable
```

Two extra crates sit alongside the pipeline:

- `pkg` reads and validates `package.toml` manifests and `package.lock` lockfiles.
- `driver` builds the `denim` command-line binary, wires all stages together, runs `denim test` and `denim report`, formats human-facing error explanations, and serves editor JSON queries.

## Stage by stage

### 1. `compiler/syntax` (`denim-syntax`)

Turns raw text into tokens and an Abstract Syntax Tree (AST), and formats Denim code back into text.

- Lexer (`src/lexer/`): hand-written tokenizer supporting Go-style newlines, string interpolation, and all reserved keywords (`src/token.rs`).
- Parser (`src/parser/`): recursive-descent parser for declarations, statements, patterns, and types, with a Pratt parser for expressions (`src/parser/expr.rs`). Large AST nodes stay boxed so deep nesting does not overflow debug stacks.
- Diagnostics (`src/span.rs`, `src/source_map.rs`, `src/render.rs`): maps byte spans across multi-file packages and renders source excerpts.
- Formatter (`src/fmt.rs`, `src/fmt_layout.rs`): powers `denim fmt`.

### 2. `compiler/sema` (`denim-sema`)

Resolves names, checks types and rules, monomorphizes generics, loads standard library packages, and emits typed High-level IR (HIR).

- Core type checking (`src/checker/`): declarations (`decls.rs`), functions (`fns.rs`), statements (`stmt.rs`), expressions (`expr.rs`), calls (`calls.rs`), methods (`methods.rs`), and switch exhaustiveness (`exhaustiveness.rs`).
- Contracts and rules (`src/checker/contracts.rs`, `src/checker/const_eval.rs`, `src/checker/purity.rs`): checks range types, struct asserts, and compile-time constants.
- Generics (`src/checker/generics.rs`, `src/checker/mono.rs`): checks concepts, infers type arguments, and produces monomorphized concrete definitions.
- Capabilities and allocation policies (`src/checker/authority.rs`, `src/checker/alloc_none.rs`, `src/checker/oom_error.rs`): infers which OS capabilities (`fs:read`, `fs:write`, `net`, `proc`, `vars`, `random`) a package uses and checks manifest `allow` lists.
- Types from later lines (`src/checker/first_use.rs`): `None` and `Map.new()` take theirs from their first use. A number local takes its type from its own line; where a body fails only for that, the earlier rule is run on the side to name the type to write, which `denim fix` does.
- Methods that may not allocate (`src/checker/alloc_none.rs`): a user's `eq`, `hash` and `drop`, through everything they call.
- Names std has given up (`src/checker/renamed.rs`): each with its `denim fix` rewrite.
- Standard library integration (`src/std_lib.rs`, `src/checker/std_pkgs.rs`): embeds `std/` sources and type-checks internal `__rt_*` runtime intrinsics. See [std.md](std.md).

### 3. `compiler/mir` (`denim-mir`)

Lowers typed HIR into Mid-level IR (MIR): a control-flow graph of basic blocks, locals, statements, and terminators (`src/ir/`).

- Explicit safety checks: every runtime check (bounds, integer overflow, division by zero, contract assert, panic, termination) is emitted as a standalone `MirStmt::Check` placed right before the operation it guards.
- Lowering (`src/lower/`): translates expressions, loops, switch patterns, closures, and contract checks (`src/lower/contracts/`).
- Backend boundary: MIR intentionally contains zero C-specific details so another backend (such as LLVM IR) can consume the same MIR later.
- Effects (`src/effects/`): what each function allocates, touches and may trap on, hidden calls included, for `denim report --effects`. It builds on the calls the termination check follows (`src/lower/recursion/calls.rs`), may list too much but never too little, and decides nothing about the program.

- Exposed locals (`src/exposure.rs`): finds the locals whose address was given out as a raw pointer. `prove` and `certify` both forget them after every statement that can run other code. `certify` relies on it, so it is reviewed like the trusted core.

### 4. `compiler/check` (`denim-check`)

Part of the trusted core. Runs directly on MIR to enforce memory and contract soundness before any optimization or proof runs.

- Ownership and moves (`src/ownership/`): tracks moves, borrows, mutable aliasing, and range/rule lending.
- Views and lifetimes (`src/views/`): tracks view origins across calls so references cannot outlive their owners or escape arenas.
- Rules and ghosts (`src/struct_rules.rs`, `src/elem_rules.rs`, `src/ghost.rs`, `src/liveness.rs`): verifies structural invariants and ghost variable rules.

### 5. `compiler/prove` (`denim-prove`)

The untrusted Layer 1 prover. It tries to prove that `MirStmt::Check` guards can never fail so they can be removed without losing safety.

- Abstract domain (`src/domain/`): target-independent integer intervals (`i128`), sparse difference bounds (`x - y <= c`), disequalities, affine definitions, and boolean branch facts. There is no external SMT solver such as Z3.
- Analysis (`src/analyze/`): forward abstract interpretation over MIR basic blocks, loop invariant checking, bounded loop unrolling, and bottom-up function summaries (`src/summary/`).
- Certificates (`src/recipe/`, `src/cert.rs`): turns abstract states into exact linear proof recipes that `certify` can independently check.
- Proof store (`src/store/`): caches verified certificates on disk keyed by function body, contracts, callee summaries, and prover version.

### 6. `compiler/certify` (`denim-certify`)

Part of the trusted core. Independently checks the linear proof certificates produced by `prove` (`src/linear/`).

`prove` can be complex and clever because a bug in `prove` can never silently make a program unsafe: if `prove` emits a bad certificate, `certify` rejects it and the runtime check stays in the binary.

### 7. `compiler/lower` (`denim-lower`)

Prepares MIR for code generation once checking and proof certification finish.

- Check deletion (`src/delete_checks.rs`): part of the trusted core; deletes only those `MirStmt::Check` statements whose proofs passed `certify`.
- Destructors and ARC (`src/drops.rs`): inserts deterministic LIFO drops, overwrite drops, and reference-count updates.
- Cleanup (`src/ghosts.rs`, `src/alloc_none_ghosts.rs`, `src/target.rs`): erases ghost locals that no remaining runtime check needs and prunes dead `target.os` branches.

### 8. `compiler/cgen` (`denim-cgen`)

Lowers MIR to a safe C11 syntax tree (`src/c_ast.rs`) and pretty-prints strict ISO C11 (`src/print/`).

- Emission (`src/emit/`): lowers types, statements, expressions, closures, clones, equality, formatting, lists, ARC/locks, and `std` intrinsics. Runs local liveness pruning (`src/emit/liveness.rs`) so generated C has no unused locals or labels.
- On-demand runtime helpers: plain C functions in `runtime/*.h` (allocators, formatting, OS/IO/FS wrappers, and vendored Ryu/Wuffs float conversion), in parts marked `#ifdef DENIM_USE_<NAME>`. `src/print/runtime_*.rs` picks the parts a program uses, so only those are emitted. The tidy test `tidy_c_runtime` compiles every part as strict C11.
- Strict C namespaces avoid collisions:
  - `denim_rt_` for runtime helpers and internal containers
  - `denim_fn_` for user functions and length-prefixed methods
  - `denim_ty_` for user structs and enums
  - `denim_c_` for top-level constants
  - `denim_ext_<lib>_<fn>` for the shims of `extern fn`
- C calls (`src/emit/shims.rs`): every `extern fn` is a small C function in a separate `.c` file per C package, which includes the real header and asserts the exact result type. The program only declares it, so another backend can reuse the shim files.

### 9. `compiler/pkg` (`denim-pkg`)

Handles multi-file packages and dependencies:

- `src/manifest.rs`: parses and validates `package.toml` (dependencies, `allow` capability grants, `[checks]` policy).
- `src/c_libs.rs`: parses and validates the `[c.name]` sections.
- `src/lockfile.rs`: generates, parses, and diffs `package.lock` (including capability diffs).

### 10. `compiler/driver` (`denim-driver`)

The user-facing `denim` executable:

- `denim review` (`src/review.rs`): the list of `unsafe` code, facts assumed about C and authority grants.
- Command dispatch and CLI help (`src/main.rs`, `src/help.rs`, `src/target.rs`, `src/pkg_cmds.rs`, `src/lock.rs`).
- Which C compiler and tools run: `DENIM_CC`, the toolchain beside `denim`, or `clang` on `PATH` (`src/toolchain.rs`).
- Build/run cache (`src/run_cache.rs`), test runner (`src/test_runner.rs`), and trap symbolization (`src/trap.rs`).
- Diagnostics and proof reports (`src/report/`): turns structured errors from `check` and unproved checks from `prove` into plain-English messages, source excerpts, and fix suggestions.
- Editor support (`src/json_out.rs`, `src/complete.rs`, `src/hover.rs`, `src/definition.rs`): powers `denim check --json` for the LSP.
- C (`src/c_pkg.rs`, `src/c_build.rs`): reads `facts/` and `c/`, makes each `[c.name]` a package of its own, compiles the shims (`-Wconversion -Werror`) and hand-written files, and turns a C error on a shim into a message at the facts line. Release builds with C use LTO so shims inline.
- Observability (`src/verbose.rs`, `src/profile.rs`): powers `-v` / `--verbose` and `--profile` stage timing.

## The trusted core

Denim splits proof finding from proof checking so that a human can audit the safety-critical code without reading the whole compiler:

- Trusted core: `compiler/check/`, `compiler/certify/`, and `compiler/lower/src/delete_checks.rs`.
- Untrusted prover: `compiler/prove/`.

Two design rules keep the trusted core small and readable:

1. The trusted core states facts; `driver/src/report/` writes the prose. Errors in `check/` carry spans, locals, types, and fix kinds rather than formatted multi-line explanations.
2. Comments inside `compiler/check/`, `compiler/certify/`, and `compiler/lower/src/delete_checks.rs` (outside test files) are the maintainer's review notes.

The workspace hygiene test `tidy_trusted_core_report` (see [tests.md](tests.md)) tracks the size of the trusted core and its assumption sources.

## Where to make a change

| What you want to do | Where to start |
|---|---|
| Add or change syntax, keywords, or formatting | `compiler/syntax/src/` |
| Add a type rule, built-in method, or capability rule | `compiler/sema/src/checker/` |
| Change how constructs lower to CFG or runtime checks | `compiler/mir/src/lower/` |
| Change ownership, view/loan, or contract checking | `compiler/check/src/` |
| Teach the prover to prove more checks | `compiler/prove/src/` |
| Change how proof certificates are verified | `compiler/certify/src/linear/` |
| Change drop/ARC insertion or ghost erasure | `compiler/lower/src/` |
| Change generated C11 or C runtime helpers | `compiler/cgen/src/emit/` and `compiler/cgen/src/print/` |
| Change CLI flags, reports, `denim fix`, or LSP JSON | `compiler/driver/src/` |
| Change `package.toml` or `package.lock` handling | `compiler/pkg/src/` |
| Add or update a standard library package | `std/<pkg>/` - see [std.md](std.md) |
| Add a test or check why a test failed | `tests/` or `compiler/driver/tests/` - see [tests.md](tests.md) |
| Search symbols | `tools/codemap/` - see [tools.md](tools.md) |

## Next docs to read

- [README.md](README.md) - workspace setup, full verification command list, and house rules
- [std.md](std.md) - how `std/` packages and `__rt_*` intrinsics plug into `sema` and `cgen`
- [tests.md](tests.md) - how to write and run unit, corpus, e2e, port, and tidy tests
- [tools.md](tools.md) - how to navigate the codebase with `codemap` and run helper scripts
