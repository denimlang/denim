# Denim

A systems language that is simple, enjoyable and proven safe.

What the compiler can prove costs nothing at runtime. What it can't, it checks.

*Assumes basic programming experience.*

## The problem it solves

Software underneath everything—image decoders, archive unpackers, network stacks, boot code—is mostly C. C is fast and runs everywhere, but trusts the programmer completely: one bounds or lifetime mistake can hand over a machine. Two newer shifts make this worse:

- **More code is written by AI.** Someone still has to check it, and C is hard to check.
- **Programs pull in hundreds of libraries.** Any dependency can quietly read files or hit the network unseen.

## What the language is

This is **a systems language with contracts**: the compiler **proves** your code is safe so you can trust it whoever or whatever wrote it, while doing everything C does at C's speed.

- **Easy to read.** Plain, short code with braces around every block.
- **Runs like C.** Compiles to portable C, so it runs fast wherever C runs.
- **Stops classic memory bugs.** No out-of-bounds reads, use-after-free, or data races. Low-level tricks stay available behind `unsafe`, so reviewers know where to look.
- **Libraries can't reach further than you allow.** Your own program may use files, the network, processes and environment variables freely; each library gets only what your manifest allows (`allow = ["net"]`), and the build fails if it reaches beyond that.
- **Built-in proofs.** The compiler proves code stays in bounds, does not overflow or crash, and obeys the rules in your types. A package can require everything to be proved; humans review only public promises, authority, and `unsafe`.

## What it looks like

*Illustrative examples; syntax lives in [spec/](https://github.com/Lauel09/denim-notes/blob/main/spec/README.md).*

```rust
struct Counter {
    value: int

    fn increment(mut self) { self.value += 1 }
    fn current(self) -> int { return self.value }
}

mut counter := Counter{}
counter.increment()
print("count: {counter.current()}")     // count: 1
```

A type's fields come first, then its methods. `mut` marks anything that can change (`mut self`, `mut counter`); names without `mut` are fixed.

```rust
fn heal(mut p: Player, amount: int) {
    p.hp = math.min(p.hp + amount, p.max_hp)
}

for mut p in game.players {
    heal(mut p, 10)
}
```

Mutation appears in both the signature and the call site, so every change is visible where it happens.

```rust
use std.fs

pub fn load_settings(path: string) -> Result[Settings, IoError] {
    text := fs.read(path)?        // return error on failure
    return parse_settings(text)
}

port := parse_int(text) or 8080   // default on failure
```

No hidden exceptions: fallible functions return `Result`, `?` propagates errors, and `or` gives a default or leaves the block. Inside your own program `fs.read` just works; in a library it compiles only if the manifest grants `fs`.

```rust
fn clamp(x: int, lo: int, hi: int >= lo) -> int in lo..=hi {
    return if x < lo then lo else if x > hi then hi else x
}

type Percent = int in 0..=100

struct SortedList {
    items: [..]int
    assert(is_sorted(items))
}
```

Rules live in types (`..=` inclusive, `..` exclusive) and struct `assert`s. The compiler proves every rule when it can and checks it at runtime otherwise; routine bounds and overflow checks need no annotations.

## How it compares

| | C | Rust | Python | This language |
|---|---|---|---|---|
| Speed | fastest | fastest | slow | as fast as C (emits C) |
| Memory-safe | no | yes | yes | yes |
| Easy to read and learn | medium | hard | easy | easy |
| Limits what libraries can touch | no | no | no | yes |
| Proves stated rules | add-on tools | add-on tools | no | yes, built in |
| Direct C libraries | yes | with effort | with effort | yes |
| Runs everywhere C runs | yes | most places | needs Python | yes |

## What it is for

- Untrusted-input code: file formats, network protocols, parsers, codecs.
- Foundational software: system libraries, OS components, firmware, build tools.
- Drop-in incremental replacements for C libraries without changing callers.

## What it is not for

- Web apps and backends (Go, TypeScript).
- ML research (Python, Mojo).
- Visual desktop GUI builders.

## Next

- Read [docs/README.md](docs/README.md) (or jump straight to [docs/compiler.md](docs/compiler.md)) to see how the compiler, standard library, tests, and tools in this repository are structured and how to contribute.
- Read [principles.md](https://github.com/Lauel09/denim-notes/blob/main/principles.md) for the identity, constitution, and prover philosophy, or [spec/README.md](https://github.com/Lauel09/denim-notes/blob/main/spec/README.md) for the language specification.

## Build and run

```sh
cargo build --release
./target/release/denim run hello.den
```

Status: early. Milestones M1–M3 are done (syntax, types, enums, the memory model, the first prover); see [plan.md](https://github.com/Lauel09/denim-notes/blob/main/plan.md).

## License

Licensed under either of [MIT](LICENSE-MIT) or [Apache License 2.0](LICENSE-APACHE), at your option.

Unless you say otherwise, any contribution you submit for inclusion is licensed under both, with no extra terms.

Code from other projects keeps its own license, named in the file: Ryu and Wuffs in `compiler/cgen/src/print/`, and the C originals and their ports under `tests/ports/`.
