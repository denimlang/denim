# Denim

**Denim is a systems language that is simple, enjoyable and proven safe.**

What it can't prove, it still checks. What a dependency can touch, you decide.

> **Status:** early and in development. There are [ready-made downloads](#install), but it is not ready for real use. [What works and what doesn't](#what-works-today) is listed below.

## Why it exists

Most of the software underneath everything is written in C: image decoders, archive tools, network stacks, firmware. C is fast and runs everywhere, but one wrong length can hand over the machine.

Dependencies make this harder every year. Programs pull in more of them, and any one can read files or open a connection without anyone noticing. Someone still has to decide whether to trust all that code.

Denim's answer is to have the compiler do more of that work. It should prove that code stays in bounds, does not overflow and keeps the rules written in its types. A person should only need to review what a function promises, what a package may access, and the few places marked `unsafe`.

## What it looks like

A parser for a small message: one byte of channel, one byte of length, then the body.

```
use std.mem

type Channel = int in 1..=16

pub struct Message {
    pub channel: Channel
    pub body: []u8 // borrows from the input, no copy
}

pub fn parse(input: []u8) -> Option[Message] {
    with Alloc = mem.none { // allocating in here is a compile error
        if input.len < 2 {
            return None
        }
        channel := Channel(int(input[0])) else {
            return None
        }
        n := int(input[1])
        if n > input.len - 2 {
            return None
        }
        return Message{channel: channel, body: input[2..2 + n]}
    }
}

fn main() {
    packet := [u8(3), 5, 'h', 'e', 'l', 'l', 'o']
    if m := parse(packet) {
        print("channel {m.channel}: {m.body.raw_str()}")
    }
}
```

```text
$ denim check
checked message: 6 checks, 6 proved, 0 run at runtime
```

Every bounds, overflow and range check in this program is proved, so none of them is in the generated C.

Remove the `if n > input.len - 2` test, and a package that requires proofs no longer builds:

```text
src/main.den:19:48  in parse: slice bounds could be out of range (`[checks] unproved = "error"`)
   19 │ return Message{channel: channel, body: input[2..2 + n]}
      │                                        ───────────────

      known    2 + n in 2..=257 (line 19), input.len >= 2 (line 12)
      missing  2 + n <= input.len

  hint: guard with `if 2 + n <= input.len { ... }`
```

## When something can't be proved

The check stays in the program, in every build. There is no release mode that drops it. `denim report` lists each one and says what was missing:

```
fn average(xs: []int) -> int {
    mut total := 0
    for x in xs {
        total += x
    }
    return total / xs.len
}
```

```text
sum:4:9  in average: could overflow int
    4 │ total += x

      missing  total + x fits in int

sum:6:12  in average: divisor could be 0
    6 │ return total / xs.len
      │        ──────────────

      known    xs.len >= 0
      missing  xs.len != 0

  hint: guard with `if xs.len != 0 { ... }`

sum: 5 checks, 3 proved, 2 run at runtime
```

If a check fails while the program runs, the program stops and names the line. A package can set `unproved = "error"` to refuse anything that isn't proved.

## Dependencies get only what you allow

Your own package can use files, the network, processes and environment variables freely. A dependency starts with none of them:

```toml
[deps]
left_pad = { path = "../left_pad" }
```

If `left_pad` reads an environment variable, the build fails and shows where:

```text
left_pad/src/left_pad.den:4:12: package `left_pad` uses `vars` (reads environment variables), which is not allowed by `package.toml`
                 4 │ key := os.var("AWS_SECRET_ACCESS_KEY") or ""
                   │        ───────────────────────────────
fix package.toml:6 │ left_pad = { path = "../left_pad", allow = ["vars"] }
```

C code is the exception: the compiler can't see what a C function does. It counts as using everything unless its declaration says otherwise, and that declaration is trusted.

## What works today

Working:

- The core language: structs, enums, generics, closures, ownership, and views that borrow without copying
- The prover, and a separate checker that must accept each proof before a check is removed
- Dependency permissions
- Calls into C, inside `unsafe`
- A standard library for files, processes, text, maps and sets
- `denim build`, `run`, `test`, `check`, `report`, `fix` and `fmt`
- macOS, and Linux and Windows on x86_64 and arm64. Development happens on macOS.

Not working yet:

- **Intel Macs:** there is no ready-made archive for them yet.
- **Signing:** the programs are not signed, so Windows and macOS may warn when they are first opened.
- **Exporting to C:** a Denim library can't be called from C yet.
- **Threads, networking and async:** designed, not built.

## Known limits

- **Expect soundness bugs.** Code without `unsafe` should never read freed memory or lose a check it needs. Bugs that broke this have been found and fixed during development, and there are probably more.
- **Proofs are only as good as the compiler.** A mistake in the checker, the C generator or the C compiler can still produce a wrong program. The compiler has had no outside review.
- **Some failures are not covered.** Very deep recursion crashes, and running out of memory stops the program unless the code uses the forms that return an error.
- **Proving takes some learning.** Code that is correct sometimes has to be written another way before the compiler can prove it.

## Speed

Denim compiles to C11, so it gets the C compiler's optimizer. Two C libraries were ported to compare against the originals, on one Mac at `-O2`:

| Port | Time compared with C |
|---|---|
| `puff` (decompression) | 1.01x |
| `jsmn` (JSON tokens) | 1.20x |

## Where it is going

The first real goal is to replace a small, widely used C library: same header, same behavior, passing the original's own tests. A C project could then use it without installing Denim, and read a report of what was proved, what is still checked and what is `unsafe`.

Longer term, the aim is a language for the code everything else depends on: parsers, codecs, compression, protocols, firmware and system tools. It should stay small enough for one person to learn completely.

Denim is not meant for web apps, scripting or machine learning. It has no garbage collector and no exceptions.

## Install

Download the archive for your system from the [latest release](https://github.com/denimlang/denim/releases/latest), unpack it and put the `denim` folder on `PATH`. There are archives for macOS on Apple Silicon, and for Linux and Windows on x86_64 and arm64.

They bring their own C compiler and linker. macOS also needs Apple's Command Line Tools (`xcode-select --install`), and Linux needs a few system libraries, listed with the release.

## Build it

You need a recent Rust toolchain and `clang`.

```sh
git clone https://github.com/denimlang/denim.git
cd denim
cargo build --release
echo 'fn main() { print("hello") }' > hello.den
./target/release/denim run hello.den
```

`denim help` lists the commands. [docs/README.md](docs/README.md) explains how the compiler, standard library and tests are laid out.

## Following along

Star or watch this repository to hear about new releases. If you find something that is wrong or unclear, please open an issue. To send a change, read [CONTRIBUTING.md](CONTRIBUTING.md).

## License

Licensed under either of [MIT](LICENSE-MIT) or [Apache License 2.0](LICENSE-APACHE), at your option.

Code from other projects keeps its own license, named in the file: Ryu and Wuffs in `compiler/cgen/src/print/`, and the C originals and their ports under `tests/ports/`.
