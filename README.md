# Denim

- **C** lets you blow your foot off at the speed of light.
- **Rust** confiscates the gun, makes you notarize `<'a, 'b: 'a>` in triplicate, and still panics at 2 AM when a slice index is off by one.
- **Go and npm** hand you a friendly helper package that quietly uploads `~/.ssh/id_ed25519` during `init()`.

**Denim** (`.den`) compiles to plain portable C11, runs at C's speed, reads like pseudocode, and makes the compiler **prove the math** before a single line of C leaves the building.

### A taste of `.den`

```rust
use std.mem

type SaneTemp = int in 60..=98

pub struct Brew {
    pub celsius: SaneTemp
    pub notes: []u8 // borrows `order` zero-copy; zero <'a> lifetimes harmed
}

// Written at 3:14 AM by an AI intern. Safe to ship at 3:15 AM.
pub fn pour(order: []u8) -> Option[Brew] {
    with Alloc = mem.none { // touch malloc() and the compiler calls security
        if order.len < 2 {
            return None
        }
        n := int(order[0])
        if n > order.len - 2 { // nice try, Heartbleed
            return None
        }
        celsius := SaneTemp(int(order[1])) else {
            return None // 4,000 C? brew your own magma
        }
        return Brew{celsius: celsius, notes: order[2..2 + n]}
    }
}

fn main() {
    mug := [u8(11), 92, 'o', 'a', 't', ' ', 'c', 'o', 'r', 't', 'a', 'd', 'o']
    if b := pour(mug) {
        headroom := 100 - b.celsius // proved >= 2 at compile time; physics intact
        ratio := 1000 / b.celsius // proved != 0 without an `if`; div-by-zero impossible
        print("{b.celsius}C ({headroom}C from steam, {ratio}x): {b.notes.raw_str()}")
    }
}
```

```text
$ denim check
checked brew: 9 checks, 9 proved, 0 run at runtime
```

*(Yes, `0 run at runtime`. Not "turned off in `--release` and good luck." Mathematically proved redundant, certified by a tiny checker, and erased from the emitted C11.)*

### Good luck sneaking anything past `package.toml`

```toml
[deps]
totally_innocent_left_pad = { path = "../left_pad" } # allow = [] by default
```

If `totally_innocent_left_pad` tries to read an environment variable, open a file, spawn a shell, or touch a network socket without your `package.toml` explicitly granting `allow = ["fs", "net", "proc", "vars"]`, it does not fail in production—**it fails to compile.** Supply-chain attacks reduced to a compiler diagnostic and hurt feelings.

---

Built for the software underneath everything: parsers, codecs, compression, protocols, daemons, and OS parts.

*Currently cooking in the oven. No public builds yet—star or watch if you are tired of choosing between `SIGSEGV`, `<'a>`, and `node_modules`.*
