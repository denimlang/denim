# Denim

- C lets you blow your foot off within a moment you didn't see coming.
- Rust takes away the gun, but now tortures you by making you notarize `<'a, 'b: 'a>` in triplicate, and still panics when your slice index is off by just one character.
- Go and npm hand you a friendly helper package that quietly uploads `~/.ssh/id_ed25519` during `init()`, and you never know it.

**Denim** (`.den`) compiles to plain portable C11/LLVM IR, runs at C's speed, reads like the code you always loved, and makes the compiler **prove the math** before a single line of C leaves the building.

### A taste of `.den`

```rust
use std.mem

type SaneTemp = int in 60..=98

pub struct Brew {
    pub celsius: SaneTemp
    pub notes: []u8 // borrows order zero-copy with zero <'a> lifetimes harmed!
}

// Written at 3:14 AM by an AI intern. Safe to ship at 3:15 AM.
pub fn pour(order: []u8) -> Option[Brew] {
    with Alloc = mem.none { // YOU touch malloc() and the compiler calls security to BEAT you up!
        if order.len < 2 {
            return None
        }
        n := int(order[0])
        if n > order.len - 2 { // nice try 
            return None
        }
        celsius := SaneTemp(int(order[1])) else {
            return None
        }
        return Brew{celsius: celsius, notes: order[2..2 + n]}
    }
}

fn main() {
    mug := [u8(11), 92, 'o', 'a', 't', ' ', 'c', 'o', 'r', 't', 'a', 'd', 'o']
    if b := pour(mug) {
        headroom := 100 - b.celsius // proved >= 2 at compile time
        ratio := 1000 / b.celsius // proved != 0 without an `if` div-by-zero is practically impossible
        print("{b.celsius}C ({headroom}C from steam, {ratio}x): {b.notes.raw_str()}")
    }
}
```

```text
$ denim check
checked brew: 9 checks, 9 proved, 0 run at runtime
```

*(Yes, `0 run at runtime`. Not "turned off in `--release` and good luck." Mathematically proved useless, certified by a tiny checker(my love), and erased from the emitted C11.)*

### Good luck trying to go past `package.toml`

```toml
[deps]
totally_innocent_left_pad = { path = "../left_pad" } # allow = [] by default
```

If `totally_innocent_left_pad` tries to read an environment variable, open a file, spawn a shell, or touch a network socket without your `package.toml` explicitly granting `allow = ["fs", "net", "proc", "vars"]`, it does not fail in production because it just fails to compile.

---

Built for the software underneath everything: parsers, codecs, compression, protocols, daemons, and OS parts.

*Currently in process. No public builds yet, star to keep an eye on here*
