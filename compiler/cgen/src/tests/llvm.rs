//! The LLVM backend: each program runs under the sanitizers and the leak counter, through IR
//! and through C, and the two must behave the same.

use std::fs;
use std::process::{Command, Output};

use super::{CgenTestDir, clang_available, lower_m3};
use crate::{TRAP_EXIT_CODE, emit_c, emit_llvm};

/// Compiles `files`, the first two of which may be IR and C, and runs the program.
fn build_and_run(dir: &CgenTestDir, files: &[(&str, &str)]) -> Output {
    let binary = dir.join(format!("bin-{}", files[0].0));
    let mut clang = Command::new("clang");
    clang.args([
        "-ffp-contract=off",
        "-fno-math-errno",
        "-fsanitize=undefined,address",
        "-fno-omit-frame-pointer",
        "-DDENIM_CHECK_LEAKS",
        // The IR names no target, and C flags mean nothing to it.
        "-Wno-override-module",
        "-Wno-unused-command-line-argument",
    ]);
    for (name, text) in files {
        let path = dir.join(name);
        fs::write(&path, text).expect("write source");
        clang.arg(path);
    }
    let built = clang.arg("-o").arg(&binary).output().expect("run clang");
    assert!(
        built.status.success(),
        "clang failed:\n{}",
        String::from_utf8_lossy(&built.stderr)
    );
    Command::new(binary).output().expect("run the program")
}

/// Runs `source` through both backends and returns what the IR one did.
fn both_backends(name: &str, source: &str) -> Option<Output> {
    if !clang_available() {
        return None;
    }
    let mir = lower_m3(name, source, false);
    let program = emit_llvm(&mir).expect("supported by the LLVM backend");
    let dir = CgenTestDir::new(name);
    let c = build_and_run(&dir, &[("prog.c", &emit_c(&mir))]);
    let llvm = build_and_run(
        &dir,
        &[
            ("prog.ll", &program.ll),
            ("companion.c", &program.companion_c),
        ],
    );
    assert_eq!(llvm.status.code(), c.status.code(), "{llvm:?}\n{c:?}");
    assert_eq!(
        String::from_utf8_lossy(&llvm.stdout),
        String::from_utf8_lossy(&c.stdout)
    );
    assert_eq!(
        String::from_utf8_lossy(&llvm.stderr),
        String::from_utf8_lossy(&c.stderr)
    );
    Some(llvm)
}

fn stdout_of(out: &Output) -> String {
    String::from_utf8_lossy(&out.stdout).into_owned()
}

const LAYOUT: &str = "\
struct Mixed {
    a: u8
    b: i64
    c: bool
    d: i16
    e: f32
    f: i8
    h: u64
}

enum Inner {
    Nothing
    Small(x: i8, y: u8)
    Wide(z: i64, w: bool)
}

enum Outer {
    Empty
    One(v: Inner)
    Two(a: Inner, b: Mixed)
}

fn twist(m: Mixed) -> Mixed {
    return Mixed{a: m.a - 1, b: m.b, c: !m.c, d: m.d - 1, e: m.e, f: m.f - 1, h: m.h}
}

fn show(o: Outer) {
    switch o {
        case .Empty: print(\"empty\")
        case .One(.Small(x, y)): print(\"small {x} {y}\")
        case .One(.Wide(z, w)): print(\"wide {z} {w}\")
        case .One(.Nothing): print(\"nothing\")
        case .Two(_, b): print(\"two {b.a} {b.d} {b.f} {b.h} {b.e}\")
    }
}

fn main() {
    m := Mixed{a: 200, b: -5, c: false, d: -300, e: 1.5, f: -100, h: 18446744073709551615}
    show(.Empty)
    show(.One(.Small(-128, 255)))
    show(.One(.Wide(-9223372036854775807, true)))
    show(.One(.Nothing))
    show(.Two(.Nothing, twist(m)))
}
";

#[test]
fn llvm_lays_out_mixed_structs_and_nested_enums_as_c_does() {
    let Some(out) = both_backends("llvm_layout.den", LAYOUT) else {
        return;
    };
    assert_eq!(
        stdout_of(&out),
        "empty\nsmall -128 255\nwide -9223372036854775807 true\nnothing\n\
         two 199 -301 -101 18446744073709551615 1.5\n"
    );
}

const NUMBERS: &str = "\
fn low() -> i8 { return -128 }
fn high() -> u8 { return 255 }
fn big() -> u64 { return 18446744073709551615 }

fn nan() -> f64 {
    mut z := 0.0
    z = 0.0
    return z / z
}

fn say(n: int, r: bool) -> bool {
    print(\"say {n}\")
    return r
}

fn main() {
    a := low()
    b := high()
    print(\"{a} {b} {int(a)} {int(b)} {a < i8(0)} {b > u8(127)}\")
    print(\"{a % i8(-1)} {a >> 3} {w8(200) + w8(100)} {w32(4000000000) * w32(3)}\")
    u := big()
    print(\"{u / 2} {u % 10} {u > u / 2} {u >> 63}\")
    n := nan()
    print(\"{n == n} {n != n} {n < 1.0} {n >= n}\")
    x := 255.9
    print(\"{u8(x)} {i8(-128.9)} {int(-2147483647.9)}\")
    y := say(1, false) && say(2, true)
    z := say(3, true) || say(4, true)
    w := say(5, true) && say(6, false) || say(7, true)
    print(\"{y} {z} {w}\")
    print(\"{i32(nan())}\")
}
";

#[test]
fn llvm_numbers_short_circuits_and_a_float_trap_match_c() {
    let Some(out) = both_backends("llvm_numbers.den", NUMBERS) else {
        return;
    };
    assert_eq!(out.status.code(), Some(i32::from(TRAP_EXIT_CODE)));
    assert_eq!(
        stdout_of(&out),
        "-128 255 -128 255 true true\n0 -16 44 3410065408\n\
         9223372036854775807 5 true 1\nfalse true false false\n255 -128 -2147483647\n\
         say 1\nsay 3\nsay 5\nsay 6\nsay 7\nfalse true true\n"
    );
}

const OWNED: &str = "\
struct Cfg {
    name: string
    limit: int
    xs: [..]int
}

fn apply(f: fn(int) -> Cfg, x: int) -> Cfg { return f(x) }

fn make(own base: Cfg) -> fn(int) -> Cfg {
    return own (extra: int) => {
        mut c := base.clone()
        c.limit += extra
        c.xs.push(extra)
        return c
    }
}

fn main() {
    xs := [..]int{1, 2}
    cfg := Cfg{name: \"a name long enough to be copied\", limit: 3, xs: own xs}
    f := make(own cfg)
    r := apply(f, 10)
    s := apply(f, 20)
    print(\"{r.name} {r.limit} {s.limit} {s.xs.len}\")
    g := (x: int) => r.limit + x + s.limit
    print(g(1))
}
";

#[test]
fn llvm_closures_capturing_structs_free_what_they_own() {
    let Some(out) = both_backends("llvm_closures.den", OWNED) else {
        return;
    };
    assert_eq!(out.status.code(), Some(0), "{out:?}");
    assert_eq!(
        stdout_of(&out),
        "a name long enough to be copied 13 23 3\n37\n"
    );
}

#[test]
fn llvm_running_out_of_stack_is_the_same_crash_report() {
    let source = "\
struct Big { a: [64]int }

fn down(n: int, b: Big) -> int {
    if n < 0 { return 0 }
    mut c := b.clone()
    c.a[n % 64] = n
    return down(n + 1, c) + c.a[0]
}

fn main() {
    print(\"start\")
    print(down(0, Big{}))
}
";
    let Some(out) = both_backends("llvm_stack.den", source) else {
        return;
    };
    assert_eq!(out.status.code(), Some(i32::from(TRAP_EXIT_CODE)));
    assert!(
        String::from_utf8_lossy(&out.stderr).contains("`down` recursed too deeply"),
        "{out:?}"
    );
}

#[test]
fn llvm_ir_names_the_source_lines_and_variables() {
    let source = "\
struct Point { x: int }

fn area(p: Point) -> int {
    mut total := p.x * 2
    total += 1
    return total
}

fn main() {
    print(area(Point{x: 4}))
}
";
    let mir = lower_m3("llvm_debug.den", source, false);
    let ir = emit_llvm(&mir).expect("supported by the LLVM backend").ll;
    for expected in [
        "!DISubprogram(name: \"area\"",
        "!DILocalVariable(name: \"p\"",
        "!DILocalVariable(name: \"total\"",
        "name: \"Point\"",
        "!DILocation(line: 5,",
    ] {
        assert!(ir.contains(expected), "no `{expected}` in:\n{ir}");
    }
}

const ATOMICS: &str = "\
mut SMALL: Atomic[u8] = Atomic.new(u8(250))
mut WRAP: Atomic[w16] = Atomic.new(w16(65535))
mut WIDE: Atomic[u64] = Atomic.new(u64(7))
mut FLAG: Atomic[bool] = Atomic.new(false)

fn step(n: u8) -> u8 {
    return n
}

fn main() {
    print(\"{WRAP.add(w16(2))} {WRAP.load()}\")
    WIDE.store(18446744073709551614)
    print(\"{WIDE.compare_exchange(0, 1)} {WIDE.add(1)} {WIDE.load()}\")
    print(\"{FLAG.compare_exchange(false, true)} {FLAG.compare_exchange(false, true)} {FLAG.load()}\")
    print(\"{SMALL.add(step(5))} {SMALL.load()}\")
    print(\"{SMALL.add(step(1))}\")
}
";

#[test]
fn llvm_does_atomic_operations_and_traps_on_their_overflow_as_c_does() {
    let Some(out) = both_backends("llvm_atomics.den", ATOMICS) else {
        return;
    };
    assert_eq!(
        out.status.code(),
        Some(i32::from(TRAP_EXIT_CODE)),
        "{out:?}"
    );
    assert_eq!(
        stdout_of(&out),
        "65535 1\nfalse 18446744073709551614 18446744073709551615\ntrue false true\n250 255\n"
    );
}

const BARE_RETURN: &str = "\
fn show(n: int) {
    if n > 0 {
        print(n)
        return
    }
    print(0)
}

fn main() {
    show(1)
}
";

/// A debugger stops on a line only if some instruction is said to come from it.
#[test]
fn llvm_gives_a_bare_return_its_own_line() {
    let mir = lower_m3("bare_return.den", BARE_RETURN, false);
    assert!(emit_c(&mir).contains("#line 4 \"bare_return.den\"\n    return;"));
    let ll = emit_llvm(&mir).expect("supported by the LLVM backend").ll;
    assert!(ll.contains("!DILocation(line: 4,"), "{ll}");
}
