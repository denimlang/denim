//! `denim report --effects`, `denim review` and the `unsafe` counts: what a reader is shown
//! must be the same every run, and must never say less than the program can do.

use crate::c_ffi::{assert_ok, write_tree};
use crate::common::clang_available;

/// The report without its count of std's `unsafe`, which must be there. The count changes
/// whenever std does, so tests of other things do not name it.
pub(crate) fn without_std_unsafe(report: &str) -> String {
    let end = report
        .find(" unsafe in std")
        .unwrap_or_else(|| panic!("no count of std's `unsafe` in:\n{report}"));
    let start = report[..end].rfind(", ").expect("a comma before the count");
    format!(
        "{}{}",
        &report[..start],
        &report[end + " unsafe in std".len()..]
    )
}

/// Runs `denim` twice and returns the output, which must not differ.
fn twice(dir: &std::path::Path, args: &[&str]) -> String {
    let first = assert_ok(dir, args);
    let second = assert_ok(dir, args);
    assert_eq!(
        first,
        second,
        "`denim {}` differs between runs",
        args.join(" ")
    );
    first
}

/// The rows of one function in `denim report --effects`, with wrapped lines joined.
fn rows_of(report: &str, function: &str) -> String {
    let heading = format!("  {function}  ");
    let start = report
        .find(&heading)
        .unwrap_or_else(|| panic!("no `{function}` in:\n{report}"));
    let block = report[start..].split("\n\n").next().unwrap_or_default();
    block.replace(",\n               ", ", ")
}

/// The row `label` of `function`.
fn row(report: &str, function: &str, label: &str) -> String {
    let rows = rows_of(report, function);
    rows.lines()
        .find_map(|line| line.trim_start().strip_prefix(label))
        .unwrap_or_else(|| panic!("no `{label}` row for `{function}` in:\n{rows}"))
        .trim()
        .to_string()
}

fn effects(name: &str, source: &str) -> String {
    let dir = write_tree(name, &[("main.den", source)]);
    twice(dir.path(), &["report", "--effects", "main.den"])
}

fn assert_row(report: &str, function: &str, label: &str, parts: &[&str]) {
    let found = row(report, function, label);
    for part in parts {
        assert!(
            found.contains(part),
            "expected `{part}` in `{label}` of `{function}`, got `{found}`\n{report}"
        );
    }
}

#[test]
fn effects_show_allocations_nobody_wrote_as_a_call() {
    let report = effects(
        "effects_hidden_alloc",
        "\
struct Name {
    s: string
    fn clone(self) -> Name {
        return Name{s: self.s.clone()}
    }
}

fn text(n: int) -> string {
    return \"n={n}\"
}

fn copy(n: Name) -> Name {
    return n.clone()
}

fn closure(k: int) -> int {
    f := own () => k
    return f()
}

fn insert(mut m: Map[string, int]) {
    m.set(\"a\", 1)
}

fn nothing(a: int in 0..10) -> int {
    return a + 1
}

fn main() {
    mut m := Map.new()
    insert(mut m)
    print(text(1))
    _ := copy(Name{s: \"x\"})
    print(closure(2) + nothing(3))
}
",
    );
    assert_row(&report, "fn text", "allocates", &["string formatting"]);
    assert_row(&report, "fn text", "may trap", &["out of memory"]);
    assert_row(&report, "fn Name.clone", "allocates", &["a copy (`clone`)"]);
    assert_row(&report, "fn copy", "allocates", &["a copy (`clone`)"]);
    assert_row(&report, "fn closure", "allocates", &["an `own` closure"]);
    assert_row(
        &report,
        "fn insert",
        "allocates",
        &["list growth (via `Map[string, int].set`)"],
    );
    assert_row(
        &report,
        "fn main",
        "allocates",
        &["list growth", "string formatting"],
    );
    assert_eq!(row(&report, "fn nothing", "allocates"), "nothing");
    assert_eq!(row(&report, "fn nothing", "touches"), "nothing");
    assert_eq!(row(&report, "fn nothing", "may trap"), "nothing");
}

#[test]
fn effects_follow_drop_eq_format_and_named_functions() {
    let report = effects(
        "effects_hidden_calls",
        "\
use std.fs
use std.fmt

struct Temp {
    n: int
    fn drop(mut self) {
        _ := fs.exists(\"x\")
    }
}

struct Key {
    n: int
    fn eq(self, other: Key) -> bool {
        assert(self.n < 100)
        return self.n == other.n
    }
}

struct Loud {
    n: int
    fn format(self, mut w: fmt.Writer) {
        assert(self.n < 10)
        w.write(\"loud\")
    }
}

fn scope() {
    _ := Temp{n: 1}
}

fn over(mut t: Temp) {
    t = Temp{n: 2}
}

fn emptied(mut ts: [..]Temp) {
    ts.clear()
}

fn same(a: []Key, b: []Key) -> bool {
    return a == b
}

fn show(x: Loud) {
    print(x)
}

fn double(x: int) -> int {
    return x * 2
}

fn named() -> int {
    g := double
    return g(3)
}

fn down(n: int) -> int {
    g := down
    if n <= 0 {
        return 0
    }
    return g(n - 1)
}

fn main() {
    scope()
    show(Loud{n: 500})
    print(named() + down(3))
}
",
    );
    for function in ["fn scope", "fn over", "fn emptied"] {
        assert_row(&report, function, "touches", &["fs:read"]);
    }
    // A requirement of `eq` is checked at no `==`, so the report does not call it proved.
    assert_row(&report, "fn same", "may trap", &["assert or rule"]);
    assert_row(&report, "fn show", "may trap", &["assert or rule"]);
    assert_row(
        &report,
        "fn named",
        "may trap",
        &["overflow (via `double`)"],
    );
    assert_row(&report, "fn down", "may trap", &["stack overflow"]);
    assert_row(&report, "fn main", "touches", &["fs:read (via `scope`)"]);
}

#[test]
fn effects_say_unknown_where_a_function_value_cannot_be_followed() {
    let report = effects(
        "effects_unknown",
        "\
concept Sink {
    fn put(mut self, n: int)
}

struct Ops {
    f: fn(int) -> int
}

fn apply(o: Ops) -> int {
    return o.f(1)
}

fn outer(o: Ops) -> int {
    return apply(o)
}

fn never[S: Sink](mut s: S) {
    s.put(1)
}

fn main() {
    print(\"x\")
}
",
    );
    for function in ["fn apply", "fn outer", "fn never"] {
        assert_eq!(row(&report, function, "allocates"), "nothing seen");
        assert_eq!(row(&report, function, "touches"), "nothing seen");
        assert_row(
            &report,
            function,
            "unknown",
            &["so it may do more than is listed"],
        );
    }
}

#[test]
fn effects_include_the_programs_own_allocator() {
    let report = effects(
        "effects_allocator",
        "\
use std.fs
use std.mem

struct Logger {
    count: int
    unsafe fn allocate(mut self, parent: Alloc, len: int > 0, align: int > 0) -> Option[RawMutPtr[u8]] {
        _ := fs.remove(\"alloc.log\")
        unsafe {
            return parent.allocate(len, align)
        }
    }
    unsafe fn resize(mut self, parent: Alloc, p: RawMutPtr[u8], old: int > 0, new: int > 0, align: int > 0) -> Option[RawMutPtr[u8]] {
        unsafe {
            return parent.resize(p, old, new, align)
        }
    }
    unsafe fn free(mut self, parent: Alloc, p: RawMutPtr[u8], len: int > 0, align: int > 0) {
        unsafe {
            parent.free(p, len, align)
        }
    }
}

fn grow() {
    mut xs := [..]int{}
    xs.push(1)
}

fn main() {
    log := mem.Root.new(Logger{count: 0})
    with Alloc = log.alloc() {
        grow()
    }
}
",
    );
    assert_row(
        &report,
        "fn grow",
        "touches",
        &["fs:write (via an allocator)"],
    );
}

#[test]
fn effects_refuse_the_flags_of_the_other_report() {
    let dir = write_tree("effects_flags", &[("main.den", "fn main() {}\n")]);
    for args in [
        ["--effects", "--short", "main.den"],
        ["--effects", "main.den:1", "-v"],
    ] {
        let out = crate::common::denim_cmd()
            .arg("report")
            .args(args)
            .current_dir(dir.path())
            .output()
            .expect("run denim");
        assert_eq!(out.status.code(), Some(2), "{args:?}");
    }
}

const APP_MANIFEST: &str = "\
[package]
name = \"app\"
version = \"0.1.0\"

[deps]
h = { path = \"../h\", allow = [\"fs\"] }

[test-deps]
t = { path = \"../t\", allow = [\"net\", \"proc\"] }

[c.m]
headers = [\"stdlib.h\"]
";

const APP: &str = "\
use h
use m
use std.mem

fn main() {
    x := unsafe { m.abs(-1) }
    arena := mem.Arena.new(64)
    with Alloc = arena.alloc() {
        print(h.there())
    }
    print(x)
}

test \"address\" {
    unsafe {
        y := 1
        _ := RawPtr(y).addr()
    }
}
";

#[test]
fn review_and_report_count_the_programs_unsafe_apart_from_stds() {
    let dir = write_tree(
        "review_package",
        &[
            ("app/package.toml", APP_MANIFEST),
            ("app/src/main.den", APP),
            (
                "app/facts/m.facts",
                "extern fn abs(n: c_int) -> c_int {\n    caps []\n}\n",
            ),
            (
                "h/package.toml",
                "[package]\nname = \"h\"\nversion = \"0.1.0\"\n",
            ),
            (
                "h/src/h.den",
                "use std.fs\n\npub unsafe fn raw() {}\n\npub fn there() -> bool {\n    return fs.exists(\"x\")\n}\n",
            ),
            (
                "t/package.toml",
                "[package]\nname = \"t\"\nversion = \"0.1.0\"\n",
            ),
            ("t/src/t.den", "pub unsafe fn poke() {}\n"),
        ],
    );
    let app = dir.path().join("app");

    let review = twice(&app, &["review"]);
    assert!(
        review.starts_with("app: 4 unsafe, 1 assumed fact, 2 grants\n"),
        "{review}"
    );
    for part in [
        "unsafe fn raw",
        "unsafe fn poke",
        "src/main.den:6   ",
        "unsafe block in test \"address\"",
        "facts/m.facts:1  `m.abs` uses no capability",
        "package.toml:6  `h` may use fs",
        "package.toml:9  `t` may use net, proc (test-deps)",
    ] {
        assert!(review.contains(part), "expected `{part}` in:\n{review}");
    }
    assert!(
        !review.contains("std/"),
        "std is reviewed with the compiler:\n{review}"
    );

    let report = twice(&app, &["report", "--short"]);
    let first = report.lines().next().unwrap_or_default();
    assert!(first.contains(", 2 unsafe, "), "{report}");
    assert!(first.contains(" unsafe in std, 1 C call"), "{report}");
    assert!(!report.contains("std/mem/mem.den:1"), "{report}");

    let effects = twice(&app, &["report", "--effects"]);
    assert_row(&effects, "fn main", "may trap", &["crash in C `m.abs`"]);
    assert_row(
        &effects,
        "fn main",
        "allocates",
        &["whatever C `m.abs` does"],
    );
    assert_row(&effects, "fn main", "touches", &["fs:read"]);

    if clang_available() {
        let built = assert_ok(&app, &["build"]);
        assert!(built.contains(", 2 unsafe, 1 C call"), "{built}");
    }
}

#[test]
fn review_of_a_safe_program_lists_nothing() {
    let dir = write_tree(
        "review_safe",
        &[("main.den", "fn main() {\n    print(\"x\")\n}\n")],
    );
    assert_eq!(
        twice(dir.path(), &["review", "main.den"]),
        "main.den: 0 unsafe, 0 assumed facts, 0 grants\n"
    );
}

#[test]
fn effects_name_no_function_the_compiler_made() {
    let report = effects(
        "effects_made_names",
        "\
struct Range {
    lo: int
    hi: int
    assert(lo + 1 <= hi)
}

fn half(n: int) -> int {
    assert(n > 0)
    return n / 2
}

fn raise(mut r: Range, n: int) {
    r.lo = n
}

fn call_it() -> int {
    f := half
    return f(2)
}

fn main() {
    mut r := Range{lo: 1, hi: 10}
    raise(mut r, 2)
    print(\"{call_it()} {r.lo}\")
}
",
    );
    assert_row(
        &report,
        "fn call_it",
        "may trap",
        &["assert or rule (via `half`)"],
    );
    assert_row(
        &report,
        "fn raise",
        "may trap",
        &["via the rules of `Range`"],
    );
    assert!(!report.contains("__"), "{report}");
}

#[test]
fn effects_follow_a_free_to_the_allocator_and_name_an_atomic_overflow() {
    let report = effects(
        "effects_free_and_atomic",
        "\
use std.mem

mut Hits := Atomic.new(i32(0))
mut Wrapping := Atomic.new(w32(0))

struct Counting: mem.Allocator {
    frees: i32

    unsafe fn allocate(mut self, parent: Alloc, len: int > 0, align: int > 0) -> Option[RawMutPtr[u8]] {
        return unsafe { parent.allocate(len, align) }
    }

    unsafe fn resize(mut self, parent: Alloc, p: RawMutPtr[u8], old: int > 0, new: int > 0, align: int > 0) -> Option[RawMutPtr[u8]] {
        return unsafe { parent.resize(p, old, new, align) }
    }

    unsafe fn free(mut self, parent: Alloc, p: RawMutPtr[u8], len: int > 0, align: int > 0) {
        self.frees += 1
        unsafe {
            parent.free(p, len, align)
        }
    }
}

unsafe fn give_back(a: Alloc, p: RawMutPtr[u8]) {
    unsafe { a.free(p, 8, 8) }
}

fn hit() {
    Hits.add(i32(1))
}

fn hit_wrapping() {
    Wrapping.add(w32(1))
}

fn main() {
    root := mem.Root[Counting].new(Counting{frees: 0})
    unsafe {
        a := root.alloc()
        p := a.allocate(8, 8) or { return }
        give_back(a, p)
    }
    hit()
    hit_wrapping()
}
",
    );
    assert_row(&report, "fn give_back", "may trap", &["overflow"]);
    assert_row(&report, "fn hit", "may trap", &["overflow"]);
    assert_row(&report, "fn hit_wrapping", "may trap", &["nothing"]);
}
