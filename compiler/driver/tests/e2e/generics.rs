//! End-to-end tests for M8 generics, concepts, inference, distinct, and format.

use crate::common::{build_emit_and_run_san, denim_cmd, temp_dir};
use std::fs;
use std::path::Path;

fn run_san(dir: &Path, name: &str, src: &str) -> (String, String) {
    let path = dir.join(format!("{name}.den"));
    fs::write(&path, src).expect("write run src");
    let (c_src, san_out, _) = build_emit_and_run_san(&path, dir, name);
    assert!(
        san_out.status.success(),
        "case `{name}` failed under sanitizer:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&san_out.stdout),
        String::from_utf8_lossy(&san_out.stderr),
    );
    (c_src, String::from_utf8_lossy(&san_out.stdout).into_owned())
}

fn assert_check_fails(dir: &Path, name: &str, src: &str, needle: &str, require_fix: bool) {
    let path = dir.join(format!("{name}.den"));
    fs::write(&path, src).expect("write reject src");
    let out = denim_cmd()
        .args(["check", path.to_str().unwrap()])
        .output()
        .expect("denim check");
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        !out.status.success(),
        "expected `{name}` to fail check, got ok"
    );
    assert!(
        stderr.contains(needle),
        "case `{name}` missing `{needle}` in stderr:\n{stderr}"
    );
    if require_fix {
        assert!(
            stderr.contains("fix │") || stderr.contains("hint:"),
            "case `{name}` expected a fix hint in stderr:\n{stderr}"
        );
    }
}

#[test]
#[allow(clippy::too_many_lines)]
fn generics_borrow_free_entry() {
    let dir = temp_dir("m8_borrow_free_entry");

    assert_check_fails(
        &dir,
        "own_param_borrowed_slice",
        r#"
fn take[T](own x: T) -> T {
    return x
}

fn main() {
    s := "hello world"
    sub := s[0..5]
    _ := take(own sub)
}
"#,
        ".clone()",
        true,
    );

    assert_check_fails(
        &dir,
        "own_param_trim",
        r#"
fn take[T](own x: T) -> T {
    return x
}

fn main() {
    s := "  hi  "
    _ := take(s.trim())
}
"#,
        ".clone()",
        true,
    );

    assert_check_fails(
        &dir,
        "struct_field_borrowed",
        r#"
struct Box[T] {
    val: T,
}

fn main() {
    s := "hello"
    sub := s[0..3]
    _ := Box[string]{ val: sub }
}
"#,
        ".clone()",
        true,
    );

    assert_check_fails(
        &dir,
        "enum_field_borrowed",
        r#"
enum Wrap[T] {
    Empty,
    Val(x: T),
}

fn main() {
    s := "hello"
    sub := s[0..3]
    _ := Wrap[string].Val(sub)
}
"#,
        ".clone()",
        true,
    );

    assert_check_fails(
        &dir,
        "closure_returning_t_borrowed",
        r#"
fn apply[T](s: string, f: fn(string) -> T) -> T {
    return f(s)
}

fn main() {
    s := "  hi  "
    _ := apply(s, (x) => x.trim())
}
"#,
        ".clone()",
        true,
    );

    assert_check_fails(
        &dir,
        "view_type_arg_rejected",
        r#"
struct Box[T] {
    val: T,
}

fn main() {
    xs := [..]int{1, 2}
    v: []int = xs
    _ := Box[[]int]{ val: v }
}
"#,
        "view",
        false,
    );

    let ok_src = r#"
struct Box[T] {
    val: T,
}

enum Wrap[T] {
    Empty,
    Val(x: T),
}

fn borrow_ok[T](x: T) -> bool {
    _ := x
    return true
}

fn take[T](own x: T) -> T {
    return x
}

fn apply[T](s: string, f: fn(string) -> T) -> T {
    return f(s)
}

fn main() {
    s := "  hello  "
    sub := s[2..7]
    ok := borrow_ok(sub)
    t := take(sub.clone())
    b := Box[string]{ val: s.trim().clone() }
    w := Wrap[string].Val(sub.clone())
    r := apply(s, (x) => x.trim().clone())
    switch w {
    case Wrap.Val(v):
        print("{ok} {t} {b.val} {v} {r}")
    case Wrap.Empty:
        print("empty")
    }
}
"#;
    let (_, out) = run_san(&dir, "borrow_free_ok", ok_src);
    assert_eq!(out.trim(), "true hello hello hello hello");
}

#[test]
#[allow(clippy::too_many_lines)]
fn generics_definitions_and_mono() {
    let dir = temp_dir("m8_generics_def_mono");

    // 1. Generic fn, struct Stack[T], enum Tree[T], impl Stack[T], fn map[U], readable C names.
    let ok_src = r#"
struct Stack[T] {
    items: [..]T,
}

impl Stack[T] {
    fn new() -> Stack[T] {
        return Stack[T]{ items: [..]T{} }
    }

    fn push(mut self, own x: T) {
        self.items.push(own x)
    }

    fn pop(mut self) -> Option[T] {
        return self.items.pop()
    }

    fn map[U](self, f: fn(T) -> U) -> Stack[U] {
        mut out := Stack[U]{ items: [..]U{} }
        for i in 0..self.items.len {
            out.push(f(self.items[i]))
        }
        return out
    }
}

enum Tree[T] {
    Leaf(val: T),
    Node(left: ref Tree[T], right: ref Tree[T]),
}

fn id[T](own x: T) -> T {
    return x
}

fn main() {
    mut s := Stack[int].new()
    s.push(10)
    s.push(20)
    mut doubled := s.map((x) => x * 2)
    a := doubled.pop() or 0
    b := doubled.pop() or 0
    c := id[i8](i8(7))
    t := Tree[int].Leaf(42)
    v := switch t {
    case Tree.Leaf(x): x
    case Tree.Node(_, _): 0
    }
    print("{a} {b} {c} {v}")
}
"#;
    let (c_src, out) = run_san(&dir, "stack_tree_ok", ok_src);
    assert_eq!(out.trim(), "40 20 7 42");
    assert!(
        c_src.contains("Stack_int"),
        "expected readable C name `Stack_int` in C output:\n{c_src}"
    );
    assert!(
        c_src.contains("id_i8"),
        "expected readable C name `id_i8` in C output:\n{c_src}"
    );

    // 2. Specialized impl `impl Stack[int]` rejected.
    assert_check_fails(
        &dir,
        "impl_concrete_rejected",
        r#"
struct Stack[T] {
    items: [..]T,
}

impl Stack[int] {
    fn len(self) -> int {
        return self.items.len
    }
}
"#,
        "impl",
        false,
    );

    // 3. No zero `T`: `T{}`, `[4]T{}`, omitted `T` field rejected.
    assert_check_fails(
        &dir,
        "zero_t_struct_lit",
        r#"
fn z[T]() -> T {
    return T{}
}
"#,
        "zero",
        false,
    );
    assert_check_fails(
        &dir,
        "zero_t_array",
        r#"
fn z[T]() -> [4]T {
    return [4]T{}
}
"#,
        "zero",
        false,
    );
    assert_check_fails(
        &dir,
        "zero_t_omitted_field",
        r#"
struct Box[T] {
    val: T,
}

fn make[T]() -> Box[T] {
    return Box[T]{}
}
"#,
        "val",
        false,
    );

    // 4. Definition-time move check: `T` may own memory, so moving `x: T` twice fails at definition.
    assert_check_fails(
        &dir,
        "double_move_t_at_def",
        r#"
fn pair[T](own x: T) -> [2]T {
    return [x, x]
}
"#,
        "moved",
        false,
    );

    // 5. Endless instantiation stops at fixed depth with one error at the starting call.
    let endless_path = dir.join("endless_inst.den");
    fs::write(
        &endless_path,
        r#"
fn grow[T](own x: T) {
    grow[Option[T]](Some(own x))
}

fn main() {
    grow(1)
}
"#,
    )
    .expect("write endless");
    let endless_out = denim_cmd()
        .args(["check", endless_path.to_str().unwrap()])
        .output()
        .expect("denim check endless");
    assert!(!endless_out.status.success());
    let endless_err = String::from_utf8_lossy(&endless_out.stderr);
    assert!(
        endless_err.contains("grow(1)") && endless_err.contains("1 error"),
        "expected single error at starting call `grow(1)`, got:\n{endless_err}"
    );

    // 6. `--complete` and `--hover` show substituted signatures on `Stack[int]`.
    let ide_path = dir.join("stack_ide.den");
    fs::write(
        &ide_path,
        "struct Stack[T] {\n    items: [..]T,\n}\n\nimpl Stack[T] {\n    fn push(mut self, own x: T) {\n        self.items.push(own x)\n    }\n}\n\nfn main() {\n    mut s := Stack[int]{ items: [..]int{} }\n    s.push(5)\n}\n",
    )
    .expect("write ide");
    let hover_out = denim_cmd()
        .args([
            "check",
            "--json",
            "--hover",
            "13:8",
            ide_path.to_str().unwrap(),
        ])
        .output()
        .expect("denim hover");
    let hover_stdout = String::from_utf8_lossy(&hover_out.stdout);
    assert!(
        hover_stdout.contains("push(mut self, own x: int)"),
        "expected substituted hover signature on Stack[int], got:\n{hover_stdout}"
    );

    let comp_src = "struct Stack[T] {\n    items: [..]T,\n}\n\nimpl Stack[T] {\n    fn push(mut self, own x: T) {\n        self.items.push(own x)\n    }\n}\n\nfn main() {\n    mut s := Stack[int]{ items: [..]int{} }\n    s.\n}\n";
    let comp_path = dir.join("stack_comp.den");
    fs::write(&comp_path, comp_src).expect("write comp");
    let comp_out = denim_cmd()
        .args([
            "check",
            "--json",
            "--complete",
            "13:7",
            comp_path.to_str().unwrap(),
        ])
        .output()
        .expect("denim complete");
    let comp_stdout = String::from_utf8_lossy(&comp_out.stdout);
    assert!(
        comp_stdout.contains("push(mut self, own x: int)"),
        "expected substituted completion signature on Stack[int], got:\n{comp_stdout}"
    );
}

#[test]
#[allow(clippy::too_many_lines)]
fn generics_concepts_and_builtins() {
    let dir = temp_dir("m8_concepts");

    // 1. User concept + automatic matching + Key + Ordered (w64, string unsigned bytes) + Int.
    let ok_src = r#"
concept Stepper {
    fn step(mut self, n: int)
    fn value(self) -> int
}

struct Counter {
    n: int,
}

impl Counter {
    fn step(mut self, n: int) {
        self.n += n
    }

    fn value(self) -> int {
        return self.n
    }
}

fn advance[T: Stepper](mut x: T, k: int) -> int {
    x.step(k)
    return x.value()
}

fn same[T: Key](a: T, b: T) -> bool {
    return a == b
}

fn smaller[T: Ordered](a: T, b: T) -> bool {
    return a < b
}

fn safe_inc[T: Int](x: T) -> T {
    if x < 100 {
        return x + 1
    }
    return x
}

fn main() {
    mut c := Counter{ n: 10 }
    v := advance(mut c, 5)
    eq := same("hi", "hi")
    lt_w := smaller(w64(1), w64(2))
    lt_s := smaller("abc", "abd")
    lt_u := smaller("a", "b")
    n1 := safe_inc(50)
    n2 := safe_inc(i8(50))
    n3 := safe_inc(u8(50))
    print("{v} {eq} {lt_w} {lt_s} {lt_u} {n1} {n2} {n3}")
}
"#;
    let (_, out) = run_san(&dir, "concepts_ok", ok_src);
    assert_eq!(out.trim(), "15 true true true true 51 51 51");

    // 2. Verify `safe_inc[T: Int]` is proved & certified across all trapping integer types (0 unproved).
    let ok_path = dir.join("concepts_ok.den");
    let rep_ok = denim_cmd()
        .args(["report", ok_path.to_str().unwrap()])
        .output()
        .expect("denim report concepts_ok");
    let rep_ok_str = format!(
        "{}{}",
        String::from_utf8_lossy(&rep_ok.stdout),
        String::from_utf8_lossy(&rep_ok.stderr)
    );
    assert!(
        !rep_ok_str.contains("safe_inc"),
        "expected `safe_inc` checks to be completely proved & certified, got:\n{rep_ok_str}"
    );

    // 3. `[T: Int]` check failing for `i8` names `when T is i8` in `denim report`.
    let int_fail_path = dir.join("int_fail_i8.den");
    fs::write(
        &int_fail_path,
        r#"
fn bump[T: Int](x: T) -> T {
    if x < 100 && x >= 0 {
        return x + 50
    }
    return x
}

fn main() {
    a := bump(10)
    b := bump(i8(10))
    print("{a} {b}")
}
"#,
    )
    .expect("write int_fail_i8");
    let rep_fail = denim_cmd()
        .args(["report", int_fail_path.to_str().unwrap()])
        .output()
        .expect("denim report int_fail_i8");
    let rep_fail_str = format!(
        "{}{}",
        String::from_utf8_lossy(&rep_fail.stdout),
        String::from_utf8_lossy(&rep_fail.stderr)
    );
    assert!(
        rep_fail_str.contains("when T is i8"),
        "expected `when T is i8` in denim report, got:\n{rep_fail_str}"
    );

    // 4. Reject cases: missing method, wrong receiver mode, concept as value type, f64 not Key/Ordered, w64 not Int.
    assert_check_fails(
        &dir,
        "missing_concept_method",
        r#"
concept Stepper {
    fn step(mut self, n: int)
}

struct Empty {}

fn run[T: Stepper](mut x: T) {
    x.step(1)
}

fn main() {
    mut e := Empty{}
    run(mut e)
}
"#,
        "step",
        false,
    );

    assert_check_fails(
        &dir,
        "wrong_receiver_mode",
        r#"
concept Stepper {
    fn step(mut self, n: int)
}

struct Bad {}

impl Bad {
    fn step(self, n: int) {
        _ := n
    }
}

fn run[T: Stepper](mut x: T) {
    x.step(1)
}

fn main() {
    mut b := Bad{}
    run(mut b)
}
"#,
        "step",
        false,
    );

    assert_check_fails(
        &dir,
        "concept_as_value_type",
        r#"
concept Stepper {
    fn step(mut self, n: int)
}

fn bad(x: Stepper) {
    _ := x
}
"#,
        "concept",
        false,
    );

    assert_check_fails(
        &dir,
        "f64_not_key",
        r#"
fn same[T: Key](a: T, b: T) -> bool {
    return a == b
}

fn main() {
    _ := same(1.0, 2.0)
}
"#,
        "Key",
        false,
    );

    assert_check_fails(
        &dir,
        "f64_not_ordered",
        r#"
fn smaller[T: Ordered](a: T, b: T) -> bool {
    return a < b
}

fn main() {
    _ := smaller(1.0, 2.0)
}
"#,
        "Ordered",
        false,
    );

    assert_check_fails(
        &dir,
        "w64_not_int",
        r#"
fn bump[T: Int](x: T) -> T {
    return x + 1
}

fn main() {
    _ := bump(w64(1))
}
"#,
        "Int",
        false,
    );
}

#[test]
#[allow(clippy::too_many_lines)]
fn generics_cautious_escape_and_effects() {
    let dir = temp_dir("m8_escape_effects");

    // 1. Cautious escape: concept method returning string from local `T` cannot escape.
    assert_check_fails(
        &dir,
        "concept_return_local_escape",
        r#"
concept Named {
    fn label(self) -> string
}

fn leak[T: Named](own x: T) -> string {
    local := x
    return local.label()
}
"#,
        "local",
        false,
    );

    // 2. Cautious escape: concept method inside `mem.arena()` on outer `mut x: T` rejected.
    assert_check_fails(
        &dir,
        "concept_arena_mut_escape",
        r#"
use std.mem

concept Stepper {
    fn step(mut self, n: int)
}

fn bad[T: Stepper](mut x: T) {
    arena := mem.Arena.new(4096)
    with Alloc = arena {
        x.step(1)
    }
}
"#,
        "value cannot leave the arena block",
        false,
    );

    // 3. Cautious escape: closure parameter inside `mem.arena()` on outer `mut x: T` rejected.
    assert_check_fails(
        &dir,
        "closure_param_arena_mut_escape",
        r#"
use std.mem

fn bad[T](mut x: T, f: fn(mut T)) {
    arena := mem.Arena.new(4096)
    with Alloc = arena {
        f(mut x)
    }
}
"#,
        "value cannot leave the arena block",
        false,
    );

    // 4. Concept method entry requirement runs at entry, listed in `denim report` at call site,
    //    and rejected under `[checks] unproved = "error"` at the call site.
    let req_dir = dir.join("concept_req_pkg");
    fs::create_dir_all(req_dir.join("src")).expect("mkdir req_pkg");
    fs::write(
        req_dir.join("package.toml"),
        "[package]\nname = \"req_pkg\"\nversion = \"0.1.0\"\n\n[checks]\nunproved = \"error\"\n",
    )
    .expect("write package.toml");
    let req_main = req_dir.join("src/main.den");
    fs::write(
        &req_main,
        r#"
concept Stepper {
    fn step(mut self, n: int)
}

struct Pos {
    v: int,
}

impl Pos {
    fn step(mut self, n: int > 0) {
        self.v += n
    }
}

fn drive[T: Stepper](mut x: T, k: int) {
    x.step(k)
}

fn main() {
    mut p := Pos{ v: 0 }
    drive(mut p, 1)
}
"#,
    )
    .expect("write req main.den");
    let rep_out = denim_cmd()
        .args(["report", req_dir.to_str().unwrap()])
        .output()
        .expect("denim report concept req");
    let rep_text = format!(
        "{}{}",
        String::from_utf8_lossy(&rep_out.stdout),
        String::from_utf8_lossy(&rep_out.stderr)
    );
    assert!(
        rep_text.contains("req_pkg:22") && rep_text.contains("drive(mut p, 1)"),
        "expected concept entry requirement reported at call line 22 in denim report:\n{rep_text}"
    );
    let chk_out = denim_cmd()
        .args(["check", req_dir.to_str().unwrap()])
        .output()
        .expect("denim check unproved=error");
    assert!(
        !chk_out.status.success(),
        "expected unproved=error to reject concept entry requirement"
    );
    let chk_err = String::from_utf8_lossy(&chk_out.stderr);
    assert!(
        chk_err.contains("main.den:22") && chk_err.contains("drive(mut p, 1)"),
        "expected unproved=error at call site line 22, got:\n{chk_err}"
    );

    // 5. Concept method entry requirement traps at runtime when violated.
    let trap_src = r#"
concept Stepper {
    fn step(mut self, n: int)
}

struct Pos {
    v: int,
}

impl Pos {
    fn step(mut self, n: int > 0) {
        self.v += n
    }
}

fn drive[T: Stepper](mut x: T, k: int) {
    x.step(k)
}

fn main() {
    mut p := Pos{ v: 0 }
    drive(mut p, -3)
}
"#;
    let trap_path = dir.join("concept_req_trap.den");
    fs::write(&trap_path, trap_src).expect("write trap src");
    let trap_run = denim_cmd()
        .args(["run", trap_path.to_str().unwrap()])
        .output()
        .expect("denim run trap");
    assert!(
        !trap_run.status.success(),
        "expected concept entry requirement to trap on -3"
    );

    // 6. Allocation under `mem.none` found on instantiated call & reported at call in `main`.
    assert_check_fails(
        &dir,
        "alloc_none_at_call",
        r#"
use std.mem

concept Maker {
    fn make(self) -> string
}

struct HeapMaker {}

impl HeapMaker {
    fn make(self) -> string {
        return "hi".clone()
    }
}

fn run[T: Maker](x: T) -> string {
    return x.make()
}

fn main() {
    m := HeapMaker{}
    with Alloc = mem.none {
        _ := run(m)
    }
}
"#,
        "run(m)",
        false,
    );

    // 7. `oom = "error"` found on instantiated call & reported at call in `main`.
    let oom_dir = dir.join("oom_generic_pkg");
    fs::create_dir_all(oom_dir.join("src")).expect("mkdir oom_pkg");
    fs::write(
        oom_dir.join("package.toml"),
        "[package]\nname = \"oom_pkg\"\nversion = \"0.1.0\"\n\n[checks]\noom = \"error\"\n",
    )
    .expect("write oom package.toml");
    fs::write(
        oom_dir.join("src/main.den"),
        r#"
fn dup[T](x: T) -> T {
    return x.clone()
}

fn main() {
    a := dup(1)
    b := dup("hi")
    print("{a} {b}")
}
"#,
    )
    .expect("write oom main.den");
    let oom_out = denim_cmd()
        .args(["check", oom_dir.to_str().unwrap()])
        .output()
        .expect("denim check oom");
    assert!(!oom_out.status.success());
    let oom_err = String::from_utf8_lossy(&oom_out.stderr);
    assert!(
        oom_err.contains("dup(\"hi\")") && !oom_err.contains("dup(1)"),
        "expected oom error reported at call `dup(\"hi\")` only, got:\n{oom_err}"
    );

    // 8. Capability check on instantiated call (dep package calls generic with FsReader without `allow`).
    let cap_root = dir.join("cap_generic_pkg");
    let cap_dep = dir.join("cap_dep_pkg");
    fs::create_dir_all(cap_root.join("src")).expect("mkdir cap_root");
    fs::create_dir_all(cap_dep.join("src")).expect("mkdir cap_dep");
    fs::write(
        cap_dep.join("package.toml"),
        "[package]\nname = \"cap_dep\"\nversion = \"0.1.0\"\n",
    )
    .expect("write dep package.toml");
    fs::write(
        cap_dep.join("src/lib.den"),
        r#"
use std.fs

concept Reader {
    fn read_var(self) -> bool
}

struct FsReader {}

impl FsReader {
    fn read_var(self) -> bool {
        return fs.read("foo.txt").is_ok()
    }
}

fn run[T: Reader](x: T) -> bool {
    return x.read_var()
}

pub fn go() -> bool {
    r := FsReader{}
    return run(r)
}
"#,
    )
    .expect("write dep lib.den");
    fs::write(
        cap_root.join("package.toml"),
        format!(
            "[package]\nname = \"cap_root\"\nversion = \"0.1.0\"\n\n[deps]\ncap_dep = {{ path = \"{}\" }}\n",
            cap_dep.display()
        ),
    )
    .expect("write root package.toml");
    fs::write(
        cap_root.join("src/main.den"),
        "use cap_dep\n\nfn main() {\n    _ := cap_dep.go()\n}\n",
    )
    .expect("write root main.den");
    let cap_out = denim_cmd()
        .args(["check", cap_root.to_str().unwrap()])
        .output()
        .expect("denim check cap");
    assert!(
        !cap_out.status.success(),
        "expected capability error for unallowed fs in dep via generic"
    );
    let cap_err = String::from_utf8_lossy(&cap_out.stderr);
    assert!(
        cap_err.contains("fs") || cap_err.contains("allow"),
        "expected fs capability error, got:\n{cap_err}"
    );

    // 9. Shared write under an arena reported at call in `main`.
    assert_check_fails(
        &dir,
        "shared_write_arena_at_call",
        r#"
use std.mem

mut GLOBAL := Lock.new("init")

concept Sinker {
    fn sink(self)
}

struct LockSinker {}

impl LockSinker {
    fn sink(self) {
        GLOBAL.set("stored".clone())
    }
}

fn run[T: Sinker](x: T) {
    x.sink()
}

fn main() {
    s := LockSinker{}
    arena := mem.Arena.new(4096)
    with Alloc = arena {
        run(s)
    }
}
"#,
        "run(s)",
        false,
    );
}

#[test]
fn generics_type_inference() {
    let dir = temp_dir("m8_type_inference");

    // 1. Receiver-first inference + lifting on substituted params + untyped None + explicit type args.
    let ok_src = r#"
struct Stack[T] {
    items: [..]T,
}

impl Stack[T] {
    fn push(mut self, own x: T) {
        self.items.push(own x)
    }

    fn len(self) -> int {
        return self.items.len
    }
}

fn pick[T](own a: T, own b: T, first: bool) -> T {
    if first {
        return a
    }
    return b
}

fn wrap[T](own x: T) -> Option[T] {
    return x
}

fn main() {
    mut s := Stack[Option[int]]{ items: [..]Option[int]{} }
    s.push(5)
    s.push(None)
    p1 := pick[Option[int]](Some(10), 20, false) or 0
    p2 := pick(Some(30), None, true) or 0
    w := wrap(40) or 0
    print("{s.len()} {p1} {p2} {w}")
}
"#;
    let (_, out) = run_san(&dir, "inference_ok", ok_src);
    assert_eq!(out.trim(), "2 20 30 40");

    // 2. Conflict without lifting produces error with fix `pick[Option[int]](...)`.
    assert_check_fails(
        &dir,
        "conflict_option_fix",
        r#"
fn pick[T](own a: T, own b: T) -> T {
    _ := b
    return a
}

fn main() {
    _ := pick(Some(1), 2)
}
"#,
        "pick[Option[int]](",
        true,
    );

    // 3. In a generic body, a value never lifts into `T` just because `T` could be `Option`.
    assert_check_fails(
        &dir,
        "no_lift_into_bare_t",
        r#"
fn bad[T](x: int) -> T {
    return x
}
"#,
        "expected `T`",
        false,
    );
}

#[test]
#[allow(clippy::too_many_lines)]
fn distinct_types_e2e() {
    let dir = temp_dir("m8_distinct");

    // 1. Positive runtime test under sanitizers: literals, ops, comparisons, .len, indexing,
    //    built-in methods (.trim() -> plain string), distinct string -> read-only []u8,
    //    conversions in/out, and distinct types meeting Ordered / Int.
    let ok_src = r#"
type UserId = distinct u64
type Pos = distinct int > 0
type Name = distinct string

fn count_bytes(b: []u8) -> int {
    return b.len
}

fn lt_ord[T: Ordered](a: T, b: T) -> bool {
    return a < b
}

fn takes_str(s: string) -> int {
    return s.len
}

fn main() {
    a := UserId(10)
    b := UserId(20)
    c := a + b
    lt := lt_ord(a, b)
    raw_u64 := u64(c)

    p1 := Pos(3)
    p2 := Pos(4)
    p3 := p1 + p2

    nm := Name("  hi  ")
    trimmed := nm.trim()
    sliced := nm[2..4]
    nbytes := count_bytes(nm)
    tl := takes_str(trimmed)
    sl := takes_str(sliced)
    back := string(own nm)
    bl := takes_str(back)

    print("{raw_u64} {lt} {p3} {trimmed} {sliced} {nbytes} {tl} {sl} {bl}")
}
"#;
    let (_, out) = run_san(&dir, "distinct_ok", ok_src);
    assert_eq!(out.trim(), "30 true 7 hi hi 6 2 2 6");

    // 2. No mixing with base type.
    assert_check_fails(
        &dir,
        "distinct_no_mix_arith",
        r#"
type UserId = distinct u64
fn main() {
    a := UserId(1)
    b := u64(2)
    _ := a + b
}
"#,
        "UserId",
        false,
    );
    assert_check_fails(
        &dir,
        "distinct_no_mix_arg",
        r#"
type UserId = distinct u64
fn take(x: u64) { _ := x }
fn main() {
    a := UserId(1)
    take(a)
}
"#,
        "UserId",
        false,
    );

    // 3. `distinct string` cannot pass as `mut []u8`.
    assert_check_fails(
        &dir,
        "distinct_string_not_mut_u8",
        r#"
type Name = distinct string
fn mutate(mut b: []u8) { _ := b }
fn main() {
    mut n := Name("hi")
    mutate(mut n)
}
"#,
        "[]u8",
        false,
    );

    // 4. Conversions move owning values (`s` cannot be used after `Name(s)`).
    assert_check_fails(
        &dir,
        "distinct_conv_moves",
        r#"
type Name = distinct string
fn main() {
    s := "hello".clone()
    n := Name(own s)
    print("{s} {n}")
}
"#,
        "moved",
        false,
    );

    // 5. Conversions preserve the borrow (cannot escape local via `Name(s[0..2])` or `string(n)`).
    assert_check_fails(
        &dir,
        "distinct_conv_keeps_borrow",
        r#"
type Name = distinct string
fn bad() -> Name {
    s := "hello".clone()
    return Name(s[0..3])
}
"#,
        "borrows `s`",
        false,
    );
    assert_check_fails(
        &dir,
        "distinct_conv_out_keeps_borrow",
        r#"
type Name = distinct string
fn bad() -> string {
    s := "hello".clone()
    n := Name(s[0..3])
    return string(own n)
}
"#,
        "borrows `s`",
        false,
    );

    // 6. Rules checked on binary operator and compound-assign results (trap at runtime).
    let rule_trap_bin = dir.join("distinct_rule_bin.den");
    fs::write(
        &rule_trap_bin,
        r#"
type Pos = distinct int > 0
fn sub_pos(a: Pos, b: Pos) -> Pos {
    return a - b
}
fn main() {
    _ := sub_pos(Pos(3), Pos(5))
}
"#,
    )
    .expect("write rule bin");
    let bin_out = denim_cmd()
        .args(["run", rule_trap_bin.to_str().unwrap()])
        .output()
        .expect("run rule bin");
    assert!(
        !bin_out.status.success(),
        "expected Pos(3) - Pos(5) to trap on rule `> 0`"
    );

    let rule_trap_compound = dir.join("distinct_rule_compound.den");
    fs::write(
        &rule_trap_compound,
        r#"
type Pos = distinct int > 0
fn dec(mut a: Pos, b: Pos) {
    a -= b
}
fn main() {
    mut p := Pos(3)
    dec(mut p, Pos(5))
}
"#,
    )
    .expect("write rule compound");
    let comp_out = denim_cmd()
        .args(["run", rule_trap_compound.to_str().unwrap()])
        .output()
        .expect("run rule compound");
    assert!(
        !comp_out.status.success(),
        "expected `a -= b` on Pos to trap on rule `> 0`"
    );
}

#[test]
#[allow(clippy::too_many_lines)]
fn format_custom_and_generic_e2e() {
    let dir = temp_dir("m8_format");

    // 1. User `format`, `distinct` custom `format`, padding (counting pass), `mem.none` with built-in
    //    and non-allocating `format`, generic `[T: Show]` with user & built-in types, `{x=}` on bare `[T]`.
    let ok_src = r#"
use std.fmt
use std.mem

struct Point {
    x: int,
    y: int,
}

impl Point {
    fn format(self, mut w: fmt.Writer) {
        w.write("({self.x},{self.y})")
    }
}

type Secret = distinct string

impl Secret {
    fn format(self, mut w: fmt.Writer) {
        _ := self
        w.write_bytes("**")
        w.write_byte(42)
    }
}

concept Show {
    fn format(self, mut w: fmt.Writer)
}

fn show_it[T: Show](x: T) -> string {
    return "[{x}]"
}

fn dbg_any[T](x: T) -> string {
    return "{x=}"
}

fn main() {
    p := Point{ x: 3, y: 4 }
    sec := Secret("password")
    s1 := "{p}"
    s2 := "|{p:-8}|{p:8}|"
    s3 := "{sec}"
    g1 := show_it(p)
    g2 := show_it(42)
    g3 := show_it(true)
    g4 := show_it("hi")
    d1 := dbg_any(7)
    with Alloc = mem.none {
        n := 9
        print(n)
        print(p)
        print("{n} {p}")
    }
    print("{s1} {s2} {s3} {g1} {g2} {g3} {g4} {d1}")
}
"#;
    let (_, out) = run_san(&dir, "format_ok", ok_src);
    assert_eq!(
        out.trim(),
        "9\n(3,4)\n9 (3,4)\n(3,4) |(3,4)   |   (3,4)| *** [(3,4)] [42] [true] [hi] x = 7"
    );

    // 2. Stream error retention: writing multi-write `format` to a read-only stream keeps the first error.
    let err_stream_src = r#"
use std.fmt
use std.fs

struct Multi {}

impl Multi {
    fn format(self, mut w: fmt.Writer) {
        _ := self
        w.write("first")
        w.write("second")
        w.write("third")
    }
}

fn main() {
    f := fs.open("/dev/null") or { return }
    m := Multi{}
    res := f.write("{m}")
    _ := f.close()
    print("{res.is_err()}")
}
"#;
    let (_, stream_out) = run_san(&dir, "format_stream_err", err_stream_src);
    assert_eq!(stream_out.trim(), "true");

    // 3. Allocating `format` rejected inside `with Alloc = mem.none`.
    assert_check_fails(
        &dir,
        "format_alloc_in_mem_none",
        r#"
use std.fmt
use std.mem

struct AllocFmt {
    v: int,
}

impl AllocFmt {
    fn format(self, mut w: fmt.Writer) {
        tmp := "v={self.v}"
        w.write(tmp)
    }
}

fn main() {
    a := AllocFmt{ v: 1 }
    with Alloc = mem.none {
        print("{a}")
    }
}
"#,
        "mem.none",
        false,
    );

    // 4. Allocating `format` rejected under `oom = "error"`, while `print(n)` passes.
    let oom_dir = dir.join("format_oom_pkg");
    fs::create_dir_all(oom_dir.join("src")).expect("mkdir format_oom");
    fs::write(
        oom_dir.join("package.toml"),
        "[package]\nname = \"fmt_oom\"\nversion = \"0.1.0\"\n\n[checks]\noom = \"error\"\n",
    )
    .expect("write oom toml");
    fs::write(
        oom_dir.join("src/main.den"),
        r#"
use std.fmt

struct AllocFmt {
    v: int,
}

impl AllocFmt {
    fn format(self, mut w: fmt.Writer) {
        tmp := "v={self.v}"
        w.write(tmp)
    }
}

fn main() {
    n := 5
    print(n)
    a := AllocFmt{ v: 1 }
    print("{a}")
}
"#,
    )
    .expect("write oom main");
    let oom_out = denim_cmd()
        .args(["check", oom_dir.to_str().unwrap()])
        .output()
        .expect("denim check fmt oom");
    assert!(!oom_out.status.success());
    let oom_err = String::from_utf8_lossy(&oom_out.stderr);
    assert!(
        oom_err.contains("oom = \"error\""),
        "expected oom error for allocating format, got:\n{oom_err}"
    );

    // 5. `format` restrictions: no capability, global, Lock, or Atomic (direct and transitive).
    assert_check_fails(
        &dir,
        "format_no_cap",
        r#"
use std.fmt

struct Bad {}
impl Bad {
    fn format(self, mut w: fmt.Writer) {
        _ := self
        print("side effect")
        w.write("bad")
    }
}
fn main() {
    b := Bad{}
    print("{b}")
}
"#,
        "capability",
        false,
    );

    assert_check_fails(
        &dir,
        "format_no_global",
        r#"
use std.fmt

mut G := Atomic.new(0)
struct Bad {}
impl Bad {
    fn format(self, mut w: fmt.Writer) {
        _ := self
        v := G.load()
        w.write("{v}")
    }
}
fn main() {
    b := Bad{}
    print("{b}")
}
"#,
        "global",
        false,
    );

    assert_check_fails(
        &dir,
        "format_no_lock",
        r#"
use std.fmt

struct Bad {
    lk: Lock[int],
}
impl Bad {
    fn format(self, mut w: fmt.Writer) {
        v := self.lk.get()
        w.write("{v}")
    }
}
fn main() {
    b := Bad{ lk: Lock.new(1) }
    print("{b}")
}
"#,
        "Lock",
        false,
    );

    assert_check_fails(
        &dir,
        "format_no_atomic_transitive",
        r#"
use std.fmt

fn helper(a: Atomic[int]) -> int {
    return a.load()
}

struct Bad {
    a: Atomic[int],
}
impl Bad {
    fn format(self, mut w: fmt.Writer) {
        v := helper(self.a)
        w.write("{v}")
    }
}
fn main() {
    b := Bad{ a: Atomic.new(1) }
    print("{b}")
}
"#,
        "Atomic",
        false,
    );

    // 6. Generic `[T]` without a `format` bound rejects `{x}` with fix `{x=}`.
    assert_check_fails(
        &dir,
        "generic_unbounded_fmt_rejected",
        r#"
fn bad[T](x: T) {
    print("{x}")
}
"#,
        "x=",
        true,
    );
}

#[test]
fn generic_closure_param_result_borrows_nothing() {
    let dir = temp_dir("m8_closure_param_result");

    let (_, out) = run_san(
        &dir,
        "apply_closure_param",
        r#"
fn apply[T](own x: T, f: fn(T) -> T) -> T {
    return f(x)
}

fn inc(x: int) -> int {
    return x + 1
}

fn same(s: string) -> string {
    return s.clone()
}

fn same_list(xs: [..]int) -> [..]int {
    return xs.clone()
}

fn main() {
    a := apply(5, inc)
    s := apply("hi", same)
    xs := apply(list(1, 2, 3), same_list)
    print("{a} {s} {xs.len}")
}
"#,
    );
    assert_eq!(out, "6 hi 3\n");

    assert_check_fails(
        &dir,
        "each_closure_returns_view",
        r#"
fn each[T](xs: [..]T, f: fn(T) -> T) {
    for x in xs {
        _ := f(x)
    }
}

fn main() {
    xs := list("ab", "cd")
    each(xs, v => v[0..1])
}
"#,
        ".clone()",
        true,
    );
}

fn check_stderr(dir: &Path, name: &str, src: &str) -> String {
    let path = dir.join(format!("{name}.den"));
    fs::write(&path, src).expect("write src");
    let out = denim_cmd()
        .args(["check", path.to_str().unwrap()])
        .output()
        .expect("denim check");
    assert!(!out.status.success(), "expected `{name}` to fail check");
    String::from_utf8_lossy(&out.stderr).into_owned()
}

#[test]
fn lending_in_generics_is_checked_at_the_definition() {
    let dir = temp_dir("m8_lending_at_definition");
    let wrap = r"
fn wrap[T](own x: T, f: fn(T) -> Option[T]) -> Option[T] {
    return f(x)
}
";

    let (_, out) = run_san(
        &dir,
        "wrap_builds",
        &format!(
            "{wrap}
fn main() {{
    a := wrap(5, v => v + 1)
    s := \"hello\".clone()
    b := wrap(own s, v => v.clone())
    if x := a {{ print(\"{{x}}\") }}
    if y := b {{ print(\"{{y}}\") }}
}}
"
        ),
    );
    assert_eq!(out, "6\nhello\n");

    let err = check_stderr(
        &dir,
        "wrap_borrowing_closure",
        &format!(
            "{wrap}
fn main() {{
    outer := \"hello\".clone()
    s := \"ab\".clone()
    b := wrap(own s, v => Some(outer[0..1]))
    if y := b {{ print(\"{{y}}\") }}
}}
"
        ),
    );
    assert!(
        err.contains("wrap_borrowing_closure.den:9:")
            && err.contains("Some(outer[0..1].clone())")
            && err.contains("1 error"),
        "expected one error at the call with the clone fix:\n{err}"
    );
    assert!(
        !err.contains("wrap_borrowing_closure.den:3:"),
        "error reported inside the generic body:\n{err}"
    );

    let err = check_stderr(
        &dir,
        "named_fn_returning_view",
        r#"
fn apply[T](own x: T, f: fn(T) -> T) -> T {
    return f(x)
}

fn first(v: string) -> string {
    return v[0..1]
}

fn main() {
    s := apply("ab".clone(), first)
    print("{s}")
}
"#,
    );
    assert!(
        err.contains("named_fn_returning_view.den:11:")
            && err.contains("cannot borrow")
            && err.contains("1 error"),
        "expected one error at the call for a borrowing function:\n{err}"
    );
}

#[test]
fn failed_concept_bound_is_reported_once() {
    let dir = temp_dir("m8_bound_reported_once");
    let path = dir.join("biggest.den");
    fs::write(
        &path,
        r#"
fn biggest[T: Ordered](a: T, b: T) -> T {
    if a > b {
        return a
    }
    return b
}

fn main() {
    x := biggest(1.5, 2.5)
    print("{x}")
}
"#,
    )
    .expect("write biggest.den");
    let out = denim_cmd()
        .args(["check", path.to_str().unwrap()])
        .output()
        .expect("denim check");
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success(), "expected the bound to fail");
    assert_eq!(
        stderr.matches("does not satisfy `Ordered`").count(),
        1,
        "bound error should appear once:\n{stderr}"
    );
}
