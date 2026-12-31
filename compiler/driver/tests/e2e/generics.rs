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

    // 2. No zero `T`: `T{}`, `[4]T{}`, omitted `T` field rejected.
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

    // 3. Definition-time move check: `T` may own memory, so moving `x: T` twice fails at definition.
    assert_check_fails(
        &dir,
        "double_move_t_at_def",
        r#"
fn pair[T](own x: T) -> [2]T {
    return [own x, own x]
}
"#,
        "moved",
        false,
    );

    // 4. Endless instantiation stops at fixed depth with one error at the starting call.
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

    // 5. `--complete` and `--hover` show substituted signatures on `Stack[int]`.
    let ide_path = dir.join("stack_ide.den");
    fs::write(
        &ide_path,
        "struct Stack[T] {\n    items: [..]T,\n\n    fn push(mut self, own x: T) {\n        self.items.push(own x)\n    }\n}\n\nfn main() {\n    mut s := Stack[int]{ items: [..]int{} }\n    s.push(5)\n}\n",
    )
    .expect("write ide");
    let hover_out = denim_cmd()
        .args([
            "check",
            "--json",
            "--hover",
            "11:8",
            ide_path.to_str().unwrap(),
        ])
        .output()
        .expect("denim hover");
    let hover_stdout = String::from_utf8_lossy(&hover_out.stdout);
    assert!(
        hover_stdout.contains("push(mut self, own x: int)"),
        "expected substituted hover signature on Stack[int], got:\n{hover_stdout}"
    );

    let comp_src = "struct Stack[T] {\n    items: [..]T,\n\n    fn push(mut self, own x: T) {\n        self.items.push(own x)\n    }\n}\n\nfn main() {\n    mut s := Stack[int]{ items: [..]int{} }\n    s.\n}\n";
    let comp_path = dir.join("stack_comp.den");
    fs::write(&comp_path, comp_src).expect("write comp");
    let comp_out = denim_cmd()
        .args([
            "check",
            "--json",
            "--complete",
            "11:7",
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

struct Bad {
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
    with Alloc = arena.alloc() {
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
    with Alloc = arena.alloc() {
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
        rep_text.contains("req_pkg:20") && rep_text.contains("drive(mut p, 1)"),
        "expected concept entry requirement reported at call line 20 in denim report:\n{rep_text}"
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
        chk_err.contains("main.den:20") && chk_err.contains("drive(mut p, 1)"),
        "expected unproved=error at call site line 20, got:\n{chk_err}"
    );

    // 5. Concept method entry requirement traps at runtime when violated.
    let trap_src = r#"
concept Stepper {
    fn step(mut self, n: int)
}

struct Pos {
    v: int,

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

struct HeapMaker {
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

struct FsReader {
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

struct LockSinker {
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
    with Alloc = arena.alloc() {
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

    fn format(self, mut w: fmt.Writer) {
        w.write("({self.x},{self.y})")
    }
}

type Secret = distinct string {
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

    // 2. Stream error retention: writing a multi-write `format` to a writer that fails keeps the first error.
    let err_stream_src = r#"
use std.fmt

enum Refused { Len(n: int) }

struct Full {
    fn write(self, s: string) -> Result[void, Refused] {
        return Err(.Len(s.len))
    }
}

struct Multi {
    fn format(self, mut w: fmt.Writer) {
        _ := self
        w.write("one")
        w.write("second")
        w.write("third")
    }
}

fn main() {
    f := Full{}
    m := Multi{}
    switch f.write("{m}") {
        case Ok: print("written")
        case Err(.Len(n)): print("{n}")
    }
}
"#;
    let (_, stream_out) = run_san(&dir, "format_stream_err", err_stream_src);
    // The pieces reach the writer together: "one", "second" and "third".
    assert_eq!(stream_out.trim(), "14");

    // 3. Allocating `format` rejected inside `with Alloc = mem.none`.
    assert_check_fails(
        &dir,
        "format_alloc_in_mem_none",
        r#"
use std.fmt
use std.mem

struct AllocFmt {
    v: int,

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

struct Bad {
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
struct Bad {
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
    xs := apply([..]int{1, 2, 3}, same_list)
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
    xs := [..]string{"ab", "cd"}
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

#[test]
fn sort_stable_unstable_and_total_lt() {
    let dir = temp_dir("m8_sort_stable_unstable_total_lt");
    let src = r#"
use std.mem
use std.rand

struct Entry {
    key: int
    ord: int
    tag: string
}

fn desc_int(a: int, b: int) -> bool {
    return a > b
}

fn sort_view_unstable(mut xs: []int) {
    with Alloc = mem.none {
        sort_in_place(mut xs)
    }
}

fn main() {
    // 1. Stable sort_by preserves original order across >16 items (half-buffer merge path)
    // and moves owning strings cleanly without leaks.
    mut items := [..]Entry{}
    for i in 0..40 {
        items.push(Entry{ key: (39 - i) % 7, ord: i, tag: "s-{i}" })
    }
    sort_stable_alloc_by(mut items, (a, b) => a.key < b.key)
    for i in 1..items.len {
        assert(items[i - 1].key <= items[i].key)
        if items[i - 1].key == items[i].key {
            assert(items[i - 1].ord < items[i].ord)
        }
    }

    // 2. Default stable sort on ints and strings, including empty and 1-elem lists.
    mut empty := [..]int{}
    sort_stable_alloc_by(mut empty, (left, right) => left < right)
    mut single := [..]int{42}
    sort_stable_alloc_by(mut single, (left, right) => left < right)
    assert(single[0] == 42)

    mut words := [..]string{"pear".clone(), "apple".clone(), "orange".clone(), "apricot".clone()}
    sort_stable_alloc_by(mut words, (left, right) => left < right)
    assert(words[0] == "apple")
    assert(words[1] == "apricot")
    assert(words[2] == "orange")
    assert(words[3] == "pear")

    // 3. Unstable sort in-place under mem.none (pdqsort + ninther + heapsort stress).
    mut rng := rand.Pcg64.new(12345)
    mut big := [..]int{}
    for _ in 0..200 {
        big.push(int(rng.range(0, 1000)))
    }
    with Alloc = mem.none {
        sort_in_place(mut big)
    }
    for i in 1..big.len {
        assert(big[i - 1] <= big[i])
    }

    // Named function comparator + mutable view sorting.
    mut desc := [..]int{3, 1, 4, 1, 5, 9, 2, 6}
    sort_in_place_by(mut desc, desc_int)
    assert(desc[0] == 9 && desc[desc.len - 1] == 1)
    sort_view_unstable(mut desc)
    assert(desc[0] == 1 && desc[desc.len - 1] == 9)

    // 4. Float sorting with f64.total_lt and f32.total_lt (-0.0 before +0.0, NaN after +inf).
    nan64 := 0.0 / 0.0
    inf64 := 1.0 / 0.0
    neg_zero64 := -0.0
    mut fs := [..]f64{nan64, 1.0, 0.0, -inf64, neg_zero64, -1.0, inf64}
    sort_stable_alloc_by(mut fs, (a, b) => a.total_lt(b))
    assert(fs[0] == -inf64)
    assert(fs[1] == -1.0)
    assert(fs[2] == 0.0 && (1.0 / fs[2]) < 0.0)
    assert(fs[3] == 0.0 && (1.0 / fs[3]) > 0.0)
    assert(fs[4] == 1.0)
    assert(fs[5] == inf64)
    assert(fs[6] != fs[6])

    nan32 := f32(0.0) / f32(0.0)
    mut f32s := [..]f32{nan32, f32(0.0), f32(-0.0), f32(-2.0)}
    with Alloc = mem.none {
        sort_in_place_by(mut f32s, (a, b) => a.total_lt(b))
    }
    assert(f32s[0] == f32(-2.0))
    assert((f32(1.0) / f32s[1]) < f32(0.0))
    assert((f32(1.0) / f32s[2]) > f32(0.0))
    assert(f32s[3] != f32s[3])

    print("sort-ok")
}
"#;
    let (_, out) = run_san(&dir, "sort_stable_unstable", src);
    assert_eq!(out.trim(), "sort-ok");
}

#[test]
fn sort_inconsistent_less_and_try_sort_oom() {
    let dir = temp_dir("m8_sort_inconsistent_and_oom");
    let pkg = dir.join("oom_pkg");
    fs::create_dir_all(pkg.join("src")).unwrap();
    fs::write(
        pkg.join("package.toml"),
        "[package]\nname = \"oom_pkg\"\nversion = \"0.1.0\"\n\n[checks]\noom = \"error\"\n",
    )
    .unwrap();
    let src = r#"
use std.mem

fn run_inconsistent() -> Result[void, AllocError] {
    mut a := [..]string{}
    mut b := [..]string{}
    mut c := [..]string{}
    mut d := [..]string{}
    for _ in 0..50 {
        a.try_push("aa".try_clone()?)?
        b.try_push("bb".try_clone()?)?
        c.try_push("cc".try_clone()?)?
        d.try_push("dd".try_clone()?)?
    }
    // Always-true and always-false comparators must stay in bounds and preserve every owner.
    try_sort_stable_alloc_by(mut a, (_x, _y) => true)?
    try_sort_stable_alloc_by(mut b, (_x, _y) => false)?
    sort_in_place_by(mut c, (_x, _y) => true)
    sort_in_place_by(mut d, (_x, _y) => false)
    assert(a.len == 50 && b.len == 50 && c.len == 50 && d.len == 50)
    for s in a { assert(s == "aa") }
    for s in b { assert(s == "bb") }
    for s in c { assert(s == "cc") }
    for s in d { assert(s == "dd") }

    // try_sort succeeds normally and returns Err(AllocError) when Limit is 0, keeping elements intact.
    mut nums := [..]int{}
    for i in 0..40 {
        nums.try_push(40 - i)?
    }
    mut lim := mem.Limit.new(0)
    mut failed := false
    with Alloc = lim.alloc() {
        switch try_sort(mut nums) {
        case Ok():
        case Err(_):
            failed = true
        }
    }
    assert(failed)
    assert(nums.len == 40)
    try_sort(mut nums)?
    assert(nums[0] == 1 && nums[39] == 40)
    return
}

fn main() -> Result[u8, AllocError] {
    run_inconsistent()?
    print("oom-inconsistent-ok")
    return 0
}
"#;
    fs::write(pkg.join("src/main.den"), src).unwrap();

    let out = denim_cmd()
        .current_dir(&pkg)
        .args(["run"])
        .output()
        .expect("denim run oom_pkg");
    assert!(
        out.status.success(),
        "oom_pkg failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&out.stdout).trim(),
        "oom-inconsistent-ok"
    );
    let (_, san_out) = run_san(&dir, "sort_inconsistent_san", src);
    assert_eq!(san_out.trim(), "oom-inconsistent-ok");
}

#[test]
fn binary_search_lower_bound_proved_and_rejects() {
    let dir = temp_dir("m8_search_proved_and_rejects");

    // 1. Prover & certifier verify bounds with unproved = "error" across lists, views, arrays, and sorts.
    let pkg = dir.join("proved_pkg");
    fs::create_dir_all(pkg.join("src")).unwrap();
    fs::write(
        pkg.join("package.toml"),
        "[package]\nname = \"proved_pkg\"\nversion = \"0.1.0\"\n\n[checks]\nunproved = \"error\"\n",
    )
    .unwrap();
    fs::write(
        pkg.join("src/main.den"),
        r#"
const FIXED = [10, 20, 20, 30, 40]

fn search_view(xs: []int, needle: int) -> int {
    if i := binary_search(xs, needle) {
        return xs[i]
    }
    k := lower_bound(xs, needle)
    if k < xs.len {
        return xs[k]
    }
    _ := xs[..k]
    return -1
}

fn sort_and_first(mut xs: [..]int) -> int {
    if xs.len == 0 {
        return -1
    }
    sort_stable_alloc_by(mut xs, (left, right) => left < right)
    sort_in_place(mut xs)
    return xs[0]
}

fn main() {
    mut xs := [..]int{30, 10, 40, 20, 20}
    first := sort_and_first(mut xs)
    found := search_view(xs, 30)
    next := search_view(xs, 25)
    end := search_view(xs, 99)

    mut arr_hit := -1
    if idx := binary_search(FIXED, 20) {
        arr_hit = FIXED[idx]
    }
    lb_dup := lower_bound(FIXED, 20)
    lb_end := lower_bound(FIXED, 50)
    _ := FIXED[..lb_dup]

    empty := [..]int{}
    mut empty_found := false
    if _ := binary_search(empty, 1) {
        empty_found = true
    }
    empty_lb := lower_bound(empty, 1)

    words := [..]string{"alpha", "beta", "gamma"}
    mut widx := -1
    if wi := binary_search(words, "beta") {
        widx = wi
    }

    print("{first} {found} {next} {end} {arr_hit} {lb_dup} {lb_end} {empty_found} {empty_lb} {widx}")
}
"#,
    )
    .unwrap();

    let run = denim_cmd()
        .current_dir(&pkg)
        .args(["run"])
        .output()
        .expect("denim run proved_pkg");
    assert!(
        run.status.success(),
        "proved_pkg failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&run.stdout),
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&run.stdout).trim(),
        "10 30 30 -1 20 1 5 false 0 1"
    );

    // 2. Reject tests.
    assert_check_fails(
        &dir,
        "sort_float_not_ordered",
        "fn main() {\n    mut xs := [..]f64{1.0, 2.0}\n    sort_in_place(mut xs)\n}\n",
        "Ordered",
        false,
    );
    assert_check_fails(
        &dir,
        "bsearch_float_not_ordered",
        "fn main() {\n    xs := [..]f64{1.0, 2.0}\n    _ := binary_search(xs, 1.0)\n}\n",
        "Ordered",
        false,
    );
    assert_check_fails(
        &dir,
        "sort_readonly_view",
        "fn bad(xs: []int) {\n    sort_in_place(mut xs)\n}\nfn main() {\n    bad([..]int{1, 2})\n}\n",
        "mut",
        false,
    );
    assert_check_fails(
        &dir,
        "sort_under_mem_none",
        "use std.mem\nfn main() {\n    mut xs := [..]int{3, 1, 2}\n    with Alloc = mem.none {\n        sort_stable_alloc_by(mut xs, (a, b) => a < b)\n    }\n}\n",
        "mem.none",
        false,
    );
    assert_check_fails(
        &dir,
        "sort_by_mut_fn",
        "fn main() {\n    mut xs := [..]int{3, 1, 2}\n    mut count := 0\n    sort_stable_alloc_by(mut xs, mut (a, b) => {\n        count += 1\n        return a < b\n    })\n}\n",
        "mut fn",
        false,
    );
    assert_check_fails(
        &dir,
        "sort_by_borrows_receiver",
        "fn main() {\n    mut xs := [..]int{3, 1, 2}\n    sort_stable_alloc_by(mut xs, (a, b) => a < xs[0])\n}\n",
        "borrow",
        false,
    );

    let oom_bad = dir.join("oom_bad");
    fs::create_dir_all(oom_bad.join("src")).unwrap();
    fs::write(
        oom_bad.join("package.toml"),
        "[package]\nname = \"oom_bad\"\nversion = \"0.1.0\"\n\n[checks]\noom = \"error\"\n",
    )
    .unwrap();
    fs::write(
        oom_bad.join("src/main.den"),
        "fn main() {\n    mut xs := [..]int{3, 1, 2}\n    sort_stable_alloc_by(mut xs, (a, b) => a < b)\n}\n",
    )
    .unwrap();
    let chk = denim_cmd()
        .current_dir(&oom_bad)
        .args(["check"])
        .output()
        .expect("denim check oom_bad");
    assert!(!chk.status.success(), "sort under oom = error must fail");
    let stderr = String::from_utf8_lossy(&chk.stderr);
    assert!(
        stderr.contains("try_sort_stable_alloc_by"),
        "expected try_sort_stable_alloc_by fix under oom = error:\n{stderr}"
    );
}

#[test]
#[allow(clippy::too_many_lines)]
fn generic_struct_field_rules_prove_for_every_type() {
    let dir = temp_dir("generic_struct_field_rules_prove");
    let pkg = dir.join("ring_pkg");
    fs::create_dir_all(pkg.join("src")).expect("mkdir src");
    fs::write(
        pkg.join("package.toml"),
        "[package]\nname = \"ring_pkg\"\nversion = \"0.1.0\"\n\n[checks]\nunproved = \"error\"\n",
    )
    .expect("write package.toml");
    fs::write(
        pkg.join("src/main.den"),
        r#"struct Ring64[T: Int] {
    slots: [64]Option[T]
    head: int in 0..64
    len: int in 0..=64

    fn new() -> Ring64[T] {
        return Ring64[T]{slots: [64]Option[T]{}, head: 0, len: 0}
    }

    fn push_back(mut self, item: T) -> bool {
        if self.len >= 64 {
            return false
        }
        idx := (self.head + self.len) & 63
        self.slots[idx] = item
        self.len = self.len + 1
        return true
    }

    fn pop_front(mut self) -> Option[T] {
        if self.len == 0 {
            return None
        }
        h := self.head
        out := self.slots[h]
        self.slots[h] = None
        self.head = (h + 1) & 63
        self.len = self.len - 1
        return out
    }
}

fn drain_ints(mut q: Ring64[int]) -> int {
    return q.pop_front() or 0
}

fn main() {
    mut ri := Ring64[int].new()
    mut ru := Ring64[u16].new()
    _ := ri.push_back(42)
    _ := ru.push_back(u16(7))
    ai := drain_ints(mut ri)
    au := ru.pop_front() or u16(0)
    print("{ai}:{au}")
}
"#,
    )
    .expect("write main.den");

    let check = denim_cmd()
        .args(["check", pkg.to_str().unwrap()])
        .output()
        .expect("denim check ring_pkg");
    assert!(
        check.status.success(),
        "expected Ring64[int] and Ring64[u16] to prove cleanly:\n{}",
        String::from_utf8_lossy(&check.stderr)
    );

    let (_, run, san_run) =
        crate::common::build_emit_and_run_san(&pkg.join("src/main.den"), dir.path(), "ring64_both");
    assert!(
        run.status.success(),
        "run failed:\n{}",
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), "42:7");
    assert!(
        san_run.status.success(),
        "san run failed:\n{}",
        String::from_utf8_lossy(&san_run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&san_run.stdout).trim(), "42:7");

    // Early signature instantiation (`fn take(q: Ring64[int])`) must still enforce field rules.
    let trap_path = dir.join("early_sig_trap.den");
    fs::write(
        &trap_path,
        r#"struct Ring64[T: Int] {
    slots: [64]Option[T]
    head: int in 0..64
    len: int in 0..=64
}

fn take(q: Ring64[int]) -> int {
    return q.head
}

fn bad(h: int) -> Ring64[int] {
    return Ring64[int]{slots: [64]Option[int]{}, head: h, len: 0}
}

fn main() {
    print("{take(bad(99))}")
}
"#,
    )
    .expect("write early_sig_trap.den");
    let trap_run = denim_cmd()
        .args(["run", trap_path.to_str().unwrap()])
        .output()
        .expect("denim run early_sig_trap");
    assert!(
        !trap_run.status.success(),
        "expected out-of-range Ring64[int] field to trap even when Ring64[int] appears in an earlier signature"
    );

    // An unproved generic struct field rule in `impl Ring64[T]` is proved/reported once at the
    // definition, not duplicated per concrete instantiation (`Ring64[int]` and `Ring64[u16]`).
    let unproved_path = dir.join("unproved_once.den");
    fs::write(
        &unproved_path,
        r#"struct Ring64[T: Int] {
    slots: [64]Option[T]
    head: int in 0..64
    len: int in 0..=64

    fn from_head(h: int) -> Ring64[T] {
        return Ring64[T]{slots: [64]Option[T]{}, head: h, len: 0}
    }

    fn bump_unchecked(mut self) {
        self.len = self.len + 1
    }
}

fn main() {
    mut ri := Ring64[int].from_head(0)
    mut ru := Ring64[u16].from_head(0)
    ri.bump_unchecked()
    ru.bump_unchecked()
    print("{ri.len}:{ru.len}")
}
"#,
    )
    .expect("write unproved_once.den");
    let rep = denim_cmd()
        .args(["report", unproved_path.to_str().unwrap()])
        .output()
        .expect("denim report unproved_once");
    let rep_out = format!(
        "{}{}",
        String::from_utf8_lossy(&rep.stdout),
        String::from_utf8_lossy(&rep.stderr)
    );
    assert_eq!(
        rep_out.matches("missing  head in 0..64").count(),
        1,
        "expected `head in 0..64` reported once at generic definition, got:\n{rep_out}"
    );
    assert_eq!(
        rep_out.matches("missing  self.len <= 64").count()
            + rep_out.matches("missing  self.len in 0..=64").count()
            + rep_out.matches("missing  len in 0..=64").count(),
        1,
        "expected `len in 0..=64` reported once at generic definition, got:\n{rep_out}"
    );
    assert!(
        !rep_out.contains("in Ring64[int]") && !rep_out.contains("in Ring64[u16]"),
        "expected no per-instantiation duplicate reports, got:\n{rep_out}"
    );
}

#[test]
#[allow(clippy::too_many_lines)]
fn generic_struct_rule_check_template_proves_once_and_traps_on_violation() {
    let dir = temp_dir("generic_struct_rule_check_template");

    // 1. Cross-field rule (`pos in 0..=items.len`) flushed via __check_rule reports once at
    //    `Cursor.pop_drop` (never duplicated for `Cursor[int]` and `Cursor[string]`), while
    //    `Cursor.push` and `Cursor.step` prove cleanly for both.
    let cursor_path = dir.join("cursor_rule.den");
    fs::write(
        &cursor_path,
        r#"struct Cursor[T] {
    items: [..]T
    pos: int in 0..=items.len

    fn new() -> Cursor[T] {
        return Cursor[T]{items: [..]T{}, pos: 0}
    }
    fn push(mut self, own x: T) {
        self.items.push(own x)
    }
    fn pop_drop(mut self) {
        _ := self.items.pop()
    }
    fn step(mut self) -> Option[int] {
        if self.pos < self.items.len {
            self.pos = self.pos + 1
            return self.pos
        }
        return None
    }
}

fn main() {
    mut c1 := Cursor[int].new()
    mut c2 := Cursor[string].new()
    c1.push(1)
    c2.push("hi".clone())
    c1.pop_drop()
    c2.pop_drop()
    print("{c1.step() or 0}:{c2.step() or 0}")
}
"#,
    )
    .expect("write cursor_rule.den");
    let cursor_rep = denim_cmd()
        .args(["report", cursor_path.to_str().unwrap()])
        .output()
        .expect("denim report cursor_rule");
    let cursor_out = format!(
        "{}{}",
        String::from_utf8_lossy(&cursor_rep.stdout),
        String::from_utf8_lossy(&cursor_rep.stderr)
    );
    assert_eq!(
        cursor_out
            .matches("rule `pos in 0..=items.len` could fail")
            .count(),
        1,
        "expected cross-field rule failure reported once at generic template, got:\n{cursor_out}"
    );
    assert!(
        cursor_out.contains("in Cursor.pop_drop")
            && !cursor_out.contains("in Cursor[int]")
            && !cursor_out.contains("in Cursor[string]"),
        "expected template-only report for Cursor.pop_drop, got:\n{cursor_out}"
    );

    // 2. Non-inferrable generic struct invariant (`a == 0 || b == 0`) reports once on the
    //    template `__check_rule_Pair` with `when T is i8` (never duplicated per instantiation)
    //    and still traps at runtime if violated.
    let inv_path = dir.join("disj_inv.den");
    fs::write(
        &inv_path,
        r#"struct Pair[T: Int] {
    x: T
    a: int
    b: int
    assert(a == 0 || b == 0)

    fn new(v: T) -> Pair[T] {
        return Pair[T]{x: v, a: 0, b: 1}
    }
    fn flip(mut self) {
        self.a = 1
        self.b = 0
    }
}

fn main() {
    mut p1 := Pair[int].new(1)
    mut p2 := Pair[u16].new(2)
    p1.flip()
    p2.flip()
    print("{p1.a}:{p2.b}")
}
"#,
    )
    .expect("write disj_inv.den");
    let inv_rep = denim_cmd()
        .args(["report", inv_path.to_str().unwrap()])
        .output()
        .expect("denim report disj_inv");
    let inv_out = format!(
        "{}{}",
        String::from_utf8_lossy(&inv_rep.stdout),
        String::from_utf8_lossy(&inv_rep.stderr)
    );
    assert_eq!(
        inv_out
            .matches("rule `a == 0 || b == 0` could fail")
            .count(),
        1,
        "expected non-inferrable invariant reported once on template, got:\n{inv_out}"
    );
    assert!(
        inv_out.contains("in __check_rule_Pair:")
            && inv_out.contains("(when T is i8)")
            && !inv_out.contains("__check_rule_Pair[int]")
            && !inv_out.contains("__check_rule_Pair[u16]"),
        "expected single template rule-check report with `when T is i8`, got:\n{inv_out}"
    );
    let (_, inv_run, inv_san) =
        crate::common::build_emit_and_run_san(&inv_path, dir.path(), "disj_inv_ok");
    assert!(inv_run.status.success());
    assert_eq!(String::from_utf8_lossy(&inv_run.stdout).trim(), "1:0");
    assert!(inv_san.status.success());
    assert_eq!(String::from_utf8_lossy(&inv_san.stdout).trim(), "1:0");

    // 3. Mutating a generic struct outside any `impl` block still traps on out-of-range fields.
    let mut_trap_path = dir.join("main_mut_trap.den");
    fs::write(
        &mut_trap_path,
        r#"struct Pair[T: Int] {
    x: T
    head: int in 0..64
    len: int in 0..=64
}

fn take_int(p: Pair[int]) -> int {
    return p.head
}

fn bad_mut(h: int) -> int {
    mut p := Pair[int]{x: 1, head: 0, len: 0}
    p.head = h
    p.len = 1
    return take_int(p)
}

fn main() {
    mut p2 := Pair[u16]{x: 2, head: 0, len: 0}
    p2.head = 3
    p2.len = 4
    print("{bad_mut(99)}:{p2.head}")
}
"#,
    )
    .expect("write main_mut_trap.den");
    let mut_trap = denim_cmd()
        .args(["run", mut_trap_path.to_str().unwrap()])
        .output()
        .expect("denim run main_mut_trap");
    assert!(
        !mut_trap.status.success(),
        "expected mutated generic struct field outside impl to trap"
    );
    let trap_err = String::from_utf8_lossy(&mut_trap.stderr);
    assert!(
        trap_err.contains("rule failed: head in 0..64"),
        "expected rule failure message on mutated generic struct, got:\n{trap_err}"
    );

    // 4. Generic free function over `Ring64[U]` proves cleanly for valid resets and reports once
    //    with `when U is i8` for unproved writes.
    let free_fn_path = dir.join("free_fn_ring.den");
    fs::write(
        &free_fn_path,
        r#"struct Ring64[T: Int] {
    slots: [64]Option[T]
    head: int in 0..64
    len: int in 0..=64
}

fn reset_ring[U: Int](mut r: Ring64[U]) {
    r.head = 0
    r.len = 0
}

fn bad_ring[U: Int](mut r: Ring64[U], h: int) {
    r.head = h
    r.len = 0
}

fn main() {
    mut r1 := Ring64[int]{slots: [64]Option[int]{}, head: 0, len: 0}
    mut r2 := Ring64[u16]{slots: [64]Option[u16]{}, head: 0, len: 0}
    reset_ring[int](mut r1)
    reset_ring[u16](mut r2)
    bad_ring[int](mut r1, 1)
    bad_ring[u16](mut r2, 1)
    print("{r1.head}:{r2.head}")
}
"#,
    )
    .expect("write free_fn_ring.den");
    let free_rep = denim_cmd()
        .args(["report", free_fn_path.to_str().unwrap()])
        .output()
        .expect("denim report free_fn_ring");
    let free_out = format!(
        "{}{}",
        String::from_utf8_lossy(&free_rep.stdout),
        String::from_utf8_lossy(&free_rep.stderr)
    );
    assert_eq!(
        free_out.matches("rule `head in 0..64` could fail").count(),
        1,
        "expected bad_ring failure reported once at generic definition, got:\n{free_out}"
    );
    assert!(
        free_out.contains("in bad_ring:")
            && free_out.contains("(when U is i8)")
            && !free_out.contains("in bad_ring[int]")
            && !free_out.contains("in bad_ring[u16]"),
        "expected single template report for bad_ring, got:\n{free_out}"
    );
}

#[test]
fn generic_method_calls_sibling_method() {
    let dir = temp_dir("generic_sibling_method");
    let (_, stdout) = run_san(
        &dir,
        "bag",
        r#"struct Bag[T: Key] {
    items: [..]T

    fn find(self, k: T) -> Option[int] {
        for i in 0..self.items.len {
            if self.items[i] == k {
                return i
            }
        }
        return None
    }

    fn has(self, k: T) -> bool {
        return self.find(k) != None
    }

    fn add_if_missing(mut self, own k: T) -> bool {
        if self.has(k) {
            return false
        }
        self.items.push(own k)
        return true
    }
}

fn main() {
    mut b := Bag[string]{items: [..]string{"a-{1}", "b-{2}"}}
    a1 := b.add_if_missing("a-{1}")
    a2 := b.add_if_missing("c-{3}")
    has_b := b.has("b-2")
    print("{has_b}:{a1}:{a2}:{b.items.len}")
}
"#,
    );
    assert_eq!(stdout.trim(), "true:false:true:3");
}

#[test]
fn for_in_user_and_generic_cursors() {
    let dir = temp_dir("generic_for_cursors");
    let (_, stdout) = run_san(
        &dir,
        "bag_iter",
        r#"use std.mem

struct Bag[T] {
    items: [..]T

    fn start(self) -> BagIter[T] {
        return BagIter[T]{items: self.items[..], idx: 0}
    }
}

struct BagIter[T] {
    items: []T
    idx: int

    fn next(mut self) -> Option[Ptr[T]] {
        if self.idx >= self.items.len || self.idx < 0 {
            return None
        }
        i := self.idx
        self.idx += 1
        return self.items[i]
    }
}

fn count_all[T](b: Bag[T]) -> int {
    mut n := 0
    for _ in b {
        n += 1
    }
    return n
}

fn main() {
    mut b := Bag[string]{items: [..]string{"x-{1}", "y-{2}"}}
    mut total := 0
    with Alloc = mem.none {
        for s in b {
            total += s.len
        }
    }
    b.items.push("z-{3}")
    print("{total}:{count_all[string](b)}")
}
"#,
    );
    assert_eq!(stdout.trim(), "6:3");
}

#[test]
fn pool_and_add_pool_oom_error() {
    let dir = temp_dir("pool_oom_error");

    // 1. `[checks] oom = "error"` rejects `Pool.add` and `AddPool.add`.
    let reject_pkg = dir.join("pool_oom_reject");
    fs::create_dir_all(reject_pkg.join("src")).expect("mkdir pool_oom_reject");
    fs::write(
        reject_pkg.join("package.toml"),
        "[package]\nname = \"pool_oom_reject\"\nversion = \"0.1.0\"\n\n[checks]\noom = \"error\"\n",
    )
    .expect("write reject package.toml");
    fs::write(
        reject_pkg.join("src/main.den"),
        r#"fn main() {
    mut p := Pool[int].new()
    _ := p.add(1)
    mut ap := AddPool[int].new()
    _ := ap.add(2)
}
"#,
    )
    .expect("write reject main.den");
    let rej_out = denim_cmd()
        .args(["check", reject_pkg.to_str().unwrap()])
        .output()
        .expect("denim check pool oom reject");
    assert!(
        !rej_out.status.success(),
        "expected Pool.add / AddPool.add to fail under oom = \"error\""
    );
    let rej_err = String::from_utf8_lossy(&rej_out.stderr);
    assert!(
        rej_err.contains("p.add(1)") && rej_err.contains("ap.add(2)"),
        "expected both p.add(1) and ap.add(2) reported under oom = \"error\", got:\n{rej_err}"
    );

    // 2. `[checks] oom = "error"` accepts `try_add`, `remove`, `get`, `at`, `update`, and
    //    `mem.Limit` returns `Err(.OutOfMemory)` cleanly without corrupting existing items.
    let ok_pkg = dir.join("pool_oom_ok");
    fs::create_dir_all(ok_pkg.join("src")).expect("mkdir pool_oom_ok");
    fs::write(
        ok_pkg.join("package.toml"),
        "[package]\nname = \"pool_oom_ok\"\nversion = \"0.1.0\"\n\n[checks]\noom = \"error\"\n",
    )
    .expect("write ok package.toml");
    fs::write(
        ok_pkg.join("src/main.den"),
        r#"use std.mem

fn fill_pool_under_limit() -> Result[int, AllocError] {
    mut res := 0
    lim := mem.Limit.new(256)
    with Alloc = lim.alloc() {
        mut p := Pool[int].new()
        h0 := p.try_add(10)?
        h1 := p.try_add(20)?
        _ := p.update(h1, (x: int) => {
            x += 5
        })
        removed := p.remove(h0)
        if removed != Some(10) {
            return 0
        }
        mut hit_oom := false
        mut i := 0
        for i < 200 {
            switch p.try_add(i) {
                case Ok(_):
                    i += 1
                case Err(_):
                    hit_oom = true
                    break
            }
        }
        if !hit_oom || !p.contains(h1) || p.at(h1) != 25 {
            return 0
        }
        res += *p.at(h1)
    }

    lim2 := mem.Limit.new(128)
    with Alloc = lim2.alloc() {
        mut ap := AddPool[int].new()
        a0 := ap.try_add(100)?
        mut ap_oom := false
        mut j := 0
        for j < 200 {
            switch ap.try_add(j) {
                case Ok(_):
                    j += 1
                case Err(_):
                    ap_oom = true
                    break
            }
        }
        if !ap_oom || ap.at(a0) != 100 {
            return 0
        }
        res += *ap.at(a0)
    }
    return res
}

fn main() {
    switch fill_pool_under_limit() {
        case Ok(v):
            print("{v}")
        case Err(_):
            print("err")
    }
}
"#,
    )
    .expect("write ok main.den");
    let ok_check = denim_cmd()
        .args(["check", ok_pkg.to_str().unwrap()])
        .output()
        .expect("denim check pool oom ok");
    assert!(
        ok_check.status.success(),
        "expected try_add/remove/update to pass oom = \"error\", stderr:\n{}",
        String::from_utf8_lossy(&ok_check.stderr)
    );
    let ok_run = denim_cmd()
        .args(["run", ok_pkg.to_str().unwrap()])
        .output()
        .expect("denim run pool oom ok");
    assert!(
        ok_run.status.success(),
        "pool_oom_ok run failed:\n{}",
        String::from_utf8_lossy(&ok_run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&ok_run.stdout).trim(), "125");
}

#[test]
fn pool_and_add_pool_asan_and_trap() {
    let dir = temp_dir("pool_asan_and_trap");

    // 1. ASan + UBSan stress test with owning `string` and `[..]int` values, slot reuse, and OOM.
    let (_, san_stdout) = run_san(
        &dir,
        "pool_owning_san",
        r#"use std.mem

struct Node {
    tag: string
    nums: [..]int
}

fn main() {
    mut p := Pool[Node].new()
    mut handles := [..]Handle[Node]{p.add(Node{tag: "n-{0}", nums: [..]int{0, 1}})}
    for i in 1..20 {
        handles.push(p.add(Node{tag: "n-{i}", nums: [..]int{i, i * 2}}))
    }
    // Remove every even handle under `mem.none`, then re-add to exercise free-list reuse.
    with Alloc = mem.none {
        for i in 0..20 {
            if i % 2 == 0 {
                _ := p.remove(handles[i])
            }
        }
    }
    assert(p.len() == 10)
    for i in 0..10 {
        _ := p.add(Node{tag: "re-{i}", nums: [..]int{100 + i}})
    }
    assert(p.len() == 20)
    // Verify stale handles stay stale and live handles still hold intact owning data.
    mut live_sum := 0
    for i in 0..20 {
        if i % 2 == 0 {
            assert(!p.contains(handles[i]))
        } else {
            node := p.at(handles[i])
            live_sum += node.nums[0]
        }
    }
    // Exercise `mem.Limit` OOM rollback with owning `Node` payload on both `AddPool` and `Pool`.
    lim := mem.Limit.new(512)
    mut oom_seen := false
    mut first_tag := ""
    with Alloc = lim.alloc() {
        mut ap := AddPool[Node].new()
        first_id := ap.add(Node{tag: "seed-{1}", nums: [..]int{7, 8}})
        for k in 0..100 {
            switch ap.try_add(Node{tag: "grow-{k}", nums: [..]int{k}}) {
                case Ok(_):
                case Err(_):
                    oom_seen = true
                    break
            }
        }
        first_tag = ap.at(first_id).tag.clone_in(mem.heap)
    }
    assert(oom_seen)
    lim_p := mem.Limit.new(512)
    mut p_oom_seen := false
    with Alloc = lim_p.alloc() {
        mut lp := Pool[Node].new()
        lh0 := lp.try_add(Node{tag: "pseed-{1}", nums: [..]int{1, 2}}) or _ {
            panic("unexpected initial pool oom")
        }
        for k in 0..100 {
            switch lp.try_add(Node{tag: "pgrow-{k}", nums: [..]int{k, k + 1}}) {
                case Ok(_):
                case Err(_):
                    p_oom_seen = true
                    break
            }
        }
        assert(lp.contains(lh0))
        assert(lp.at(lh0).tag == "pseed-1")
    }
    assert(p_oom_seen)

    // Direct owning `Pool[string]` and `AddPool[[..]int]` leak checks on remove and drop,
    // plus `Handle[f64]`/`Id[f64]` meeting `Key` and bare closure `v => ...` updates.
    mut ps := Pool[string].new()
    hs0 := ps.add(own "heap-{0}")
    hs1 := ps.add(own "heap-{1}")
    _ := ps.update(hs1, v => {
        v = "{v}!"
    })
    rem_s := ps.remove(hs0)
    assert(rem_s == "heap-0")
    mut al := AddPool[[..]int].new()
    al0 := al.add([..]int{10, 20})
    _ := al.update(al0, xs => {
        xs.push(30)
    })
    assert(al.at(al0).len == 3)
    mut pf := Pool[f64].new()
    hf1 := pf.add(1.5)
    hf2 := pf.add(2.5)
    mut af := AddPool[f64].new()
    af1 := af.add(3.5)
    af2 := af.add(4.5)
    key_ok := hf1 != hf2 && hf1 == hf1 && af1 != af2 && af1 == af1

    print("{live_sum}:{first_tag}:{ps.at(hs1)}:{al.at(al0)[2]}:{key_ok}")
}
"#,
    );
    assert_eq!(san_stdout.trim(), "100:seed-1:heap-1!:30:true");

    // 4. Stale handle trap via `denim run`: exits 70 and reports `stale pool handle`.
    let trap_file = dir.join("stale_trap.den");
    fs::write(
        &trap_file,
        r#"fn main() {
    mut p := Pool[int].new()
    h := p.add(1)
    _ := p.remove(h)
    print("{p.at(h)}")
}
"#,
    )
    .expect("write stale_trap.den");
    let trap_out = denim_cmd()
        .args(["run", trap_file.to_str().unwrap()])
        .output()
        .expect("denim run stale_trap.den");
    assert_eq!(
        trap_out.status.code(),
        Some(70),
        "expected exit code 70 on stale handle trap, stderr:\n{}",
        String::from_utf8_lossy(&trap_out.stderr)
    );
    let trap_err = String::from_utf8_lossy(&trap_out.stderr);
    assert!(
        trap_err.contains("stale pool handle"),
        "expected `stale pool handle` in trap stderr, got:\n{trap_err}"
    );
}

#[test]
#[allow(clippy::too_many_lines)]
fn add_pool_strict_unproved_error() {
    let dir = temp_dir("add_pool_strict");

    // 1. Strict `[checks] unproved = "error"`: `g.at(a)` proves both right after `g.add(...)`
    //    and across recursive `parse(mut g, depth)` that only grows `g`, plus inside a struct field.
    let ok_pkg = dir.join("add_pool_strict_ok");
    fs::create_dir_all(ok_pkg.join("src")).expect("mkdir add_pool_strict_ok");
    fs::write(
        ok_pkg.join("package.toml"),
        "[package]\nname = \"add_pool_strict_ok\"\nversion = \"0.1.0\"\n\n[checks]\nunproved = \"error\"\n",
    )
    .expect("write ok package.toml");
    fs::write(
        ok_pkg.join("src/main.den"),
        r#"struct Node {
    val: int in 0..=1000
}

fn parse(mut g: AddPool[Node], depth: int in 0..=10) -> Id[Node] {
    a := g.add(Node{val: depth})
    if depth == 0 {
        return a
    }
    b := parse(mut g, depth - 1)
    va := g.at(a).val
    vb := g.at(b).val
    if va < 0 || vb < 0 || va > 500 || vb > 500 {
        return a
    }
    return g.add(Node{val: va + vb})
}

struct PositiveTag {
    v: int
    assert(v > 0)
}

struct Graph {
    pool: AddPool[Node]

    fn add_and_read(mut self, x: int in 0..=100) -> int {
        id := self.pool.add(Node{val: x})
        _ := self.pool.add(Node{val: x})
        return self.pool.at(id).val
    }
}

struct BoxedCounter {
    n: int in 0..=100

    fn check_positive(self, k: int in 1..=10) -> int {
        assert(self.n >= PositiveTag{v: k}.v)
        return self.n
    }
}

struct OuterCounter {
    inner: BoxedCounter

    fn read(self, k: int in 1..=10) -> int {
        if self.inner.n >= k {
            return self.inner.check_positive(k)
        }
        return 0
    }
}

fn main() {
    mut g := AddPool[Node].new()
    root := g.add(Node{val: 10})
    first := g.at(root).val
    res := parse(mut g, 4)
    mut gr := Graph{pool: AddPool[Node].new()}
    gv := gr.add_and_read(7)
    oc := OuterCounter{inner: BoxedCounter{n: 5}}
    ov := oc.read(3)
    print("{first}:{g.at(root).val}:{g.at(res).val}:{g.len()}:{gv}:{ov}")
}
"#,
    )
    .expect("write ok main.den");

    let check_out = denim_cmd()
        .args(["check", ok_pkg.to_str().unwrap()])
        .output()
        .expect("denim check add_pool_strict_ok");
    assert!(
        check_out.status.success(),
        "expected AddPool.at across recursion to pass unproved = \"error\", stderr:\n{}",
        String::from_utf8_lossy(&check_out.stderr)
    );
    let check_stdout = String::from_utf8_lossy(&check_out.stdout);
    assert!(
        check_stdout.contains("0 run at runtime"),
        "expected 0 runtime checks in strict AddPool package, got:\n{check_stdout}"
    );
    let run_out = denim_cmd()
        .args(["run", ok_pkg.to_str().unwrap()])
        .output()
        .expect("denim run add_pool_strict_ok");
    assert!(
        run_out.status.success(),
        "add_pool_strict_ok run failed:\n{}",
        String::from_utf8_lossy(&run_out.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&run_out.stdout).trim(),
        "10:10:10:10:7:5"
    );

    // 2. Negative strict test: an unproved foreign `Id` fails `unproved = "error"`,
    //    and in normal mode the same out-of-bounds `AddPool.at` traps cleanly with exit code 70.
    let bad_src = r#"use std.os

fn main() {
    mut g1 := AddPool[int].new()
    _ := g1.add(1)
    mut g2 := AddPool[int].new()
    mut id := g2.add(10)
    if os.args().len > 0 {
        id = g2.add(99)
    }
    print("{g1.at(id)}")
}
"#;
    let bad_pkg = dir.join("add_pool_strict_bad");
    fs::create_dir_all(bad_pkg.join("src")).expect("mkdir add_pool_strict_bad");
    fs::write(
        bad_pkg.join("package.toml"),
        "[package]\nname = \"add_pool_strict_bad\"\nversion = \"0.1.0\"\n\n[checks]\nunproved = \"error\"\n",
    )
    .expect("write bad package.toml");
    fs::write(bad_pkg.join("src/main.den"), bad_src).expect("write bad main.den");
    let bad_check = denim_cmd()
        .args(["check", bad_pkg.to_str().unwrap()])
        .output()
        .expect("denim check add_pool_strict_bad");
    assert!(
        !bad_check.status.success(),
        "expected foreign Id on g1.at(id) to fail under unproved = \"error\""
    );
    let bad_err = String::from_utf8_lossy(&bad_check.stderr);
    assert!(
        bad_err.contains("unproved = \"error\""),
        "expected unproved error for foreign Id, got:\n{bad_err}"
    );

    // 3. Out-of-bounds `AddPool.at` traps cleanly with exit code 70 in normal mode.
    let oob_file = dir.join("add_pool_oob_trap.den");
    fs::write(&oob_file, bad_src).expect("write add_pool_oob_trap.den");
    let oob_out = denim_cmd()
        .args(["run", oob_file.to_str().unwrap()])
        .output()
        .expect("denim run add_pool_oob_trap.den");
    assert_eq!(
        oob_out.status.code(),
        Some(70),
        "expected exit code 70 on out-of-bounds AddPool.at, stderr:\n{}",
        String::from_utf8_lossy(&oob_out.stderr)
    );
}

#[test]
#[allow(clippy::too_many_lines)]
fn pool_generation_retirement_and_option_ptr_layout() {
    use crate::common::{CLANG_SAN_FLAGS, clang_available};
    use std::process::Command;

    let dir = temp_dir("pool_retire_and_ptr_layout");
    let src_path = dir.join("pool_probe.den");
    let c_path = dir.join("pool_probe.c");
    let bin_path = dir.join("pool_probe");
    fs::write(
        &src_path,
        r#"fn main() {
    mut p := Pool[int].new()
    h := p.add(10)
    _ := p.try_add(20)
    if ptr := p.get(h) {
        print("{ptr}")
    }
    _ := p.contains(h)
    _ := p.at(h)
    _ := p.len()
    _ := p.remove(h)
    mut ap := AddPool[int].new()
    id := ap.add(30)
    _ := ap.try_add(40)
    if ptr2 := ap.get(id) {
        print("{ptr2}")
    }
    _ := ap.len()
}
"#,
    )
    .expect("write pool_probe.den");

    let build = denim_cmd()
        .args([
            "build",
            src_path.to_str().unwrap(),
            "--emit-c",
            c_path.to_str().unwrap(),
            "-o",
            bin_path.to_str().unwrap(),
        ])
        .output()
        .expect("denim build pool_probe");
    assert!(
        build.status.success(),
        "denim build failed:\n{}",
        String::from_utf8_lossy(&build.stderr)
    );
    let c_src = fs::read_to_string(&c_path).expect("read pool_probe.c");

    // 1. Verify Option[Ptr[T]] from Pool.get and AddPool.get uses bare pointer niche (no wrapper struct).
    assert!(
        !c_src.contains("denim_rt_opt_ptr_"),
        "Option[Ptr[T]] must not emit a tagged wrapper typedef:\n{c_src}"
    );
    assert!(
        c_src.contains("static intptr_t *denim_fn_std_core_8Pool_int_3get("),
        "Pool[int].get must return bare `intptr_t *` in C"
    );
    assert!(
        c_src.contains("static intptr_t *denim_fn_std_core_11AddPool_int_3get("),
        "AddPool[int].get must return bare `intptr_t *` in C"
    );

    if !clang_available() {
        return;
    }

    // 2. Drive the emitted std/core Pool[int] and AddPool[int] C functions under ASan/UBSan to verify:
    //    - sizeof(Pool.get(...)) == sizeof(void *) and sizeof(AddPool.get(...)) == sizeof(void *)
    //    - generation increment at u32.MAX - 1 reuses slot 0 with gen = u32.MAX
    //    - generation retirement at u32.MAX retires slot 0 forever (no wrap, not pushed to free list,
    //      next add allocates slot 1, old handle and wrapped handle {0, 0} both stay stale)
    //    - capacity cap at 2^31 - 1 returns Err(.OutOfMemory) from try_add on both Pool and AddPool.
    let find_drop_fn = |suffix: &str| -> String {
        c_src
            .lines()
            .find_map(|line| {
                let rest = line.strip_prefix("static void ")?;
                let name = rest.split('(').next()?;
                (name.starts_with("denim_rt_drop_") && name.ends_with(suffix))
                    .then(|| name.to_string())
            })
            .unwrap_or_else(|| panic!("missing drop helper ending in `{suffix}` in emitted C"))
    };
    let drop_pool = find_drop_fn("_Pool_int");
    let drop_add_pool = find_drop_fn("_AddPool_int");
    let main_marker = "\nint main(void) {";
    let cut = c_src
        .find(main_marker)
        .expect("emitted C must contain `int main(void) {`");
    let mut harness_c = c_src[..cut].to_string();
    harness_c.push_str(&format!(
        r#"
#include <assert.h>
#include <stdio.h>

int main(void) {{
    denim_rt_ignore_sigpipe();
    denim_fn_main();
    denim_ty_std_core_Pool_int p = denim_fn_std_core_8Pool_int_3new();
    denim_ty_std_core_Handle_int h0 = denim_fn_std_core_8Pool_int_3add(&p, 100);
    _Static_assert(
        sizeof(denim_fn_std_core_8Pool_int_3get(&p, &h0)) == sizeof(void *),
        "Option[Ptr[T]] from Pool.get must be a single pointer"
    );
    assert(h0.f_idx == 0U && h0.f_gen == 1U);

    // Move slot 0 to u32.MAX - 1: removal increments gen to u32.MAX and reuses slot 0.
    p.f_slots.data[0].f_gen = 0xFFFFFFFEU;
    h0.f_gen = 0xFFFFFFFEU;
    assert(denim_fn_std_core_8Pool_int_6remove(&p, h0).tag == 1U);
    assert(p.f_slots.data[0].f_gen == 0xFFFFFFFFU);
    assert(p.f_free_head == 1U);

    denim_ty_std_core_Handle_int h_max = denim_fn_std_core_8Pool_int_3add(&p, 200);
    assert(h_max.f_idx == 0U && h_max.f_gen == 0xFFFFFFFFU);
    assert(p.f_slots.len == 1);
    assert(!denim_fn_std_core_8Pool_int_8contains(&p, h0));
    assert(denim_fn_std_core_8Pool_int_3get(&p, &h0) == NULL);
    assert(denim_fn_std_core_8Pool_int_8contains(&p, h_max));
    assert(*denim_fn_std_core_8Pool_int_3get(&p, &h_max) == 200);

    // Removing at u32.MAX must retire slot 0 (never wrap gen, never push onto free_head).
    assert(denim_fn_std_core_8Pool_int_6remove(&p, h_max).tag == 1U);
    assert(!p.f_slots.data[0].f_live);
    assert(p.f_slots.data[0].f_gen == 0xFFFFFFFFU);
    assert(p.f_free_head == 0U);

    // Next add must allocate fresh slot 1 rather than reusing retired slot 0.
    denim_ty_std_core_Handle_int h_new = denim_fn_std_core_8Pool_int_3add(&p, 300);
    assert(h_new.f_idx == 1U && h_new.f_gen == 1U);
    assert(p.f_slots.len == 2);
    assert(denim_fn_std_core_8Pool_int_3len(&p) == 1);

    // Neither the retired handle nor a wrapped gen=0 handle may alias anything.
    denim_ty_std_core_Handle_int h_zero = {{ .f_idx = 0U, .f_gen = 0U }};
    assert(!denim_fn_std_core_8Pool_int_8contains(&p, h_max));
    assert(denim_fn_std_core_8Pool_int_3get(&p, &h_max) == NULL);
    assert(!denim_fn_std_core_8Pool_int_8contains(&p, h_zero));
    assert(denim_fn_std_core_8Pool_int_3get(&p, &h_zero) == NULL);
    assert(denim_fn_std_core_8Pool_int_8contains(&p, h_new));
    assert(*denim_fn_std_core_8Pool_int_2at(&p, &h_new) == 300);
    {drop_pool}(&p);

    // Verify 2^31 - 1 capacity cap returns Err(.OutOfMemory) on try_add for Pool and AddPool.
    denim_ty_std_core_Pool_int p_cap = denim_fn_std_core_8Pool_int_3new();
    p_cap.f_items.len = 2147483647;
    assert(denim_fn_std_core_8Pool_int_7try_add(&p_cap, 1).tag != 0U);
    p_cap.f_items.len = 0;
    {drop_pool}(&p_cap);

    denim_ty_std_core_AddPool_int ap = denim_fn_std_core_11AddPool_int_3new();
    denim_ty_std_core_Id_int id0 = denim_fn_std_core_11AddPool_int_3add(&ap, 400);
    _Static_assert(
        sizeof(denim_fn_std_core_11AddPool_int_3get(&ap, &id0)) == sizeof(void *),
        "Option[Ptr[T]] from AddPool.get must be a single pointer"
    );
    assert(*denim_fn_std_core_11AddPool_int_3get(&ap, &id0) == 400);
    {drop_add_pool}(&ap);

    denim_ty_std_core_AddPool_int ap_cap = denim_fn_std_core_11AddPool_int_3new();
    ap_cap.f_items.len = 2147483647;
    assert(denim_fn_std_core_11AddPool_int_7try_add(&ap_cap, 1).tag != 0U);
    ap_cap.f_items.len = 0;
    {drop_add_pool}(&ap_cap);

    puts("retired_ok");
    return 0;
}}
"#
    ));

    let harness_path = dir.join("pool_retire_harness.c");
    let harness_bin = dir.join("pool_retire_harness");
    fs::write(&harness_path, &harness_c).expect("write pool_retire_harness.c");
    let cc = Command::new("clang")
        .args(CLANG_SAN_FLAGS)
        .arg(&harness_path)
        .arg("-o")
        .arg(&harness_bin)
        .output()
        .expect("clang compile pool_retire_harness");
    assert!(
        cc.status.success(),
        "clang failed on retirement harness:\n{}\nC:\n{harness_c}",
        String::from_utf8_lossy(&cc.stderr)
    );
    let run = Command::new(&harness_bin)
        .output()
        .expect("run pool_retire_harness");
    assert!(
        run.status.success(),
        "retirement harness failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&run.stdout),
        String::from_utf8_lossy(&run.stderr)
    );
    assert!(
        String::from_utf8_lossy(&run.stdout).lines().last() == Some("retired_ok"),
        "expected retired_ok, got:\n{}",
        String::from_utf8_lossy(&run.stdout)
    );
}

#[test]
fn writer_concept_fmt_e2e() {
    let dir = temp_dir("writer_concept_fmt_e2e");
    let src = r#"use std.fmt
use std.io
use std.mem
use std.strings

enum SinkErr {
    Full
}

struct Counter {
    bytes: int
    calls: int

    fn write(mut self, s: []u8) {
        self.bytes += s.len
        self.calls += 1
    }
}

struct ByteSink {
    cap: int
    count: int
    checksum: int

    fn write(mut self, bytes: []u8) -> Result[int, SinkErr] {
        if self.count >= self.cap {
            return Err(.Full)
        }
        room := self.cap - self.count
        mut take := bytes.len
        if take > room {
            take = room
        }
        if take > 3 {
            take = 3
        }
        mut i := 0
        for i < take {
            self.checksum += int(bytes[i])
            i += 1
        }
        self.count += take
        return take
    }
}

struct FallibleStr {
    limit: int
    seen: int

    fn try_write(mut self, s: string) -> Result[void, SinkErr] {
        if self.seen + s.len > self.limit {
            return Err(.Full)
        }
        self.seen += s.len
        return
    }
}

concept BytesWriter {
    fn write(mut self, s: []u8)
}

fn write_pair[W: BytesWriter](mut w: W, k: string, v: int) {
    w.write("{k}={v};")
}

struct Tagged {
    id: int

    fn format(self, mut w: fmt.Writer) {
        w.write("T#{self.id}")
    }
}

fn main() -> Result[void, io.Error] {
    mut c := Counter{}
    with Alloc = mem.none {
        c.write("a={1 + 2}, b={Tagged{ id: 9 }}")
        write_pair(mut c, "k", 42)
    }

    mut bs := ByteSink{ cap: 100 }
    n1 := switch bs.write("hi={7}") {
        case Ok(n): n
        case Err(_): -1
    }
    mut small := ByteSink{ cap: 2 }
    err_hit := switch small.write("abcd={1}") {
        case Ok(_): false
        case Err(_): true
    }

    mut fs := FallibleStr{ limit: 5 }
    ok_fs := switch fs.try_write("x={10}") {
        case Ok: true
        case Err(_): false
    }
    err_fs := switch fs.try_write("y={999}") {
        case Ok: false
        case Err(_): true
    }

    mut b := strings.Builder{}
    write_pair(mut b, "m", 7)
    b.write("+{Tagged{ id: 3 }}")

    n_stream := io.stdout().write("stream={n1}\n")?
    print("{c.bytes}:{c.calls}:{bs.count}:{err_hit}:{ok_fs}:{err_fs}:{b.str()}:{n_stream}")
    return
}
"#;
    let (_, out) = run_san(&dir, "writer_concept_fmt", src);
    assert_eq!(out, "stream=4\n15:2:4:true:true:true:m=7;+T#3:9\n");
}

#[test]
fn claims_across_packages_hover_and_fix() {
    let dir = temp_dir("m8_claims");
    let dep = dir.join("shapes");
    let app = dir.join("app");
    fs::create_dir_all(dep.join("src")).expect("mkdir dep");
    fs::create_dir_all(app.join("src")).expect("mkdir app");
    fs::write(
        dep.join("package.toml"),
        "[package]\nname = \"shapes\"\nversion = \"0.1.0\"\n",
    )
    .expect("dep manifest");
    fs::write(
        dep.join("src/lib.den"),
        "pub concept Area {\n    fn area(self) -> int\n}\n",
    )
    .expect("dep source");
    fs::write(
        app.join("package.toml"),
        "[package]\nname = \"app\"\nversion = \"0.1.0\"\n\n[deps]\nshapes = { path = \"../shapes\" }\n",
    )
    .expect("app manifest");
    let main = app.join("src/main.den");
    fs::write(
        &main,
        "use shapes\n\nstruct Sq {\n    s: int\n}\n\nimpl Sq: shapes.Area {\n    fn area(self) -> int {\n        return self.s\n    }\n}\n\nfn main() {\n    print(\"{Sq{s: 4}.area()}\")\n}\n",
    )
    .expect("app source");
    let run = |args: &[&str]| {
        let out = denim_cmd()
            .current_dir(&app)
            .args(args)
            .output()
            .expect("denim");
        let text = String::from_utf8_lossy(&out.stdout).into_owned()
            + &String::from_utf8_lossy(&out.stderr);
        (out.status.success(), text)
    };

    assert!(run(&["fix", "."]).0);
    let fixed = fs::read_to_string(&main).expect("read");
    assert!(
        fixed.contains("struct Sq: shapes.Area {\n    s: int\n\n    fn area(self)"),
        "{fixed}"
    );
    let (ok, text) = run(&["check", "."]);
    assert!(ok && !text.contains("hint"), "{text}");

    // The type names every concept it meets; a method only those that ask for it.
    let area = "{\"name\": \"shapes.Area\", \"claimed\": true}";
    let (_, on_type) = run(&["check", "--json", "--hover", "3:8", "src/main.den"]);
    let key = "{\"name\": \"Key\", \"claimed\": false}";
    assert!(
        on_type.contains(&format!("\"concepts\": [{key}, {area}]")),
        "{on_type}"
    );
    let (_, on_method) = run(&["check", "--json", "--hover", "6:8", "src/main.den"]);
    assert!(
        on_method.contains(&format!("\"concepts\": [{area}]")),
        "{on_method}"
    );

    // A concept of another package needs its package name.
    fs::write(&main, fixed.replace("Sq: shapes.Area", "Sq: Area")).expect("bare name");
    let (ok, text) = run(&["check", "."]);
    assert!(!ok && text.contains("unknown concept `Area`"), "{text}");

    fs::write(
        &main,
        fixed
            .replace("fn area", "fn aera")
            .replace(".area()", ".aera()"),
    )
    .expect("break it");
    let (ok, text) = run(&["check", "."]);
    assert!(!ok);
    assert!(
        text.contains("`Sq` does not satisfy `Area`: missing method `area`")
            && text.contains("add `fn area(self) -> int` inside `Sq`")
            && text.contains("1 error"),
        "{text}"
    );
}

#[test]
fn actions_offer_claim_here_on_types_and_methods() {
    let dir = temp_dir("m8_actions");
    let path = dir.join("a.den");
    let src = "concept Show {\n    fn show(self) -> int\n}\n\nstruct Plain {\n    a: int\n\n    fn show(self) -> int {\n        return self.a\n    }\n}\n\nstruct Has: Key {\n    a: int\n\n    fn show(self) -> int {\n        return self.a\n    }\n}\n\nstruct Gen[T] {\n    x: int\n\n    fn show(self) -> int {\n        return self.x\n    }\n}\n\nenum Tok {\n    A\n    B\n\n    fn show(self) -> int {\n        return 1\n    }\n}\n\ntype Id = distinct u64\n\ntype Al = int\n\nfn main() {}\n";
    fs::write(&path, src).expect("write");
    let run = |pos: &str, file: &Path| {
        let out = denim_cmd()
            .args(["check", "--json", "--actions", pos])
            .arg(file)
            .output()
            .expect("denim");
        String::from_utf8_lossy(&out.stdout).into_owned()
    };
    let edit = |line: usize, col: usize, text: &str| {
        format!(
            "\"kind\": \"quickfix\", \"edit\": {{\"line\": {line}, \"col\": {col}, \"end_line\": {line}, \"end_col\": {col}, \"new_text\": \"{text}\"}}}}"
        )
    };

    // No claims: the first line gets `: Show`; on a method only the concepts asking for it.
    let on_name = run("5:8", &path);
    assert!(
        on_name.contains("\"title\": \"claim `Show` here\""),
        "{on_name}"
    );
    assert!(on_name.contains(&edit(5, 13, ": Show")), "{on_name}");
    assert!(on_name.contains("claim `Key` here"), "{on_name}");
    let on_method = run("8:8", &path);
    assert!(on_method.contains(&edit(5, 13, ": Show")), "{on_method}");
    assert!(!on_method.contains("Key"), "{on_method}");

    // Existing claims: appended after the last one; a claimed concept is not offered.
    let has = run("13:8", &path);
    assert!(has.contains(&edit(13, 16, ", Show")), "{has}");
    assert!(!has.contains("claim `Key`"), "{has}");

    // After the type parameters of a generic type, and on an enum and a distinct type.
    assert!(run("21:8", &path).contains(&edit(21, 14, ": Show")));
    assert!(run("29:7", &path).contains(&edit(29, 9, ": Show")));
    let distinct = run("38:6", &path);
    assert!(distinct.contains(&edit(38, 8, ": Key")), "{distinct}");
    assert!(!distinct.contains("Show"), "{distinct}");

    // Aliases, functions and blank places get nothing.
    for pos in ["40:6", "42:4", "4:1"] {
        assert_eq!(
            run(pos, &path),
            "{\"version\": 1, \"actions\": []}\n",
            "{pos}"
        );
    }

    // Applying each edit gives a file that checks and now reports the concept as claimed.
    let apply = |text: &str, line: usize, col: usize, insert: &str| {
        let mut offset = 0;
        for (i, l) in text.split_inclusive('\n').enumerate() {
            if i + 1 == line {
                break;
            }
            offset += l.len();
        }
        let at = offset + col - 1;
        format!("{}{insert}{}", &text[..at], &text[at..])
    };
    let mut fixed = src.to_string();
    for (line, col, text) in [
        (38, 8, ": Key"),
        (29, 9, ": Show"),
        (21, 14, ": Show"),
        (13, 16, ", Show"),
        (5, 13, ": Show"),
    ] {
        fixed = apply(&fixed, line, col, text);
    }
    fs::write(&path, &fixed).expect("write fixed");
    let out = denim_cmd()
        .args(["check", "--json", "--hover", "5:8"])
        .arg(&path)
        .output()
        .expect("denim");
    let hover = String::from_utf8_lossy(&out.stdout).into_owned();
    assert!(
        hover.contains("{\"name\": \"Show\", \"claimed\": true}"),
        "{hover}"
    );
    let check = denim_cmd().arg("check").arg(&path).output().expect("denim");
    assert!(
        check.status.success(),
        "{}",
        String::from_utf8_lossy(&check.stderr)
    );
}

#[test]
fn unused_private_concept_gets_a_hint_and_a_pub_one_does_not() {
    let dir = temp_dir("m8_unused_concept");
    let path = dir.join("c.den");
    fs::write(
        &path,
        "concept Dead {\n    fn a(self)\n}\n\npub concept Open {\n    fn b(self)\n}\n\nfn main() {}\n",
    )
    .expect("write");
    let out = denim_cmd().arg("check").arg(&path).output().expect("check");
    let text =
        String::from_utf8_lossy(&out.stdout).into_owned() + &String::from_utf8_lossy(&out.stderr);
    assert!(out.status.success(), "{text}");
    assert!(text.contains("unused concept `Dead`"), "{text}");
    assert!(!text.contains("unused concept `Open`"), "{text}");
}

#[test]
fn self_recursive_generic_fn_and_method() {
    let dir = temp_dir("self_recursive_generic");
    let src = dir.join("rec.den");
    fs::write(
        &src,
        r#"fn count[T](xs: []T, i: int >= 0) -> int {
    if i >= xs.len {
        return 0
    }
    return 1 + count(xs, i + 1)
}

struct Counter {
    step: int >= 1,

    fn count[T](self, xs: []T, i: int >= 0) -> int {
        if i >= xs.len {
            return 0
        }
        return 1 + self.count(xs, i + self.step)
    }
}

struct Boxed[A] {
    tag: A,

    fn scan[B](self, xs: []B, i: int >= 0) -> int {
        if i >= xs.len {
            return 0
        }
        return 1 + self.scan(xs, i + 1)
    }
}

fn main() {
    nums := [..]int{10, 20, 30, 40}
    words := [..]string{"a", "b", "c"}
    c := Counter{step: 2}
    b := Boxed[string]{tag: "ok"}
    print("{count(nums, 0)} {count(words, 0)} {c.count(nums, 0)} {c.count(words, 0)} {b.scan(nums, 0)} {b.tag}")
}
"#,
    )
    .expect("write rec.den");

    let out = denim_cmd()
        .args(["run", src.to_str().unwrap()])
        .output()
        .expect("denim run rec.den");
    assert!(
        out.status.success() && String::from_utf8_lossy(&out.stdout).trim() == "4 3 2 2 4 ok",
        "expected self-recursive generic fn and methods to build and run:\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
}

/// A `Map` that hashes nothing still gives right answers, only one long chain slower, so no
/// output can show it: the emitted C is read for the writes into each key's `Hasher`.
#[test]
fn map_and_set_feed_every_key_into_its_hash() {
    let dir = temp_dir("m8_map_hashes_keys");
    let (c_src, out) = run_san(
        &dir,
        "map_hashes",
        r#"struct P {
    x: int
}

fn main() {
    mut a := Map[int, int].new()
    a.set(1, 2)
    mut b := Map[string, int].new()
    b.set("one", 2)
    mut c := Set[P].new()
    _ := c.add(P{x: 1})
    print("{a.contains(1)} {b.contains("one")} {c.contains(P{x: 1})}")
}
"#,
    );
    assert_eq!(out.trim(), "true true true");
    let mut hashes = 0;
    for body in c_src.split("\n}\n") {
        let Some(start) = body.find("\nstatic uint64_t denim_fn_std_core_") else {
            continue;
        };
        let body = &body[start..];
        let header = body.trim_start().lines().next().unwrap_or("");
        if header.contains("_8key_hash(") && header.ends_with('{') {
            hashes += 1;
            assert!(body.contains("_9write_u64("), "key not hashed:\n{body}");
        }
    }
    assert_eq!(
        hashes, 3,
        "expected one key_hash for each key type:\n{c_src}"
    );
}

#[test]
fn map_and_set_oom_error() {
    let dir = temp_dir("map_oom_error");
    let manifest =
        "[package]\nname = \"map_oom\"\nversion = \"0.1.0\"\n\n[checks]\noom = \"error\"\n";

    // 1. `[checks] oom = "error"` rejects `Map.set`, `Set.add` and both `reserve`s.
    let reject_pkg = dir.join("map_oom_reject");
    fs::create_dir_all(reject_pkg.join("src")).expect("mkdir map_oom_reject");
    fs::write(reject_pkg.join("package.toml"), manifest).expect("write reject package.toml");
    fs::write(
        reject_pkg.join("src/main.den"),
        r#"fn main() {
    mut m := Map[int, int].new()
    m.set(1, 2)
    m.reserve(8)
    mut s := Set[int].new()
    _ := s.add(3)
    s.reserve(8)
}
"#,
    )
    .expect("write reject main.den");
    let rej_out = denim_cmd()
        .args(["check", reject_pkg.to_str().unwrap()])
        .output()
        .expect("denim check map oom reject");
    assert!(!rej_out.status.success(), "expected oom = \"error\" errors");
    let rej_err = String::from_utf8_lossy(&rej_out.stderr);
    for call in ["m.set(1, 2)", "m.reserve(8)", "s.add(3)", "s.reserve(8)"] {
        assert!(
            rej_err.contains(call),
            "expected `{call}` reported:\n{rej_err}"
        );
    }

    // 2. The `try_` forms and everything that only reads or removes are accepted, and running
    //    out under `mem.Limit` returns `Err` and keeps what was already there, leak free.
    let src = r#"use std.mem

fn fill() -> Result[int, AllocError] {
    mut res := 0
    lim := mem.Limit.new(2048)
    with Alloc = lim.alloc() {
        mut m := Map[int, string].new()
        m.try_reserve(2)?
        base := "a value long enough to be worth owning"
        m.try_set(1, base.try_clone()?)?
        mut hit_oom := false
        for i in 2..200 {
            v := base.try_clone() or _ {
                hit_oom = true
                break
            }
            switch m.try_set(i, own v) {
                case Ok:
                    res += 0
                case Err(_):
                    hit_oom = true
                    break
            }
        }
        if !hit_oom {
            return 0
        }
        with Alloc = mem.none {
            _ := m.update(1, (mut v: string) => {
                v = ""
            })
            if m.contains(1) && m.get(1) != None {
                res += 1
            }
            mut walked := 0
            for _ in m {
                walked += 1
            }
            if walked == m.len() {
                res += 10
            }
            _ := m.remove(1)
            if !m.contains(1) {
                res += 100
            }
        }
    }

    lim2 := mem.Limit.new(1024)
    with Alloc = lim2.alloc() {
        mut s := Set[int].new()
        s.try_reserve(4)?
        _ := s.try_add(7)?
        if s.contains(7) && s.remove(7) {
            res += 1000
        }
    }
    return res
}

fn main() {
    switch fill() {
        case Ok(v):
            print("{v}")
        case Err(_):
            print("err")
    }
}
"#;
    let ok_pkg = dir.join("map_oom_ok");
    fs::create_dir_all(ok_pkg.join("src")).expect("mkdir map_oom_ok");
    fs::write(ok_pkg.join("package.toml"), manifest).expect("write ok package.toml");
    fs::write(ok_pkg.join("src/main.den"), src).expect("write ok main.den");
    let ok_check = denim_cmd()
        .args(["check", ok_pkg.to_str().unwrap()])
        .output()
        .expect("denim check map oom ok");
    assert!(
        ok_check.status.success(),
        "expected the try_ forms to pass oom = \"error\", stderr:\n{}",
        String::from_utf8_lossy(&ok_check.stderr)
    );
    let (_, san_out) = run_san(&dir, "map_oom_san", src);
    assert_eq!(san_out.trim(), "1111");
}

/// `Hasher` as std writes it, under another name, so its 128-bit key can be given. The
/// vectors are SipHash-1-3's published ones: key bytes 0..16, message bytes 0..n.
#[test]
fn hasher_matches_the_siphash_1_3_vectors() {
    let core = include_str!("../../../../std/core/core.den");
    let start = core.find("struct SipState {").expect("SipHash in std/core");
    let last = core
        .find("pub struct Hasher {")
        .expect("Hasher in std/core");
    let end = last + core[last..].find("\n}\n").expect("end of Hasher") + 3;
    let hasher = core[start..end]
        .replace("Hasher", "Sip")
        .replace("SipState", "Words")
        .replace("sip_", "mix_");
    let program = format!(
        "{hasher}
fn main() {{
    mut data := [..]u8{{}}
    for i in 0..64 {{
        data.push(u8(i))
    }}
    for n in 0..64 {{
        mut whole := Sip.keyed(0x0706050403020100, 0x0f0e0d0c0b0a0908)
        whole.write_bytes(data[0..n])
        mut single := Sip.keyed(0x0706050403020100, 0x0f0e0d0c0b0a0908)
        for i in 0..n {{
            single.write_u8(data[i])
        }}
        assert(whole.finish() == single.finish())
        print(\"{{whole.finish()}}\")
    }}
}}
"
    );
    let dir = temp_dir("siphash_vectors");
    let (_, out) = run_san(&dir, "sip", &program);
    let lines: Vec<&str> = out.lines().collect();
    assert_eq!(lines.len(), 64, "{out}");
    let expected: [(usize, u64); 8] = [
        (0, 0xabac_0158_050f_c4dc),
        (1, 0xc9f4_9bf3_7d57_ca93),
        (7, 0xd392_7d98_9bb1_1140),
        (8, 0x3690_9511_8d29_9a8e),
        (9, 0x25a4_8eb3_6c06_3de4),
        (15, 0xd320_d86d_2a51_9956),
        (16, 0xcc4f_dd1a_7d90_8b66),
        (63, 0x9d19_9062_b7bb_b3a8),
    ];
    for (n, hash) in expected {
        assert_eq!(lines[n], hash.to_string(), "message of {n} bytes");
    }
}

/// The seed comes from the system once a run: two runs differ in it, what a program
/// reads from its maps does not, and neither does anything `denim report` says.
#[test]
fn map_seed_differs_between_runs_and_stays_out_of_reports() {
    let program = "fn main() {
    mut m := Map[string, int].new()
    mut other := Map[int, int].new()
    for i in 0..40 {
        m.set(\"k{i}\", i)
        other.set(i, i)
    }
    for e in m {
        print(\"{e.key}\")
    }
    print(\"{m=}\")
    print(\"{other=}\")
}
";
    let dir = temp_dir("map_seed");
    let path = dir.join("seed.den");
    fs::write(&path, program).expect("write src");
    let (_, first, sanitized) = build_emit_and_run_san(&path, &dir, "seed");
    assert!(sanitized.status.success(), "{sanitized:?}");
    let second = std::process::Command::new(dir.join("seed"))
        .output()
        .expect("second run");
    let first = String::from_utf8_lossy(&first.stdout).into_owned();
    let second = String::from_utf8_lossy(&second.stdout).into_owned();
    let lines = |out: &str, start: &str| -> Vec<String> {
        out.lines()
            .map(str::trim)
            .filter(|l| l.starts_with(start))
            .map(ToString::to_string)
            .collect()
    };
    assert_ne!(lines(&first, "seed:"), lines(&second, "seed:"));
    // One seed for every map of a run.
    let seeds = lines(&first, "seed:");
    assert_eq!(seeds.len(), 2, "{first}");
    assert_eq!(seeds[0], seeds[1]);
    let keys =
        |out: &str| -> Vec<String> { out.lines().take(40).map(ToString::to_string).collect() };
    assert_eq!(keys(&first), keys(&second));

    let report = denim_cmd()
        .args(["report", path.to_str().unwrap()])
        .output()
        .expect("denim report");
    let report = String::from_utf8_lossy(&report.stderr).into_owned()
        + &String::from_utf8_lossy(&report.stdout);
    // std's `unsafe` is counted on the first line and listed nowhere.
    let report = crate::review::without_std_unsafe(&report);
    for noise in ["std/core", "random", "unsafe", "into C", "assumed"] {
        assert!(!report.contains(noise), "`{noise}` in report:\n{report}");
    }
}

/// Asking for a seed needs no capability of a dependency, adds no link-time optimization,
/// and takes no name from a package's own C.
#[test]
fn map_seed_in_a_dependency_beside_a_c_package_named_like_std() {
    let dir = temp_dir("map_seed_packages");
    let app = dir.join("app");
    let dep = dir.join("dep");
    let files = [
        (
            app.join("package.toml"),
            "[package]\nname = \"app\"\nversion = \"0.1.0\"\n\n[deps]\ndep = { path = \"../dep\" }\n\n[c.abort]\nheaders = [\"stdlib.h\"]\n",
        ),
        (
            app.join("facts/abort.facts"),
            "extern fn abs(x: c_int) -> c_int {\n    caps []\n}\n",
        ),
        (
            app.join("src/main.den"),
            "use dep\nuse abort\n\nfn main() {\n    print(\"{dep.distinct_of([1, 1, 2])} {unsafe { abort.abs(-4) }}\")\n}\n",
        ),
        (
            dep.join("package.toml"),
            "[package]\nname = \"dep\"\nversion = \"0.1.0\"\n",
        ),
        (
            dep.join("src/dep.den"),
            "pub fn distinct_of(xs: []int) -> int {\n    mut s := Set[int].new()\n    for x in xs {\n        s.add(x)\n    }\n    return s.len()\n}\n",
        ),
    ];
    for (path, text) in &files {
        fs::create_dir_all(path.parent().expect("parent")).expect("mkdir");
        fs::write(path, text).expect("write package file");
    }
    let run = denim_cmd()
        .args(["run", "--release", app.to_str().unwrap()])
        .output()
        .expect("denim run");
    assert!(run.status.success(), "{run:?}");
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), "2 4");

    let plain = dir.join("plain.den");
    fs::write(
        &plain,
        "fn main() {\n    mut s := Set[int].new()\n    s.add(1)\n    print(s.len())\n}\n",
    )
    .expect("write src");
    let build = denim_cmd()
        .args(["build", "--release", "-v", "-o"])
        .arg(dir.join("plain"))
        .arg(&plain)
        .output()
        .expect("denim build -v");
    let log = String::from_utf8_lossy(&build.stderr).into_owned()
        + &String::from_utf8_lossy(&build.stdout);
    assert!(build.status.success(), "{log}");
    assert!(log.contains("ext_std_random"), "{log}");
    assert!(!log.contains("-flto"), "{log}");
}

#[test]
fn a_program_without_a_map_gets_no_shim_and_no_seed() {
    let dir = temp_dir("no_map_no_shim");
    let path = dir.join("plain.den");
    let program = "fn main() {\n    for p in \"a,b\".split(\",\") {\n        print(p)\n    }\n}\n";
    fs::write(&path, program).expect("write src");
    let (c, _, sanitized) = build_emit_and_run_san(&path, &dir, "plain");
    assert!(sanitized.status.success(), "{sanitized:?}");
    assert!(!c.contains("denim_ext_") && !c.contains("SEED_"), "{c}");
    assert!(crate::common::emitted_shims(&dir.join("plain.c")).is_empty());
}
