//! End-to-end tests for `unsafe` blocks/functions, raw pointers (`RawPtr[T]` / `RawMutPtr[T]`),
//! `size_of[T]()` / `align_of[T]()`, `write(own v)` / `read()`, unsafe slices, and `denim report`.

use std::fs;
use std::process::Output;

use crate::common::{clang_available, compile_and_run_sanitized, denim_cmd, temp_dir};

fn run_denim(name: &str, args: &[&str], source: &str) -> Output {
    let dir = temp_dir(name);
    let file = dir.path().join("main.den");
    fs::write(&file, source).expect("write source");
    let mut cmd = denim_cmd();
    for a in args {
        cmd.arg(a);
    }
    cmd.arg(&file);
    cmd.output().expect("run denim")
}

fn assert_check_fails(name: &str, source: &str, expected_substr: &str) {
    let out = run_denim(name, &["check"], source);
    assert!(
        !out.status.success(),
        "expected `{name}` to fail check, but it succeeded.\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains(expected_substr),
        "expected `{expected_substr}` in stderr for `{name}`, got:\n{stderr}"
    );
}

#[test]
fn raw_ptr_sanitized_ops_casts_slices_and_owning_read_write() {
    if !clang_available() {
        return;
    }
    let src = r#"
struct Pair {
    a: i32
    b: i64

    unsafe fn raw_a(self) -> i32 {
        p := RawPtr(self.a)
        return p.read()
    }
}

unsafe fn write_twice(p: RawMutPtr[int], v: int) {
    p.write(own v)
    cur := p.read()
    p.write(own (cur * 2))
}

fn elem_size[T]() -> int {
    return size_of[T]()
}

fn elem_align[T]() -> int {
    return align_of[T]()
}

fn main() {
    // size_of / align_of work in safe code, concrete and generic
    assert(size_of[u8]() == 1)
    assert(align_of[u8]() == 1)
    assert(size_of[i32]() == 4)
    assert(align_of[i32]() == 4)
    assert(size_of[u64]() == 8)
    assert(size_of[Pair]() >= 16)
    assert(align_of[Pair]() == 8)
    assert(elem_size[i32]() == 4)
    assert(elem_align[u64]() == 8)
    // Option[RawPtr[T]] uses nullable pointer niche (same size as RawPtr[T])
    assert(size_of[Option[RawPtr[int]]]() == size_of[RawPtr[int]]())
    assert(size_of[Option[RawMutPtr[int]]]() == size_of[RawMutPtr[int]]())

    // unsafe block as statement and expression, plus unsafe fn and method
    mut x := 21
    unsafe {
        p := RawMutPtr(x)
        write_twice(p, 21)
    }
    assert(x == 42)

    pair := Pair{a: 7, b: 9}
    got_a := unsafe { pair.raw_a() }
    assert(got_a == 7)

    // casts: void round-trip, addr/u64/int round-trip, as_const/as_mut, == / !=
    unsafe {
        p := RawMutPtr(x)
        vp := p.cast[void]()
        p2 := vp.cast[int]()
        assert(p == p2)
        c1 := p.as_const()
        c2 := RawPtr[int](p)
        assert(c1 == c2)
        a1 := p.addr()
        a2 := u64(p)
        assert(a1 == a2)
        p3 := RawMutPtr[int](a1)
        assert(p3 == p)
        m2 := c1.as_mut()
        assert(m2 == p)
        // Option[RawPtr[T]] None and Some
        mut opt := Option[RawPtr[int]](None)
        assert(opt == None)
        opt = Some(c1)
        v := switch opt {
            case Some(rp): rp.read()
            case None: 0
        }
        assert(v == 42)
    }

    // pointer arithmetic + as_ptr / as_mut_ptr + unsafe slice (read & mut)
    mut arr := [10, 20, 30, 40]
    unsafe {
        base := arr.as_mut_ptr()
        p2 := base.add(2)
        v2 := p2.read()
        assert(v2 == 30)
        p1 := p2.sub(1)
        v1 := p1.read()
        assert(v1 == 20)
        p3 := p1.offset(2)
        v3 := p3.read()
        assert(v3 == 40)
        mut sl := base.add(1).slice(2)
        assert(sl.len == 2)
        assert(sl[0] == 20)
        assert(sl[1] == 30)
        sl[1] = 300
        ro := arr.as_ptr().slice(4)
        assert(ro[2] == 300)
    }
    assert(arr[2] == 300)

    // string.as_ptr() -> RawPtr[u8]
    s := "abc"
    b1 := unsafe { s.as_ptr().add(1).read() }
    assert(b1 == u8(98))

    // Owning types (string and [..]int) with write(own v) and read() -> T under ASan/UBSan
    // Move ownership into a raw slot, then move it back out via read(); no leak, no double-free.
    mut slot_s := ""
    mut slot_xs := [..]int{}
    unsafe {
        ps := RawMutPtr(slot_s)
        owned_s := "hello {x}"
        ps.write(own owned_s)
        moved_out_s := ps.read()
        // Restore a valid empty string so slot_s's scope drop doesn't double-free moved_out_s.
        ps.write(own "")
        assert(moved_out_s == "hello 42")

        pxs := RawMutPtr(slot_xs)
        mut xs := [..]int{}
        xs.push(1)
        xs.push(2)
        xs.push(3)
        xs.push(4)
        pxs.write(own xs)
        moved_out_xs := pxs.read()
        pxs.write(own [..]int{})
        assert(moved_out_xs.len == 4)
        assert(moved_out_xs[3] == 4)
    }

    // unsafe block expression returning an owning value created inside the block
    greeting := unsafe {
        tmp := "hi {x}"
        tmp
    }
    assert(greeting == "hi 42")

    print("ok")
}
"#;
    let dir = temp_dir("raw_ptr_sanitized");
    let out = compile_and_run_sanitized(dir.path(), src, false);
    assert_eq!(out.trim(), "ok");
}

#[test]
fn raw_ptr_reject_rules() {
    // 1. RawPtr constructor outside unsafe
    assert_check_fails(
        "raw_ptr_ctor_safe",
        "fn main() {\n    x := 1\n    p := RawPtr(x)\n    _ := p\n}\n",
        "unsafe",
    );
    // 2. Calling unsafe fn outside unsafe
    assert_check_fails(
        "raw_ptr_call_unsafe_fn_safe",
        "unsafe fn boom() {}\nfn main() {\n    boom()\n}\n",
        "unsafe",
    );
    // 3. unsafe fn main() rejected
    assert_check_fails(
        "raw_ptr_unsafe_main",
        "unsafe fn main() {}\n",
        "`main` cannot be declared `unsafe`",
    );
    // 4. RawPtr[T].write rejected (const)
    assert_check_fails(
        "raw_ptr_const_write",
        "fn main() {\n    x := 1\n    unsafe {\n        p := RawPtr(x)\n        p.write(own 2)\n    }\n}\n",
        "RawMutPtr",
    );
    // 5. RawPtr[void].read() rejected
    assert_check_fails(
        "raw_ptr_void_read",
        "fn main() {\n    x := 1\n    unsafe {\n        p := RawPtr(x).cast[void]()\n        _ := p.read()\n    }\n}\n",
        "void",
    );
    // 6. size_of[void]() rejected
    assert_check_fails(
        "raw_ptr_sizeof_void",
        "fn main() {\n    _ := size_of[void]()\n}\n",
        "void",
    );
    // 7. RawPtr[int] has no zero value (struct field and array zero-init rejected)
    assert_check_fails(
        "raw_ptr_zero_value_struct",
        "struct Hold { p: RawPtr[int] }\nfn main() {\n    h := Hold{}\n    _ := h\n}\n",
        "has no empty value",
    );
    assert_check_fails(
        "raw_ptr_zero_value_array",
        "fn main() {\n    a := [2]RawPtr[int]{}\n    _ := a\n}\n",
        "has no empty value",
    );
    // 8. unsafe block inside assert (pure context) rejected
    assert_check_fails(
        "raw_ptr_unsafe_in_assert",
        "fn main() {\n    x := 1\n    assert(unsafe { RawPtr(x).read() } == 1)\n}\n",
        "unsafe",
    );
    // 9. write(v) without `own` for owning type rejected
    assert_check_fails(
        "raw_ptr_write_missing_own",
        "fn main() {\n    mut slot := \"\"\n    s := \"hi\"\n    unsafe {\n        RawMutPtr(slot).write(s)\n    }\n}\n",
        "own",
    );
    // 10. Use-after-move after p.write(own s) on owning types (string and [..]int)
    assert_check_fails(
        "raw_ptr_write_use_after_move_str",
        "fn main() {\n    mut slot := \"\"\n    s := \"hi\"\n    unsafe {\n        RawMutPtr(slot).write(own s)\n    }\n    print(s)\n}\n",
        "moved",
    );
    assert_check_fails(
        "raw_ptr_write_use_after_move_list",
        "fn main() {\n    mut slot := [..]int{}\n    xs := [..]int{1, 2}\n    unsafe {\n        RawMutPtr(slot).write(own xs)\n    }\n    _ := xs.len\n}\n",
        "moved",
    );
    // 11. Binding a read-only RawPtr[T].slice(len) to mut and mutating through it
    assert_check_fails(
        "raw_ptr_const_slice_mut",
        "fn main() {\n    arr := [1, 2, 3]\n    unsafe {\n        mut sl := arr.as_ptr().slice(3)\n        sl[0] = 9\n    }\n}\n",
        "read-only",
    );
    // 12. Using unsafe inside pure `eq` and `format` methods
    assert_check_fails(
        "raw_ptr_unsafe_in_eq",
        "struct Boxed {\n    x: int\n\n    fn eq(self, other: Boxed) -> bool {\n        return unsafe { RawPtr(self.x).read() } == other.x\n    }\n}\nfn main() {\n    a := Boxed{x: 1}\n    b := Boxed{x: 1}\n    _ := a == b\n}\n",
        "unsafe",
    );
    assert_check_fails(
        "raw_ptr_unsafe_in_format",
        "use std.fmt\nstruct Boxed {\n    x: int\n\n    fn format(self, mut w: fmt.Writer) {\n        v := unsafe { RawPtr(self.x).read() }\n        w.write(\"{v}\")\n    }\n}\nfn main() {\n    a := Boxed{x: 1}\n    print(a)\n}\n",
        "unsafe",
    );
}

#[test]
fn raw_ptr_reject_unsafe_ops_outside_unsafe() {
    let cases = [
        (
            "read",
            "fn f(p: RawPtr[int]) -> int {\n    return p.read()\n}\nfn main() {}\n",
        ),
        (
            "write",
            "fn f(p: RawMutPtr[int]) {\n    p.write(own 1)\n}\nfn main() {}\n",
        ),
        (
            "slice",
            "fn f(p: RawPtr[int]) {\n    _ := p.slice(1)\n}\nfn main() {}\n",
        ),
        (
            "cast",
            "fn f(p: RawPtr[int]) {\n    _ := p.cast[u8]()\n}\nfn main() {}\n",
        ),
        (
            "add",
            "fn f(p: RawPtr[int]) {\n    _ := p.add(1)\n}\nfn main() {}\n",
        ),
        (
            "sub",
            "fn f(p: RawPtr[int]) {\n    _ := p.sub(1)\n}\nfn main() {}\n",
        ),
        (
            "offset",
            "fn f(p: RawPtr[int]) {\n    _ := p.offset(1)\n}\nfn main() {}\n",
        ),
        (
            "addr",
            "fn f(p: RawPtr[int]) {\n    _ := p.addr()\n}\nfn main() {}\n",
        ),
        (
            "u64_cast",
            "fn f(p: RawPtr[int]) {\n    _ := u64(p)\n}\nfn main() {}\n",
        ),
        ("ctor_addr", "fn main() {\n    _ := RawPtr[u8](u64(0))\n}\n"),
        (
            "as_ptr",
            "fn main() {\n    a := [1, 2]\n    _ := a.as_ptr()\n}\n",
        ),
        (
            "as_mut_ptr",
            "fn main() {\n    mut a := [1, 2]\n    _ := a.as_mut_ptr()\n}\n",
        ),
        (
            "unsafe_method",
            "struct S {\n    x: int\n\n    unsafe fn raw(self) -> int {\n        return self.x\n    }\n}\nfn main() {\n    s := S{x: 1}\n    _ := s.raw()\n}\n",
        ),
    ];
    for (label, src) in cases {
        assert_check_fails(&format!("raw_ptr_outside_unsafe_{label}"), src, "unsafe");
    }
}

#[test]
fn raw_ptr_zero_check_const_ptr_local_compiles_and_runs() {
    if !clang_available() {
        return;
    }
    let src = "\
fn main() -> u8 {
    unsafe {
        p := RawPtr[u8](u64(0))
        if p.addr() == u64(0) {
            return 1
        }
        return 0
    }
}
";
    let out = run_denim("raw_ptr_zero_check_const_ptr", &["run"], src);
    assert_eq!(
        out.status.code(),
        Some(1),
        "expected exit code 1 for zero-check RawPtr[u8] local, got {:?}\nstdout: {}\nstderr: {}",
        out.status.code(),
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
}

#[test]
fn raw_ptr_report_counts_and_lists_unsafe_sites() {
    let safe_src = "fn main() {\n    x := 1 + 2\n    print(x)\n}\n";
    let safe_rep = run_denim("raw_ptr_report_safe", &["report", "--short"], safe_src);
    assert!(safe_rep.status.success());
    let safe_out = String::from_utf8_lossy(&safe_rep.stdout);
    assert!(
        !safe_out.contains("unsafe"),
        "safe report should not mention unsafe:\n{safe_out}"
    );

    let unsafe_src = "\
unsafe fn helper(p: RawPtr[int]) -> int {
    return p.read()
}

fn main() {
    x := 5
    a := unsafe { helper(RawPtr(x)) }
    unsafe {
        _ := RawPtr(x).addr()
    }
    print(a)
}
";
    let chk = run_denim("raw_ptr_check_unsafe", &["check"], unsafe_src);
    assert!(
        chk.status.success(),
        "check failed: {}",
        String::from_utf8_lossy(&chk.stderr)
    );
    let chk_out = String::from_utf8_lossy(&chk.stdout);
    assert!(
        chk_out.contains(", 3 unsafe"),
        "expected `, 3 unsafe` in check output:\n{chk_out}"
    );

    let short_rep = run_denim("raw_ptr_report_short", &["report", "--short"], unsafe_src);
    assert!(short_rep.status.success());
    let short_out = String::from_utf8_lossy(&short_rep.stdout);
    assert!(
        short_out.contains(", 3 unsafe"),
        "short report missing count:\n{short_out}"
    );
    assert!(
        short_out.contains("unsafe fn helper"),
        "short report missing unsafe fn:\n{short_out}"
    );
    assert!(
        short_out.contains("unsafe block"),
        "short report missing unsafe block:\n{short_out}"
    );

    let full_rep = run_denim("raw_ptr_report_full", &["report"], unsafe_src);
    assert!(full_rep.status.success());
    let full_out = String::from_utf8_lossy(&full_rep.stdout);
    assert!(
        full_out.contains(", 3 unsafe"),
        "full report missing count:\n{full_out}"
    );
    assert!(
        full_out.contains("unsafe fn `helper`"),
        "full report missing unsafe fn:\n{full_out}"
    );
    assert!(
        full_out.contains("unsafe block"),
        "full report missing unsafe block:\n{full_out}"
    );
}

/// Calls that nothing writes out: an `unsafe fn` behind one would run from safe code.
#[test]
fn raw_ptr_reject_unsafe_fn_called_implicitly() {
    assert_check_fails(
        "raw_ptr_unsafe_behind_concept",
        "struct S {\n    x: int\n\n    unsafe fn val(self) -> int {\n        return self.x\n    }\n}\nconcept V {\n    fn val(self) -> int\n}\nfn run[T: V](t: T) -> int {\n    return t.val()\n}\nfn main() {\n    print(run(S{x: 1}))\n}\n",
        "`S` does not satisfy `V`: method `val` is `unsafe`",
    );
    assert_check_fails(
        "raw_ptr_unsafe_next",
        "struct C {\n    n: int\n\n    fn start(self) -> C {\n        return C{n: self.n}\n    }\n    unsafe fn next(mut self) -> Option[int] {\n        return None\n    }\n}\nfn main() {\n    c := C{n: 2}\n    for x in c {\n        print(x)\n    }\n}\n",
        "`for` cannot call `unsafe fn next` of `C`",
    );
    assert_check_fails(
        "raw_ptr_unsafe_drop",
        "struct S {\n    x: int\n\n    unsafe fn drop(mut self) {\n        print(self.x)\n    }\n}\nfn main() {\n    s := S{x: 1}\n    print(s.x)\n}\n",
        "`drop` on `S` cannot be `unsafe`",
    );
    assert_check_fails(
        "raw_ptr_unsafe_clone",
        "struct S {\n    x: int\n\n    unsafe fn clone(self) -> S {\n        return S{x: self.x}\n    }\n}\nfn main() {\n    xs := [..]S{S{x: 1}}\n    print(xs.clone().len)\n}\n",
        "`clone` on `S` cannot be `unsafe`",
    );
    assert_check_fails(
        "raw_ptr_no_drop_method",
        "fn main() {\n    mut x := 1\n    unsafe {\n        RawMutPtr(x).drop()\n    }\n}\n",
        "has no method `drop`",
    );
}

#[test]
fn size_of_without_brackets_and_parens_gets_the_right_call() {
    let cases = [
        ("size_of(int)", "size_of[int]()"),
        ("size_of[int]", "size_of[int]()"),
        ("sizeof(int)", "size_of[int]()"),
        ("sizeof[int]()", "size_of[int]()"),
        ("align_of(Pair)", "align_of[Pair]()"),
        ("alignof(int)", "align_of[int]()"),
        ("size_of(pair)", "size_of[Pair]()"),
        ("size_of(Option[int])", "size_of[Option[int]]()"),
        ("size_of([]u8)", "size_of[[]u8]()"),
        ("size_of([4][4]int)", "size_of[[4][4]int]()"),
        ("size_of[16 * int]()", "size_of[[16]int]()"),
        ("size_of(int * 16)", "size_of[[16]int]()"),
        ("size_of()", "write `size_of[T]()`"),
        ("size_of", "write `size_of[T]()`"),
        ("size_of(1 + 2)", "write `size_of[T]()`"),
        ("size_of(missing)", "write `size_of[T]()`"),
    ];
    let program = |call: &str| {
        format!(
            "struct Pair {{\n    a: int\n}}\n\nfn main() {{\n    pair := Pair{{a: 1}}\n    print(pair.a)\n    print({call})\n}}\n"
        )
    };
    for (idx, (wrong, fix)) in cases.iter().enumerate() {
        assert_check_fails(&format!("size_of_misuse_{idx}"), &program(wrong), fix);
        if !fix.starts_with("write") {
            let out = run_denim(&format!("size_of_fixed_{idx}"), &["check"], &program(fix));
            assert!(out.status.success(), "the fix `{fix}` does not build");
        }
    }
}

#[test]
fn a_users_own_size_of_function_is_called() {
    let src = "fn size_of(n: int) -> int {\n    return n + 1\n}\n\nfn main() {\n    print(size_of(4))\n}\n";
    let out = run_denim("own_size_of", &["run"], src);
    assert_eq!(String::from_utf8_lossy(&out.stdout).trim(), "5");
}

/// A raw pointer can be written through without being an argument of anything.
#[test]
fn raw_ptr_writes_without_arguments_are_not_assumed_away() {
    if !clang_available() {
        return;
    }
    for (name, source) in [
        (
            "raw_closure_write",
            "fn main() {\n    xs := [10, 20, 30, 40]\n    mut i := 0\n    p := unsafe { RawMutPtr[int](RawMutPtr(i).addr()) }\n    f := () => unsafe { p.write(1000000) }\n    i = 2\n    f()\n    print(xs[i])\n}\n",
        ),
        (
            "raw_slice_write",
            "fn main() {\n    xs := [10, 20, 30, 40]\n    mut i := 0\n    unsafe {\n        mut v := RawMutPtr[int](RawMutPtr(i).addr()).slice(1)\n        i = 2\n        v[0] = 1000000\n    }\n    print(xs[i])\n}\n",
        ),
        (
            "raw_global_write",
            "mut g: Lock[Option[RawMutPtr[int]]] = Lock.new(Option[RawMutPtr[int]](None))\n\nfn poke() {\n    q := g.get() or { return }\n    unsafe { q.write(1000000) }\n}\n\nfn main() {\n    xs := [10, 20, 30, 40]\n    mut i := 0\n    g.set(unsafe { RawMutPtr[int](RawMutPtr(i).addr()) })\n    i = 2\n    poke()\n    print(xs[i])\n}\n",
        ),
        (
            "raw_user_clone_write",
            r#"struct K {
    p: RawMutPtr[int]

    fn clone(self) -> K {
        unsafe { self.p.write(1000000) }
        return K{p: self.p}
    }
}

fn main() {
    xs := [10, 20, 30, 40]
    mut i := 0
    ks := [..]K{K{p: unsafe { RawMutPtr[int](RawMutPtr(i).addr()) }}}
    i = 2
    cs := ks.clone()
    print("{xs[i]} {cs.len}")
}
"#,
        ),
        (
            "raw_sort_callback_write",
            r#"fn main() {
    xs := [10, 20, 30, 40]
    mut i := 0
    mut ys := [..]int{3, 1, 2}
    p := unsafe { RawMutPtr[int](RawMutPtr(i).addr()) }
    i = 2
    sort_stable_alloc_by(mut ys, (a, b) => {
        unsafe { p.write(1000000) }
        return a < b
    })
    print("{xs[i]} {ys[0]}")
}
"#,
        ),
    ] {
        let out = run_denim(name, &["run"], source);
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains("index 1000000 is out of bounds for length 4"),
            "{name}: {stderr}"
        );
    }
}

/// A custom `drop` or `clone` can make a raw pointer from a safe one it was handed, and
/// they run from statements that name no function.
#[test]
fn raw_ptrs_made_by_drop_and_clone_are_not_assumed_away() {
    if !clang_available() {
        return;
    }
    // Each program ends by writing 1000000 into `i` through the pointer that was kept.
    let program = |method: &str, decls: &str, body: &str| {
        format!(
            "mut g: Lock[Option[RawMutPtr[int]]] = Lock.new(Option[RawMutPtr[int]](None))\n\nfn poke() {{\n    q := g.get() or {{ return }}\n    unsafe {{ q.write(1000000) }}\n}}\n\nstruct K {{\n{method}}}\n\n{decls}fn main() {{\n    xs := [10, 20, 30, 40]\n    mut i := 0\n{body}    i = 2\n    poke()\n    print(xs[i])\n}}\n"
        )
    };
    let drops = "    m: MutPtr[int]\n\n    fn drop(mut self) {\n        unsafe { g.set(RawMutPtr[int](RawMutPtr(self.m).addr())) }\n    }\n";
    let clones = "    m: Ptr[int]\n\n    fn clone(self) -> K {\n        unsafe { g.set(RawMutPtr[int](RawPtr(self.m).addr())) }\n        return K{m: self.m}\n    }\n";
    let read_drops = "    m: Ptr[int]\n\n    fn drop(mut self) {\n        unsafe { g.set(RawMutPtr[int](RawPtr(self.m).addr())) }\n    }\n";
    let outer = "struct O {\n    k: K\n}\n\n";
    let in_scope = |lines: &str| format!("    if i == 0 {{\n{lines}    }}\n");

    let mut cases = vec![
        (
            "maker_drop_named",
            program(drops, "", &in_scope("        _k := K{m: MutPtr(i)}\n")),
        ),
        (
            "maker_drop_scope",
            program(drops, "", &in_scope("        _ := K{m: mut i}\n")),
        ),
        (
            "maker_drop_in_struct",
            program(
                drops,
                outer,
                &in_scope("        o := O{k: K{m: mut i}}\n        _ := o\n"),
            ),
        ),
        (
            "maker_drop_nested_list",
            program(
                read_drops,
                "",
                &in_scope("        _v := [..]K{K{m: Ptr(i)}}\n"),
            ),
        ),
        (
            "maker_drop_nested_option",
            program(
                read_drops,
                "",
                &in_scope("        _v := Option[K](Some(K{m: Ptr(i)}))\n"),
            ),
        ),
        (
            "maker_drop_nested_in_all",
            program(
                read_drops,
                outer,
                &in_scope("        _v := [..]Option[O]{Some(O{k: K{m: Ptr(i)}})}\n"),
            ),
        ),
        (
            "maker_drop_list_clear",
            program(
                drops,
                "",
                &in_scope("        mut ks := [..]K{K{m: mut i}}\n        ks.clear()\n"),
            ),
        ),
        (
            "maker_drop_in_callee",
            program(
                drops,
                "fn eat(mut i: int) {\n    _ := K{m: mut i}\n}\n\n",
                "    eat(mut i)\n",
            ),
        ),
        (
            "maker_drop_of_own_param",
            program(
                drops,
                "fn eat(own k: K) {\n    _ := k\n}\n\n",
                "    eat(K{m: mut i})\n",
            ),
        ),
        (
            "maker_drop_after_list_insert",
            program(
                read_drops,
                "",
                &in_scope("        mut ks := [..]K{}\n        ks.insert(0, K{m: Ptr(i)})\n"),
            ),
        ),
        (
            "maker_drop_after_move_in_callee",
            program(
                read_drops,
                "fn put(mut ks: [..]K, own k: K) {\n    ks.push(own k)\n}\n\n",
                &in_scope(
                    "        mut ks := [..]K{}\n        k := K{m: Ptr(i)}\n        put(mut ks, own k)\n",
                ),
            ),
        ),
        (
            "maker_clone_direct",
            program(
                clones,
                "",
                &in_scope(
                    "        k := K{m: i}\n        c := k.clone()\n        assert(c.m == 0)\n",
                ),
            ),
        ),
        (
            "maker_clone_nested",
            program(
                clones,
                outer,
                &in_scope(
                    "        o := O{k: K{m: i}}\n        c := o.clone()\n        assert(c.k.m == 0)\n",
                ),
            ),
        ),
        (
            "maker_clone_list",
            program(
                clones,
                "",
                &in_scope(
                    "        o := [..]K{K{m: i}}\n        c := o.clone()\n        print(c.len)\n",
                ),
            ),
        ),
        (
            "maker_clone_in_callee",
            program(
                clones,
                "fn dup(i: Ptr[int]) {\n    k := K{m: i}\n    c := k.clone()\n    assert(c.m == 0)\n}\n\n",
                "    dup(i)\n",
            ),
        ),
    ];
    // A generic template has no `Drop` statements, but its proofs are used by its copies.
    for (name, bound) in [
        ("maker_drop_in_generic", "T"),
        ("maker_drop_in_int_generic", "T: Int"),
    ] {
        cases.push((
            name,
            program(
                read_drops,
                &format!(
                    "fn run[{bound}](v: T) {{\n    xs := [10, 20, 30, 40]\n    mut i := 0\n    if i == 0 {{\n        _k := K{{m: Ptr(i)}}\n    }}\n    i = 2\n    poke()\n    print(xs[i])\n}}\n\n"
                ),
                "    run(1)\n",
            ),
        ));
    }
    cases.push((
        "maker_drop_overwrite_in_generic",
        "mut g: Lock[Option[RawMutPtr[int]]] = Lock.new(Option[RawMutPtr[int]](None))\n\nstruct K {\n    n: int\n\n    fn drop(mut self) {\n        q := g.get() or { return }\n        unsafe { q.write(1000000) }\n    }\n}\n\nfn run[T](own v: T, own w: T) {\n    xs := [10, 20, 30, 40]\n    mut i := 0\n    mut _a := own v\n    g.set(unsafe { RawMutPtr[int](RawMutPtr(i).addr()) })\n    i = 2\n    _a = own w\n    print(xs[i])\n}\n\nfn main() {\n    run(K{n: 1}, K{n: 2})\n}\n".to_string(),
    ));
    cases.push((
        "raw_slice_swap",
        "struct P {\n    a: int\n    b: int\n}\n\nfn main() {\n    xs := [10, 20, 30, 40]\n    mut s := P{a: 0, b: 0}\n    unsafe {\n        mut v := RawMutPtr[int](RawMutPtr(s.a).addr()).slice(2)\n        s.b = 1000000\n        s.a = 2\n        v.swap(0, 1)\n    }\n    print(xs[s.a])\n}\n".to_string(),
    ));

    for (name, source) in &cases {
        for mode in ["--debug", "--release"] {
            let out = run_denim(&format!("{name}{mode}"), &["run", mode], source);
            let stderr = String::from_utf8_lossy(&out.stderr);
            assert!(
                stderr.contains("index 1000000 is out of bounds for length 4"),
                "{name} {mode}: {stderr}"
            );
        }
    }
}

/// Only what a pointer can reach is forgotten when a `drop` runs.
#[test]
fn a_drop_keeps_the_proofs_about_unexposed_locals() {
    let src = "struct K {\n    n: int\n\n    fn drop(mut self) {\n        print(self.n)\n    }\n}\n\nfn main() {\n    xs := [10, 20, 30, 40]\n    mut i := 0\n    mut j := 0\n    p := unsafe { RawMutPtr(j) }\n    i = 2\n    if i == 2 {\n        _k := K{n: 1}\n    }\n    print(xs[i])\n    unsafe { print(p.read()) }\n}\n";
    let out = run_denim("drop_keeps_proof", &["report", "--short"], src);
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains("0 run at runtime"), "{stdout}");
}

#[test]
#[allow(clippy::too_many_lines)]
fn references_a_raw_pointer_made_overlap_are_not_assumed_apart() {
    if !clang_available() {
        return;
    }
    // `cast` and pointer arithmetic make two references overlap whatever their types.
    // Each program proves or checks an index, then writes 1000000 over it.
    let cases = [
        (
            "element_of_slice",
            "fn g(mut b: i32, mut i: int) {\n    xs := [10, 20, 30, 40]\n    i = 2\n    b = 1000000\n    print(xs[i])\n}\n\nfn main() {\n    mut i := 0\n    unsafe {\n        mut v := RawMutPtr[int](RawMutPtr(i).addr()).cast[i32]().slice(2)\n        g(mut v[0], mut i)\n    }\n}\n",
        ),
        (
            "mut_ptr_param",
            "struct M {\n    b: i32\n    c: i32\n}\n\nstruct N {\n    a: int\n}\n\nfn g(m: MutPtr[M], mut n: N) {\n    xs := [10, 20, 30, 40]\n    n.a = 2\n    m.b = 1000000\n    print(xs[n.a])\n}\n\nfn main() {\n    mut n := N{a: 0}\n    unsafe {\n        mut v := RawMutPtr[N](RawMutPtr(n).addr()).cast[M]().slice(1)\n        g(mut v[0], mut n)\n    }\n}\n",
        ),
        (
            "no_cast",
            "struct P {\n    b: i32\n    c: i32\n}\n\nstruct N {\n    a: int\n    p: P\n}\n\nfn g(mut p: P, mut a: int) {\n    xs := [10, 20, 30, 40]\n    a = 2\n    p.b = 1000000\n    print(xs[a])\n}\n\nfn main() {\n    mut n := N{a: 0, p: P{b: 0, c: 0}}\n    unsafe {\n        mut v := RawMutPtr[P](RawMutPtr(n.p).addr()).sub(1).slice(1)\n        g(mut v[0], mut n.a)\n    }\n}\n",
        ),
        (
            "mut_ptr_local",
            "struct M {\n    b: i32\n    c: i32\n}\n\nstruct N {\n    a: int\n}\n\nfn main() {\n    xs := [10, 20, 30, 40]\n    mut n := N{a: 0}\n    unsafe {\n        mut v := RawMutPtr[N](RawMutPtr(n).addr()).cast[M]().slice(1)\n        mut m := MutPtr(v[0])\n        n.a = 2\n        m.b = 1000000\n        print(xs[n.a])\n    }\n}\n",
        ),
        (
            "holder",
            "struct M {\n    b: i32\n    c: i32\n}\n\nstruct H {\n    m: MutPtr[M]\n}\n\nstruct N {\n    a: int\n}\n\nfn main() {\n    xs := [10, 20, 30, 40]\n    mut n := N{a: 0}\n    unsafe {\n        mut v := RawMutPtr[N](RawMutPtr(n).addr()).cast[M]().slice(1)\n        mut h := H{m: mut v[0]}\n        n.a = 2\n        h.m.b = 1000000\n        print(xs[n.a])\n    }\n}\n",
        ),
        (
            "method_self",
            "struct M {\n    b: i32\n    c: i32\n\n    fn set(mut self, mut i: int) {\n        xs := [10, 20, 30, 40]\n        i = 2\n        self.b = 1000000\n        print(xs[i])\n    }\n}\n\nfn main() {\n    mut i := 0\n    unsafe {\n        mut v := RawMutPtr[int](RawMutPtr(i).addr()).cast[M]().slice(1)\n        v[0].set(mut i)\n    }\n}\n",
        ),
        (
            "direct_write_to_exposed",
            "struct M {\n    b: i32\n    c: i32\n}\n\nstruct N {\n    a: int\n}\n\nfn main() {\n    xs := [10, 20, 30, 40]\n    mut n := N{a: 0}\n    unsafe {\n        mut v := RawMutPtr[N](RawMutPtr(n).addr()).cast[M]().slice(1)\n        m := MutPtr(v[0])\n        if m.b >= 0 && m.b < 4 {\n            n.a = 1000000\n            print(xs[m.b])\n        }\n    }\n}\n",
        ),
    ];
    for (name, source) in cases {
        for mode in ["--debug", "--release"] {
            let out = run_denim(&format!("overlap_{name}{mode}"), &["run", mode], source);
            let stderr = String::from_utf8_lossy(&out.stderr);
            assert!(
                stderr.contains("index 1000000 is out of bounds for length 4"),
                "{name} {mode}: {stderr}"
            );
        }
    }
}

/// A list no raw pointer reaches keeps its length, and dropping it exposes nothing.
#[test]
fn a_plain_list_keeps_its_length_beside_a_raw_pointer() {
    let src = "fn sum(xs: []int) -> int {\n    mut t := 0\n    for x in xs {\n        t = x\n    }\n    return t\n}\n\nfn raw(mut x: int) {\n    unsafe { RawMutPtr(x).write(1) }\n}\n\nfn main() {\n    mut a := 0\n    raw(mut a)\n    ys := [..]int{1, 2, 3}\n    print(sum(ys))\n    print(ys[2])\n}\n";
    let out = run_denim("list_keeps_length", &["report", "--short"], src);
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(stdout.contains("0 run at runtime"), "{stdout}");
}

/// Runs `check --json` with every proof certified and returns the output.
fn check_json(name: &str, source: &str) -> String {
    let dir = temp_dir(name);
    let file = dir.path().join("main.den");
    fs::write(&file, source).expect("write source");
    let out = denim_cmd()
        .env("DENIM_STRICT_CERTIFY", "1")
        .args(["check", "--json"])
        .arg(&file)
        .output()
        .expect("run denim");
    assert!(
        out.status.success(),
        "{name}: {}",
        String::from_utf8_lossy(&out.stdout)
    );
    String::from_utf8_lossy(&out.stdout).into_owned()
}

/// `proved` of the bounds check on `line`.
fn bounds_proved(json: &str, line: usize) -> bool {
    let check = json
        .split("\n    {\n")
        .find(|c| c.contains(&format!("\"line\": {line},")) && c.contains("\"kind\": \"bounds\""))
        .unwrap_or_else(|| panic!("no bounds check on line {line}:\n{json}"));
    check.contains("\"proved\": true")
}

#[test]
fn raw_ptr_slice_count_gives_its_length() {
    let src = "\
unsafe fn written(p: RawPtr[int]) -> int {
    b := p.slice(2)
    return b[1]
}
unsafe fn computed(p: RawPtr[int], n: int, i: int) -> int {
    b := p.slice(n)
    if i >= 0 && i < n { return b[i] }
    return 0
}
unsafe fn count_stays_unknown(p: RawPtr[int], n: int, a: [4]int) -> int {
    b := p.slice(n)
    print(b.len)
    if n < 4 { return a[n] }
    return 0
}
unsafe fn no_upper_bound(p: RawPtr[int], n: int, a: [4]int, i: int) -> int {
    b := p.slice(n)
    if n <= 4 && i >= 0 && i < b.len { return a[i] }
    return 0
}
unsafe fn negative(p: RawPtr[int]) -> int {
    b := p.slice(-1)
    return b[0]
}
unsafe fn sliced_again(p: RawPtr[int], n: int) -> int {
    c := if n > 2 then p.slice(4) else p.slice(1)
    return c[3]
}
fn main() {
    x := [1, 2, 3, 4]
    unsafe {
        p := x.as_ptr()
        print(written(p) + computed(p, 2, 1) + count_stays_unknown(p, 1, x))
        print(no_upper_bound(p, 2, x, 1) + negative(p) + sliced_again(p, 3))
    }
}
";
    let json = check_json("raw_ptr_slice_len", src);
    assert!(bounds_proved(&json, 3), "{json}");
    assert!(bounds_proved(&json, 7), "{json}");
    // A wrong count is the `unsafe` code's mistake; it must not remove other checks.
    for line in [13, 18, 23, 27] {
        assert!(!bounds_proved(&json, line), "line {line}:\n{json}");
    }
}

/// A raw pointer to `a` can change `a.x` behind the prover's back, whatever `.slice` says.
#[test]
fn raw_ptr_overlapping_write_keeps_the_check_and_says_why() {
    let src = "\
struct A { x: int }
struct B { y: i32 }
fn main() {
    list := [1, 2, 3]
    mut a := A{x: 0}
    unsafe {
        mut b := RawMutPtr[A](RawMutPtr(a).addr()).cast[B]().slice(1)
        mut m := MutPtr(b[0])
        a.x = 2
        m.y = 10000000
        print(list[a.x])
    }
}
";
    let json = check_json("raw_ptr_overlap", src);
    assert!(!bounds_proved(&json, 11), "{json}");
    assert!(json.contains("\"raw_reachable\": \"a\""), "{json}");
}

#[test]
fn a_raw_pointer_constructor_refuses_a_raw_pointer() {
    let program = |call: &str| {
        format!(
            "fn main() {{\n    mut x := 1\n    unsafe {{\n        p := RawMutPtr(x)\n        q := {call}\n        print(q.read())\n        p.write(2)\n    }}\n}}\n"
        )
    };
    for (idx, (wrong, fix)) in [
        ("RawMutPtr(p)", "q := p"),
        ("RawPtr(p)", "q := p.as_const()"),
    ]
    .iter()
    .enumerate()
    {
        assert_check_fails(&format!("raw_of_raw_{idx}"), &program(wrong), fix);
    }
    assert_check_fails(
        "raw_of_raw_call",
        &program("RawMutPtr(p.as_const())"),
        "write `.as_mut()` after the pointer instead",
    );
}
