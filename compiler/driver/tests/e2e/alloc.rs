//! Allocation and arenas: `with Alloc`, `Alloc.none`, arena escape diagnostics.

use crate::common::{TempDir, denim_cmd, temp_dir};
use std::fs;
use std::process::Command;

#[test]
fn proved_allocating_ghost_inside_alloc_none_is_erased_and_runs_cleanly() {
    let source = "\
use std.mem

fn check_non_empty(xs: [..]int) -> int {
    with Alloc = mem.none {
        // `before` allocates via `.clone()`, but the assert is trivially proved
        // (`before.len >= 0`), so the prover erases both assert and ghost before codegen.
        before := xs.clone()
        assert(before.len >= 0)
        return xs.len
    }
}

fn main() {
    mut xs := [..]int{}
    xs.push(10)
    xs.push(20)
    print(\"len={check_non_empty(xs)}\")
}
";
    let tmp = TempDir::new("proved_ghost");
    let pk = tmp.0.join("proved_ghost.den");
    fs::write(&pk, source).expect("write pk");

    let out = crate::common::denim_cmd()
        .args(["run", pk.to_str().unwrap()])
        .output()
        .expect("run denim");
    assert!(
        out.status.success(),
        "expected proved allocating ghost in `with Alloc.none` to pass:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&out.stdout), "len=2\n");
}

#[test]
fn alloc_none_stderr_debug_write_flushes_stdout_and_never_allocates() {
    let source = "\
use std.io
use std.mem

struct Pair {
    a: int
    b: int
}

fn main() {
    p := Pair{ a: 1, b: 2 }
    with Alloc = mem.none {
        print(\"first\")
        _ := io.stderr().write(\"second: {p=}\\n\")
    }
}
";
    let tmp = TempDir::new("stderr_dbg");
    let pk = tmp.0.join("stderr_dbg.den");
    let bin = tmp.0.join("stderr_dbg");
    fs::write(&pk, source).expect("write pk");

    let build = crate::common::denim_cmd()
        .args(["build", pk.to_str().unwrap(), "-o", bin.to_str().unwrap()])
        .output()
        .expect("build");
    assert!(
        build.status.success(),
        "build failed: {}",
        String::from_utf8_lossy(&build.stderr)
    );

    let combined = Command::new("sh")
        .args(["-c", &format!("{} 2>&1", bin.display())])
        .output()
        .expect("run piped");
    assert!(combined.status.success());
    let text = String::from_utf8_lossy(&combined.stdout);
    assert_eq!(text, "first\nsecond: p = Pair{a: 1, b: 2}\n");
}

#[test]
fn arena_escape_diagnostic_names_alloc_line_and_shows_clone_in_code_fix() {
    let source = "\
use std.mem

fn main() {
    arena := mem.Arena.new(1024)
    mut kept := [..]int{}
    with Alloc = arena.alloc() {
        mut xs := [..]int{}
        xs.push(1)
        kept = own xs
    }
    _ := kept
}
";
    let tmp = TempDir::new("arena_fix");
    let pk = tmp.0.join("arena_fix.den");
    fs::write(&pk, source).expect("write pk");

    let out = crate::common::denim_cmd()
        .args(["check", pk.to_str().unwrap()])
        .output()
        .expect("check");
    assert!(!out.status.success());
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        stderr.contains("allocated in the arena on line 7")
            && stderr.contains("fix │ kept = xs.clone_in(mem.heap)"),
        "unexpected arena diagnostic:\n{stderr}"
    );
}

#[test]
fn m5a_arena_escape_in_two_package_m4_tour_names_local_alloc_line() {
    let dir = temp_dir("m4-tour-escape");
    let helper_dir = dir.join("helper");
    let app_dir = dir.join("app");
    fs::create_dir_all(helper_dir.join("src")).expect("mkdir helper/src");
    fs::create_dir_all(app_dir.join("src")).expect("mkdir app/src");

    fs::write(
        helper_dir.join("package.toml"),
        "[package]\nname = \"helper\"\nversion = \"0.1.0\"\n",
    )
    .expect("write helper manifest");
    fs::write(
        helper_dir.join("src/lib.den"),
        "\
use std.fs

pub fn load(path: string) -> Result[string, fs.Error] {
    return fs.read(path)
}
",
    )
    .expect("write helper/lib.den");

    fs::write(
        app_dir.join("package.toml"),
        "\
[package]
name = \"app\"
version = \"0.1.0\"

[deps]
helper = { path = \"../helper\", allow = [\"fs\"] }
",
    )
    .expect("write app manifest");
    // Arena escape example program:
    // L20: with Alloc = arena.alloc() {
    // L21:     msg := "config has {n} bytes"
    // L23:     last = msg
    // L27: print(last)
    fs::write(
        app_dir.join("src/main.den"),
        "\
use std.sim
use std.mem
use helper

enum ConfigErr { Empty }

fn read_config() -> Result[int, _] {
    text := helper.load(\"cfg.txt\")?
    if text.len == 0 { return Err(ConfigErr.Empty) }
    return text.len
}

fn main() -> Result[void, _] {
    mut disk := sim.Disk.new()
    disk.add(\"cfg.txt\", \"port=80\")
    mut last := \"\"
    with Fs = disk.fs() {
        n := read_config()?
        with arena := mem.Arena.new(4096) {
            with Alloc = arena.alloc() {
                msg := \"config has {n} bytes\"
                print(msg)
                last = own msg
            }
        }
    }
    print(last)
    return
}
",
    )
    .expect("write app/main.den");

    let out = crate::common::denim_cmd()
        .args(["check", "."])
        .current_dir(&app_dir)
        .output()
        .expect("denim check .");
    assert!(!out.status.success(), "expected arena escape error");
    let stderr = String::from_utf8_lossy(&out.stderr);
    let expected = "\n\
src/main.den:23:24: value cannot leave the arena block
   23 │ last = own msg
      │        ─────── allocated in the arena on line 21; arena block starts on line 20
  fix │ last = msg.clone_in(mem.heap)

app: 1 error

";
    assert_eq!(stderr, expected, "exact diagnostic mismatch:\n{stderr}");
}

#[test]
fn r8_leak_counter_catches_leaked_list_only_under_check_leaks() {
    let dir = TempDir::new("r8_leak_e2e");
    let src = dir.0.join("leak_probe.den");
    fs::write(
        &src,
        "\
fn main() {
    xs := [..]int{1, 2, 3}
    print(\"{xs.len}\")
}
",
    )
    .expect("write leak_probe.den");

    // 1. Unmodified program passes both normal `denim build` and sanitizer + `-DDENIM_CHECK_LEAKS`.
    let (c_src, run_ok, san_ok) = crate::common::build_emit_and_run_san(&src, &dir.0, "ok");
    assert!(run_ok.status.success(), "normal run failed");
    assert_eq!(String::from_utf8_lossy(&run_ok.stdout), "3\n");
    assert!(san_ok.status.success(), "sanitized leak-checked run failed");
    assert_eq!(String::from_utf8_lossy(&san_ok.stdout), "3\n");

    // 2. Remove the list drop call from emitted C so the allocation genuinely leaks.
    let drop_call = "denim_rt_drop_list_int((&v_xs_0));";
    assert!(
        c_src.contains(drop_call),
        "expected `{drop_call}` in emitted C:\n{c_src}"
    );
    let leaked_c = c_src.replacen(drop_call, "(void)denim_rt_drop_list_int; (void)v_xs_0;", 1);
    let leaked_c_path = dir.0.join("leaked.c");
    fs::write(&leaked_c_path, &leaked_c).expect("write leaked.c");

    // 2a. With `-DDENIM_CHECK_LEAKS` (without ASan LSan abort so our runtime counter reports).
    let check_leaks_bin = dir.0.join("leaked_checked");
    let cc_checked = Command::new("clang")
        .args([
            "-std=c11",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-pedantic",
            "-DDENIM_CHECK_LEAKS",
        ])
        .arg(&leaked_c_path)
        .arg("-o")
        .arg(&check_leaks_bin)
        .output()
        .expect("clang -DDENIM_CHECK_LEAKS");
    assert!(
        cc_checked.status.success(),
        "clang -DDENIM_CHECK_LEAKS failed:\n{}",
        String::from_utf8_lossy(&cc_checked.stderr)
    );
    let run_checked = Command::new(&check_leaks_bin)
        .output()
        .expect("run leaked_checked");
    assert_eq!(
        run_checked.status.code(),
        Some(99),
        "expected exit 99 on leaked list; stdout={} stderr={}",
        String::from_utf8_lossy(&run_checked.stdout),
        String::from_utf8_lossy(&run_checked.stderr)
    );
    let checked_err = String::from_utf8_lossy(&run_checked.stderr);
    assert!(
        checked_err.contains("leak: 1 allocations still live"),
        "expected `leak: 1 allocations still live`, got:\n{checked_err}"
    );

    // 2b. Without `-DDENIM_CHECK_LEAKS` (`denim build` flags), leak counter is never compiled in.
    let release_bin = dir.0.join("leaked_release");
    let cc_release = Command::new("clang")
        .args(["-std=c11", "-O2", "-g"])
        .arg(&leaked_c_path)
        .arg("-o")
        .arg(&release_bin)
        .output()
        .expect("clang release");
    assert!(
        cc_release.status.success(),
        "clang release failed:\n{}",
        String::from_utf8_lossy(&cc_release.stderr)
    );
    let run_release = Command::new(&release_bin)
        .output()
        .expect("run leaked_release");
    assert!(
        run_release.status.success(),
        "expected release binary without -DDENIM_CHECK_LEAKS to exit 0; stderr={}",
        String::from_utf8_lossy(&run_release.stderr)
    );
    assert!(
        !String::from_utf8_lossy(&run_release.stderr).contains("allocations still live"),
        "release binary must not print leak counter diagnostic"
    );
}

fn check_probe_b_case(dir: &std::path::Path, main_src: &str, expect_ok: bool) -> String {
    let target = if dir.join("package.toml").is_file() {
        let src_dir = dir.join("src");
        fs::create_dir_all(&src_dir).expect("mkdir src");
        fs::write(src_dir.join("main.den"), main_src).expect("write src/main.den");
        "."
    } else {
        fs::write(dir.join("main.den"), main_src).expect("write main.den");
        "main.den"
    };
    let out = crate::common::denim_cmd()
        .args(["check", target])
        .current_dir(dir)
        .output()
        .expect("denim check probe_b");
    let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
    assert_eq!(
        out.status.success(),
        expect_ok,
        "unexpected status:\n{stderr}"
    );
    stderr
}

#[test]
fn r10_probe_b_oom_error_and_try_clone_mut_under_san() {
    let dir = TempDir::new("r10_probe_b");
    let b_dir = dir.0.join("probe_b");
    fs::create_dir_all(&b_dir).expect("mkdir probe_b");
    fs::write(
        b_dir.join("package.toml"),
        "[package]\nname = \"b\"\nversion = \"0.1.0\"\n[checks]\noom = \"error\"\n",
    )
    .expect("write package.toml");

    // 1. Exact probe b (`for mut x in r.xs`) fails under `[checks] oom = "error"`.
    let err_b = check_probe_b_case(
        &b_dir,
        "\
struct S { xs: [..]int }
fn run() -> Result[int, _] {
    mut r := ref.try_new(S{ xs: [1, 2, 3][..].try_clone()? })?
    r2 := r.clone()
    for mut x in r.xs { x += 1 }
    return Ok(r2.xs[0] + r.xs[0])
}
fn main() -> int {
    v := run() or { return 9 }
    return v
}
",
        false,
    );
    assert!(
        err_b.contains("read-only") && err_b.contains("clone_mut()"),
        "unexpected probe b diagnostic:\n{err_b}"
    );

    // 2. `with mut s := r.clone_mut()` fails under `oom = "error"` suggesting `.try_clone_mut()?`.
    let err_mm = check_probe_b_case(
        &b_dir,
        "\
struct S { xs: [..]int }
fn run() -> Result[int, _] {
    mut r := ref.try_new(S{ xs: [1, 2, 3][..].try_clone()? })?
    r2 := r.clone()
    with mut s := r.clone_mut() {
        for mut x in s.xs { x += 1 }
    }
    return Ok(r2.xs[0] + r.xs[0])
}
fn main() -> int {
    v := run() or { return 9 }
    return v
}
",
        false,
    );
    assert!(
        err_mm.contains("`.clone_mut()` stops on out-of-memory")
            && err_mm.contains("`.try_clone_mut()?`"),
        "unexpected make_mut oom diagnostic:\n{err_mm}"
    );

    // 3. `with mut s := r.try_clone_mut()?` passes `oom = "error"` and runs cleanly under sanitizers.
    check_probe_b_case(
        &b_dir,
        "\
struct S { xs: [..]int }
fn run() -> Result[int, _] {
    mut r := ref.try_new(S{ xs: [1, 2, 3][..].try_clone()? })?
    r2 := r.clone()
    with mut s := r.try_clone_mut()? {
        for mut x in s.xs { x += 1 }
    }
    return Ok(r2.xs[0] + r.xs[0])
}
fn main() -> int {
    v := run() or { return 9 }
    return v
}
",
        true,
    );
    let (_, run_ok, san_ok) =
        crate::common::build_emit_and_run_san(&b_dir.join("src/main.den"), &dir.0, "try_mm_ok");
    // r2.xs[0] == 1, r.xs[0] == 2 -> exit code 3.
    assert_eq!(run_ok.status.code(), Some(3));
    assert_eq!(san_ok.status.code(), Some(3));
}

#[test]
fn r10_ref_readonly_and_make_mut_weak_clone_in_rejects() {
    let dir = TempDir::new("r10_rejects");
    let cases: &[(&str, &str, &[&str])] = &[
        (
            "assign_field.den",
            "struct S { x: int }\nfn main() {\n    mut r := ref S{ x: 1 }\n    r.x = 2\n}\n",
            &["read-only", "r.clone_mut()"],
        ),
        (
            "with_mut_field.den",
            "struct S { xs: [..]int }\nfn main() {\n    mut r := ref S{ xs: [..]int{1} }\n    with mut xs := r.xs { xs.push(2) }\n}\n",
            &["read-only", "r.clone_mut()"],
        ),
        (
            "mut_method_on_ref.den",
            "struct S {\n    x: int\n\n    fn bump(mut self) { self.x += 1 }\n}\nfn main() {\n    mut r := ref S{ x: 1 }\n    r.bump()\n}\n",
            &["read-only", "r.clone_mut()"],
        ),
        (
            "mut_arg_field.den",
            "struct S { xs: [..]int }\nfn add(mut xs: [..]int) { xs.push(1) }\nfn main() {\n    mut r := ref S{ xs: [..]int{1} }\n    add(mut r.xs)\n}\n",
            &["read-only", "r.clone_mut()"],
        ),
        (
            "mut_view_binding.den",
            "struct S { xs: [..]int }\nfn main() {\n    mut r := ref S{ xs: [..]int{1} }\n    mut v := r.xs[..]\n    v[0] = 2\n}\n",
            &["cannot bind read-only view to `mut v`", "r.clone_mut()"],
        ),
        (
            "make_mut_missing_with_mut.den",
            "struct S { x: int }\nfn main() {\n    mut r := ref S{ x: 1 }\n    with s := r.clone_mut() { _ := s.x }\n}\n",
            &["target of `with mut`", "with mut s := r.clone_mut()"],
        ),
        (
            "make_mut_immutable_ref.den",
            "struct S { x: int }\nfn main() {\n    r := ref S{ x: 1 }\n    with mut s := r.clone_mut() { s.x = 2 }\n}\n",
            &["`r` is fixed and cannot be changed", "mut r"],
        ),
        (
            "try_clone_mut_without_try.den",
            "struct S { x: int }\nfn f() -> Result[void, _] {\n    mut r := ref S{ x: 1 }\n    with mut s := r.try_clone_mut() { _ := s }\n    return Ok()\n}\nfn main() { _ := f() }\n",
            &["try_clone_mut()?"],
        ),
        (
            "try_clone_mut_alloc_none.den",
            "use std.mem\nstruct S { x: int }\nfn f() -> Result[void, _] {\n    mut r := ref S{ x: 1 }\n    with Alloc = mem.none {\n        with mut s := r.try_clone_mut()? { s.x = 2 }\n    }\n    return Ok()\n}\nfn main() { _ := f() }\n",
            &["`.try_clone_mut()` allocation is not allowed inside `with Alloc = mem.none`"],
        ),
        (
            "try_clone_in_weak_list.den",
            "use std.mem\nstruct Node { v: int }\nstruct Holder { w: weak Node }\nfn f() -> Result[int, _] {\n    r := ref Node{ v: 7 }\n    xs := [..]Holder{Holder{ w: weak r }}\n    c := xs.try_clone_in(mem.heap)?\n    return Ok(c.len)\n}\nfn main() { _ := f() }\n",
            &["holds `weak`"],
        ),
        (
            "clone_in_ref_holding_weak.den",
            "use std.mem\nstruct Node { v: int, back: Option[weak Node] }\nfn main() {\n    r := ref Node{ v: 7, back: None }\n    _ := r.clone_in(mem.heap)\n}\n",
            &["holds `weak`"],
        ),
    ];

    for (name, code, must_have) in cases {
        let p = dir.0.join(name);
        fs::write(&p, code).expect("write r10 reject case");
        let out = crate::common::denim_cmd()
            .args(["check"])
            .arg(&p)
            .output()
            .expect("denim check");
        assert!(!out.status.success(), "{name} must fail");
        let stderr = String::from_utf8_lossy(&out.stderr);
        for w in *must_have {
            assert!(stderr.contains(w), "{name}: expected `{w}` in:\n{stderr}");
        }
    }
}

#[test]
fn r10_make_mut_cnt06_exits_and_oom_under_san() {
    let dir = TempDir::new("r10_cnt06_san");

    // Fallthrough, break, return, nested ruled struct, and early `?` all enforce struct rules on `make_mut`.
    let src_ok = "\
struct Inner { n: int in 0..=3 }
struct Outer {
    lo: int
    hi: int
    inner: Inner
    assert(lo <= hi)
}
fn main() {
    mut r := ref Outer{ lo: 1, hi: 2, inner: Inner{ n: 1 } }
    for i in 0..2 {
        with mut s := r.clone_mut() {
            s.lo += 10
            s.inner.n = 100
            if i == 1 {
                s.hi += 10
                s.inner.n = 2
                break
            }
            s.hi += 10
            s.inner.n = 3
        }
    }
    print(\"{r.lo} {r.hi} {r.inner.n}\")
}
";
    let out = crate::common::compile_and_run_sanitized(&dir.0, src_ok, false);
    assert_eq!(out, "21 22 2");

    // Trap on normal fallthrough when rule stays broken.
    let trap_fallthrough = dir.0.join("trap_fall.den");
    fs::write(
        &trap_fallthrough,
        "\
use std.os
struct Range { lo: int, hi: int, assert(lo <= hi) }
fn main() {
    mut r := ref Range{ lo: 1, hi: 5 }
    with mut s := r.clone_mut() {
        s.lo += os.args().len * 20
    }
    print(\"{r.lo}\")
}
",
    )
    .expect("write trap_fall.den");
    let (_, _, san_fall) =
        crate::common::build_emit_and_run_san(&trap_fallthrough, &dir.0, "trap_fall");
    assert!(!san_fall.status.success(), "broken fallthrough must trap");
    let err_fall = String::from_utf8_lossy(&san_fall.stderr);
    assert!(
        err_fall.contains("trap: rule failed: lo <= hi"),
        "unexpected fallthrough trap:\n{err_fall}"
    );

    // Trap on `return` inside `with mut s := r.clone_mut()` when nested ruled struct is broken.
    let trap_ret = dir.0.join("trap_ret.den");
    fs::write(
        &trap_ret,
        "\
use std.os
struct Inner { n: int in 0..=3 }
struct Outer { inner: Inner }
fn bad(mut r: ref Outer, x: int, early: bool) -> int {
    with mut s := r.clone_mut() {
        s.inner.n = x
        if early {
            return 1
        }
    }
    return 0
}
fn main() {
    mut r := ref Outer{ inner: Inner{ n: 1 } }
    res := bad(mut r, os.args().len * 5, true)
    print(\"{res}\")
}
",
    )
    .expect("write trap_ret.den");
    let (_, _, san_ret) = crate::common::build_emit_and_run_san(&trap_ret, &dir.0, "trap_ret");
    assert!(!san_ret.status.success(), "broken early return must trap");
    let err_ret = String::from_utf8_lossy(&san_ret.stderr);
    assert!(
        err_ret.contains("trap: rule failed: n in 0..=3"),
        "unexpected early return trap:\n{err_ret}"
    );
}

#[test]
fn r10_ref_readonly_extra_forms_and_borrow_rejects() {
    let dir = TempDir::new("r10_extra_rejects");
    let cases: &[(&str, &str, &[&str])] = &[
        (
            "index_assign.den",
            "struct S { xs: [..]int }\nfn main() {\n    mut r := ref S{ xs: [..]int{1, 2} }\n    r.xs[0] = 9\n}\n",
            &["read-only", "r.clone_mut()"],
        ),
        (
            "compound_assign.den",
            "struct S { x: int }\nfn main() {\n    mut r := ref S{ x: 1 }\n    r.x += 1\n}\n",
            &["read-only", "r.clone_mut()"],
        ),
        (
            "for_mut_ref.den",
            "struct S { xs: [..]int }\nfn main() {\n    mut r := ref S{ xs: [..]int{1, 2} }\n    for mut x in r.xs { x += 1 }\n}\n",
            &["read-only", "r.clone_mut()"],
        ),
        (
            "enum_weak_clone_in.den",
            "use std.mem\nstruct Node { v: int }\nenum E { W(w: weak Node), Empty }\nfn main() {\n    r := ref Node{ v: 7 }\n    xs := [..]E{E.W(weak r)}\n    _ := xs.clone_in(mem.heap)\n}\n",
            &["holds `weak`"],
        ),
        (
            "read_r_inside_make_mut.den",
            "struct S { x: int }\nfn main() {\n    mut r := ref S{ x: 1 }\n    with mut s := r.clone_mut() {\n        s.x = 2\n        print(\"{r.x}\")\n    }\n}\n",
            &["cannot read `r` while it is mutably borrowed by `s`"],
        ),
    ];

    for (name, code, must_have) in cases {
        let p = dir.0.join(name);
        fs::write(&p, code).expect("write r10 extra reject case");
        let out = crate::common::denim_cmd()
            .args(["check"])
            .arg(&p)
            .output()
            .expect("denim check");
        assert!(!out.status.success(), "{name} must fail");
        let stderr = String::from_utf8_lossy(&out.stderr);
        for w in *must_have {
            assert!(stderr.contains(w), "{name}: expected `{w}` in:\n{stderr}");
        }
    }
}

#[test]
fn r10_make_mut_continue_and_or_break_exits_and_field_ref_under_san() {
    let dir = TempDir::new("r10_exits_field");

    // Field `box.r.clone_mut()` works cleanly under ASan/UBSan.
    let field_src = "\
struct S { x: int }
struct Box { r: ref S }
fn main() {
    mut b := Box{ r: ref S{ x: 1 } }
    r2 := b.r.clone()
    with mut s := b.r.clone_mut() {
        s.x = 42
    }
    print(\"{r2.x} {b.r.x}\")
}
";
    assert_eq!(
        crate::common::compile_and_run_sanitized(&dir.0, field_src, false),
        "1 42"
    );

    // `continue` exit inside `with mut s := r.clone_mut()` traps on broken struct rule.
    let trap_cont = dir.0.join("trap_continue.den");
    fs::write(
        &trap_cont,
        "\
use std.os
struct Range { lo: int, hi: int, assert(lo <= hi) }
fn main() {
    mut r := ref Range{ lo: 1, hi: 5 }
    for i in 0..2 {
        with mut s := r.clone_mut() {
            s.lo += os.args().len * 20
            if i == 0 {
                continue
            }
            s.hi += os.args().len * 20
        }
    }
}
",
    )
    .expect("write trap_continue.den");
    let (_, _, san_cont) = crate::common::build_emit_and_run_san(&trap_cont, &dir.0, "trap_cont");
    assert!(!san_cont.status.success(), "broken `continue` must trap");
    let err_cont = String::from_utf8_lossy(&san_cont.stderr);
    assert!(
        err_cont.contains("trap: rule failed: lo <= hi"),
        "unexpected continue trap:\n{err_cont}"
    );

    // `or { break }` exit inside `with mut s := r.clone_mut()` traps on broken struct rule.
    let trap_or_break = dir.0.join("trap_or_break.den");
    fs::write(
        &trap_or_break,
        "\
use std.os
struct Range { lo: int, hi: int, assert(lo <= hi) }
fn maybe() -> Option[int] { return None }
fn main() {
    mut r := ref Range{ lo: 1, hi: 5 }
    for _ in 0..2 {
        with mut s := r.clone_mut() {
            s.lo += os.args().len * 20
            _ := maybe() or { break }
            s.hi += os.args().len * 20
        }
    }
}
",
    )
    .expect("write trap_or_break.den");
    let (_, _, san_or) =
        crate::common::build_emit_and_run_san(&trap_or_break, &dir.0, "trap_or_break");
    assert!(
        !san_or.status.success(),
        "broken `or {{ break }}` must trap"
    );
    let err_or = String::from_utf8_lossy(&san_or.stderr);
    assert!(
        err_or.contains("trap: rule failed: lo <= hi"),
        "unexpected `or {{ break }}` trap:\n{err_or}"
    );
}

#[test]
fn r12_arena_err_and_try_fix_snapshots_q1_q1b() {
    let dir = TempDir::new("r12_q1_q1b");
    let q1_src = "\
use std.mem
enum ParseError { Msg(s: string) }
fn fail_here(pos: int) -> Result[int, ParseError] {
    return Err(.Msg(\"bad byte at {pos}\"))
}
fn parse_request() -> Result[int, ParseError] {
    arena := mem.Arena.new(4096)
    with Alloc = arena.alloc() {
        n := fail_here(12)?
        return n
    }
}
fn main() {
    switch parse_request() {
        case Ok(n): print(\"{n}\")
        case Err(.Msg(s)): print(s)
    }
}
";
    let q1b_src = q1_src.replace(
        "n := fail_here(12)?",
        "n := fail_here(12) or e { return Err(e) }",
    );
    fs::write(dir.0.join("q1.den"), q1_src).expect("write q1.den");
    fs::write(dir.0.join("q1b.den"), &q1b_src).expect("write q1b.den");

    let out_q1 = crate::common::denim_cmd()
        .current_dir(&dir.0)
        .args(["check", "q1.den"])
        .output()
        .expect("denim check q1.den");
    assert!(!out_q1.status.success(), "q1 must fail");
    let err_q1 = String::from_utf8_lossy(&out_q1.stderr);
    insta::assert_snapshot!(err_q1, @r#"

    q1.den:9:14: value cannot leave the arena block
        9 │ n := fail_here(12)?
          │      ───────────── allocated in the arena on line 9; arena block starts on line 8
      fix │ n := fail_here(12) or e { return Err(e.clone_in(mem.heap)) }

    q1.den: 1 error

    "#);

    let out_q1b = crate::common::denim_cmd()
        .current_dir(&dir.0)
        .args(["check", "q1b.den"])
        .output()
        .expect("denim check q1b.den");
    assert!(!out_q1b.status.success(), "q1b must fail");
    let err_q1b = String::from_utf8_lossy(&out_q1b.stderr);
    insta::assert_snapshot!(err_q1b, @r#"

    q1b.den:9:35: value cannot leave the arena block
        9 │ n := fail_here(12) or e { return Err(e) }
          │      ───────────── allocated in the arena
          │                           ───────────── arena block starts on line 8
      fix │ n := fail_here(12) or e { return Err(e.clone_in(mem.heap)) }

    q1b.den: 1 error

    "#);

    // Also check `return Ok(own xs)` inside an arena unwraps `Ok(...)` cleanly.
    let ok_src = "\
use std.mem
enum E { Fail }
fn bad() -> Result[[..]int, E] {
    arena := mem.Arena.new(1024)
    with Alloc = arena.alloc() {
        mut xs := [..]int{}
        xs.push(1)
        return Ok(own xs)
    }
}
fn main() { _ := bad() }
";
    fs::write(dir.0.join("ok_ret.den"), ok_src).expect("write ok_ret.den");
    let out_ok_ret = crate::common::denim_cmd()
        .current_dir(&dir.0)
        .args(["check", "ok_ret.den"])
        .output()
        .expect("denim check ok_ret.den");
    assert!(!out_ok_ret.status.success(), "ok_ret must fail");
    let err_ok_ret = String::from_utf8_lossy(&out_ok_ret.stderr);
    assert!(
        err_ok_ret.contains("fix │ return Ok(xs.clone_in(mem.heap))"),
        "expected `return Ok(xs.clone_in(mem.heap))` fix:\n{err_ok_ret}"
    );

    // Applying the q1/q1b fix compiles and runs cleanly under ASan/UBSan + leak check.
    let fixed_src = q1_src.replace(
        "n := fail_here(12)?",
        "n := fail_here(12) or e { return Err(e.clone_in(mem.heap)) }",
    );
    assert_eq!(
        crate::common::compile_and_run_sanitized(&dir.0, &fixed_src, false),
        "bad byte at 12"
    );
}

#[test]
fn r12_direct_return_err_fix_and_no_false_unused_e() {
    let dir = TempDir::new("r12_direct_err");

    // Direct `return Err(e)` inside arena gets `return Err(e.clone_in(mem.heap))`, not `Err(e).clone_in(...)`.
    let direct_pk = dir.0.join("direct.den");
    fs::write(
        &direct_pk,
        "\
use std.mem
enum ParseError { Msg(s: string) }
fn parse_request(pos: int) -> Result[int, ParseError] {
    arena := mem.Arena.new(4096)
    with Alloc = arena.alloc() {
        e := ParseError.Msg(\"bad at {pos}\")
        return Err(e)
    }
}
fn main() { _ := parse_request(1) }
",
    )
    .expect("write direct.den");
    let out_direct = crate::common::denim_cmd()
        .current_dir(&dir.0)
        .args(["check", "direct.den"])
        .output()
        .expect("denim check direct.den");
    assert!(!out_direct.status.success());
    let err_direct = String::from_utf8_lossy(&out_direct.stderr);
    assert!(
        err_direct.contains("fix │ return Err(e.clone_in(mem.heap))")
            && !err_direct.contains("Err(e).clone_in"),
        "expected `return Err(e.clone_in(mem.heap))` fix:\n{err_direct}"
    );

    // `return Err(own msg)` strips `own ` inside `clone_in`.
    let own_pk = dir.0.join("own_err.den");
    fs::write(
        &own_pk,
        "\
use std.mem
fn bad(pos: int) -> Result[int, string] {
    arena := mem.Arena.new(1024)
    with Alloc = arena.alloc() {
        msg := \"bad {pos}\"
        return Err(own msg)
    }
}
fn main() { _ := bad(1) }
",
    )
    .expect("write own_err.den");
    let out_own = crate::common::denim_cmd()
        .current_dir(&dir.0)
        .args(["check", "own_err.den"])
        .output()
        .expect("denim check own_err.den");
    assert!(!out_own.status.success());
    let err_own = String::from_utf8_lossy(&out_own.stderr);
    assert!(
        err_own.contains("fix │ return Err(msg.clone_in(mem.heap))"),
        "expected `return Err(msg.clone_in(mem.heap))` fix:\n{err_own}"
    );

    // Broken `Err(e).clone_in(mem.heap)` must NOT emit a spurious `unused local variable e` hint.
    let broken_pk = dir.0.join("broken.den");
    fs::write(
        &broken_pk,
        "\
use std.mem
enum ParseError { Msg(s: string) }
fn fail_here(pos: int) -> Result[int, ParseError] {
    return Err(.Msg(\"bad byte at {pos}\"))
}
fn parse_request() -> Result[int, ParseError] {
    arena := mem.Arena.new(4096)
    with Alloc = arena.alloc() {
        n := fail_here(12) or e { return Err(e).clone_in(mem.heap) }
        return Ok(n)
    }
}
fn main() { _ := parse_request() }
",
    )
    .expect("write broken.den");
    let out_broken = crate::common::denim_cmd()
        .current_dir(&dir.0)
        .args(["check", "broken.den"])
        .output()
        .expect("denim check broken.den");
    assert!(!out_broken.status.success());
    let err_broken = String::from_utf8_lossy(&out_broken.stderr);
    assert!(
        err_broken.contains("cannot tell the success type for `Err` here")
            && !err_broken.contains("unused local variable"),
        "expected no false unused `e` hint:\n{err_broken}"
    );
}

#[test]
fn r11_part1_probes_and_depth_rules_under_san() {
    let dir = TempDir::new("r11_part1");

    // 1. Reject probes: p4, p4b, p4c, p2a, statement-temp view, and arena-after-outer reset UAF guard.
    let reject_cases: &[(&str, &str, &[&str])] = &[
        (
            "p4.den",
            "fn main() {\n    mut f := () => 0\n    defer { print(\"{f()}\") }\n    xs := [..]int{99}\n    f = () => xs[0]\n}\n",
            &[
                "borrowing closure cannot escape into outer variable `f`",
                "`xs` declared on line 4",
                "write `own (...) => ...`",
            ],
        ),
        (
            "p4b.den",
            "struct S { x: int }\nfn main() {\n    mut f := () => 0\n    defer { print(\"{f()}\") }\n    r := ref S{ x: 7 }\n    f = () => r.x\n}\n",
            &[
                "borrowing closure cannot escape into outer variable `f`",
                "`r` declared on line 5",
            ],
        ),
        (
            "p4c.den",
            "fn main() {\n    mut f := () => 0\n    defer { print(\"{f()}\") }\n    xs := [..]int{5, 6, 7}\n    v := xs[0..3]\n    f = () => v[2]\n}\n",
            &[
                "borrowing closure cannot escape into outer variable `f`",
                "`v` declared on line 5",
            ],
        ),
        (
            "p2a.den",
            "use std.mem\nfn main() {\n    mut outer := \"ok\"\n    mut set := mut () => { outer = \"{99}\" }\n    arena := mem.Arena.new(4096)\n    with Alloc = arena.alloc() { set() }\n    print(outer)\n}\n",
            &["value cannot leave the arena block", "clone_in(mem.heap)"],
        ),
        (
            "temp_view.den",
            "fn main() {\n    v := [..]int{1, 2}[..]\n    print(\"{v[0]}\")\n}\n",
            &["cannot hold a view of a temporary value"],
        ),
        (
            "arena_reset_uaf_guard.den",
            "use std.mem\nfn main() {\n    mut arena := mem.Arena.new(256)\n    mut saved := \"\"\n    with Alloc = arena.alloc() {\n        saved = \"hi {1}\"\n    }\n    arena.reset()\n    print(saved)\n}\n",
            &[
                "value cannot leave the arena block",
                "saved = \"hi {1}\".clone_in(mem.heap)",
            ],
        ),
    ];

    for (name, src, must_have) in reject_cases {
        let p = dir.0.join(name);
        fs::write(&p, src).expect("write r11 reject case");
        let out = crate::common::denim_cmd()
            .args(["check"])
            .arg(&p)
            .output()
            .expect("denim check");
        assert!(!out.status.success(), "{name} must be rejected");
        let stderr = String::from_utf8_lossy(&out.stderr);
        for needle in *must_have {
            assert!(
                stderr.contains(needle),
                "{name}: expected `{needle}` in:\n{stderr}"
            );
        }
    }

    // 2. Accept probe p4d under ASan/UBSan + `-DDENIM_CHECK_LEAKS`.
    let p4d_src = "\
fn main() {
    mut n := 0
    defer { print(\"{n}\") }
    s := \"{12345}\"
    f := () => s.len
    n = f()
}
";
    assert_eq!(
        crate::common::compile_and_run_sanitized(&dir.0, p4d_src, false),
        "5"
    );

    // 3. Accept `mut xs := list(1); mut v := xs[..]; mut ys := list(2); v = ys[..]` under ASan/UBSan + leak check.
    let rebind_view_src = "\
fn main() {
    mut xs := [..]int{1}
    mut v := xs[..]
    mut ys := [..]int{2}
    v = ys[..]
    print(\"{v[0]}\")
}
";
    assert_eq!(
        crate::common::compile_and_run_sanitized(&dir.0, rebind_view_src, false),
        "2"
    );
}

#[test]
fn r11_part1_defer_order_option_and_with_mut_depth_under_san() {
    let dir = TempDir::new("r11_part1_extra");

    let reject_cases: &[(&str, &str, &[&str])] = &[
        (
            "defer_before_ys_view.den",
            "fn main() {\n    mut xs := [..]int{1}\n    mut v := xs[..]\n    defer { print(\"{v[0]}\") }\n    mut ys := [..]int{2}\n    v = ys[..]\n}\n",
            &[
                "`v` cannot hold a borrow of inner local `ys`",
                "`ys` declared on line 5",
            ],
        ),
        (
            "defer_before_ys_option_view.den",
            "fn main() {\n    mut xs := [..]int{1}\n    mut opt := Some(xs[..])\n    defer {\n        switch opt {\n            case Some(v): print(\"{v[0]}\")\n            case None:\n        }\n    }\n    mut ys := [..]int{2}\n    opt = Some(ys[..])\n}\n",
            &[
                "`opt` cannot hold a borrow of inner local `ys`",
                "`ys` declared on line 10",
            ],
        ),
        (
            "with_mut_alias_arena_write.den",
            "use std.mem\nstruct Box { s: string }\nfn main() {\n    mut b := Box{ s: \"ok\" }\n    arena := mem.Arena.new(1024)\n    with mut p := b {\n        with Alloc = arena.alloc() {\n            p.s = \"hi {1}\"\n        }\n    }\n    print(b.s)\n}\n",
            &[
                "value cannot leave the arena block",
                "p.s = \"hi {1}\".clone_in(mem.heap)",
            ],
        ),
        (
            "inner_block_view_escape.den",
            "fn main() {\n    mut xs := [..]int{1}\n    mut v := xs[..]\n    if true {\n        mut ys := [..]int{5, 6}\n        v = ys[..]\n    }\n    print(\"{v[0]}\")\n}\n",
            &[
                "`v` cannot hold a borrow of inner local `ys`",
                "`ys` declared on line 5",
            ],
        ),
    ];

    for (name, src, must_have) in reject_cases {
        let p = dir.0.join(name);
        fs::write(&p, src).expect("write r11 extra reject case");
        let out = crate::common::denim_cmd()
            .args(["check"])
            .arg(&p)
            .output()
            .expect("denim check");
        assert!(!out.status.success(), "{name} must be rejected");
        let stderr = String::from_utf8_lossy(&out.stderr);
        for needle in *must_have {
            assert!(
                stderr.contains(needle),
                "{name}: expected `{needle}` in:\n{stderr}"
            );
        }
    }

    // `defer` AFTER `ys` runs before `ys` drops (LIFO), so `v = ys[..]` is safe and runs clean.
    let defer_after_src = "\
fn main() {
    mut arr := [1, 2, 3, 4]
    mut v := arr[..]
    mut ys := [..]int{5, 6}
    defer { print(\"{v[0]}\") }
    v = ys[..]
}
";
    assert_eq!(
        crate::common::compile_and_run_sanitized(&dir.0, defer_after_src, false),
        "5"
    );

    // `Option[[]int]` rebound to later list view without `defer` runs clean under ASan/UBSan.
    let opt_rebind_src = "\
fn main() {
    mut xs := [..]int{1}
    mut opt := Some(xs[..])
    mut ys := [..]int{5, 6}
    opt = Some(ys[..])
    switch opt {
        case Some(v): print(\"{v[1]}\")
        case None:
    }
}
";
    assert_eq!(
        crate::common::compile_and_run_sanitized(&dir.0, opt_rebind_src, false),
        "6"
    );

    // Non-capturing closure inside `with Alloc(arena)` assigned to outer binding runs clean.
    let non_cap_closure_src = "\
use std.mem
fn main() {
    mut f := (x: int) => x > 0
    arena := mem.Arena.new(1024)
    with Alloc = arena.alloc() {
        f = (x: int) => x > 10
    }
    print(\"{f(15)}\")
}
";
    assert_eq!(
        crate::common::compile_and_run_sanitized(&dir.0, non_cap_closure_src, false),
        "true"
    );
}

#[test]
fn r11_part1_clone_ref_weak_and_clone_in_arena_under_san() {
    let dir = TempDir::new("r11_part1_clone_fixes");

    // 1. `.clone()` inside nested `with Alloc(mem.heap)` does NOT deep-copy `ref`/`weak`
    //    control blocks, so arena-backed `ref`/`weak` values must still be rejected on escape.
    let reject_cases: &[(&str, &str)] = &[
        (
            "clone_box_ref.den",
            "use std.mem\nstruct Node { x: int }\nstruct Box { r: ref Node }\nfn main() {\n    mut saved := Box{ r: ref Node{ x: 1 } }\n    arena := mem.Arena.new(1024)\n    with Alloc = arena.alloc() {\n        b := Box{ r: ref Node{ x: 42 } }\n        with Alloc = mem.heap {\n            saved = b.clone()\n        }\n    }\n    print(\"{saved.r.x}\")\n}\n",
        ),
        (
            "clone_box_weak.den",
            "use std.mem\nstruct Node { x: int }\nstruct Box { w: weak Node }\nfn main() {\n    r0 := ref Node{ x: 1 }\n    mut saved := Box{ w: weak r0 }\n    arena := mem.Arena.new(1024)\n    with Alloc = arena.alloc() {\n        r := ref Node{ x: 42 }\n        b := Box{ w: weak r }\n        with Alloc = mem.heap {\n            saved = b.clone()\n        }\n    }\n    _ := saved.w.upgrade()\n}\n",
        ),
        (
            "clone_list_ref.den",
            "use std.mem\nstruct Node { x: int }\nfn main() {\n    mut saved := [..]ref Node{}\n    arena := mem.Arena.new(1024)\n    with Alloc = arena.alloc() {\n        xs := [..]ref Node{ref Node{ x: 42 }}\n        with Alloc = mem.heap {\n            saved = xs.clone()\n        }\n    }\n    print(\"{saved[0].x}\")\n}\n",
        ),
        (
            "clone_view_ref.den",
            "use std.mem\nstruct Node { x: int }\nfn main() {\n    mut saved := [..]ref Node{}\n    arena := mem.Arena.new(1024)\n    with Alloc = arena.alloc() {\n        xs := [..]ref Node{ref Node{ x: 42 }}\n        v := xs[..]\n        with Alloc = mem.heap {\n            saved = v.clone()\n        }\n    }\n    print(\"{saved[0].x}\")\n}\n",
        ),
    ];

    for (name, src) in reject_cases {
        let p = dir.0.join(name);
        fs::write(&p, src).expect("write clone ref/weak reject case");
        let out = crate::common::denim_cmd()
            .args(["check"])
            .arg(&p)
            .output()
            .expect("denim check");
        assert!(!out.status.success(), "{name} must be rejected");
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains("value cannot leave the arena block"),
            "{name}: expected arena escape diagnostic in:\n{stderr}"
        );
    }
}

#[test]
fn r11_part1_clone_in_mem_heap_only_under_san() {
    let dir = TempDir::new("r11_part1_clone_in_heap");

    // 1. Reject `clone_in(a)` / `try_clone_in(a)` for any allocator other than `mem.heap`,
    //    closing the `r.clone_in(arena); arena.reset()` UAF probe and offering `.clone()` inside
    //    `with Alloc(...)` vs `.clone_in(mem.heap)` outside.
    let clone_in_rejects: &[(&str, &str, &[&str])] = &[
        (
            "clone_in_arena_reset_uaf.den",
            "use std.mem\nstruct Bag { xs: [..]int }\nfn main() {\n    mut arena := mem.Arena.new(4096)\n    r := ref Bag{ xs: [..]int{1, 2, 3} }\n    saved := r.clone_in(arena)\n    arena.reset()\n    print(\"{saved.xs[0]}\")\n}\n",
            &[
                "`clone_in` only takes `mem.heap`",
                "fix │ saved := r.clone_in(mem.heap)",
            ],
        ),
        (
            "try_clone_in_arena_outside.den",
            "use std.mem\nfn f() -> Result[string, _] {\n    arena := mem.Arena.new(1024)\n    s := \"hello\"\n    saved := s.try_clone_in(arena)?\n    return Ok(saved)\n}\nfn main() { _ := f() }\n",
            &[
                "`try_clone_in` only takes `mem.heap`",
                "fix │ saved := s.try_clone_in(mem.heap)?",
            ],
        ),
        (
            "clone_in_arena_inside_with.den",
            "use std.mem\nfn main() {\n    s := \"hello\"\n    arena := mem.Arena.new(1024)\n    with Alloc = arena.alloc() {\n        mut xs := [..]string{}\n        xs.push(own s.clone_in(arena))\n        print(\"{xs[0]}\")\n    }\n}\n",
            &[
                "`clone_in` only takes `mem.heap`",
                "fix │ xs.push(own s.clone())",
            ],
        ),
        (
            "try_clone_in_arena_inside_with.den",
            "use std.mem\nfn f() -> Result[int, _] {\n    s := \"hello\"\n    arena := mem.Arena.new(1024)\n    with Alloc = arena.alloc() {\n        c := s.try_clone_in(arena)?\n        return Ok(c.len)\n    }\n}\nfn main() { _ := f() }\n",
            &[
                "`try_clone_in` only takes `mem.heap`",
                "fix │ c := s.try_clone()?",
            ],
        ),
        (
            "clone_in_alloc_param.den",
            "fn dup(s: string, a: Alloc) -> string {\n    return s.clone_in(a)\n}\nfn main() { _ := dup }\n",
            &[
                "`clone_in` only takes `mem.heap`",
                "fix │ return s.clone_in(mem.heap)",
            ],
        ),
    ];

    for (name, src, must_have) in clone_in_rejects {
        let p = dir.0.join(name);
        fs::write(&p, src).expect("write clone_in reject case");
        let out = crate::common::denim_cmd()
            .args(["check"])
            .arg(&p)
            .output()
            .expect("denim check");
        assert!(!out.status.success(), "{name} must be rejected");
        let stderr = String::from_utf8_lossy(&out.stderr);
        for needle in *must_have {
            assert!(
                stderr.contains(needle),
                "{name}: expected `{needle}` in:\n{stderr}"
            );
        }
    }

    // 3. Positive controls under ASan/UBSan + `-DDENIM_CHECK_LEAKS`:
    //    `s.clone()` inside `with Alloc(arena)` and `r.clone_in(mem.heap)` surviving `arena.reset()`.
    let clone_in_heap_src = "\
use std.mem
struct Bag { xs: [..]int }
fn main() {
    mut arena := mem.Arena.new(4096)
    s := \"hello\"
    mut kept := ref Bag{ xs: [..]int{0} }
    with Alloc = arena.alloc() {
        mut xs := [..]string{}
        xs.push(own s.clone())
        r := ref Bag{ xs: [..]int{7, 8, 9} }
        kept = r.clone_in(mem.heap)
        print(\"{xs[0]}\")
    }
    arena.reset()
    print(\"{kept.xs[2]}\")
}
";
    assert_eq!(
        crate::common::compile_and_run_sanitized(&dir.0, clone_in_heap_src, false),
        "hello\n9"
    );
}

#[test]
fn heap_clone_in_and_try_clone_in_survive_arena_reset_under_san() {
    let dir = TempDir::new("heap_clone_in_arena_reset");
    let src = "\
use std.mem
struct Bag { label: string, xs: [..]int }
fn copy_try(mut arena: mem.Arena) -> Result[string, _] {
    mut out := \"\"
    with Alloc = arena.alloc() {
        n := 99
        s := \"world-{n}\"
        out = s.try_clone_in(mem.heap)?
    }
    arena.reset()
    return Ok(out)
}
fn main() {
    mut arena := mem.Arena.new(4096)
    mut kept := ref Bag{ label: \"\", xs: [..]int{} }
    with Alloc = arena.alloc() {
        n := 42
        b := ref Bag{ label: \"hello-{n}\", xs: [..]int{10, 20, 30} }
        kept = b.clone_in(mem.heap)
    }
    arena.reset()
    with Alloc = arena.alloc() {
        _ := [..]int{1, 2, 3, 4, 5, 6, 7, 8}
    }
    try_label := copy_try(mut arena) or \"err\"
    print(\"{kept.label}:{kept.xs[2]}:{try_label}\")
}
";
    assert_eq!(
        crate::common::compile_and_run_sanitized(&dir.0, src, false),
        "hello-42:30:world-99"
    );
}

#[test]
fn option_view_clone_and_clone_in_keep_borrow_under_san() {
    let dir = TempDir::new("option_view_clone_borrow");

    // 1. Both escape probes are refused with a clear borrow message and real-code copy-out fix.
    let probe_clone = dir.0.join("probe_clone.den");
    std::fs::write(
        &probe_clone,
        "\
fn f() -> Option[[]int] {
    ys := [..]int{1, 2, 3}
    o := Some(ys[..])
    return o.clone()
}
fn main() {
    r := f()
    switch r {
    case Some(v): print(\"{v[0]}\")
    default: print(\"none\")
    }
}
",
    )
    .expect("write probe_clone.den");
    let out_clone = crate::common::denim_cmd()
        .args(["check", probe_clone.to_str().unwrap()])
        .output()
        .expect("run denim check");
    assert!(!out_clone.status.success(), "probe_clone must be rejected");
    let err_clone = String::from_utf8_lossy(&out_clone.stderr);
    assert!(
        err_clone.contains("a copy of an `Option` holding a view still borrows local `ys`")
            && err_clone.contains("Option[[..]int]")
            && err_clone.contains("Some(ys.clone())"),
        "unexpected probe_clone diagnostic:\n{err_clone}"
    );

    let probe_clone_in = dir.0.join("probe_clone_in.den");
    std::fs::write(
        &probe_clone_in,
        "\
use std.mem
fn f() -> Option[[]int] {
    ys := [..]int{1, 2, 3}
    o := Some(ys[..])
    return o.clone_in(mem.heap)
}
fn main() {
    r := f()
    switch r {
    case Some(v): print(\"{v[0]}\")
    default: print(\"none\")
    }
}
",
    )
    .expect("write probe_clone_in.den");
    let out_clone_in = crate::common::denim_cmd()
        .args(["check", probe_clone_in.to_str().unwrap()])
        .output()
        .expect("run denim check");
    assert!(
        !out_clone_in.status.success(),
        "probe_clone_in must be rejected"
    );
    let err_clone_in = String::from_utf8_lossy(&out_clone_in.stderr);
    assert!(
        err_clone_in.contains("a copy of an `Option` holding a view still borrows local `ys`")
            && err_clone_in.contains("Option[[..]int]")
            && err_clone_in.contains("Some(ys.clone_in(mem.heap))"),
        "unexpected probe_clone_in diagnostic:\n{err_clone_in}"
    );
}

#[test]
fn option_view_local_copy_and_top_view_clone_run_under_san() {
    let dir = TempDir::new("option_view_local_copy");
    let local_ok_src = "\
use std.mem
fn copy_top() -> [..]int {
    xs := [..]int{10, 20}
    v := xs[..]
    return v.clone()
}
fn copy_top_heap() -> [..]int {
    mut arena := mem.Arena.new(4096)
    mut out := [..]int{}
    with Alloc = arena.alloc() {
        xs := [..]int{10, 20}
        v := xs[..]
        out = v.clone_in(mem.heap)
    }
    arena.reset()
    return out
}
fn main() {
    ys := [..]int{1, 2, 3}
    o := Some(ys[..])
    c1 := o.clone()
    c2 := o.clone_in(mem.heap)
    mut s := 0
    switch c1 {
    case Some(v): s += v[0] + v[2]
    default:
    }
    switch c2 {
    case Some(v): s += v[1]
    default:
    }
    t1 := copy_top()
    t2 := copy_top_heap()
    print(\"{s}:{t1[0]}:{t2[1]}\")
}
";
    assert_eq!(
        crate::common::compile_and_run_sanitized(&dir.0, local_ok_src, false),
        "6:10:20"
    );
}

#[test]
fn own_param_view_return_rejected_and_return_own_runs_under_san() {
    let dir = TempDir::new("own_param_view");
    let reject_cases: &[(&str, &str, &[&str])] = &[
        (
            "probe.den",
            "fn bad(own xs: [..]int) -> []int {\n    return xs[..]\n}\nfn main() {\n    v := bad([..]int{1, 2, 3})\n    _ := v\n}\n",
            &[
                "cannot return a view borrowing `own` parameter `xs` (the parameter is dropped when the function returns)",
                "hint: return the list itself or a copy",
            ],
        ),
        (
            "option.den",
            "fn bad(own xs: [..]int) -> Option[[]int] {\n    return Some(xs[..])\n}\n",
            &[
                "the parameter is dropped when the function returns",
                "hint: return the list itself or a copy",
            ],
        ),
        (
            "field.den",
            "struct W { xs: [..]int }\nfn bad(own w: W) -> []int {\n    return w.xs[..]\n}\n",
            &[
                "the parameter is dropped when the function returns",
                "hint: return the list itself or a copy",
            ],
        ),
        (
            "own_self.den",
            "struct B {\n    xs: [..]int\n\n    fn bad(own self) -> []int {\n        return self.xs[..]\n    }\n}\n",
            &[
                "the parameter is dropped when the function returns",
                "hint: return the list itself or a copy",
            ],
        ),
        (
            "closure_own_param.den",
            "fn main() {\n    f := (own xs: [..]int) => xs[..]\n    _ := f([..]int{1, 2})\n}\n",
            &[
                "the parameter is dropped when the function returns",
                "hint: return the list itself or a copy",
            ],
        ),
        (
            "mut_store.den",
            "struct S { v: []int }\nfn bad(own xs: [..]int, mut out: S) {\n    out = S{ v: xs[..] }\n}\n",
            &[
                "cannot store a view of `own` parameter `xs` into `mut` parameter `out`",
                "borrow from a non-`own` parameter",
            ],
        ),
    ];
    for (name, src, needles) in reject_cases {
        let p = dir.0.join(name);
        fs::write(&p, src).expect("write own param reject case");
        let out = crate::common::denim_cmd()
            .args(["check", p.to_str().unwrap()])
            .output()
            .expect("run denim check");
        assert!(!out.status.success(), "{name} must be rejected");
        let stderr = String::from_utf8_lossy(&out.stderr);
        for needle in *needles {
            assert!(
                stderr.contains(needle),
                "{name}: expected `{needle}` in:\n{stderr}"
            );
        }
    }

    let ok_src = "\
struct Bag {
    xs: [..]int

    fn take(own self) -> Bag { return self }
}
fn id(own xs: [..]int) -> [..]int { return xs }
fn main() {
    a := id([..]int{1, 2, 3})
    b := Bag{ xs: [..]int{4, 5} }.take()
    print(\"{a[0]}:{b.xs[1]}\")
}
";
    assert_eq!(
        crate::common::compile_and_run_sanitized(&dir.0, ok_src, false),
        "1:5"
    );
}

#[test]
fn r11_part2_reject_probes_and_messages() {
    let dir = TempDir::new("r11_part2_reject");
    let reject_cases: &[(&str, &str, &[&str])] = &[
        (
            "p2b.den",
            "use std.mem\nfn main() {\n    mut outer := \"ok\"\n    mut set2 := mut (own s: string) => { outer = s }\n    arena := mem.Arena.new(4096)\n    with Alloc = arena.alloc() { set2(\"{99}\") }\n    print(outer)\n}\n",
            &[
                "value cannot leave the arena block",
                "this `mut` closure may store an arena allocation",
                "clone_in(mem.heap)",
            ],
        ),
        (
            "p6.den",
            "use std.mem\nstruct Shared { name: Lock[string] }\nfn remember(s: ref Shared, n: int) { s.name.set(\"{n}\") }\nfn main() {\n    sh := ref Shared{ name: Lock.new(\"start\") }\n    if true {\n        arena := mem.Arena.new(4096)\n        with Alloc = arena.alloc() { remember(sh.clone(), 42) }\n    }\n    print(sh.name.replace(\"x\"))\n}\n",
            &[
                "value cannot leave the arena block",
                "store an arena allocation in a `Lock`",
                "clone_in(mem.heap)",
            ],
        ),
        (
            "c3.den",
            "use std.mem\nfn each_row(n: int, mut cb: mut fn(int)) {\n    arena := mem.Arena.new(4096)\n    with Alloc = arena.alloc() {\n        for i in 0..n { cb(i) }\n    }\n}\nfn main() {\n    mut saved := [..]string{\"start\"}\n    mut add := mut (i: int) => { saved.push(\"{i}\") }\n    each_row(2, mut add)\n    print(saved[1])\n}\n",
            &[
                "value cannot leave the arena block in `each_row` (stored into `saved`)",
                "`saved` declared on line 9",
                "clone_in(mem.heap)",
            ],
        ),
        (
            "stored_mut_fn.den",
            "use std.mem\nstruct Runner { cb: mut fn() }\nfn run_in_arena(mut r: Runner) {\n    arena := mem.Arena.new(1024)\n    with Alloc = arena.alloc() { r.cb() }\n}\nfn main() {\n    mut xs := [..]string{\"start\"}\n    mut r := Runner{ cb: mut own () => { xs.push(\"v{xs.len}\") } }\n    run_in_arena(mut r)\n}\n",
            &[
                "value cannot leave the arena block",
                "this stored function value may store an arena allocation",
            ],
        ),
        (
            "captured_closure_mut_arg_callee_arena.den",
            "use std.mem\nfn run(cb: mut fn()) {\n    arena := mem.Arena.new(4096)\n    with Alloc = arena.alloc() {\n        cb()\n    }\n}\nfn main() {\n    mut saved := [..]string{\"start\"}\n    inner := (mut xs: [..]string) => { xs.push(\"v{1}\") }\n    run(mut () => { inner(mut saved) })\n    print(saved[1])\n}\n",
            &[
                "value cannot leave the arena block in `run` (stored into `saved`)",
                "`saved` declared on line 9",
                "clone_in(mem.heap)",
            ],
        ),
    ];
    for (name, src, needles) in reject_cases {
        let p = dir.0.join(name);
        fs::write(&p, src).expect("write r11 part2 reject");
        let out = crate::common::denim_cmd()
            .args(["check", p.to_str().unwrap()])
            .output()
            .expect("run denim check");
        assert!(!out.status.success(), "{name} must be rejected");
        let stderr = String::from_utf8_lossy(&out.stderr);
        for needle in *needles {
            assert!(
                stderr.contains(needle),
                "{name}: expected `{needle}` in:\n{stderr}"
            );
        }
    }
}

#[test]
fn r11_part2_must_compile_under_san() {
    let dir = TempDir::new("r11_part2_ok");
    let ok_src = "\
use std.mem
fn each_row(n: int, mut cb: mut fn(int)) {
    arena := mem.Arena.new(4096)
    with Alloc = arena.alloc() {
        for i in 0..n { cb(i) }
    }
}
fn count_if(xs: []int, pred: fn(int) -> bool) -> int {
    mut c := 0
    for x in xs {
        if pred(x) { c += 1 }
    }
    return c
}
fn copy_out(s: string) -> string {
    return s.clone_in(mem.heap)
}
fn main() {
    mut xs := [..]int{1}
    mut v := xs[..]
    mut ys := [..]int{2}
    v = ys[..]
    mut nums := [..]int{}
    mut push_int := mut (i: int) => { nums.push(i) }
    each_row(3, mut push_int)
    mut pos := 0
    mut saved := \"\"
    mut keep := [..]string{}
    mut arena := mem.Arena.new(4096)
    with Alloc = arena.alloc() {
        data := [..]int{-2, 4, 7}
        pos = count_if(data[..], x => x > 0)
        s := \"a-{10}\"
        saved = copy_out(s)
        s2 := \"b-{20}\"
        f := own () => s2.clone_in(mem.heap)
        keep.push(own f())
    }
    arena.reset()
    print(\"{v[0]}:{nums.len}:{pos}:{saved}:{keep[0]}\")
}
";
    assert_eq!(
        crate::common::compile_and_run_sanitized(&dir.0, ok_src, false),
        "2:3:2:a-10:b-20"
    );
}

#[test]
fn own_param_view_summary_locks_source_and_runs_under_san() {
    let dir = TempDir::new("own_param_view_summary");
    let ok_src = "\
struct Holder {
    v: []int,

    fn put(mut self, own v: []int) {
        self = Holder{ v: v }
    }
}
fn pass(own v: []int) -> []int {
    return v
}
fn main() {
    base := [..]int{0}
    mut src := [..]int{10, 20, 30}
    mut first := 0
    with mut h := Holder{ v: base[..] } {
        h.put(own src[..])
        h.put(own src[..])
        first = h.v[0]
        src.push(40)
    }
    v := pass(own src[..])
    fourth := v[3]
    src.push(50)
    print(\"{first}:{fourth}:{src[4]}\")
}
";
    assert_eq!(
        crate::common::compile_and_run_sanitized(&dir.0, ok_src, false),
        "10:40:50"
    );
}

#[test]
fn string_slicing_and_may_own_run_under_san_and_reject_if_join_and_fixed_array() {
    let dir = TempDir::new("string_slicing_may_own");
    let ok_src = include_str!("../../../../tests/run/206_string_slicing_and_may_own.den");
    assert_eq!(
        crate::common::compile_and_run_sanitized(&dir.0, ok_src, false),
        "bc:bc:cd:ell:bc:ell:0:0"
    );

    let if_join_src =
        include_str!("../../../../tests/reject/300_string_slice_if_join_owned_and_view.den");
    let err1 = check_probe_b_case(&dir.0, if_join_src, false);
    assert!(
        err1.contains("cannot hold a borrow") || err1.contains("outlive"),
        "expected inner borrow escape on if-joined string slice, got:\n{err1}"
    );

    let fixed_arr_src =
        include_str!("../../../../tests/reject/301_fixed_array_param_view_escape.den");
    let err2 = check_probe_b_case(&dir.0, fixed_arr_src, false);
    assert!(
        err2.contains("borrows `arr`, which is freed when `bad` returns"),
        "expected fixed-array param borrow escape, got:\n{err2}"
    );
}

#[test]
fn containers_hold_views_all_six_kinds_run_under_san() {
    let cases = [
        (
            "list",
            include_str!("../../../../tests/run/207_container_list_holds_views.den"),
            "10:30:70:ab:cd",
        ),
        (
            "array",
            include_str!("../../../../tests/run/208_container_array_holds_views.den"),
            "1:4:2:3",
        ),
        (
            "option",
            include_str!("../../../../tests/run/209_container_option_holds_views.den"),
            "20:99",
        ),
        (
            "result",
            include_str!("../../../../tests/run/210_container_result_holds_views.den"),
            "20:30",
        ),
        (
            "enum",
            include_str!("../../../../tests/run/211_container_enum_holds_views.den"),
            "5:6",
        ),
        (
            "view_struct",
            include_str!("../../../../tests/run/212_container_view_struct_local_and_return.den"),
            "7:8:2",
        ),
    ];
    for (tag, src, expected) in cases {
        let dir = TempDir::new(&format!("containers_views_{tag}"));
        assert_eq!(
            crate::common::compile_and_run_sanitized(&dir.0, src, false),
            expected,
            "container kind `{tag}` output mismatch"
        );
    }
}

#[test]
fn oq26_oom_error_follows_calls_and_builder_streams_under_san() {
    let dir = TempDir::new("oq26_oom_error");
    let dep_dir = dir.0.join("dep");
    let app_dir = dir.0.join("app");
    fs::create_dir_all(dep_dir.join("src")).expect("mkdir dep/src");
    fs::create_dir_all(app_dir.join("src")).expect("mkdir app/src");
    fs::write(
        dep_dir.join("package.toml"),
        "[package]\nname = \"dep\"\nversion = \"0.1.0\"\n",
    )
    .expect("write dep toml");
    fs::write(
        dep_dir.join("src/dep.den"),
        "pub fn make_items() -> [..]int {\n    mut xs := [..]int{}\n    xs.push(1)\n    return xs\n}\n",
    )
    .expect("write dep.den");
    fs::write(
        app_dir.join("package.toml"),
        "[package]\nname = \"app\"\nversion = \"0.1.0\"\n[deps]\ndep = { path = \"../dep\" }\n[checks]\noom = \"error\"\n",
    )
    .expect("write app toml");

    // 1. `strings.join` and plain `b.write` refused; `strings.join` points to `strings.Builder`.
    let err_join = check_probe_b_case(
        &app_dir,
        "use std.strings\nfn main() {\n    parts := [\"a\", \"b\"]\n    print(strings.join(parts[..], \",\"))\n}\n",
        false,
    );
    assert!(
        err_join.contains("`strings.join` may stop on out-of-memory")
            && err_join.contains("strings.Builder")
            && err_join.contains("try_write")
            && !err_join.contains("try_join"),
        "unexpected strings.join diagnostic:\n{err_join}"
    );

    let err_write = check_probe_b_case(
        &app_dir,
        "use std.strings\nfn main() {\n    mut b := strings.Builder{}\n    b.write(\"a\")\n    print(b.finish())\n}\n",
        false,
    );
    assert!(
        err_write.contains("`.write(...)` stops on out-of-memory")
            && err_write.contains("`.try_write(...)?`"),
        "unexpected b.write diagnostic:\n{err_write}"
    );

    // 2. Same-package helper pushing is refused ONCE (at its `push`, not again at each call).
    let err_helper = check_probe_b_case(
        &app_dir,
        "fn add_one(mut xs: [..]int) {\n    xs.push(1)\n}\nfn main() {\n    mut xs := [..]int{}\n    add_one(mut xs)\n    add_one(mut xs)\n    print(\"{xs.len}\")\n}\n",
        false,
    );
    assert_eq!(
        err_helper.matches("out-of-memory").count(),
        1,
        "expected exactly one OOM error at helper's push:\n{err_helper}"
    );

    // 3. Dependency user function & `path.join` get plain message, never an invented `try_` name.
    let err_dep = check_probe_b_case(
        &app_dir,
        "use dep\nuse std.path\nfn main() {\n    xs := dep.make_items()\n    p := path.join(\"a\", \"b\")\n    print(\"{xs.len}:{p}\")\n}\n",
        false,
    );
    assert!(
        err_dep.contains("`dep.make_items` may stop on out-of-memory")
            && !err_dep.contains("try_make_items")
            && err_dep.contains("`path.join` may stop on out-of-memory")
            && !err_dep.contains("try_join"),
        "unexpected dep/path.join diagnostic:\n{err_dep}"
    );

    verify_oq26_ok_package_under_san(&app_dir, &dir.0);
}

fn verify_oq26_ok_package_under_san(app_dir: &std::path::Path, work_dir: &std::path::Path) {
    let ok_src = "\
use std.mem
use std.strings

fn add_one(mut xs: [..]int) -> Result[void, AllocError] {
    xs.try_push(1)?
    return Ok()
}

fn build_under_limit(n: int) -> Result[string, AllocError] {
    lim := mem.Limit.new(40)
    mut s := \"\"
    with Alloc = lim.alloc() {
        mut b := strings.Builder.try_with_cap(32)?
        before := lim.used()
        b.try_write(\"x={n}\")?
        if lim.used() != before {
            panic(\"unexpected extra allocation during builder try_write\")
        }
        mut out := \"\"
        with Alloc = mem.none {
            out = b.finish()
        }
        s = out.try_clone_in(mem.heap)?
    }
    return Ok(s)
}

fn main() -> Result[void, _] {
    mut xs := [..]int{}
    add_one(mut xs)?
    s := build_under_limit(42)?
    tiny := mem.Limit.new(8)
    mut hit_oom := false
    with Alloc = tiny.alloc() {
        mut b2 := strings.Builder{}
        switch b2.try_write(\"01234567890123456789={xs.len}\") {
            case Ok(): panic(\"expected OOM\")
            case Err(_): hit_oom = true
        }
    }
    if !hit_oom {
        panic(\"expected OOM error from builder try_write\")
    }
    print(\"{xs.len}:{s}\")
    return Ok()
}
";
    check_probe_b_case(app_dir, ok_src, true);
    let (_, run_ok, san_ok) =
        crate::common::build_emit_and_run_san(&app_dir.join("src/main.den"), work_dir, "oq26_ok");
    assert_eq!(String::from_utf8_lossy(&run_ok.stdout).trim(), "1:x=42");
    assert_eq!(String::from_utf8_lossy(&san_ok.stdout).trim(), "1:x=42");
}

const STD_NON_ALLOC_PACKAGE_SRC: &str = r#"
use std.mem
use std.math
use std.path
use std.strings
use std.utf8

enum CheckFail {
    Mismatch
}

fn check_strings_non_alloc() -> Result[void, CheckFail] {
    with Alloc = mem.none {
        s := "  alpha,beta,alpha  "
        if s.is_empty() || !"".is_empty() {
            return Err(CheckFail.Mismatch)
        }
        trimmed := s.trim()
        if trimmed != "alpha,beta,alpha" || !trimmed.starts_with("alpha") || !trimmed.ends_with("alpha") {
            return Err(CheckFail.Mismatch)
        }
        if !trimmed.contains("beta") || trimmed.trim_prefix("alpha,") != "beta,alpha" || trimmed.trim_suffix(",alpha") != "alpha,beta" {
            return Err(CheckFail.Mismatch)
        }

        switch trimmed.index_of("beta") {
        case Some(idx):
            if idx != 6 || trimmed.len < 4 || idx > trimmed.len - 4 {
                return Err(CheckFail.Mismatch)
            }
            if trimmed[idx..idx + 4] != "beta" {
                return Err(CheckFail.Mismatch)
            }
        case None:
            return Err(CheckFail.Mismatch)
        }

        switch trimmed.last_index_of("alpha") {
        case Some(idx):
            if idx != 11 {
                return Err(CheckFail.Mismatch)
            }
        case None:
            return Err(CheckFail.Mismatch)
        }

        switch trimmed.split_once(",") {
        case Some(pair):
            if pair.before != "alpha" || pair.after != "beta,alpha" {
                return Err(CheckFail.Mismatch)
            }
        case None:
            return Err(CheckFail.Mismatch)
        }

        mut split_count := 0
        mut split_bytes := 0
        for part in trimmed.split(",") {
            split_count = math.sat_add(split_count, 1)
            split_bytes = math.sat_add(split_bytes, part.len)
        }
        if split_count != 3 || split_bytes != 14 {
            return Err(CheckFail.Mismatch)
        }

        mut line_count := 0
        for line in "one\ntwo\r\nthree\n".lines() {
            if line_count == 0 && line != "one" {
                return Err(CheckFail.Mismatch)
            }
            if line_count == 1 && line != "two" {
                return Err(CheckFail.Mismatch)
            }
            if line_count == 2 && line != "three" {
                return Err(CheckFail.Mismatch)
            }
            line_count = math.sat_add(line_count, 1)
        }
        if line_count != 3 {
            return Err(CheckFail.Mismatch)
        }

        switch strings.parse_int("-12345") {
        case Ok(v):
            if v != -12345 {
                return Err(CheckFail.Mismatch)
            }
        case Err(_):
            return Err(CheckFail.Mismatch)
        }
        switch strings.parse_int("not_a_number") {
        case Ok(_):
            return Err(CheckFail.Mismatch)
        case Err(_):
        }

        mut empty_b := strings.Builder{}
        if empty_b.len() != 0 || !empty_b.is_empty() || empty_b.str() != "" {
            return Err(CheckFail.Mismatch)
        }
        empty_b.clear()
        done := empty_b.finish()
        if done != "" {
            return Err(CheckFail.Mismatch)
        }
        return Ok()
    }
}

fn check_path_non_alloc() -> Result[void, CheckFail] {
    with Alloc = mem.none {
        p := path.of("/usr/local/bin/archive.tar.gz")
        if p.str() != "/usr/local/bin/archive.tar.gz" || p.name() != "archive.tar.gz" {
            return Err(CheckFail.Mismatch)
        }
        if p.stem() != "archive.tar" || p.ext() != "gz" || p.parent().str() != "/usr/local/bin" {
            return Err(CheckFail.Mismatch)
        }

        mut parts_count := 0
        mut last_ok := false
        for part in p.parts() {
            if parts_count == 3 {
                last_ok = part == "archive.tar.gz"
            }
            parts_count = math.sat_add(parts_count, 1)
        }
        if parts_count != 4 || !last_ok {
            return Err(CheckFail.Mismatch)
        }

        dot := path.of(".gitignore")
        if dot.stem() != ".gitignore" || dot.ext() != "" {
            return Err(CheckFail.Mismatch)
        }
        return Ok()
    }
}

fn check_utf8_non_alloc() -> Result[void, CheckFail] {
    with Alloc = mem.none {
        good := []u8("hi café 😀")
        switch utf8.validate(good) {
        case Ok():
        case Err(_):
            return Err(CheckFail.Mismatch)
        }

        switch good.utf8() {
        case Ok(s):
            if s != "hi café 😀" {
                return Err(CheckFail.Mismatch)
            }
        case Err(_):
            return Err(CheckFail.Mismatch)
        }
        if good.raw_str() != "hi café 😀" {
            return Err(CheckFail.Mismatch)
        }

        switch utf8.decode(good) {
        case Ok(Some(d)):
            if d.code != u32(104) || d.len != 1 {
                return Err(CheckFail.Mismatch)
            }
        case Ok(None):
            return Err(CheckFail.Mismatch)
        case Err(_):
            return Err(CheckFail.Mismatch)
        }

        mut count := 0
        mut last_cp := u32(0)
        for cp in utf8.runes(good) {
            count = math.sat_add(count, 1)
            last_cp = cp
        }
        if count != 9 || last_cp != u32(0x1f600) {
            return Err(CheckFail.Mismatch)
        }

        bad_arr := [u8(0x61), u8(0xff), u8(0x62)]
        bad := bad_arr[..]
        switch utf8.validate(bad) {
        case Ok():
            return Err(CheckFail.Mismatch)
        case Err(e):
            if e.offset() != 1 {
                return Err(CheckFail.Mismatch)
            }
        }
        return Ok()
    }
}

test "non-allocating strings, path, and utf8 under Alloc = mem.none" {
    check_strings_non_alloc()?
    check_path_non_alloc()?
    check_utf8_non_alloc()?
}

fn main() -> Result[u8, CheckFail] {
    check_strings_non_alloc()?
    check_path_non_alloc()?
    check_utf8_non_alloc()?
    print("non-alloc-ok")
    return Ok(u8(0))
}
"#;

#[test]
fn std_non_allocating_strings_path_utf8_in_alloc_none_package() {
    let dir = TempDir::new("std_non_alloc_pkg");
    let pkg = dir.0.join("non_alloc_check");
    fs::create_dir_all(pkg.join("src")).expect("mkdir src");
    fs::write(
        pkg.join("package.toml"),
        "[package]\nname = \"non_alloc_check\"\nversion = \"0.1.0\"\n\n[checks]\nunproved = \"error\"\n",
    )
    .expect("write package.toml");
    fs::write(pkg.join("src/main.den"), STD_NON_ALLOC_PACKAGE_SRC).expect("write src/main.den");

    let test_out = crate::common::denim_cmd()
        .args(["test", pkg.to_str().unwrap()])
        .output()
        .expect("denim test");
    assert!(
        test_out.status.success(),
        "denim test failed:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&test_out.stdout),
        String::from_utf8_lossy(&test_out.stderr)
    );

    let (_, run, san_run) =
        crate::common::build_emit_and_run_san(&pkg.join("src/main.den"), &dir.0, "std_non_alloc");
    assert!(
        run.status.success(),
        "run failed:\n{}",
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), "non-alloc-ok");
    assert!(
        san_run.status.success(),
        "san run failed:\n{}",
        String::from_utf8_lossy(&san_run.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&san_run.stdout).trim(),
        "non-alloc-ok"
    );
}

#[test]
fn view_struct_mut_binding_lends_origin_readonly() {
    let dir = temp_dir("view_struct_mut_readonly");
    let ok_path = dir.join("ok.den");
    fs::write(
        &ok_path,
        r#"struct Lexer {
    src: []u8
    pos: int in 0..=src.len

    fn new(src: []u8) -> Lexer {
        return Lexer{src: src, pos: 0}
    }

    fn bump(mut self) -> u8 {
        if self.pos >= self.src.len {
            return 0
        }
        b := self.src[self.pos]
        self.pos = self.pos + 1
        return b
    }
}

fn scan(src: []u8) -> int {
    mut lx := Lexer.new(src)
    mut sum := 0
    for lx.pos < src.len {
        sum += int(lx.bump())
    }
    return sum
}

fn main() {
    data := [u8(10), 20, 30]
    print("{scan(data)}")
}
"#,
    )
    .expect("write ok.den");

    let (_, run, san_run) =
        crate::common::build_emit_and_run_san(&ok_path, dir.path(), "view_struct_mut_ok");
    assert!(
        run.status.success(),
        "run failed:\n{}",
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), "60");
    assert!(
        san_run.status.success(),
        "san run failed:\n{}",
        String::from_utf8_lossy(&san_run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&san_run.stdout).trim(), "60");

    // Mutating the origin while the view struct is still live must still be rejected.
    let bad_mutate_origin = dir.join("bad_mutate_origin.den");
    fs::write(
        &bad_mutate_origin,
        r#"struct Lexer {
    src: []u8
    pos: int in 0..=src.len

    fn new(src: []u8) -> Lexer {
        return Lexer{src: src, pos: 0}
    }

    fn bump(mut self) -> u8 {
        if self.pos >= self.src.len {
            return 0
        }
        b := self.src[self.pos]
        self.pos = self.pos + 1
        return b
    }
}

fn main() {
    mut data := [..]u8{10, 20}
    mut lx := Lexer.new(data)
    data.push(30)
    print("{lx.bump()}")
}
"#,
    )
    .expect("write bad_mutate_origin.den");
    let out1 = denim_cmd()
        .args(["check", bad_mutate_origin.to_str().unwrap()])
        .output()
        .expect("check bad_mutate_origin");
    assert!(
        !out1.status.success(),
        "expected mutating origin while view struct lives to be rejected"
    );

    // Writing through a view struct's read-only view field must be rejected even on a `mut` binding.
    let bad_write_field = dir.join("bad_write_field.den");
    fs::write(
        &bad_write_field,
        r#"struct Lexer {
    src: []u8
    pos: int in 0..=src.len
}

fn main() {
    mut data := [u8(10), 20]
    mut lx := Lexer{src: data[..], pos: 0}
    lx.src[0] = 99
    print("{lx.src[0]}")
}
"#,
    )
    .expect("write bad_write_field.den");
    let out2 = denim_cmd()
        .args(["check", bad_write_field.to_str().unwrap()])
        .output()
        .expect("check bad_write_field");
    let stderr2 = String::from_utf8_lossy(&out2.stderr);
    assert!(
        !out2.status.success() && stderr2.contains("cannot write through a read-only view"),
        "expected read-only view write error, got:\n{stderr2}"
    );
}

#[test]
fn view_struct_mut_binding_rejects_field_writes_and_allows_if_mut_rebind() {
    let dir = temp_dir("view_struct_mut_edges");

    // Passing a view struct's read-only view field as `mut []u8`, iterating `for mut`,
    // and mutating `self.src[0]` inside a `mut self` method must all be rejected.
    for (name, body) in [
        (
            "bad_pass_mut_field.den",
            r#"struct Lexer { src: []u8 }
fn touch(mut s: []u8) { s[0] = 1 }
fn main() {
    mut data := [u8(10), 20]
    mut lx := Lexer{src: data[..]}
    touch(mut lx.src)
}
"#,
        ),
        (
            "bad_for_mut_field.den",
            r#"struct Lexer { src: []u8 }
fn main() {
    mut data := [u8(10), 20]
    mut lx := Lexer{src: data[..]}
    for mut b in lx.src { b = 1 }
}
"#,
        ),
        (
            "bad_method_write_field.den",
            r#"struct Lexer {
    src: []u8

    fn clobber(mut self) {
        if self.src.len > 0 { self.src[0] = 99 }
    }
}
fn main() {
    mut data := [u8(10), 20]
    mut lx := Lexer{src: data[..]}
    lx.clobber()
}
"#,
        ),
    ] {
        let p = dir.join(name);
        fs::write(&p, body).expect("write reject case");
        let out = denim_cmd()
            .args(["check", p.to_str().unwrap()])
            .output()
            .expect("check reject case");
        assert!(
            !out.status.success(),
            "expected {name} to be rejected, but it succeeded"
        );
    }

    // `if mut lx := ...` also lends its origin read-only, and rebinding `lx.src = other[..]` works.
    let if_mut_path = dir.join("if_mut_rebind.den");
    fs::write(
        &if_mut_path,
        r#"struct Lexer {
    src: []u8
    pos: int in 0..=src.len

    fn maybe(src: []u8) -> Option[Lexer] {
        if src.len == 0 {
            return None
        }
        return Lexer{src: src, pos: 0}
    }

    fn bump(mut self) -> u8 {
        if self.pos >= self.src.len {
            return 0
        }
        b := self.src[self.pos]
        self.pos = self.pos + 1
        return b
    }
}

fn scan_opt(src: []u8, other: []u8) -> int {
    mut total := 0
    if mut lx := Lexer.maybe(src) {
        for lx.pos < src.len {
            total += int(lx.bump())
        }
        lx.src = other
        lx.pos = 0
        for lx.pos < other.len {
            total += int(lx.bump())
        }
    }
    return total
}

fn main() {
    a := [u8(10), 20]
    b := [u8(3), 4]
    print("{scan_opt(a, b)}")
}
"#,
    )
    .expect("write if_mut_rebind.den");
    let (_, run_opt, san_opt) =
        crate::common::build_emit_and_run_san(&if_mut_path, dir.path(), "if_mut_rebind");
    assert!(
        run_opt.status.success() && san_opt.status.success(),
        "if_mut_rebind failed:\n{}\n{}",
        String::from_utf8_lossy(&run_opt.stderr),
        String::from_utf8_lossy(&san_opt.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&san_opt.stdout).trim(), "37");
}

#[test]
fn std_mem_endian_oom_error_and_unproved_error_under_san() {
    let dir = TempDir::new("std_mem_endian_oom");
    let pkg = dir.0.join("endian_oom");
    fs::create_dir_all(pkg.join("src")).expect("mkdir src");
    fs::write(
        pkg.join("package.toml"),
        "[package]\nname = \"endian_oom\"\nversion = \"0.1.0\"\n\n[checks]\nunproved = \"error\"\noom = \"error\"\n",
    )
    .expect("write package.toml");

    // 1. `mem.append_*` is rejected under `oom = "error"`.
    let err_append = check_probe_b_case(
        &pkg,
        "use std.mem\nfn main() {\n    mut buf := [..]u8{}\n    mem.append_u16_be(mut buf, 0x0102)\n    print(\"{buf.len}\")\n}\n",
        false,
    );
    assert!(
        err_append.contains("out-of-memory"),
        "expected OOM error for mem.append_u16_be under oom = \"error\", got:\n{err_append}"
    );

    // 2. `mem.try_append_*`, `mem.read_*`, and `mem.write_*` pass `unproved = "error"` + `oom = "error"`
    //    and run cleanly under ASan/UBSan + `-DDENIM_CHECK_LEAKS`.
    let ok_src = r#"
use std.mem

enum CheckFail {
    Mismatch
}

fn encode_all(mut dst: [..]u8) -> Result[void, AllocError] {
    mem.try_append_u16_be(mut dst, 0x0102)?
    mem.try_append_u16_le(mut dst, 0x0102)?
    mem.try_append_u32_be(mut dst, 0x01020304)?
    mem.try_append_u32_le(mut dst, 0x01020304)?
    mem.try_append_u64_be(mut dst, 0x0102030405060708)?
    mem.try_append_u64_le(mut dst, u64.MAX)?
    return
}

fn main() -> Result[void, _] {
    mut out := [..]u8{}
    encode_all(mut out)?
    if out.len != 28 {
        return Err(CheckFail.Mismatch)
    }

    with Alloc = mem.none {
        a := mem.read_u16_be(out, 0)
        b := mem.read_u16_le(out, 2)
        c := mem.read_u32_be(out, 4)
        d := mem.read_u32_le(out, 8)
        e := mem.read_u64_be(out, 12)
        f := mem.read_u64_le(out, 20)
        if a != 0x0102 || b != 0x0102 || c != 0x01020304 || d != 0x01020304 || e != 0x0102030405060708 || f != u64.MAX {
            return Err(CheckFail.Mismatch)
        }
        mut scratch := [8]u8{}
        mem.write_u64_be(mut scratch, 0, 0x1122334455667788)
        if mem.read_u64_be(scratch, 0) != 0x1122334455667788 {
            return Err(CheckFail.Mismatch)
        }
    }

    lim := mem.Limit.new(0)
    mut oom_hit := false
    mut untouched := false
    with Alloc = lim.alloc() {
        mut tiny := [..]u8{}
        oom_hit = mem.try_append_u64_le(mut tiny, 0x0102030405060708).is_err()
        untouched = tiny.len == 0
    }
    if !oom_hit || !untouched {
        return Err(CheckFail.Mismatch)
    }
    print("endian-oom-ok")
    return
}
"#;
    check_probe_b_case(&pkg, ok_src, true);
    let (_, run_ok, san_ok) =
        crate::common::build_emit_and_run_san(&pkg.join("src/main.den"), &dir.0, "endian_oom_ok");
    assert!(
        run_ok.status.success() && san_ok.status.success(),
        "endian_oom_ok failed:\n{}\n{}",
        String::from_utf8_lossy(&run_ok.stderr),
        String::from_utf8_lossy(&san_ok.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&san_ok.stdout).trim(),
        "endian-oom-ok"
    );
}

#[test]
fn root_q6_failed_state_block_alloc() {
    let dir = TempDir::new("root_q6_oom");
    let src_path = dir.0.join("main.den");
    let c_path = dir.0.join("prog.c");
    let bin_path = dir.0.join("prog");
    let san_bin = dir.0.join("prog_san");

    let src = r#"
use std.mem

struct TrackedBump {
    label: string
    buf: [4096]u8
    used: int

    unsafe fn allocate(mut self, parent: Alloc, len: int > 0, align: int > 0) -> Option[RawMutPtr[u8]] {
        _ := parent
        a := if align > 16 then align else 16
        rem := self.used % a
        off := if rem == 0 then self.used else self.used + (a - rem)
        if off < 0 || off > 4096 || len > 4096 - off {
            return None
        }
        self.used = off + len
        unsafe {
            return RawMutPtr(self.buf[0]).add(off)
        }
    }

    unsafe fn resize(mut self, parent: Alloc, p: RawMutPtr[u8], old: int > 0, new: int > 0, align: int > 0) -> Option[RawMutPtr[u8]] {
        if new <= old { return p }
        return self.allocate(parent, new, align)
    }

    unsafe fn free(mut self, parent: Alloc, p: RawMutPtr[u8], len: int > 0, align: int > 0) {
        _ := parent
        _ := p
        _ := len
        _ := align
    }

    fn drop(mut self) {
        print("drop:{self.label}")
    }
}

fn main() {
    tag := "oom-{1}"
    mut b := mem.Root[TrackedBump].new(TrackedBump{label: own tag})
    mut st_none := false
    unsafe {
        st_none = switch b.state() {
            case None: true
            case Some(_): false
        }
    }
    st_mut_none := switch b.state_mut() {
        case None: true
        case Some(_): false
    }
    mut list_oom := false
    mut ref_oom := false
    with Alloc = b.alloc() {
        mut xs := [..]int{}
        list_oom = switch xs.try_push(1) {
            case Err(.OutOfMemory): true
            case Ok(): false
        }
        ref_oom = switch ref.try_new(99) {
            case Err(.OutOfMemory): true
            case Ok(_): false
        }
    }
    print("state_none={st_none}")
    print("state_mut_none={st_mut_none}")
    print("list_oom={list_oom}")
    print("ref_oom={ref_oom}")
}
"#;
    fs::write(&src_path, src).expect("write main.den");

    let build_out = Command::new(env!("CARGO_BIN_EXE_denim"))
        .args([
            "build",
            "--debug",
            "--emit-c",
            c_path.to_str().unwrap(),
            "-o",
            bin_path.to_str().unwrap(),
            src_path.to_str().unwrap(),
        ])
        .output()
        .expect("run denim build");
    assert!(
        build_out.status.success(),
        "denim build failed:\n{}",
        String::from_utf8_lossy(&build_out.stderr)
    );

    let c_src = fs::read_to_string(&c_path).expect("read prog.c");
    let needle = "void *p = malloc(n == 0 ? 1 : n);";
    assert!(c_src.contains(needle), "expected denim_rt_alloc in prog.c");
    let patched = c_src.replacen(
        needle,
        "void *p = (n >= 2048u) ? NULL : malloc(n == 0 ? 1 : n);",
        1,
    );
    fs::write(&c_path, patched).expect("write patched prog.c");

    let cc_out = Command::new("clang")
        .args([
            "-std=c11",
            "-O0",
            "-g",
            "-fsanitize=address,undefined",
            "-fno-omit-frame-pointer",
            "-DDENIM_CHECK_LEAKS",
            c_path.to_str().unwrap(),
            "-o",
            san_bin.to_str().unwrap(),
        ])
        .output()
        .expect("run clang");
    assert!(
        cc_out.status.success(),
        "clang failed:\n{}",
        String::from_utf8_lossy(&cc_out.stderr)
    );

    let run_out = Command::new(&san_bin).output().expect("run prog_san");
    assert!(
        run_out.status.success(),
        "prog_san failed (status {:?}):\nstdout:\n{}\nstderr:\n{}",
        run_out.status.code(),
        String::from_utf8_lossy(&run_out.stdout),
        String::from_utf8_lossy(&run_out.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&run_out.stdout).trim(),
        "drop:oom-1\nstate_none=true\nstate_mut_none=true\nlist_oom=true\nref_oom=true"
    );
}

#[test]
fn oom_error_lets_no_system_result_through() {
    let dir = TempDir::new("oom_system_results");
    let pkg = dir.0.join("strict");
    fs::create_dir_all(pkg.join("src")).expect("mkdir strict");
    fs::write(
        pkg.join("package.toml"),
        "[package]\nname = \"strict\"\nversion = \"0.1.0\"\n\n[checks]\noom = \"error\"\n",
    )
    .expect("write package.toml");
    fs::write(
        pkg.join("src/main.den"),
        "use std.fs\nuse std.os\n\nfn main() {\n    a := os.cwd()\n    b := os.vars()\n    c := fs.temp_dir()\n    print(\"{a.len} {b.len} {c.len}\")\n}\n",
    )
    .expect("write main.den");
    let out = crate::common::denim_cmd()
        .args(["check", pkg.to_str().unwrap()])
        .output()
        .expect("denim check strict");
    let err = String::from_utf8_lossy(&out.stderr);
    for call in ["`os.cwd`", "`os.vars`", "`fs.temp_dir`"] {
        assert!(
            !out.status.success() && err.contains(&format!("{call} may stop on out-of-memory")),
            "{err}"
        );
    }
}
