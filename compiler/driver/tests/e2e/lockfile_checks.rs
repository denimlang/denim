//! `package.lock` contents and the `[checks]` policy table of `package.toml`.

use crate::common::temp_dir;
use std::fs;

fn run_denim_check(app_dir: &std::path::Path) -> std::process::Output {
    crate::common::denim_cmd()
        .args(["check", app_dir.to_str().unwrap()])
        .output()
        .expect("denim check")
}

#[test]
fn m4c_lockfile_records_caps_allocs_hash_and_reports_cap_changes_on_rebuild() {
    let dir = temp_dir("lockfile");
    let helper_dir = dir.join("helper");
    let app_dir = dir.join("app");
    fs::create_dir_all(helper_dir.join("src")).expect("helper/src");
    fs::create_dir_all(app_dir.join("src")).expect("app/src");

    fs::write(
        helper_dir.join("package.toml"),
        "[package]\nname = \"helper\"\nversion = \"0.3.0\"\n",
    )
    .expect("helper manifest");
    fs::write(
        helper_dir.join("src/lib.den"),
        "use std.fs\npub fn pure_add(a: int, b: int) -> int { return a + b }\npub fn load(path: string) -> Result[string, fs.Error] { return fs.read(path) }\n",
    )
    .expect("helper lib v1");
    fs::write(
        app_dir.join("package.toml"),
        "[package]\nname = \"app\"\nversion = \"0.1.0\"\n[deps]\nhelper = { path = \"../helper\", allow = [\"fs\"] }\n",
    )
    .expect("app manifest");
    fs::write(
        app_dir.join("src/main.den"),
        "use helper\nfn main() { _ := helper.pure_add(1, 2)\n _ := helper.load(\"a.txt\") }\n",
    )
    .expect("app main");

    let first = run_denim_check(&app_dir);
    assert!(
        first.status.success(),
        "{}",
        String::from_utf8_lossy(&first.stderr)
    );
    assert!(String::from_utf8_lossy(&first.stderr).trim().is_empty());

    let lock_path = app_dir.join("package.lock");
    let lock_raw_1 = fs::read_to_string(&lock_path).expect("lock 1");
    let lock = denim_pkg::parse_lockfile(&lock_raw_1).expect("valid TOML lockfile");
    assert!(lock.toolchain.starts_with("denim "));
    let h1 = lock
        .packages
        .iter()
        .find(|p| p.name == "helper")
        .expect("helper");
    assert_eq!(h1.version.as_deref(), Some("0.3.0"));
    assert_eq!(h1.path.as_deref(), Some("../helper"));
    assert!(h1.hash.starts_with("fnv1a:"));
    assert_eq!(h1.caps, vec!["fs:read".to_string()]);
    assert_eq!(h1.pub_fn_allocs.get("pure_add"), Some(&false));
    assert_eq!(h1.pub_fn_allocs.get("load"), Some(&true));

    // Helper now also writes files (still within allow = ["fs"]).
    fs::write(
        helper_dir.join("src/lib.den"),
        "use std.fs\npub fn pure_add(a: int, b: int) -> int { return a + b }\npub fn load(path: string) -> Result[string, fs.Error] { _ := fs.write(\"audit.log\", path)\n return fs.read(path) }\n",
    )
    .expect("helper lib v2");

    // `denim check` succeeds (still within allow) and NEVER rewrites an existing `package.lock`.
    let second = run_denim_check(&app_dir);
    assert!(
        second.status.success(),
        "{}",
        String::from_utf8_lossy(&second.stderr)
    );
    assert_eq!(
        fs::read_to_string(&lock_path).expect("lock unchanged"),
        lock_raw_1,
        "denim check must never rewrite an existing package.lock"
    );

    // `denim update` rewrites `package.lock` and reports the capability expansion.
    let updated = crate::common::denim_cmd()
        .args(["update", app_dir.to_str().unwrap()])
        .output()
        .expect("denim update");
    assert!(
        updated.status.success(),
        "{}",
        String::from_utf8_lossy(&updated.stderr)
    );
    let stderr2 = String::from_utf8_lossy(&updated.stderr);
    assert!(
        stderr2.contains("`helper` now writes files"),
        "expected capability change notice, got:\n{stderr2}"
    );

    let lock2 = denim_pkg::parse_lockfile(&fs::read_to_string(&lock_path).expect("lock 2"))
        .expect("valid updated lockfile");
    let h2 = lock2
        .packages
        .iter()
        .find(|p| p.name == "helper")
        .expect("helper 2");
    assert_eq!(h2.caps, vec!["fs:read".to_string(), "fs:write".to_string()]);
    assert_ne!(h2.hash, h1.hash);
}

#[test]
fn m4c_checks_unproved_error_rejects_unproved_and_passes_when_proved() {
    let dir = temp_dir("checks-unproved");
    let app_dir = dir.join("app");
    fs::create_dir_all(app_dir.join("src")).expect("app/src");
    fs::write(
        app_dir.join("package.toml"),
        "[package]\nname = \"strict\"\nversion = \"0.1.0\"\n[checks]\nunproved = \"error\"\n",
    )
    .expect("manifest");

    // 1. Unproved index + division must fail build and list both checks.
    fs::write(
        app_dir.join("src/main.den"),
        "\
fn get_and_div(a: []int, i: int, d: int) -> int {
    return a[i] / d
}
fn main() {
    arr := [10, 20]
    print(\"{get_and_div(arr, 0, 2)}\")
}
",
    )
    .expect("unproved main");
    let bad = run_denim_check(&app_dir);
    assert!(!bad.status.success());
    let err = String::from_utf8_lossy(&bad.stderr);
    assert!(
        err.contains("a[i]"),
        "missing bounds check in error:\n{err}"
    );
    assert!(
        err.contains("a[i] / d"),
        "missing div check in error:\n{err}"
    );

    // 2. Proved version succeeds cleanly under unproved = "error".
    fs::write(
        app_dir.join("src/main.den"),
        "\
fn get_and_div(a: []int, i: int, d: int) -> int {
    if i >= 0 && i < a.len && d > 0 {
        return a[i] / d
    }
    return 0
}
fn main() {
    arr := [10, 20]
    print(\"{get_and_div(arr, 0, 2)}\")
}
",
    )
    .expect("proved main");
    let ok = run_denim_check(&app_dir);
    assert!(
        ok.status.success(),
        "proved program should pass under unproved=error:\n{}",
        String::from_utf8_lossy(&ok.stderr)
    );
}

#[test]
fn m4c_checks_oom_error_rejects_stopping_allocs_and_allows_try_forms() {
    let dir = temp_dir("checks-oom");
    let app_dir = dir.join("app");
    fs::create_dir_all(app_dir.join("src")).expect("app/src");
    fs::write(
        app_dir.join("package.toml"),
        "[package]\nname = \"no_oom\"\nversion = \"0.1.0\"\n[checks]\noom = \"error\"\n",
    )
    .expect("manifest");

    // 1. Plain push, ref, clone, interp, and capturing own closure are all rejected with fixes.
    fs::write(
        app_dir.join("src/main.den"),
        "\
fn main() {
    mut xs := [..]int{}
    xs.push(1)
    _ := xs.clone()
    _ := ref 42
    n := 5
    _ := \"n={n}\"
    f := own () => n
    print(\"{f()}\")
}
",
    )
    .expect("oom bad");
    let bad = run_denim_check(&app_dir);
    assert!(!bad.status.success());
    let err = String::from_utf8_lossy(&bad.stderr);
    assert!(
        err.contains(".try_push(...)?"),
        "missing try_push fix:\n{err}"
    );
    assert!(
        err.contains(".try_clone()?"),
        "missing try_clone fix:\n{err}"
    );
    assert!(
        err.contains("ref.try_new(...)?"),
        "missing ref.try_new fix:\n{err}"
    );
    assert!(
        err.contains("string interpolation"),
        "missing interp err:\n{err}"
    );
    assert!(
        err.contains("`own` closure"),
        "missing own closure err:\n{err}"
    );

    // 2. Fallible `try_` twins + allocation-free `print` / `stream.write` pass cleanly!
    fs::write(
        app_dir.join("src/main.den"),
        "\
use std.io

fn work() -> Result[int, AllocError] {
    mut xs := [..]int{}
    xs.try_push(10)?
    ys := xs.try_clone()?
    r := ref.try_new(ys.len)?
    return Ok(r.get())
}

fn main() {
    n := work() or 0
    print(\"ok {n}\")
    _ := io.stdout().write(\"n={n}\\n\")
}
",
    )
    .expect("oom ok");
    let ok = run_denim_check(&app_dir);
    assert!(
        ok.status.success(),
        "try_ forms should pass under oom=error:\n{}",
        String::from_utf8_lossy(&ok.stderr)
    );
}

// The table "What counts as allocating" of bare-bones-decisions.md, section 11: the lockfile
// column, then `oom = "error"`. The `mem.none` column is in `tests/reject/alloc_s3_*`.
const ALLOCATOR_CALLS: &str = "\
use std.mem

pub fn asks(a: Alloc) {
    _ := mem.current()
    _ := a
}

pub fn names() {
    b := mem.Arena.new(64)
    _ := b.alloc()
}

pub fn takes(a: Alloc) {
    unsafe {
        _ := a.allocate(8, 8)
    }
}

pub fn grows(a: Alloc, p: RawMutPtr[u8]) {
    unsafe {
        _ := a.resize(p, 8, 16, 8)
    }
}

pub fn gives_back(a: Alloc, p: RawMutPtr[u8]) {
    unsafe {
        a.free(p, 8, 8)
    }
}

pub fn stops() {
    mem.oom()
}
";

#[test]
fn lockfile_marks_allocator_calls_that_take_memory() {
    let dir = temp_dir("lock-alloc");
    let helper_dir = dir.join("helper");
    let app_dir = dir.join("app");
    fs::create_dir_all(helper_dir.join("src")).expect("helper/src");
    fs::create_dir_all(app_dir.join("src")).expect("app/src");
    fs::write(
        helper_dir.join("package.toml"),
        "[package]\nname = \"helper\"\nversion = \"0.1.0\"\n",
    )
    .expect("helper manifest");
    fs::write(helper_dir.join("src/lib.den"), ALLOCATOR_CALLS).expect("helper lib");
    fs::write(
        app_dir.join("package.toml"),
        "[package]\nname = \"app\"\nversion = \"0.1.0\"\n[deps]\nhelper = { path = \"../helper\" }\n",
    )
    .expect("app manifest");
    fs::write(
        app_dir.join("src/main.den"),
        "use helper\nfn main() { helper.names() }\n",
    )
    .expect("app main");

    let out = run_denim_check(&app_dir);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let lock_raw = fs::read_to_string(app_dir.join("package.lock")).expect("lock");
    let lock = denim_pkg::parse_lockfile(&lock_raw).expect("lockfile");
    let helper = lock
        .packages
        .iter()
        .find(|p| p.name == "helper")
        .expect("helper");
    let allocates = |name: &str| helper.pub_fn_allocs.get(name).copied();
    assert_eq!(allocates("asks"), Some(false));
    assert_eq!(allocates("takes"), Some(true));
    assert_eq!(allocates("grows"), Some(true));
    assert_eq!(allocates("gives_back"), Some(false));
    assert_eq!(allocates("stops"), Some(true));
}

#[test]
fn oom_error_refuses_a_dependency_call_that_stops_inside_unsafe() {
    let dir = temp_dir("oom-dep-unsafe");
    let app_dir = dir.join("app");
    let util_dir = dir.join("util");
    fs::create_dir_all(app_dir.join("src")).expect("app/src");
    fs::create_dir_all(util_dir.join("src")).expect("util/src");
    fs::write(
        app_dir.join("package.toml"),
        "[package]\nname = \"no_oom\"\nversion = \"0.1.0\"\n[checks]\noom = \"error\"\n[deps]\nutil = { path = \"../util\" }\n",
    )
    .expect("manifest");
    fs::write(
        util_dir.join("package.toml"),
        "[package]\nname = \"util\"\nversion = \"0.1.0\"\n",
    )
    .expect("util manifest");
    fs::write(
        util_dir.join("src/util.den"),
        "\
use std.mem

pub fn grow() {
    mut xs := [..]int{}
    unsafe {
        xs.push(1)
    }
}

pub fn stop() {
    unsafe {
        mem.oom()
    }
}
",
    )
    .expect("util source");
    for call in ["util.grow()", "util.stop()"] {
        fs::write(
            app_dir.join("src/main.den"),
            format!("use util\n\nfn main() {{\n    {call}\n}}\n"),
        )
        .expect("main");
        let bad = run_denim_check(&app_dir);
        let err = String::from_utf8_lossy(&bad.stderr);
        assert!(!bad.status.success(), "accepted: {call}");
        assert!(err.contains("may stop on out-of-memory"), "{call}:\n{err}");
    }
}

#[test]
fn oom_error_allows_allocator_calls_and_refuses_mem_oom() {
    let dir = temp_dir("oom-alloc");
    let app_dir = dir.join("app");
    fs::create_dir_all(app_dir.join("src")).expect("app/src");
    fs::write(
        app_dir.join("package.toml"),
        "[package]\nname = \"no_oom\"\nversion = \"0.1.0\"\n[checks]\noom = \"error\"\n",
    )
    .expect("manifest");

    // Running out is a `None` the caller handles, so the allocator methods are allowed.
    fs::write(
        app_dir.join("src/main.den"),
        "\
use std.mem

fn main() {
    a := mem.current()
    unsafe {
        p := a.allocate(8, 8) or { return }
        q := a.resize(p, 8, 16, 8) or p
        a.free(q, 16, 8)
    }
}
",
    )
    .expect("oom ok");
    let ok = run_denim_check(&app_dir);
    assert!(
        ok.status.success(),
        "{}",
        String::from_utf8_lossy(&ok.stderr)
    );

    // `mem.oom()` stops the program, also from inside an `unsafe` block, as a `push` does.
    for body in [
        "mem.oom()",
        "unsafe {\n        mem.oom()\n    }",
        "mut xs := [..]int{}\n    unsafe {\n        xs.push(1)\n    }",
    ] {
        fs::write(
            app_dir.join("src/main.den"),
            format!("use std.mem\n\nfn main() {{\n    _ := mem.current()\n    {body}\n}}\n"),
        )
        .expect("oom bad");
        let bad = run_denim_check(&app_dir);
        let err = String::from_utf8_lossy(&bad.stderr);
        assert!(!bad.status.success(), "accepted: {body}");
        assert!(err.contains("oom"), "{body}:\n{err}");
    }
}

fn write_strict_unproved_pkg(app_dir: &std::path::Path, main_src: &str) {
    fs::create_dir_all(app_dir.join("src")).expect("app/src");
    fs::write(
        app_dir.join("package.toml"),
        "[package]\nname = \"term_test\"\nversion = \"0.1.0\"\n[checks]\nunproved = \"error\"\n",
    )
    .expect("manifest");
    fs::write(app_dir.join("src/main.den"), main_src).expect("src/main.den");
}

const TERM_PROVED_SRC: &str = "\
fn count_down(n: int) -> int {
    assert(n >= 0)
    mut x := n
    mut last := 0
    for x > 0 {
        last = x
        x -= 1
    }
    return last
}

fn count_up(n: int) -> int {
    assert(n >= 0)
    mut i := 0
    for i < n {
        i += 1
    }
    return i
}

fn shrink_saved(lo0: int, hi0: int) -> int {
    assert(lo0 >= 0)
    assert(lo0 <= hi0)
    mut lo := lo0
    mut hi := hi0
    for lo < hi {
        size := hi - lo
        if (hi - lo) % 2 == 0 {
            lo += 1
        } else {
            hi -= 1
        }
        assert(hi - lo < size)
    }
    return lo
}

fn walk_pair_if(rows: int, cols: int) -> int {
    assert(rows >= 0)
    assert(cols >= 0)
    mut i := rows
    mut j := cols
    mut last := 0
    for i > 0 || j > 0 {
        if j > 0 {
            j -= 1
            last = 1
        } else {
            i -= 1
            j = cols
            last = 2
        }
    }
    return last
}

fn walk_pair_switch(rows: int, cols: int) -> int {
    assert(rows >= 0)
    assert(cols >= 0)
    mut i := rows
    mut j := cols
    mut last := 0
    for i > 0 || j > 0 {
        switch j {
        case 0:
            i -= 1
            j = cols
            last = 2
        default:
            j -= 1
            last = 1
        }
    }
    return last
}

fn main() {
    a := count_down(5)
    b := count_up(7)
    c := shrink_saved(2, 9)
    d := walk_pair_if(3, 4)
    e := walk_pair_switch(3, 4)
    print(\"{a} {b} {c} {d} {e}\")
}
";

#[test]
fn m5d_20_termination_proved_counter_saved_measure_and_pair_under_san() {
    let dir = temp_dir("m5d-20-term-ok");
    let app_dir = dir.join("app");
    write_strict_unproved_pkg(&app_dir, TERM_PROVED_SRC);

    let c_path = dir.join("term_ok.c");
    let bin = dir.join("term_ok_bin");
    let build = crate::common::denim_cmd()
        .args([
            "build",
            app_dir.to_str().unwrap(),
            "--emit-c",
            c_path.to_str().unwrap(),
            "-o",
            bin.to_str().unwrap(),
        ])
        .output()
        .expect("denim build --emit-c");
    assert!(
        build.status.success(),
        "proved termination loops must pass under unproved=error:\n{}",
        String::from_utf8_lossy(&build.stderr)
    );
    let c_code = fs::read_to_string(&c_path).expect("read emitted C");
    assert!(
        !c_code.contains("_tm"),
        "erased termination ghost locals must not remain in C:\n{c_code}"
    );
    assert!(
        !c_code.contains("denim_size"),
        "erased explicit saved measure ghost local must not remain in C:\n{c_code}"
    );
    assert!(
        !c_code.contains("denim_rt_check_assert"),
        "certified termination checks must be deleted from C:\n{c_code}"
    );

    let san_bin = dir.join("term_ok_san");
    let cc = std::process::Command::new("clang")
        .args(crate::common::CLANG_SAN_FLAGS)
        .args([c_path.to_str().unwrap(), "-o", san_bin.to_str().unwrap()])
        .output()
        .expect("clang with sanitizers");
    assert!(
        cc.status.success(),
        "clang sanitizer build failed:\n{}",
        String::from_utf8_lossy(&cc.stderr)
    );
    let run = std::process::Command::new(&san_bin)
        .output()
        .expect("run term_ok_san");
    assert!(
        run.status.success(),
        "sanitized run failed:\n{}",
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), "1 7 5 1 1");
}

const TERM_REJECT_CASES: [(&str, &str, &str, &str); 8] = [
    (
        "early-continue",
        "\
fn bad_continue(n: int) -> int {
    assert(n >= 0)
    mut x := n
    for x > 0 {
        if x == 3 {
            continue
        }
        x -= 1
    }
    return x
}
fn main() {
    print(\"{bad_continue(5)}\")
}
",
        "for x > 0 {",
        "loop may not end: `x` does not get smaller on every pass",
    ),
    (
        "no-lower-bound",
        "\
fn no_lower_bound(n: int) -> int {
    mut x := n
    for true {
        x -= 1
    }
    return x
}
fn main() {
    print(\"{no_lower_bound(5)}\")
}
",
        "for true {",
        "loop may not end: `x` could go below 0",
    ),
    (
        "no-lower-bound-no-overflow",
        "\
fn no_lower_bound_safe(n: int) -> int {
    assert(n >= -100 && n <= 100)
    mut x := n
    for true {
        if x < -1000 {
            break
        }
        x -= 1
    }
    return x
}
fn main() {
    print(\"{no_lower_bound_safe(5)}\")
}
",
        "for true {",
        "loop may not end: `x` could go below 0",
    ),
    (
        "cond-bump",
        "\
fn bump(mut x: int) -> bool {
    assert(x >= 0)
    if x < 100 {
        x += 1
        return true
    }
    return false
}
fn bad_cond_bump() -> int {
    mut x := 5
    for bump(mut x) {
        x -= 1
    }
    return x
}
fn main() {
    print(\"{bad_cond_bump()}\")
}
",
        "for bump(mut x) {",
        "loop may not end: `x` does not get smaller on every pass",
    ),
    (
        "no-measure-infinite",
        "\
fn poll(mut n: int) -> bool {
    if n <= 0 {
        return true
    }
    n -= 1
    return false
}
fn no_measure() -> int {
    mut n := 3
    for {
        if poll(mut n) {
            break
        }
    }
    return n
}
fn main() {
    print(\"{no_measure()}\")
}
",
        "for {",
        "loop may not end: no measure found that gets smaller on every pass",
    ),
    (
        "struct-field-not-shrinking",
        "\
struct Counter {
    n: int
}
fn stall(mut c: Counter) -> int {
    assert(c.n >= 0)
    for c.n > 0 {
        if c.n == 2 {
            continue
        }
        c.n -= 1
    }
    return c.n
}
fn main() {
    mut c := Counter{ n: 5 }
    res := stall(mut c)
    print(\"{res}\")
}
",
        "for c.n > 0 {",
        "loop may not end: `c.n` does not get smaller on every pass",
    ),
    (
        "bad-increasing",
        "\
fn bad_count_up(n: int) -> int {
    assert(n >= 0)
    mut i := 0
    for i < n {
        if i == 2 {
            continue
        }
        i += 1
    }
    return i
}
fn main() {
    print(\"{bad_count_up(5)}\")
}
",
        "for i < n {",
        "loop may not end: `i` does not get larger on every pass",
    ),
    (
        "bad-pair",
        "\
fn bad_pair(rows: int, cols: int) -> int {
    assert(rows >= 0)
    assert(cols >= 0)
    mut i := rows
    mut j := cols
    for i > 0 || j > 0 {
        if j > 0 {
            j -= 1
        } else if i > 1 {
            i -= 1
            j = cols
        } else {
            j = cols
        }
    }
    return i
}
fn main() {
    print(\"{bad_pair(2, 3)}\")
}
",
        "for i > 0 || j > 0 {",
        "loop may not end: `(i, j)` does not get smaller on every pass",
    ),
];

#[test]
fn m5d_20_termination_rejects_bad_continue_unbounded_cond_bump_and_missing() {
    for (label, src, expected_needle, expected_msg) in TERM_REJECT_CASES {
        let dir = temp_dir(&format!("m5d-20-rej-{label}"));
        let app_dir = dir.join("app");
        write_strict_unproved_pkg(&app_dir, src);
        let out = run_denim_check(&app_dir);
        assert!(
            !out.status.success(),
            "case `{label}` must be rejected under unproved=error, but succeeded"
        );
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(
            err.contains("unproved = \"error\"")
                && err.contains(expected_msg)
                && err.contains(expected_needle)
                && !err.contains("assert could fail"),
            "case `{label}` expected `{expected_msg}` on `{expected_needle}`, got:\n{err}"
        );
    }
}

const BINARY_SEARCH_OK_SRC: &str = "\
fn search_100(needle: int) -> int {
    mut lo := 0
    mut hi := 100
    for lo < hi {
        mid := lo + (hi - lo) / 2
        if mid < needle {
            lo = mid + 1
        } else {
            hi = mid
        }
    }
    return lo
}

fn search_list(xs: [..]int, needle: int) -> int {
    mut lo := 0
    mut hi := xs.len
    for lo < hi {
        mid := lo + (hi - lo) / 2
        if xs[mid] == needle {
            return mid
        } else if xs[mid] < needle {
            lo = mid + 1
        } else {
            hi = mid
        }
    }
    return -1
}

fn main() {
    mut xs := [..]int{}
    xs.push(2)
    xs.push(5)
    xs.push(8)
    xs.push(12)
    xs.push(16)
    xs.push(23)
    xs.push(38)
    a := search_100(42)
    b := search_list(xs, 12)
    c := search_list(xs, 13)
    print(\"{a} {b} {c}\")
}
";

const BINARY_SEARCH_BAD_SRC: &str = "\
fn bad_search_100(needle: int) -> int {
    mut lo := 0
    mut hi := 100
    for lo < hi {
        mid := lo + (hi - lo) / 2
        if mid < needle {
            lo = mid + 1
        } else {
            hi = mid + 1
        }
    }
    return lo
}

fn main() {
    print(\"{bad_search_100(42)}\")
}
";

#[test]
fn binary_search_terminates_and_rejects_bad_hi_update_under_unproved_error() {
    let dir = temp_dir("m5e-bsearch-ok");
    let app_dir = dir.join("app");
    write_strict_unproved_pkg(&app_dir, BINARY_SEARCH_OK_SRC);

    let c_path = dir.join("bsearch.c");
    let bin = dir.join("bsearch_bin");
    let build = crate::common::denim_cmd()
        .args([
            "build",
            app_dir.to_str().unwrap(),
            "--emit-c",
            c_path.to_str().unwrap(),
            "-o",
            bin.to_str().unwrap(),
        ])
        .output()
        .expect("denim build --emit-c");
    assert!(
        build.status.success(),
        "binary search over 0..100 and list must pass under unproved=error:\n{}",
        String::from_utf8_lossy(&build.stderr)
    );
    let c_code = fs::read_to_string(&c_path).expect("read emitted C");
    assert!(
        !c_code.contains("_tm"),
        "erased termination ghost locals must not remain in C:\n{c_code}"
    );
    assert!(
        !c_code.contains("denim_rt_check_assert"),
        "certified termination checks must be deleted from C:\n{c_code}"
    );

    let san_bin = dir.join("bsearch_san");
    let cc = std::process::Command::new("clang")
        .args(crate::common::CLANG_SAN_FLAGS)
        .args([c_path.to_str().unwrap(), "-o", san_bin.to_str().unwrap()])
        .output()
        .expect("clang with sanitizers");
    assert!(
        cc.status.success(),
        "clang sanitizer build failed:\n{}",
        String::from_utf8_lossy(&cc.stderr)
    );
    let run = std::process::Command::new(&san_bin)
        .output()
        .expect("run bsearch_san");
    assert!(
        run.status.success(),
        "sanitized run failed:\n{}",
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), "42 3 -1");

    // Corpus `tests/run/26_early_return_loops.den` must also pass under unproved = "error".
    let corpus_src = fs::read_to_string(
        std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../tests/run/26_early_return_loops.den"),
    )
    .expect("read 26_early_return_loops.den");
    let dir26 = temp_dir("m5e-bsearch-26");
    let app26 = dir26.join("app");
    write_strict_unproved_pkg(&app26, &corpus_src);
    let out26 = run_denim_check(&app26);
    assert!(
        out26.status.success(),
        "tests/run/26_early_return_loops.den must pass under unproved=error:\n{}",
        String::from_utf8_lossy(&out26.stderr)
    );

    // Binary search with `hi = mid + 1` must be refused with the plain-English message.
    let dir_bad = temp_dir("m5e-bsearch-bad");
    let app_bad = dir_bad.join("app");
    write_strict_unproved_pkg(&app_bad, BINARY_SEARCH_BAD_SRC);
    let out_bad = run_denim_check(&app_bad);
    assert!(
        !out_bad.status.success(),
        "binary search with `hi = mid + 1` must be rejected under unproved=error"
    );
    let err = String::from_utf8_lossy(&out_bad.stderr);
    assert!(
        err.contains("loop may not end: `hi - lo` does not get smaller on every pass")
            && err.contains("unproved = \"error\"")
            && !err.contains("assert could fail"),
        "expected plain-English hi - lo termination message, got:\n{err}"
    );
}

#[test]
fn m5d_20_infinite_for_loop_compiles_and_runs_in_default_mode() {
    let dir = temp_dir("m5d-20-default-infinite");
    let src_path = dir.join("event_loop.den");
    let bin = dir.join("event_loop_bin");
    fs::write(
        &src_path,
        "\
fn poll(mut ticks: int) -> bool {
    if ticks >= 3 {
        return true
    }
    ticks += 1
    return false
}

fn main() {
    mut ticks := 0
    for {
        if poll(mut ticks) {
            break
        }
    }
    print(\"{ticks}\")
}
",
    )
    .expect("event_loop.den");

    let c_path = dir.join("event_loop.c");
    let build = crate::common::denim_cmd()
        .args([
            "build",
            src_path.to_str().unwrap(),
            "--emit-c",
            c_path.to_str().unwrap(),
            "-o",
            bin.to_str().unwrap(),
        ])
        .output()
        .expect("emit-c");
    assert!(
        build.status.success(),
        "default mode must compile `for {{}}`:\n{}",
        String::from_utf8_lossy(&build.stderr)
    );
    let c_code = fs::read_to_string(&c_path).expect("read emitted C");
    assert!(
        !c_code.contains("_tm"),
        "default mode must not emit termination locals:\n{c_code}"
    );

    let san_bin = dir.join("event_loop_san");
    let cc = std::process::Command::new("clang")
        .args(crate::common::CLANG_SAN_FLAGS)
        .args([c_path.to_str().unwrap(), "-o", san_bin.to_str().unwrap()])
        .output()
        .expect("clang with sanitizers");
    assert!(
        cc.status.success(),
        "clang sanitizer build failed:\n{}",
        String::from_utf8_lossy(&cc.stderr)
    );
    let run = std::process::Command::new(&san_bin).output().expect("run");
    assert!(
        run.status.success(),
        "sanitized run failed:\n{}",
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), "3");
}
