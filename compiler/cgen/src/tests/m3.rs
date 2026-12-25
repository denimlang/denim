//! End-to-end C11 codegen tests for M3 ownership, drops, closures, `test assert`, and leak-checked corpus cases.

use std::fs;
use std::path::PathBuf;

use denim_mir::lower;
use denim_sema::{check, render_errors};

use crate::emit_c;

use super::{build_and_run_c_mode, clang_available, compile_m3_to_c};

#[test]
fn end_to_end_test_assert_erased_in_release_and_traps_in_test_build() {
    let src = "\
fn check_it(x: int) -> int {
    snap := x
    test assert(snap > 0)
    return x
}

fn main() {
    v := check_it(-5)
    print(\"{v}\")
}
";
    // Non-test build: `test assert` and ghost `snap` are erased, so it runs and prints `-5`.
    let c_release = compile_m3_to_c("test_assert_mode.den", src, false);
    if let Some(out) = build_and_run_c_mode("test-assert-release", &c_release, true) {
        assert!(
            out.status.success(),
            "non-test build should erase test assert:\n{}",
            String::from_utf8_lossy(&out.stderr)
        );
        assert_eq!(String::from_utf8_lossy(&out.stdout), "-5\n");
    }

    // Test build: `test assert` and ghost `snap` remain active, so `-5` traps!
    let c_test = compile_m3_to_c("test_assert_mode.den", src, true);
    if let Some(out) = build_and_run_c_mode("test-assert-testbuild", &c_test, true) {
        assert!(
            !out.status.success(),
            "test build should trap on failing test assert"
        );
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            stderr.contains("test_assert_mode.den:3: trap: assertion failed"),
            "unexpected stderr:\n{stderr}"
        );
    }
}

#[test]
fn end_to_end_m3_corpus_130_to_159_pass_with_asan_ubsan_and_leak_checks() {
    if !clang_available() {
        return;
    }
    let run_dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/run");
    let mut entries: Vec<PathBuf> = fs::read_dir(&run_dir)
        .expect("read tests/run")
        .filter_map(|e| e.ok().map(|e| e.path()))
        .filter(|p| {
            p.extension().and_then(|s| s.to_str()) == Some("den")
                && p.file_name()
                    .and_then(|s| s.to_str())
                    .and_then(|s| s.split('_').next())
                    .and_then(|n| n.parse::<u32>().ok())
                    .is_some_and(|n| (130..=159).contains(&n))
        })
        .collect();
    entries.sort();
    assert!(
        !entries.is_empty(),
        "expected M3 corpus tests 130_*.den..159_*.den in {}",
        run_dir.display()
    );

    for path in entries {
        run_m3_corpus_case(&path);
    }
}

fn run_m3_corpus_case(path: &std::path::Path) {
    let file_name = path
        .file_name()
        .and_then(|s| s.to_str())
        .expect("file name")
        .to_string();
    let src = fs::read_to_string(path).expect("read .den file");

    let mut expected_lines: Vec<String> = Vec::new();
    let mut trap_loc: Option<String> = None;
    let mut trap_contains: Vec<String> = Vec::new();
    for line in src.lines() {
        let trimmed = line.trim();
        if let Some(rest) = trimmed.strip_prefix("// expect: ") {
            expected_lines.push(rest.to_string());
        } else if let Some(rest) = trimmed.strip_prefix("// trap: ") {
            trap_loc = Some(rest.trim().to_string());
        } else if let Some(rest) = trimmed.strip_prefix("// trap-contains: ") {
            trap_contains.push(rest.trim().to_string());
        }
    }

    let c = compile_m3_to_c(&file_name, &src, false);
    let tag = file_name.trim_end_matches(".den");
    let out = build_and_run_c_mode(tag, &c, true).expect("clang");
    let stdout = String::from_utf8_lossy(&out.stdout);
    let stderr = String::from_utf8_lossy(&out.stderr);

    for marker in [
        "AddressSanitizer",
        "UndefinedBehaviorSanitizer",
        "runtime error:",
    ] {
        assert!(
            !stderr.contains(marker),
            "sanitizer error `{marker}` in `{file_name}`:\nstderr:\n{stderr}\nC:\n{c}"
        );
    }

    if let Some(loc) = trap_loc {
        assert!(
            !out.status.success(),
            "expected trap in `{file_name}`, but exited 0\nstdout:\n{stdout}\nC:\n{c}"
        );
        assert!(
            stderr.contains(&loc),
            "trap stderr for `{file_name}` did not contain `{loc}`:\n{stderr}"
        );
        for sub in &trap_contains {
            assert!(
                stderr.contains(sub),
                "trap stderr for `{file_name}` did not contain `{sub}`:\n{stderr}"
            );
        }
    } else {
        assert!(
            out.status.success(),
            "`{file_name}` failed with {:?}\nstderr:\n{stderr}\nC:\n{c}",
            out.status.code()
        );
        let mut expected = expected_lines.join("\n");
        if !expected.is_empty() {
            expected.push('\n');
        }
        assert_eq!(
            stdout, expected,
            "stdout mismatch in `{file_name}`\nC:\n{c}"
        );
    }
}

#[test]
fn end_to_end_m3_for_mut_with_mut_and_mutating_closure_codegen_zero_leaks() {
    // Exercises `for mut` on `[..]int`, `with mut` on `[..]int`, and mutating-capture borrowing
    // closures directly through `sema -> mir -> prove -> lower -> cgen` with `-DDENIM_CHECK_LEAKS`.
    let src = "\
fn run_each(xs: []int, f: mut fn(int)) {
    for x in xs {
        f(x)
    }
}

fn main() {
    mut xs := [..]int{}
    xs.push(1)
    xs.push(2)
    xs.push(3)

    for mut v in xs {
        v *= 10
    }

    with mut m := xs {
        m[0] += 5
    }

    mut total := 0
    run_each(xs, mut x => {
        total += x
    })

    print(\"xs={xs[0]},{xs[1]},{xs[2]} total={total}\")
}
";
    let checked = check(src);
    assert!(
        checked.errors.is_empty(),
        "unexpected sema errors:\n{}",
        render_errors("mut_loans.den", src, &checked.errors)
    );
    let mut mir = lower("mut_loans.den", src, &checked.module);
    denim_lower::insert_drops(&mut mir);
    let (_, cert) = denim_prove::prove_module_with_cert(&mut mir);
    let report = denim_certify::certify_module(&mut mir, &cert);
    assert_eq!(
        report.rejected_checks, 0,
        "certify rejected checks: {:?}",
        report.rejections
    );
    denim_lower::lower_module(
        &mut mir,
        denim_lower::LowerOptions {
            is_test_build: false,
            ..denim_lower::LowerOptions::default()
        },
    );
    let c = emit_c(&mir);
    let Some(out) = build_and_run_c_mode("m3-mut-loans", &c, true) else {
        return;
    };
    assert!(
        out.status.success(),
        "program failed:\nstderr: {}\nC:\n{c}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&out.stdout),
        "xs=15,20,30 total=65\n"
    );
}

#[test]
fn end_to_end_move_struct_with_list_in_option_in_array_zero_leaks() {
    let src = "\
struct Bag {
    items: [2]Option[[..]int]
}

fn consume(own b: Bag) -> int {
    return switch b.items[0] {
        case Some(xs): xs[0] + xs[1]
        case None: -1
    }
}

fn main() {
    mut xs := [..]int{}
    xs.push(10)
    xs.push(32)
    b := Bag{ items: [Some(own xs), None] }
    got := consume(own b)
    print(\"{got}\")
}
";
    let checked = check(src);
    assert!(
        checked.errors.is_empty(),
        "unexpected sema errors:\n{}",
        render_errors("bag_move.den", src, &checked.errors)
    );
    let mut mir = lower("bag_move.den", src, &checked.module);
    denim_lower::insert_drops(&mut mir);
    let check_errs = denim_check::check_module(src, &mut mir);
    assert!(check_errs.is_empty(), "check errors: {check_errs:?}");
    let (_, cert) = denim_prove::prove_module_with_cert(&mut mir);
    let report = denim_certify::certify_module(&mut mir, &cert);
    assert_eq!(
        report.rejected_checks, 0,
        "certify rejected checks: {:?}",
        report.rejections
    );
    denim_lower::lower_module(
        &mut mir,
        denim_lower::LowerOptions {
            is_test_build: false,
            ..denim_lower::LowerOptions::default()
        },
    );
    let c = emit_c(&mir);
    let Some(out) = build_and_run_c_mode("m3-bag-move", &c, true) else {
        return;
    };
    assert!(
        out.status.success(),
        "program failed:\nstderr: {}\nC:\n{c}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&out.stdout), "42\n");
}

#[test]
fn borrowing_and_mut_closures_have_zero_heap_allocations_or_drops() {
    let src = "\
fn apply(x: int, f: fn(int) -> int) -> int {
    return f(x)
}

fn run_twice(f: mut fn(int)) {
    f(3)
    f(7)
}

fn main() {
    base := 10
    scale := 2
    add_scaled := (x: int) => x * scale + base
    a := apply(5, add_scaled)

    mut acc := 0
    mut step := 1
    run_twice(mut (d: int) => {
        acc += d * step
        step += 1
    })

    // Inline borrowing closure inside a loop
    mut sum := 0
    for i in 0..4 {
        sum += apply(i, (v: int) => v + base)
    }

    print(\"a={a} acc={acc} step={step} sum={sum}\")
}
";
    let c = compile_m3_to_c("stack_closures.den", src, false);
    assert!(
        !c.contains("denim_rt_alloc"),
        "borrowing/mut closures must not allocate on the heap:\n{c}"
    );
    assert!(
        !c.contains("denim_rt_drop_env_"),
        "borrowing/mut closures must not emit env drop helpers:\n{c}"
    );
    assert!(
        !c.contains("denim_rt_drop_fn_"),
        "non-escaping borrowing closures must not emit fn drop helpers:\n{c}"
    );
    let Some(out) = build_and_run_c_mode("stack-closures", &c, true) else {
        return;
    };
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "program failed:\nstderr: {stderr}\nC:\n{c}"
    );
    assert_eq!(
        String::from_utf8_lossy(&out.stdout),
        "a=20 acc=17 step=3 sum=46\n"
    );
}

#[test]
fn list_literal_writes_directly_to_heap_without_stack_array_copy() {
    let src = "\
fn make(n: int) -> [..]int {
    return [..]int{n, n + 1, 7, 8}
}

fn main() {
    xs := make(5)
    print(\"{xs[0]} {xs[1]} {xs[2]} {xs[3]}\")
}
";
    let c = compile_m3_to_c("list_lit_direct.den", src, false);
    assert!(
        c.contains("denim_rt_list_alloc_int"),
        "expected single-alloc helper in C:\n{c}"
    );
    assert!(
        !c.contains("denim_rt_arr_"),
        "list literal must not construct an intermediate stack array:\n{c}"
    );
    assert!(
        !c.contains("denim_rt_list_lit_"),
        "list literal must not copy through a list_lit helper:\n{c}"
    );
    let Some(out) = build_and_run_c_mode("list-lit-direct", &c, true) else {
        return;
    };
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        out.status.success(),
        "program failed:\nstderr: {stderr}\nC:\n{c}"
    );
    assert_eq!(String::from_utf8_lossy(&out.stdout), "5 6 7 8\n");
}
