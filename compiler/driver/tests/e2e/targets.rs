//! `targets` in `package.toml`: which `target.os` branches are checked, what can be built,
//! and which packages can depend on which.

use crate::c_ffi::{assert_ok, write_tree};
use crate::common::{clang_available, denim_cmd};
use std::path::Path;
use std::process::Output;

/// The system the tests run on and one they do not, as `targets` and `os.Kind` name them.
const HOST: (&str, &str) = if cfg!(target_os = "windows") {
    ("windows", "Windows")
} else if cfg!(target_os = "macos") {
    ("macos", "MacOs")
} else {
    ("linux", "Linux")
};
const OTHER: (&str, &str) = if cfg!(target_os = "windows") {
    ("linux", "Linux")
} else {
    ("windows", "Windows")
};

fn check(dir: &Path) -> Output {
    denim_cmd()
        .current_dir(dir)
        .args(["check"])
        .output()
        .expect("run denim")
}

fn assert_check_fails(dir: &Path, expected: &str) {
    let out = check(dir);
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(!out.status.success(), "expected failure with `{expected}`");
    assert!(
        stderr.contains(expected),
        "expected `{expected}`, got:\n{stderr}"
    );
}

fn assert_fails(dir: &Path, args: &[&str], expected: &str) {
    let out = denim_cmd()
        .current_dir(dir)
        .args(args)
        .output()
        .expect("run denim");
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(
        !out.status.success(),
        "`denim {}` succeeded",
        args.join(" ")
    );
    assert!(
        stderr.contains(expected),
        "expected `{expected}`, got:\n{stderr}"
    );
}

fn manifest(name: &str, targets: &str, rest: &str) -> String {
    let line = if targets.is_empty() {
        String::new()
    } else {
        format!("targets = [{targets}]\n")
    };
    format!("[package]\nname = \"{name}\"\nversion = \"0.1.0\"\n{line}{rest}")
}

/// A program whose branches for `OTHER` hold a type error, a missing name and an index no
/// proof covers, in every position a branch can take.
fn program_with_broken_other_branches() -> String {
    let (host, other) = (HOST.1, OTHER.1);
    format!(
        r#"use std.os

fn statements(xs: []int, i: int) -> int {{
    if target.os == .{other} {{
        wrong := 1 + "text"
        missing_on_this_system(wrong)
        return xs[i]
    }}
    mut total := 0
    for n in 0..2 {{
        switch target.os {{
        case .{other}:
            total += xs[n + i]
        default:
            total += n
        }}
    }}
    return total
}}

fn kept[T](own x: T) -> T {{
    elsewhere := target.os == .{other}
    if elsewhere {{
        x.no_such_method()
    }}
    unsafe {{
        if target.os == .{other} {{
            no_such_unsafe_call()
        }}
    }}
    return x
}}

fn values() -> int {{
    a := if target.os == .{other} then no_such_function() else 1
    b := if target.os != .{other} then 2 else "text"
    c := switch target.os {{
    case .{other}:
        nothing_here
    case .{host}:
        3
    default:
        4
    }}
    return a + b + c
}}

fn main() {{
    xs := [1, 2]
    print("{{statements(xs[..], 0)}} {{values()}} {{kept(7)}}")
}}
"#
    )
}

#[test]
fn branches_for_unlisted_systems_are_neither_checked_nor_emitted() {
    let strict = "\n[checks]\nunproved = \"error\"\n";
    let main = program_with_broken_other_branches();
    let listed = format!("\"{}\"", HOST.0);
    let dir = write_tree(
        "targets_branches",
        &[
            ("listed/package.toml", &manifest("listed", &listed, strict)),
            ("listed/src/main.den", &main),
            ("all/package.toml", &manifest("all", "", strict)),
            ("all/src/main.den", &main),
        ],
    );

    assert_check_fails(&dir.path().join("all"), "no_such_function");

    let app = dir.path().join("listed");
    assert_ok(&app, &["check"]);
    if !clang_available() {
        return;
    }
    assert_eq!(assert_ok(&app, &["run", "--quiet"]), "1 6 7\n");
}

#[test]
fn a_branch_no_system_reaches_is_still_an_error() {
    let main = format!(
        "use std.os\nfn main() {{\n    if target.os == .{0} && target.os != .{0} {{\n        print(\"never\")\n    }}\n}}\n",
        OTHER.1
    );
    let listed = format!("\"{}\"", HOST.0);
    let dir = write_tree(
        "targets_impossible",
        &[
            ("app/package.toml", &manifest("app", &listed, "")),
            ("app/src/main.den", &main),
        ],
    );
    assert_check_fails(&dir.path().join("app"), "never be true");
}

#[test]
fn building_for_an_unlisted_target_names_the_list() {
    let main = "fn main() {\n    print(\"hi\")\n}\ntest \"t\" {\n    assert(true)\n}\n";
    let other = format!("\"{}\"", OTHER.0);
    let dir = write_tree(
        "targets_build",
        &[
            ("app/package.toml", &manifest("app", &other, "")),
            ("app/src/main.den", main),
            (
                "cpu/package.toml",
                &manifest("cpu", "\"linux\", \"arm64\"", ""),
            ),
            ("cpu/src/main.den", main),
        ],
    );
    let app = dir.path().join("app");
    assert_ok(&app, &["check"]);
    let expected = format!(
        "cannot build for `{}`: `[package].targets` is [\"{}\"]",
        HOST.0, OTHER.0
    );
    for command in ["build", "run", "test"] {
        assert_fails(&app, &[command], &expected);
    }

    let cpu = dir.path().join("cpu");
    assert_fails(
        &cpu,
        &["build", "--target", "linux-x86_64"],
        "cannot build for `x86_64`: `[package].targets` is [\"linux\", \"arm64\"]",
    );
    assert_fails(
        &cpu,
        &["build", "--target", "windows-arm64"],
        "cannot build for `windows`",
    );

    if !clang_available() {
        return;
    }
    let host_cpu = if cfg!(target_arch = "aarch64") {
        "arm64"
    } else {
        "x86_64"
    };
    let listed = format!("\"{}\", \"{host_cpu}\"", HOST.0);
    let own = write_tree(
        "targets_build_listed",
        &[
            ("app/package.toml", &manifest("app", &listed, "")),
            ("app/src/main.den", main),
        ],
    );
    assert_eq!(
        assert_ok(&own.path().join("app"), &["run", "--quiet"]),
        "hi\n"
    );
}

#[test]
fn an_unknown_target_names_the_allowed_ones() {
    let dir = write_tree(
        "targets_unknown",
        &[
            ("app/package.toml", &manifest("app", "\"freebsd\"", "")),
            ("app/src/main.den", "fn main() {}\n"),
        ],
    );
    let app = dir.path().join("app");
    assert_check_fails(&app, "unsupported target `freebsd`");
    assert_check_fails(
        &app,
        "\"windows\", \"macos\", \"linux\", \"x86_64\", \"arm64\" and \"64-bit\"",
    );
}

#[test]
fn a_dependency_supports_every_target_of_its_parent() {
    let listed = format!("\"{}\"", HOST.0);
    let both = format!("\"{}\", \"{}\"", HOST.0, OTHER.0);
    let dep = "\n[deps]\nlib = { path = \"../lib\" }\n";
    let test_dep = "\n[test-deps]\nlib = { path = \"../lib\" }\n";
    let lib = "pub fn one() -> int {\n    return 1\n}\n";
    let main = "use lib\nfn main() {\n    print(\"{lib.one()}\")\n}\n";
    let dir = write_tree(
        "targets_deps",
        &[
            ("lib/package.toml", &manifest("lib", &listed, "")),
            ("lib/src/lib.den", lib),
            ("narrow/package.toml", &manifest("narrow", &listed, dep)),
            ("narrow/src/main.den", main),
            ("wide/package.toml", &manifest("wide", &both, dep)),
            ("wide/src/main.den", main),
            ("any/package.toml", &manifest("any", "", dep)),
            ("any/src/main.den", main),
            ("tests/package.toml", &manifest("tests", &both, test_dep)),
            ("tests/src/main.den", "fn main() {}\n"),
        ],
    );
    assert_ok(&dir.path().join("narrow"), &["check"]);
    let missing = format!("package supports `{}`, which dependency `lib`", OTHER.0);
    assert_check_fails(&dir.path().join("wide"), &missing);
    assert_check_fails(&dir.path().join("tests"), &missing);
    assert_check_fails(&dir.path().join("any"), "which dependency `lib`");
}

#[test]
fn a_dependency_is_checked_against_its_own_list() {
    let listed = format!("\"{}\"", HOST.0);
    let lib = format!(
        "use std.os\npub fn one() -> int {{\n    if target.os == .{} {{\n        return no_such_function()\n    }}\n    return 1\n}}\n",
        OTHER.1
    );
    let dir = write_tree(
        "targets_dep_own_list",
        &[
            ("lib/package.toml", &manifest("lib", "", "")),
            ("lib/src/lib.den", &lib),
            (
                "app/package.toml",
                &manifest("app", &listed, "\n[deps]\nlib = { path = \"../lib\" }\n"),
            ),
            (
                "app/src/main.den",
                "use lib\nfn main() {\n    print(\"{lib.one()}\")\n}\n",
            ),
        ],
    );
    assert_check_fails(&dir.path().join("app"), "no_such_function");
}

#[test]
fn a_list_of_cpus_only_is_a_list_of_64_bit_targets() {
    let main = "fn main() {\n    big := 5_000_000_000\n    print(\"{big}\")\n}\n";
    let dir = write_tree(
        "targets_cpu_width",
        &[
            (
                "cpus/package.toml",
                &manifest("cpus", "\"x86_64\", \"arm64\"", ""),
            ),
            ("cpus/src/main.den", main),
            ("system/package.toml", &manifest("system", "\"linux\"", "")),
            ("system/src/main.den", main),
        ],
    );
    assert_ok(&dir.path().join("cpus"), &["check"]);
    assert_check_fails(&dir.path().join("system"), "5_000_000_000");
}
