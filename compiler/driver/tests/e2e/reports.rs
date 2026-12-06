//! `proto report` and prover output: golden reports, excerpts, rule and fix wording.

use crate::common;
use crate::common::temp_dir;
use std::fs;
use std::process::Command;

// spec: CNT-10
#[test]
fn golden_report_s13_full_short_and_single_location() {
    common::install_e2e_spec_tag_panic_hook();
    let dir = std::env::temp_dir().join(format!(
        "proto-driver-report-golden-s13-{}",
        std::process::id()
    ));
    fs::create_dir_all(&dir).expect("create temp dir");

    // Canonical s13.pk example from contracts.md §5 point 6.
    let s13_path = dir.join("s13.pk");
    let s13_src = "\
fn get(xs: []int, i: int) -> int {
    if i <= xs.len {
        return xs[i]
    }
    return 0
}
fn main() {
    a := [1, 2, 3]
    _ := get(a, 1)
}
";
    fs::write(&s13_path, s13_src).expect("write s13.pk");

    let full = Command::new(env!("CARGO_BIN_EXE_proto"))
        .current_dir(&dir)
        .args(["report", "s13.pk"])
        .output()
        .expect("invoke proto report s13.pk");
    assert!(
        full.status.success(),
        "{}",
        String::from_utf8_lossy(&full.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&full.stdout),
        "\
s13.pk:3:16  in get: index could be negative, or equal to length
    3 │ return xs[i]
      │        ─────

      known    i <= xs.len (line 2)
      missing  i >= 0, and i < xs.len

  hint: guard with `if i >= 0 && i < xs.len { ... }`

s13.pk: 1 check, 0 proved, 1 runs at runtime
"
    );

    let short = Command::new(env!("CARGO_BIN_EXE_proto"))
        .current_dir(&dir)
        .args(["report", "--short", "s13.pk"])
        .output()
        .expect("invoke proto report --short s13.pk");
    assert!(
        short.status.success(),
        "{}",
        String::from_utf8_lossy(&short.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&short.stdout),
        "\
s13.pk: 1 check, 0 proved, 1 runs at runtime

  fn get
    3:16  xs[i]   index could be negative, or equal to length

details: proto report s13.pk:3:16
"
    );

    let single = Command::new(env!("CARGO_BIN_EXE_proto"))
        .current_dir(&dir)
        .args(["report", "s13.pk:3:16"])
        .output()
        .expect("invoke proto report s13.pk:3:16");
    assert!(
        single.status.success(),
        "{}",
        String::from_utf8_lossy(&single.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&single.stdout),
        "\
s13.pk:3:16  in get: index could be negative, or equal to length
    3 │ return xs[i]
      │        ─────

      known    i <= xs.len (line 2)
      missing  i >= 0, and i < xs.len

  hint: guard with `if i >= 0 && i < xs.len { ... }`
"
    );

    let _ = fs::remove_dir_all(&dir);
}

// spec: CNT-10
#[test]
fn golden_report_multi_check_plurals_and_omitted_fix() {
    common::install_e2e_spec_tag_panic_hook();
    let dir = std::env::temp_dir().join(format!(
        "proto-driver-report-golden-multi-{}",
        std::process::id()
    ));
    fs::create_dir_all(&dir).expect("create temp dir");

    // Multi-check file: plurals (`3 checks`, `3 run at runtime`), multi-fn `--short` grouping,
    // and omitting `fix:` when no obvious single fix exists (unbounded `a + b` overflow).
    let multi_path = dir.join("multi.pk");
    let multi_src = "\
fn add(a: int, b: int) -> int {
    return a + b
}

fn div(a: int, b: int) -> int {
    return a / b
}

fn main() {
    _ := add(1, 2)
    _ := div(10, 2)
}
";
    fs::write(&multi_path, multi_src).expect("write multi.pk");

    let multi_full = Command::new(env!("CARGO_BIN_EXE_proto"))
        .current_dir(&dir)
        .args(["report", "multi.pk"])
        .output()
        .expect("invoke proto report multi.pk");
    assert!(
        multi_full.status.success(),
        "{}",
        String::from_utf8_lossy(&multi_full.stderr)
    );
    let multi_full_out = String::from_utf8_lossy(&multi_full.stdout);
    assert!(
        multi_full_out.ends_with("multi.pk: 3 checks, 0 proved, 3 run at runtime\n"),
        "expected plural summary:\n{multi_full_out}"
    );
    assert!(
        multi_full_out.contains("  hint: guard with `if b != 0 { ... }`"),
        "expected obvious fix for div-by-zero:\n{multi_full_out}"
    );

    // Single-check on `a + b` (line 2:14) must omit `= fix:` (no single obvious fix).
    let multi_short = Command::new(env!("CARGO_BIN_EXE_proto"))
        .current_dir(&dir)
        .args(["report", "--short", "multi.pk"])
        .output()
        .expect("invoke proto report --short multi.pk");
    assert!(
        multi_short.status.success(),
        "{}",
        String::from_utf8_lossy(&multi_short.stderr)
    );
    let multi_short_out = String::from_utf8_lossy(&multi_short.stdout);
    assert!(
        multi_short_out.contains("\n  fn add\n")
            && multi_short_out.contains("\n  fn div\n")
            && multi_short_out.contains("\ndetails: proto report multi.pk:2:"),
        "unexpected multi --short output:\n{multi_short_out}"
    );

    let add_loc = multi_short_out
        .lines()
        .find_map(|l| l.strip_prefix("details: proto report "))
        .expect("details line in --short output");
    let add_single = Command::new(env!("CARGO_BIN_EXE_proto"))
        .current_dir(&dir)
        .args(["report", add_loc])
        .output()
        .expect("invoke proto report multi.pk:2:col");
    assert!(
        add_single.status.success(),
        "{}",
        String::from_utf8_lossy(&add_single.stderr)
    );
    let add_single_out = String::from_utf8_lossy(&add_single.stdout);
    assert!(
        add_single_out.contains("multi.pk:2:12  in add: could overflow int")
            && add_single_out.contains("      missing  a + b fits in int")
            && !add_single_out.contains("fix │")
            && !add_single_out.contains("  hint:"),
        "unbounded overflow should omit fix:\n{add_single_out}"
    );

    let _ = fs::remove_dir_all(&dir);
}

// spec: CNT-10
#[test]
fn golden_report_never_shows_compiler_temp_names() {
    common::install_e2e_spec_tag_panic_hook();
    let dir = std::env::temp_dir().join(format!(
        "proto-driver-report-no-temp-{}",
        std::process::id()
    ));
    fs::create_dir_all(&dir).expect("create temp dir");

    let path = dir.join("loop_idx.pk");
    let src = "\
fn main() {
    a := [1, 2, 3, 4]
    mut i := 0
    for n in 0..6 {
        if i < 4 { print(\"{a[i]}\") }
        i = n * 2
        print(\"{a[i]}\")
    }
}
";
    fs::write(&path, src).expect("write loop_idx.pk");

    let out = Command::new(env!("CARGO_BIN_EXE_proto"))
        .current_dir(&dir)
        .args(["report", "loop_idx.pk"])
        .output()
        .expect("invoke proto report loop_idx.pk");
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&out.stdout),
        "\
loop_idx.pk:7:17  in main: index could be past the end
    7 │ print(\"{a[i]}\")
      │         ────

      known    i in 0..=10 (line 6)
      missing  i < 4

  hint: guard with `if i < 4 { ... }`

loop_idx.pk: 4 checks, 3 proved, 1 runs at runtime
"
    );

    let _ = fs::remove_dir_all(&dir);
}

// spec: CNT-10, EXP-14
#[test]
fn report_names_closures_by_line_not_internal_name() {
    common::install_e2e_spec_tag_panic_hook();
    let dir = std::env::temp_dir().join(format!(
        "proto-driver-report-closure-name-{}",
        std::process::id()
    ));
    fs::create_dir_all(&dir).expect("create temp dir");

    let path = dir.join("closure_report.pk");
    let src = "\
fn apply(x: int, f: fn(int) -> int) -> int {
    return f(x)
}

fn main() {
    r := apply(10, (x: int) => x * x)
    print(\"{r}\")
}
";
    fs::write(&path, src).expect("write closure_report.pk");

    let short_out = Command::new(env!("CARGO_BIN_EXE_proto"))
        .current_dir(&dir)
        .args(["report", "--short", "closure_report.pk"])
        .output()
        .expect("invoke proto report --short");
    assert!(
        short_out.status.success(),
        "{}",
        String::from_utf8_lossy(&short_out.stderr)
    );
    let stdout = String::from_utf8_lossy(&short_out.stdout);
    assert!(
        stdout.contains("the closure on line 6"),
        "expected `the closure on line 6` in --short report:\n{stdout}"
    );
    assert!(
        !stdout.contains("__closure_"),
        "report leaked internal closure name:\n{stdout}"
    );
    assert!(
        !stdout.contains("fn the closure"),
        "closure heading should not have redundant `fn ` prefix:\n{stdout}"
    );

    let full_out = Command::new(env!("CARGO_BIN_EXE_proto"))
        .current_dir(&dir)
        .args(["report", "closure_report.pk"])
        .output()
        .expect("invoke proto report");
    assert!(full_out.status.success());
    let full_stdout = String::from_utf8_lossy(&full_out.stdout);
    assert!(
        !full_stdout.contains("__closure_"),
        "full report leaked internal closure name:\n{full_stdout}"
    );

    let _ = fs::remove_dir_all(&dir);
}

// spec: STM-14, CHK-11
#[test]
fn stm14_switch_range_proves_all_checks() {
    common::install_e2e_spec_tag_panic_hook();
    let dir = std::env::temp_dir().join(format!("proto-driver-stm14-{}", std::process::id()));
    fs::create_dir_all(&dir).expect("create temp dir");

    let path = dir.join("digit.pk");
    let src = "\
fn lookup_digit(c: u8) -> int {
    table := [0, 10, 20, 30, 40, 50, 60, 70, 80, 90]
    switch c {
    case '0'..='9':
        idx := int(c - '0')
        return table[idx]
    default:
        return 0
    }
}

fn main() {
    print(\"{lookup_digit('7')}\")
}
";
    fs::write(&path, src).expect("write digit.pk");

    let out = Command::new(env!("CARGO_BIN_EXE_proto"))
        .current_dir(&dir)
        .args(["check", "digit.pk"])
        .output()
        .expect("invoke proto check digit.pk");
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert!(
        stdout.contains("0 run at runtime"),
        "expected all checks proved inside case '0'..='9': {stdout}"
    );

    let _ = fs::remove_dir_all(&dir);
}

// spec: CNT-10, CNT-06
#[test]
fn k1_report_self_field_rule_does_not_duplicate_field_name() {
    let dir = temp_dir("k1-self-field");
    let src = dir.join("parser.pk");
    fs::write(
        &src,
        "\
struct Parser {
    depth: int >= 0
}

impl Parser {
    pub fn set_depth(mut self, next: int) {
        self.depth = next
    }
}

fn main() {
    mut p := Parser{ depth: 2 }
    p.set_depth(1)
    print(\"{p.depth}\")
}
",
    )
    .expect("write parser.pk");

    let proto = env!("CARGO_BIN_EXE_proto");
    let short = Command::new(proto)
        .current_dir(&dir)
        .args(["report", "--short", "parser.pk"])
        .output()
        .expect("proto report --short parser.pk");
    assert!(
        short.status.success(),
        "proto report --short failed:\n{}",
        String::from_utf8_lossy(&short.stderr)
    );
    let short_out = String::from_utf8_lossy(&short.stdout);
    assert_eq!(
        short_out,
        "\
parser.pk: 2 checks, 1 proved, 1 runs at runtime

  fn Parser.set_depth
    6:5  assert(self.depth >= 0)   rule could fail

details: proto report parser.pk:6:5
"
    );

    let _ = fs::remove_dir_all(&dir);
}

// spec: CNT-10
#[test]
fn g1_report_hints_are_complete_plain_words_never_dangling_braces() {
    let dir = temp_dir("g1-report-hints");
    let src = dir.join("guards.pk");
    fs::write(
        &src,
        "\
fn index_check(xs: []int, n: int) -> int {
    return xs[n]
}

fn div_check(a: int, b: int) -> int {
    return a / b
}

fn neg_check(x: int) -> int {
    return -x
}

fn slice_check(xs: []int, a: int, b: int) -> []int {
    return xs[a..b]
}

fn shift_check(x: int, s: int) -> int {
    return x << s
}

fn main() {
    xs := [1, 2, 3]
    _ := index_check(xs, 1)
    _ := div_check(10, 2)
    _ := neg_check(5)
    _ := slice_check(xs, 0, 2)
    _ := shift_check(1, 2)
}
",
    )
    .expect("write guards.pk");

    let proto = env!("CARGO_BIN_EXE_proto");
    let rep = Command::new(proto)
        .current_dir(&dir)
        .args(["report", "guards.pk"])
        .output()
        .expect("proto report guards.pk");
    assert!(
        rep.status.success(),
        "proto report failed:\n{}",
        String::from_utf8_lossy(&rep.stderr)
    );
    let out = String::from_utf8_lossy(&rep.stdout);
    for expected in [
        "  hint: guard with `if n >= 0 && n < xs.len { ... }`",
        "  hint: guard with `if b != 0 { ... }`",
        "  hint: guard with `if x > -2147483648 { ... }`",
        "  hint: guard with `if a >= 0 && a <= b && b <= xs.len { ... }`",
        "  hint: guard with `if s >= 0 && s < 32 { ... }`",
    ] {
        assert!(
            out.contains(expected),
            "expected `{expected}` in report output:\n{out}"
        );
    }
    for line in out.lines() {
        assert!(
            !line.trim_end().ends_with('{'),
            "found dangling open-brace hint line `{line}` in:\n{out}"
        );
    }

    let _ = fs::remove_dir_all(&dir);
}

// spec: CNT-06, CNT-10
#[test]
fn r3a_report_rules_and_asserts_name_rule_and_show_known_missing() {
    let dir = temp_dir("r3a-report");
    let proto = env!("CARGO_BIN_EXE_proto");

    let probe = dir.join("probe.pk");
    fs::write(
        &probe,
        "\
struct R {
    pub lo: int
    pub hi: int
    assert(lo <= hi)
}

fn set(mut r: R, n: int) {
    r.lo = n
}

fn main() {
    mut r := R{ lo: 1, hi: 5 }
    set(mut r, 2)
    print(\"{r.lo}\")
}
",
    )
    .expect("write probe.pk");

    let out = Command::new(proto)
        .current_dir(&dir)
        .args(["report", "probe.pk"])
        .output()
        .expect("proto report probe.pk");
    assert!(
        out.status.success(),
        "proto report failed:\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&out.stdout),
        "\
probe.pk:7:1  in set: rule `lo <= hi` could fail
    7 │ fn set(mut r: R, n: int) {

      known    r.lo == n (line 8)
      missing  r.lo <= r.hi

probe.pk: 2 checks, 1 proved, 1 runs at runtime
"
    );

    let _ = fs::remove_dir_all(&dir);
}

// spec: CNT-10
#[test]
fn f5_rule1_trailing_comments_cut_from_shown_lines() {
    let dir = temp_dir("f5-r1");
    let proto = env!("CARGO_BIN_EXE_proto");
    // Before: `    let x = 1 // trailing comment` kept the trailing `// ...` in excerpt & fix.
    fs::write(
        dir.join("r1.pk"),
        "fn main() {\n    let x = 1 // trailing comment\n}\n",
    )
    .expect("write r1.pk");
    let out = Command::new(proto)
        .current_dir(&dir)
        .args(["check", "r1.pk"])
        .output()
        .expect("check r1");
    assert_eq!(
        String::from_utf8_lossy(&out.stderr),
        "\
r1.pk:2:5: `let` is not a keyword
    2 │ let x = 1
      │ ───
  fix │ x := 1
"
    );
    let _ = fs::remove_dir_all(&dir);
}

// spec: CNT-10
#[test]
fn f5_rule2_thin_underline_only_for_partial_line_never_whole_stmt() {
    let dir = temp_dir("f5-r2");
    let proto = env!("CARGO_BIN_EXE_proto");
    // Before: whole-statement `1 + 2` drew `^^^^^` under the entire statement.
    fs::write(dir.join("r2.pk"), "fn main() {\n    1 + 2\n}\n").expect("write r2.pk");
    let out = Command::new(proto)
        .current_dir(&dir)
        .args(["check", "r2.pk"])
        .output()
        .expect("check r2");
    assert_eq!(
        String::from_utf8_lossy(&out.stderr),
        "\
r2.pk:2:5: this value is computed and never used
    2 │ 1 + 2

  hint: bind it with `_ := 1 + 2` or remove it
"
    );
    let _ = fs::remove_dir_all(&dir);
}

// spec: CNT-10
#[test]
fn f5_rule3_no_repeating_label_and_no_missing_restating_assert() {
    let dir = temp_dir("f5-r3");
    let proto = env!("CARGO_BIN_EXE_proto");
    // Before: `assert(n > 5)` repeated the expression in a label and emitted `missing │ n > 5`.
    fs::write(
        dir.join("r3.pk"),
        "use std.os\nfn main() {\n    n := os.args().len\n    assert(n > 5)\n}\n",
    )
    .expect("write r3.pk");
    let out = Command::new(proto)
        .current_dir(&dir)
        .args(["report", "r3.pk"])
        .output()
        .expect("report r3");
    assert_eq!(
        String::from_utf8_lossy(&out.stdout),
        "\
r3.pk:4:5  in main: assert could fail
    4 │ assert(n > 5)

      known    n >= 0 (line 3), n == os.args().len (line 3)

r3.pk: 1 check, 0 proved, 1 runs at runtime
"
    );
    let _ = fs::remove_dir_all(&dir);
}

// spec: CNT-10
#[test]
fn f5_rule4_gutter_only_line_and_fix_facts_indented_below() {
    let dir = temp_dir("f5-r4");
    let proto = env!("CARGO_BIN_EXE_proto");
    // Before: `  known │ ...` and `missing │ ...` sat inside the `│` gutter without a blank line.
    fs::write(
        dir.join("r4.pk"),
        "use std.os\nfn main() {\n    i := os.args().len * 1000\n    print(\"{i}\")\n}\n",
    )
    .expect("write r4.pk");
    let out = Command::new(proto)
        .current_dir(&dir)
        .args(["report", "r4.pk"])
        .output()
        .expect("report r4");
    assert_eq!(
        String::from_utf8_lossy(&out.stdout),
        "\
r4.pk:3:10  in main: could overflow int
    3 │ i := os.args().len * 1000
      │      ────────────────────

      known    os.args().len >= 0
      missing  os.args().len * 1000 fits in int

r4.pk: 1 check, 0 proved, 1 runs at runtime
"
    );
    let _ = fs::remove_dir_all(&dir);
}

// spec: CNT-10
#[test]
fn f5_rule5_plain_fits_in_type_facts_no_numeric_ranges() {
    let dir = temp_dir("f5-r5");
    let proto = env!("CARGO_BIN_EXE_proto");
    // Before: `missing │ i >= 0, and i <= 255` and `(-2147483648..=2147483647)` printed raw ranges.
    fs::write(
        dir.join("r5.pk"),
        "fn narrow(x: int) -> u8 {\n    return u8(x)\n}\nfn main() {\n    print(\"{narrow(1)}\")\n}\n",
    )
    .expect("write r5.pk");
    let out = Command::new(proto)
        .current_dir(&dir)
        .args(["report", "r5.pk"])
        .output()
        .expect("report r5");
    assert_eq!(
        String::from_utf8_lossy(&out.stdout),
        "\
r5.pk:2:12  in narrow: could be outside u8
    2 │ return u8(x)
      │        ─────

      missing  x fits in u8

  hint: guard with `if x >= 0 && x <= 255 { ... }`

r5.pk: 1 check, 0 proved, 1 runs at runtime
"
    );
    let _ = fs::remove_dir_all(&dir);
}

// spec: CNT-10
#[test]
fn f5_rule6_report_headline_names_function_and_two_blank_lines_separate_entries() {
    let dir = temp_dir("f5-r6");
    let proto = env!("CARGO_BIN_EXE_proto");
    // Before: headline omitted `in main` and only one blank line separated report entries.
    fs::write(
        dir.join("r6.pk"),
        "\
use std.os

fn main() {
    i := os.args().len * 1000 // scale
    b := u8(i)
    print(\"{b}\")
}
",
    )
    .expect("write r6.pk");
    let out = Command::new(proto)
        .current_dir(&dir)
        .args(["report", "r6.pk"])
        .output()
        .expect("report r6");
    assert_eq!(
        String::from_utf8_lossy(&out.stdout),
        "\
r6.pk:4:10  in main: could overflow int
    4 │ i := os.args().len * 1000
      │      ────────────────────

      known    os.args().len >= 0
      missing  os.args().len * 1000 fits in int


r6.pk:5:10  in main: could be outside u8
    5 │ b := u8(i)
      │      ─────

      known    i >= 0 (line 4)
      missing  i fits in u8

  hint: guard with `if i <= 255 { ... }`

r6.pk: 2 checks, 0 proved, 2 run at runtime
"
    );
    let _ = fs::remove_dir_all(&dir);
}

// spec: CNT-10
#[test]
fn f5_rule7_excerpt_and_fix_drop_shared_leading_indentation() {
    let dir = temp_dir("f5-r7");
    let proto = env!("CARGO_BIN_EXE_proto");
    // Before: deeply indented code showed 12 leading spaces in both the excerpt and `fix │`.
    fs::write(
        dir.join("r7.pk"),
        "\
fn main() {
    if true {
        if true {
            x := 1
            x = 2
        }
    }
}
",
    )
    .expect("write r7.pk");
    let out = Command::new(proto)
        .current_dir(&dir)
        .args(["check", "r7.pk"])
        .output()
        .expect("check r7");
    assert_eq!(
        String::from_utf8_lossy(&out.stderr),
        "\
r7.pk:5:13: `x` is fixed and cannot be changed
    5 │ x = 2
      │ ─ declared without `mut` on line 4
fix 4 │ mut x := 1
"
    );
    let _ = fs::remove_dir_all(&dir);
}
