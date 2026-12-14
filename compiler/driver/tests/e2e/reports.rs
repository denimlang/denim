//! `proto report` and prover output: golden reports, excerpts, rule and fix wording.

use crate::common::temp_dir;
use std::fs;

#[test]
fn golden_report_s13_full_short_and_single_location() {
    let dir = temp_dir("report-golden-s13");

    // Canonical s13.pk report example.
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

    let full = crate::common::proto_cmd()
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
        "\n\
s13.pk:3:16  in get: index could be negative, or equal to length
    3 │ return xs[i]
      │        ─────

      known    i <= xs.len (line 2)
      missing  i >= 0, and i < xs.len

  hint: guard with `if i >= 0 && i < xs.len { ... }`

s13.pk: 1 check, 0 proved, 1 runs at runtime

"
    );

    let short = crate::common::proto_cmd()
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

    let single = crate::common::proto_cmd()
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
        "\n\
s13.pk:3:16  in get: index could be negative, or equal to length
    3 │ return xs[i]
      │        ─────

      known    i <= xs.len (line 2)
      missing  i >= 0, and i < xs.len

  hint: guard with `if i >= 0 && i < xs.len { ... }`

"
    );
}

#[test]
fn golden_report_multi_check_plurals_and_omitted_fix() {
    let dir = temp_dir("report-golden-multi");

    // Multi-check file: plurals (`3 checks`, `3 run at runtime`), multi-fn `--short` grouping,
    // and omitting `fix:` when no obvious single fix exists (unbounded `a + b` overflow).
    let multi_path = dir.join("multi.pk");
    let multi_src = "\
fn add(a: int, b: int) -> int {
    return a + b
}

fn div(a: int, b: int) -> int {
    print(\"\")
    return a / b
}

fn main() {
    _ := add(1, 2)
    _ := div(10, 2)
}
";
    fs::write(&multi_path, multi_src).expect("write multi.pk");

    let multi_full = crate::common::proto_cmd()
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
        multi_full_out.ends_with("multi.pk: 3 checks, 0 proved, 3 run at runtime\n\n"),
        "expected plural summary:\n{multi_full_out}"
    );
    assert!(
        multi_full_out.contains("  hint: guard with `if b != 0 { ... }`"),
        "expected obvious fix for div-by-zero:\n{multi_full_out}"
    );

    // Single-check on `a + b` (line 2:14) must omit `= fix:` (no single obvious fix).
    let multi_short = crate::common::proto_cmd()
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
    let add_single = crate::common::proto_cmd()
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
}

#[test]
fn golden_report_never_shows_compiler_temp_names() {
    let dir = temp_dir("report-no-temp");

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

    let out = crate::common::proto_cmd()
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
        "\n\
loop_idx.pk:7:17  in main: index could be past the end
    7 │ print(\"{a[i]}\")
      │         ────

      known    i in 0..=10 (line 6)
      missing  i < 4

  hint: guard with `if i < 4 { ... }`

loop_idx.pk: 4 checks, 3 proved, 1 runs at runtime

"
    );
}

#[test]
fn report_names_closures_by_line_not_internal_name() {
    let dir = temp_dir("report-closure-name");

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

    let short_out = crate::common::proto_cmd()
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

    let full_out = crate::common::proto_cmd()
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
}

#[test]
fn stm14_switch_range_proves_all_checks() {
    let dir = temp_dir("stm14");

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

    let out = crate::common::proto_cmd()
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
}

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

    let short = crate::common::proto_cmd()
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
}

#[test]
fn g1_report_hints_are_complete_plain_words_never_dangling_braces() {
    let dir = temp_dir("g1-report-hints");
    let src = dir.join("guards.pk");
    fs::write(
        &src,
        "\
fn index_check(xs: []int, n: int) -> int {
    print(\"\")
    return xs[n]
}

fn div_check(a: int, b: int) -> int {
    print(\"\")
    return a / b
}

fn neg_check(x: int) -> int {
    print(\"\")
    return -x
}

fn slice_check(xs: []int, a: int, b: int) -> []int {
    print(\"\")
    return xs[a..b]
}

fn shift_check(x: int, s: int) -> int {
    print(\"\")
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

    let rep = crate::common::proto_cmd()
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
}

#[test]
fn r3a_report_rules_and_asserts_name_rule_and_show_known_missing() {
    let dir = temp_dir("r3a-report");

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

    let out = crate::common::proto_cmd()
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
        "\n\
probe.pk:7:1  in set: rule `lo <= hi` could fail
    7 │ fn set(mut r: R, n: int) {

      known    r.lo == n (line 8)
      missing  r.lo <= r.hi

probe.pk: 2 checks, 1 proved, 1 runs at runtime

"
    );
}

#[test]
fn f5_rule1_trailing_comments_cut_from_shown_lines() {
    let dir = temp_dir("f5-r1");
    // Before: `    let x = 1 // trailing comment` kept the trailing `// ...` in excerpt & fix.
    fs::write(
        dir.join("r1.pk"),
        "fn main() {\n    let x = 1 // trailing comment\n}\n",
    )
    .expect("write r1.pk");
    let out = crate::common::proto_cmd()
        .current_dir(&dir)
        .args(["check", "r1.pk"])
        .output()
        .expect("check r1");
    assert_eq!(
        String::from_utf8_lossy(&out.stderr),
        "\n\
r1.pk:2:5: `let` is not a keyword
    2 │ let x = 1
      │ ───
  fix │ x := 1

r1.pk: 1 error

"
    );
}

#[test]
fn f5_rule2_thin_underline_only_for_partial_line_never_whole_stmt() {
    let dir = temp_dir("f5-r2");
    // Before: whole-statement `1 + 2` drew `^^^^^` under the entire statement.
    fs::write(dir.join("r2.pk"), "fn main() {\n    1 + 2\n}\n").expect("write r2.pk");
    let out = crate::common::proto_cmd()
        .current_dir(&dir)
        .args(["check", "r2.pk"])
        .output()
        .expect("check r2");
    assert_eq!(
        String::from_utf8_lossy(&out.stderr),
        "\n\
r2.pk:2:5: this value is computed and never used
    2 │ 1 + 2

  hint: bind it with `_ := 1 + 2` or remove it

r2.pk: 1 error

"
    );
}

#[test]
fn f5_rule3_no_repeating_label_and_no_missing_restating_assert() {
    let dir = temp_dir("f5-r3");
    // Before: `assert(n > 5)` repeated the expression in a label and emitted `missing │ n > 5`.
    fs::write(
        dir.join("r3.pk"),
        "use std.os\nfn main() {\n    n := os.args().len\n    assert(n > 5)\n}\n",
    )
    .expect("write r3.pk");
    let out = crate::common::proto_cmd()
        .current_dir(&dir)
        .args(["report", "r3.pk"])
        .output()
        .expect("report r3");
    assert_eq!(
        String::from_utf8_lossy(&out.stdout),
        "\n\
r3.pk:4:5  in main: assert could fail
    4 │ assert(n > 5)

      known    n >= 0 (line 3), n == os.args().len (line 3)

r3.pk: 1 check, 0 proved, 1 runs at runtime

"
    );
}

#[test]
fn f5_rule4_gutter_only_line_and_fix_facts_indented_below() {
    let dir = temp_dir("f5-r4");
    // Before: `  known │ ...` and `missing │ ...` sat inside the `│` gutter without a blank line.
    fs::write(
        dir.join("r4.pk"),
        "use std.os\nfn main() {\n    i := os.args().len * 1000\n    print(\"{i}\")\n}\n",
    )
    .expect("write r4.pk");
    let out = crate::common::proto_cmd()
        .current_dir(&dir)
        .args(["report", "r4.pk"])
        .output()
        .expect("report r4");
    assert_eq!(
        String::from_utf8_lossy(&out.stdout),
        "\n\
r4.pk:3:10  in main: could overflow int
    3 │ i := os.args().len * 1000
      │      ────────────────────

      known    os.args().len >= 0
      missing  os.args().len * 1000 fits in int

r4.pk: 1 check, 0 proved, 1 runs at runtime

"
    );
}

#[test]
fn f5_rule5_plain_fits_in_type_facts_no_numeric_ranges() {
    let dir = temp_dir("f5-r5");
    // Before: `missing │ i >= 0, and i <= 255` and `(-2147483648..=2147483647)` printed raw ranges.
    fs::write(
        dir.join("r5.pk"),
        "fn narrow(x: int) -> u8 {\n    if 0 == 1 { return u8(0) }\n    return u8(x)\n}\nfn main() {\n    print(\"{narrow(1)}\")\n}\n",
    )
    .expect("write r5.pk");
    let out = crate::common::proto_cmd()
        .current_dir(&dir)
        .args(["report", "r5.pk"])
        .output()
        .expect("report r5");
    assert_eq!(
        String::from_utf8_lossy(&out.stdout),
        "\n\
r5.pk:3:12  in narrow: could be outside u8
    3 │ return u8(x)
      │        ─────

      missing  x fits in u8

  hint: guard with `if x >= 0 && x <= 255 { ... }`

r5.pk: 1 check, 0 proved, 1 runs at runtime

"
    );
}

#[test]
fn f5_rule6_report_headline_names_function_and_two_blank_lines_separate_entries() {
    let dir = temp_dir("f5-r6");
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
    let out = crate::common::proto_cmd()
        .current_dir(&dir)
        .args(["report", "r6.pk"])
        .output()
        .expect("report r6");
    assert_eq!(
        String::from_utf8_lossy(&out.stdout),
        "\n\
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
}

#[test]
fn f5_rule7_excerpt_and_fix_drop_shared_leading_indentation() {
    let dir = temp_dir("f5-r7");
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
    let out = crate::common::proto_cmd()
        .current_dir(&dir)
        .args(["check", "r7.pk"])
        .output()
        .expect("check r7");
    assert_eq!(
        String::from_utf8_lossy(&out.stderr),
        "\n\
r7.pk:5:13: `x` is fixed and cannot be changed
    5 │ x = 2
      │ ─ declared without `mut` on line 4
fix 4 │ mut x := 1

r7.pk: 1 error

"
    );
}

#[test]
fn r8_report_known_lines_filtered_and_deduped() {
    let dir = temp_dir("r8-known-report");

    fs::write(
        dir.join("req.pk"),
        "use std.os\n\
         pub fn get(xs: []int, i: int) -> int {\n\
             assert(i >= 0 && i < xs.len)\n\
             return xs[i]\n\
         }\n\
         fn mid(i: int) -> int {\n\
             if 0 == 1 { return 0 }\n\
             arr := [10, 20, 30]\n\
             v := get(arr[..], i)\n\
             return v\n\
         }\n\
         fn main() {\n\
             i := 7 - os.args().len\n\
             print(\"{mid(i)}\")\n\
         }\n",
    )
    .expect("write req.pk");

    let out = crate::common::proto_cmd()
        .current_dir(&dir)
        .args(["report", "req.pk"])
        .output()
        .expect("proto report req.pk");
    assert!(
        out.status.success(),
        "proto report failed:\n{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&out.stdout),
        "\n\
req.pk:9:6  in mid: requirement `i >= 0` could fail
    9 │ v := get(arr[..], i)
      │      ───────────────

      missing  i >= 0


req.pk:9:6  in mid: requirement `i < xs.len` could fail
    9 │ v := get(arr[..], i)
      │      ───────────────

      known    i >= 0 (line 9), xs.len == 3 (line 9)
      missing  i < xs.len

req.pk: 5 checks, 3 proved, 2 run at runtime

"
    );

    fs::write(
        dir.join("bounds.pk"),
        "use std.os\n\
         fn neg_only() -> int {\n\
             xs := [10, 20, 30]\n\
             i := 2 - os.args().len\n\
             return xs[i]\n\
         }\n\
         fn slice_hi(xs: []int) -> []int {\n\
             lo := 0\n\
             hi := os.args().len\n\
             return xs[lo..hi]\n\
         }\n\
         fn main() {\n\
             xs := [1, 2, 3]\n\
             print(\"{neg_only()} {slice_hi(xs).len}\")\n\
         }\n",
    )
    .expect("write bounds.pk");

    let bounds_out = crate::common::proto_cmd()
        .current_dir(&dir)
        .args(["report", "bounds.pk"])
        .output()
        .expect("proto report bounds.pk");
    assert!(
        bounds_out.status.success(),
        "proto report bounds.pk failed:\n{}",
        String::from_utf8_lossy(&bounds_out.stderr)
    );
    let bounds_stdout = String::from_utf8_lossy(&bounds_out.stdout);
    assert!(
        bounds_stdout.contains("known    i <= 2 (line 4)\n      missing  i >= 0")
            && !bounds_stdout.contains("xs.len == 3"),
        "neg-only index check should not emit unrelated `xs.len == 3`:\n{bounds_stdout}"
    );
    assert!(
        bounds_stdout.contains("missing  hi <= xs.len")
            && !bounds_stdout.contains("lo == 0")
            && !bounds_stdout.contains("lo >= 0"),
        "slice hi-only check should not emit unrelated `lo` facts:\n{bounds_stdout}"
    );
}

#[test]
fn r8_report_non_equality_diffs_do_not_restate_equalities() {
    let dir = temp_dir("r8-eq-chain-report");
    // Non-equality diffs must not restate facts through equalities (`c.len == a.len`, `xs.len == ys.len`).
    fs::write(
        dir.join("eq_chain.pk"),
        "use std.os\n\
         fn f(a: []int, i: int) -> int {\n\
             b := a[..]\n\
             c := b[..]\n\
             if i >= 0 && i <= c.len {\n\
                 return c[i]\n\
             }\n\
             return 0\n\
         }\n\
         fn g(xs: []int, ys: []int, i: int) -> int {\n\
             assert(xs.len == ys.len)\n\
             if i >= 0 && i <= xs.len {\n\
                 return xs[i]\n\
             }\n\
             return 0\n\
         }\n\
         fn main() {\n\
             xs := [10, 20, 30]\n\
             ys := [1, 2, 3]\n\
             print(\"{f(xs[..], os.args().len)} {g(xs[..], ys[..], os.args().len)}\")\n\
         }\n",
    )
    .expect("write eq_chain.pk");

    let eq_out = crate::common::proto_cmd()
        .current_dir(&dir)
        .args(["report", "eq_chain.pk"])
        .output()
        .expect("proto report eq_chain.pk");
    assert!(
        eq_out.status.success(),
        "proto report eq_chain.pk failed:\n{}",
        String::from_utf8_lossy(&eq_out.stderr)
    );
    let eq_stdout = String::from_utf8_lossy(&eq_out.stdout);
    assert!(
        eq_stdout.contains("known    i in 0..=c.len (line 5), c.len == a.len (line 3)")
            && !eq_stdout.contains("i <= a.len")
            && !eq_stdout.contains("i <= b.len"),
        "chained view non-equality diff should not restate `i <= a.len` or `i <= b.len`:\n{eq_stdout}"
    );
    assert!(
        eq_stdout.contains("known    i in 0..=xs.len (line 12), xs.len == ys.len (line 11)")
            && !eq_stdout.contains("i <= ys.len"),
        "asserted equality should not restate `i <= ys.len`:\n{eq_stdout}"
    );
}

fn check_unused_hint_cmd(dir: &std::path::Path, args: &[&str]) -> (String, String) {
    let out = crate::common::proto_cmd()
        .current_dir(dir)
        .args(args)
        .output()
        .expect("invoke proto command");
    let stdout = String::from_utf8_lossy(&out.stdout).into_owned();
    let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
    assert!(
        out.status.success(),
        "{args:?} must succeed on unused locals:\nstdout:\n{stdout}\nstderr:\n{stderr}"
    );
    (stdout, stderr)
}

#[test]
fn stm08_unused_local_is_hint_across_commands_and_in_report() {
    let dir = temp_dir("stm08-hints");
    fs::write(
        dir.join("unused.pk"),
        "\
fn parse(ok: bool) -> Result[int, string] {
    if ok { return Ok(1) }
    return Err(\"bad\")
}
fn main() {
    x := 42
    mut w := 1
    w = 2
    for i in 0..2 {}
    a := switch Some(7) {
        case Some(h): 1
        case None: 0
    }
    b := parse(true) or e { return }
    print(\"{a + b}\")
}
test \"unused\" {
    t := 9
    test assert(1 == 1)
}
",
    )
    .expect("write unused.pk");

    let (_, check_err) = check_unused_hint_cmd(&dir, &["check", "unused.pk"]);
    assert!(
        check_err.contains("hint: unused local variable `x`")
            && check_err.contains("fix │ _ := 42")
            && check_err.contains("hint: unused local variable `w`")
            && check_err.contains("hint: name it `_`")
            && check_err.contains("hint: unused local variable `i`")
            && check_err.contains("hint: unused local variable `h`")
            && check_err.contains("hint: unused local variable `e`"),
        "expected unused local hints on check:\n{check_err}"
    );

    let (json_out, _) = check_unused_hint_cmd(&dir, &["check", "--json", "unused.pk"]);
    assert!(
        json_out.contains("\"severity\": \"hint\"")
            && json_out.contains("unused local variable `x`"),
        "expected hint in check --json:\n{json_out}"
    );

    let (_, build_err) = check_unused_hint_cmd(&dir, &["build", "unused.pk"]);
    assert!(build_err.contains("hint: unused local variable `x`"));

    let (run_out, run_err) = check_unused_hint_cmd(&dir, &["run", "unused.pk"]);
    assert_eq!(run_out, "2\n");
    assert!(run_err.contains("hint: unused local variable `x`"));

    let (_, test_err) = check_unused_hint_cmd(&dir, &["test", "unused.pk"]);
    assert!(
        test_err.contains("hint: unused local variable `t`"),
        "expected test-block hint:\n{test_err}"
    );

    let (rep_out, rep_err) = check_unused_hint_cmd(&dir, &["report", "unused.pk"]);
    assert!(
        rep_err.is_empty(),
        "report should list hints on stdout, not stderr:\n{rep_err}"
    );
    assert!(
        rep_out.contains("hint: unused local variable `x`")
            && rep_out.contains("fix │ _ := 42")
            && rep_out.contains("hint: unused local variable `e`"),
        "report must list unused-local hints:\n{rep_out}"
    );

    let (short_out, _) = check_unused_hint_cmd(&dir, &["report", "--short", "unused.pk"]);
    assert!(
        short_out.contains("  hints\n") && short_out.contains("unused local variable `x`"),
        "report --short must list hints:\n{short_out}"
    );

    // Ignored `Result` remains a compile error.
    fs::write(
        dir.join("ignored_res.pk"),
        "fn parse() -> Result[int, string] { return Ok(1) }\nfn main() { parse() }\n",
    )
    .expect("write ignored_res.pk");
    let bad = crate::common::proto_cmd()
        .current_dir(&dir)
        .args(["check", "ignored_res.pk"])
        .output()
        .expect("check ignored_res.pk");
    assert!(!bad.status.success(), "ignored Result must still fail");
    assert!(String::from_utf8_lossy(&bad.stderr).contains("this `Result` is ignored"));
}

#[test]
fn unused_import_and_private_items_render_as_hints_with_fix() {
    let dir = temp_dir("unused-items");
    fs::write(
        dir.join("unused_items.pk"),
        "use std.fs\nconst DEAD = 1\nfn helper() -> int { return 1 }\nfn main() {}\n",
    )
    .expect("write unused_items.pk");
    let (_, items_err) = check_unused_hint_cmd(&dir, &["check", "unused_items.pk"]);
    assert!(
        items_err.contains(
            "\
unused_items.pk:1:1: hint: unused import `std.fs`
    1 │ use std.fs
      │ ──────────
  fix │ delete this line"
        ) && !items_err.contains("  hint:")
            && items_err.contains("hint: unused constant `DEAD`")
            && items_err.contains("hint: unused function `helper`"),
        "expected unused import/item hints:\n{items_err}"
    );
    let _ = check_unused_hint_cmd(&dir, &["fix", "unused_items.pk"]);
    let after_fix = fs::read_to_string(dir.join("unused_items.pk")).expect("read fixed");
    assert!(
        !after_fix.contains("use std.fs"),
        "proto fix should delete unused import:\n{after_fix}"
    );
}

const M5E_23_GHOST_WALKS_SRC: &str = "\
use std.os

fn is_sorted(xs: []int) -> bool {
    for i in 1..xs.len {
        if xs[i - 1] > xs[i] {
            return false
        }
    }
    return true
}

fn same_sum(a: []int, b: []int) -> bool {
    if a.len != b.len {
        return false
    }
    mut sa := 0
    mut sb := 0
    for i in 0..a.len {
        sa = sa + a[i]
        sb = sb + b[i]
    }
    return sa == sb
}

fn sort_pair(mut a: [..]int) {
    before := a.clone()
    defer assert(is_sorted(a))
    defer assert(same_sum(a, before))
    if a.len >= 2 && a[0] > a[1] {
        tmp := a[0]
        a[0] = a[1]
        a[1] = tmp
    }
}

fn keep_len(a: [..]int) -> int {
    snap := [..]int{}
    defer assert(snap.len == 0)
    return a.len
}

fn main() {
    mut xs := [..]int{}
    xs.push(5 - os.args().len)
    xs.push(2)
    sort_pair(mut xs)
    print(\"{keep_len(xs)}:{xs[0]},{xs[1]}\")
}
";

#[test]
fn m5e_23_report_keeps_unproved_ghost_and_build_line_counts_walks_under_san() {
    let dir = temp_dir("m5e-23-ghost-walks");
    let src = dir.join("sort_demo.pk");
    fs::write(&src, M5E_23_GHOST_WALKS_SRC).expect("write sort_demo.pk");

    let full = crate::common::proto_cmd()
        .current_dir(&dir)
        .args(["report", "sort_demo.pk"])
        .output()
        .expect("proto report sort_demo.pk");
    assert!(
        full.status.success(),
        "{}",
        String::from_utf8_lossy(&full.stderr)
    );
    let full_out = String::from_utf8_lossy(&full.stdout);
    assert!(
        full_out.contains("hint: keeps before := a.clone()")
            && !full_out.contains("keeps snap :=")
            && full_out.contains("(2 walk a list)"),
        "expected unproved ghost + walk count in full report:\n{full_out}"
    );

    let short = crate::common::proto_cmd()
        .current_dir(&dir)
        .args(["report", "--short", "sort_demo.pk"])
        .output()
        .expect("proto report --short sort_demo.pk");
    assert!(
        short.status.success(),
        "{}",
        String::from_utf8_lossy(&short.stderr)
    );
    let short_out = String::from_utf8_lossy(&short.stdout);
    assert!(
        short_out.contains("(2 walk a list)")
            && short_out.contains("fn sort_pair")
            && short_out.contains("(keeps before := a.clone())"),
        "expected grouped `--short` report with `(2 walk a list)` and kept ghost:\n{short_out}"
    );

    if crate::common::clang_available() {
        let c_path = dir.join("sort_demo.c");
        let bin_path = dir.join("sort_demo");
        let build = crate::common::proto_cmd()
            .current_dir(&dir)
            .args([
                "build",
                "sort_demo.pk",
                "--emit-c",
                c_path.to_str().unwrap(),
                "-o",
                bin_path.to_str().unwrap(),
            ])
            .output()
            .expect("proto build sort_demo.pk");
        assert!(
            build.status.success(),
            "proto build failed:\n{}",
            String::from_utf8_lossy(&build.stderr)
        );
        let build_out = String::from_utf8_lossy(&build.stdout);
        assert!(
            build_out.starts_with("built sort_demo.pk:") && build_out.contains("(2 walk a list)"),
            "expected `built sort_demo.pk: ... (2 walk a list)`, got:\n{build_out}"
        );

        let san_bin = dir.join("sort_demo_san");
        let cc = std::process::Command::new("clang")
            .args([
                "-std=c11",
                "-Wall",
                "-Wextra",
                "-Werror",
                "-pedantic",
                "-fno-strict-aliasing",
                "-fsanitize=undefined,address",
                "-fno-omit-frame-pointer",
            ])
            .arg(&c_path)
            .arg("-o")
            .arg(&san_bin)
            .output()
            .expect("compile sort_demo.c with sanitizers");
        assert!(
            cc.status.success(),
            "sanitized clang failed:\n{}",
            String::from_utf8_lossy(&cc.stderr)
        );
        let run = std::process::Command::new(&san_bin)
            .output()
            .expect("run sort_demo_san");
        assert!(
            run.status.success(),
            "sort_demo_san failed:\n{}",
            String::from_utf8_lossy(&run.stderr)
        );
        assert_eq!(String::from_utf8_lossy(&run.stdout), "2:2,4\n");
    }
}

#[test]
fn m5e_23_multifile_report_short_uses_per_file_lines_and_puff_filters_interval_diffs() {
    let dir = temp_dir("m5e-23-multifile-report");
    fs::create_dir_all(dir.join("src")).expect("mkdir src");
    fs::write(
        dir.join("package.toml"),
        "[package]\nname = \"repkg\"\nversion = \"0.1.0\"\n",
    )
    .expect("write package.toml");
    fs::write(
        dir.join("src/helper.pk"),
        "\
fn pick(xs: []int, i: int) -> int {
    unused := 1
    if 0 == 1 { return 0 }
    return xs[i]
}
",
    )
    .expect("write src/helper.pk");
    fs::write(
        dir.join("src/main.pk"),
        "\
use std.os

fn main() {
    n := os.args().len * 1000
    xs := [10, 20]
    print(\"{pick(xs, n)}\")
}
",
    )
    .expect("write src/main.pk");

    let short = crate::common::proto_cmd()
        .current_dir(&dir)
        .args(["report", "--short", "."])
        .output()
        .expect("proto report --short .");
    assert!(
        short.status.success(),
        "{}",
        String::from_utf8_lossy(&short.stderr)
    );
    let short_out = String::from_utf8_lossy(&short.stdout);
    assert!(
        short_out.contains("src/helper.pk:4:12")
            && short_out.contains("src/main.pk:4:10")
            && short_out.contains("src/helper.pk:2:5")
            && short_out.contains("details: proto report src/helper.pk:4:12"),
        "expected per-file locations in multi-file `--short` report:\n{short_out}"
    );

    let full = crate::common::proto_cmd()
        .current_dir(&dir)
        .args(["report", "."])
        .output()
        .expect("proto report .");
    assert!(
        full.status.success(),
        "{}",
        String::from_utf8_lossy(&full.stderr)
    );
    let full_out = String::from_utf8_lossy(&full.stdout);
    assert!(
        full_out.contains("helper.pk:4:12  in pick:")
            && full_out.contains("main.pk:4:10  in main:"),
        "expected per-file headlines in multi-file report:\n{full_out}"
    );

    // Verify `puff.pk:433:13` omits interval-implied Floyd-Warshall diffs (`ndist <= r.hold + 30`).
    let puff_path = format!(
        "{}:433:13",
        std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../tests/ports/puff/puff.pk")
            .display()
    );
    let puff_rep = crate::common::proto_cmd()
        .args(["report", &puff_path])
        .output()
        .expect("proto report puff.pk:433:13");
    assert!(
        puff_rep.status.success(),
        "{}",
        String::from_utf8_lossy(&puff_rep.stderr)
    );
    let puff_out = String::from_utf8_lossy(&puff_rep.stdout);
    assert!(
        puff_out.contains("ndist in 1..=30")
            && !puff_out.contains("r.hold")
            && !puff_out.contains("r.input.len"),
        "expected concise known facts without interval-implied noise on puff.pk:436:\n{puff_out}"
    );
}

#[test]
fn reachable_rem_loop_reports_normal_reasons_never_unreachable_and_ports_hold() {
    let manifest_dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
    let src_path = manifest_dir.join("../../tests/run/244_rem_neg_loop_reachable.pk");
    let src_str = src_path.to_str().unwrap();

    for args in [vec!["report", src_str], vec!["report", "--short", src_str]] {
        let out = crate::common::proto_cmd()
            .args(&args)
            .output()
            .expect("proto report 244");
        assert!(
            out.status.success(),
            "proto {:?} must pass under PROTO_STRICT_CERTIFY=1:\n{}",
            args,
            String::from_utf8_lossy(&out.stderr)
        );
        let stdout = String::from_utf8_lossy(&out.stdout);
        assert!(
            !stdout.contains("unreachable"),
            "reachable checks must never say \"unreachable\" in {:?}:\n{stdout}",
            args
        );
        assert!(
            stdout.contains("could overflow int") && !stdout.contains("f_nonneg"),
            "expected normal overflow reasons in `f` and 0 runtime checks in `f_nonneg`:\n{stdout}"
        );
    }

    let jsmn_path = manifest_dir.join("../../tests/ports/jsmn/jsmn.pk");
    let jsmn = crate::common::proto_cmd()
        .args(["report", "--short", jsmn_path.to_str().unwrap()])
        .output()
        .expect("proto report --short jsmn");
    assert!(
        jsmn.status.success(),
        "jsmn report failed:\n{}",
        String::from_utf8_lossy(&jsmn.stderr)
    );
    let jsmn_out = String::from_utf8_lossy(&jsmn.stdout);
    assert!(
        jsmn_out.contains("197 checks, 197 proved, 0 run at runtime"),
        "jsmn proved count must stay 197/197:\n{jsmn_out}"
    );

    let puff_path = manifest_dir.join("../../tests/ports/puff/puff.pk");
    let puff = crate::common::proto_cmd()
        .args(["report", "--short", puff_path.to_str().unwrap()])
        .output()
        .expect("proto report --short puff");
    assert!(
        puff.status.success(),
        "puff report failed:\n{}",
        String::from_utf8_lossy(&puff.stderr)
    );
    let puff_out = String::from_utf8_lossy(&puff.stdout);
    assert!(
        puff_out.contains("201 checks, 197 proved, 4 run at runtime (2 walk a list)"),
        "puff proved count must stay 197/201:\n{puff_out}"
    );
}

#[test]
fn multifile_known_fact_uses_file_local_line() {
    let dir = temp_dir("multifile-known-line");
    let pkg = dir.join("mf");
    fs::create_dir_all(pkg.join("src")).expect("mkdir src");
    fs::write(
        pkg.join("package.toml"),
        "[package]\nname = \"mf\"\nversion = \"0.1.0\"\n",
    )
    .expect("write package.toml");
    fs::write(
        pkg.join("src/a.pk"),
        "// line 1\n// line 2\n// line 3\n// line 4\n// line 5\nfn pad() -> int {\n    return 1\n}\n",
    )
    .expect("write a.pk");
    fs::write(
        pkg.join("src/b.pk"),
        "use std.os\nfn check_it(x: int) {\n    y := x\n    assert(y > 10)\n}\nfn main() {\n    check_it(os.args().len + pad())\n}\n",
    )
    .expect("write b.pk");

    let json = crate::common::proto_cmd()
        .current_dir(&dir)
        .args(["check", "--json", "mf/src/b.pk"])
        .output()
        .expect("proto check --json mf/src/b.pk");
    assert!(
        json.status.success(),
        "check --json failed:\n{}",
        String::from_utf8_lossy(&json.stderr)
    );
    let json_out = String::from_utf8_lossy(&json.stdout);
    assert!(
        json_out.contains("\"pad() == 1 (line 7)\"") && !json_out.contains("line 15"),
        "expected file-local line 7 for known fact in check --json:\n{json_out}"
    );

    let rep = crate::common::proto_cmd()
        .current_dir(&dir)
        .args(["report", "mf"])
        .output()
        .expect("proto report mf");
    assert!(
        rep.status.success(),
        "report failed:\n{}",
        String::from_utf8_lossy(&rep.stderr)
    );
    let rep_out = String::from_utf8_lossy(&rep.stdout);
    assert!(
        rep_out.contains("pad() == 1 (line 7)") && !rep_out.contains("line 15"),
        "expected file-local line 7 for known fact in proto report:\n{rep_out}"
    );
}

#[test]
fn report_omits_always_true_facts() {
    let dir = temp_dir("report-no-tautology");
    let src = "\
fn peek_next(xs: []int, i: int) -> int {
    if i >= 0 && i < 100 && i < xs.len {
        return xs[i + 1]
    }
    return 0
}
fn main() {
    a := [1, 2, 3]
    _ := peek_next(a, 0)
}
";
    let file = dir.join("taut.pk");
    fs::write(&file, src).expect("write taut.pk");
    let rep = crate::common::proto_cmd()
        .current_dir(&dir)
        .args(["report", "taut.pk"])
        .output()
        .expect("proto report taut.pk");
    assert!(
        rep.status.success(),
        "report failed:\n{}",
        String::from_utf8_lossy(&rep.stderr)
    );
    let out = String::from_utf8_lossy(&rep.stdout);
    assert!(
        !out.contains("i + 1 <= i + 1") && !out.contains("i == i") && !out.contains("i <= i + 1"),
        "report must not contain always-true facts:\n{out}"
    );
    assert!(
        out.contains("i + 1") && out.contains("xs.len"),
        "expected genuine bounds facts in report:\n{out}"
    );
}

#[test]
fn known_line_names_mutating_call_line() {
    let dir = temp_dir("known-call-line");
    let src = "\
use std.os

struct Range {
    lo: int in 0..=100
    hi: int >= lo
}

fn setit(mut x: int) {
    n := os.args().len
    if n <= 100 {
        x = n
    } else {
        x = 100
    }
}

fn main() {
    mut r := Range{ lo: 1, hi: 80 }
    setit(mut r.lo)
    assert(r.lo < 40)
    print(\"{r.lo}\")
}
";
    let file = dir.join("known_call.pk");
    fs::write(&file, src).expect("write known_call.pk");
    let rep = crate::common::proto_cmd()
        .current_dir(&dir)
        .args(["report", "known_call.pk"])
        .output()
        .expect("proto report known_call.pk");
    assert!(
        rep.status.success(),
        "report failed:\n{}",
        String::from_utf8_lossy(&rep.stderr)
    );
    let out = String::from_utf8_lossy(&rep.stdout);
    assert!(
        out.contains("r.lo in 0..=100 (line 19)"),
        "expected known fact `r.lo in 0..=100 (line 19)` after setit(mut r.lo) on line 19:\n{out}"
    );
    assert!(
        !out.contains("(line 18)"),
        "must not cite declaration line 18 for r.lo updated on line 19:\n{out}"
    );
}

#[test]
fn fixed_array_knows_len_across_mut_view_call() {
    let dir = temp_dir("fixed-array-len");
    let src = "\
type Ver = u8 in 1..=2

fn bump(mut dst: []u8, k: int, ver: Ver) -> Result[int, int] {
    assert(dst.len >= 8)
    if k < 0 || k > dst.len {
        return Err(1)
    }
    if k > 0 {
        dst[0] = ver
    }
    return k
}

fn encode(k: int) -> Result[int, int] {
    mut wire := [256]u8{}
    end2 := bump(mut wire, k, 1)?
    s := wire[..end2]
    return s.len
}

fn main() {
    n := encode(10) or 0
    print(\"{n}\")
}
";
    let file = dir.join("fixed_arr_len.pk");
    fs::write(&file, src).expect("write fixed_arr_len.pk");
    let rep = crate::common::proto_cmd()
        .current_dir(&dir)
        .args(["report", "fixed_arr_len.pk"])
        .output()
        .expect("proto report fixed_arr_len.pk");
    assert!(
        rep.status.success(),
        "report failed:\n{}",
        String::from_utf8_lossy(&rep.stderr)
    );
    let out = String::from_utf8_lossy(&rep.stdout);
    assert!(
        out.contains("0 run at runtime"),
        "expected every check on fixed array [256]u8 to prove:\n{out}"
    );
}
