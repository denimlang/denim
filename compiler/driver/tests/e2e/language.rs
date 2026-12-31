//! Language features checked under sanitizers: subset types, string views, view equality, alias/distinct, literals.

use crate::common::{build_emit_and_run_san, temp_dir};
use std::fs;

#[test]
fn l1_subset_convert_proved_under_san() {
    let dir = temp_dir("l1-proved");

    let proved_src = dir.join("proved.den");
    fs::write(
        &proved_src,
        "\
type Digit = u8 in 0..=9
type Percent = int in 0..=100

fn take_digit(d: Digit) -> int {
    return int(d)
}

fn guarded(x: int) -> Option[int] {
    table := [u8(0), 10, 20, 30, 40, 50, 60, 70, 80, 90]
    if x >= 0 && x <= 9 {
        d := Digit(x)
        return Some(take_digit(d) + int(table[d]))
    }
    return None
}

fn main() {
    a := Digit(7)
    p := Percent(u8(50))
    res := guarded(5) or 0
    print(\"{take_digit(a)} {p} {res}\")
}
",
    )
    .expect("write proved.den");

    let report = crate::common::denim_cmd()
        .args(["report", proved_src.to_str().unwrap()])
        .output()
        .expect("denim report");
    assert!(
        report.status.success(),
        "denim report failed:\n{}",
        String::from_utf8_lossy(&report.stderr)
    );
    let report_out = format!(
        "{}{}",
        String::from_utf8_lossy(&report.stdout),
        String::from_utf8_lossy(&report.stderr)
    );
    assert!(
        report_out.contains("0 run at runtime") || report_out.contains("all "),
        "expected Digit(x) and downstream uses to be proved:\n{report_out}"
    );
    assert!(
        !report_out.contains("rule failed") && !report_out.contains("could overflow"),
        "expected zero unproved checks:\n{report_out}"
    );

    let (_, run, san_run) = build_emit_and_run_san(&proved_src, &dir, "proved");
    assert!(run.status.success());
    assert!(san_run.status.success());
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), "7 50 55");
    assert_eq!(String::from_utf8_lossy(&san_run.stdout).trim(), "7 50 55");
}

#[test]
fn l1_subset_convert_traps_and_const_oob() {
    let dir = temp_dir("l1-trap");

    // 1. Runtime out-of-range traps cleanly under ASan/UBSan with the subset rule message.
    let trap_src = dir.join("trap.den");
    fs::write(
        &trap_src,
        "\
use std.os
type Digit = u8 in 0..=9

fn to_digit(x: int) -> u8 {
    return Digit(x)
}

fn main() {
    x := os.args().len + 300
    d := to_digit(x)
    print(\"{d}\")
}
",
    )
    .expect("write trap.den");

    let (_, run_trap, san_trap) = build_emit_and_run_san(&trap_src, &dir, "trap");
    assert!(!run_trap.status.success(), "expected runtime trap");
    assert!(
        !san_trap.status.success(),
        "expected ASan/UBSan runtime trap"
    );
    let san_err = String::from_utf8_lossy(&san_trap.stderr);
    assert!(
        san_err.contains("rule failed: Digit in 0..=9"),
        "expected subset rule trap message, got:\n{san_err}"
    );

    // 2. Compile-time out-of-range constant is a compile error.
    let bad_const = dir.join("bad_const.den");
    fs::write(
        &bad_const,
        "\
type Digit = u8 in 0..=9
fn main() {
    d := Digit(10)
    _ := d
}
",
    )
    .expect("write bad_const.den");
    let bad_build = crate::common::denim_cmd()
        .args(["build", bad_const.to_str().unwrap()])
        .output()
        .expect("denim build bad_const");
    assert!(!bad_build.status.success());
    let bad_err = String::from_utf8_lossy(&bad_build.stderr);
    assert!(
        bad_err.contains("`10` does not satisfy `Digit` (`Digit in 0..=9`)"),
        "unexpected error:\n{bad_err}"
    );
}

#[test]
fn l2_string_passes_as_readonly_u8_view_under_san() {
    let dir = temp_dir("l2");

    let ok_src = dir.join("str_view.den");
    fs::write(
        &ok_src,
        "\
fn parse(js: []u8) -> int {
    mut sum := 0
    for b in js {
        sum += int(b)
    }
    return sum
}

fn first_byte(bs: []u8) -> Option[u8] {
    if bs.len == 0 {
        return None
    }
    return Some(bs[0])
}

fn main() {
    n := parse(\"[1, 2]\")
    a := first_byte(\"[1, 2]\") or u8(0)
    empty := first_byte(\"\") or u8(0)
    k := 7
    dyn_s := \"k={k}\"
    dn := parse(dyn_s)
    print(\"{n} {a} {empty} {dn}\")
}
",
    )
    .expect("write str_view.den");

    let (_, run, san_run) = build_emit_and_run_san(&ok_src, &dir, "str_view");
    assert!(run.status.success());
    assert!(san_run.status.success());
    // '['(91) + '1'(49) + ','(44) + ' '(32) + '2'(50) + ']'(93) = 359
    // 'k'(107) + '='(61) + '7'(55) = 223
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), "359 91 0 223");
    assert_eq!(
        String::from_utf8_lossy(&san_run.stdout).trim(),
        "359 91 0 223"
    );

    // Passing a string to `mut []u8` is rejected.
    let bad_src = dir.join("str_mut_view.den");
    fs::write(
        &bad_src,
        "\
fn mutate(mut buf: []u8) {
    buf[0] = 65
}
fn main() {
    mut s := \"abc\"
    mutate(mut s)
}
",
    )
    .expect("write str_mut_view.den");
    let bad = crate::common::denim_cmd()
        .args(["build", bad_src.to_str().unwrap()])
        .output()
        .expect("denim build bad");
    assert!(!bad.status.success());
    let err = String::from_utf8_lossy(&bad.stderr);
    assert!(
        err.contains("cannot pass `string` as `mut []u8`; string bytes are read-only"),
        "unexpected error:\n{err}"
    );
}

#[test]
fn l3_view_compares_with_array_under_san() {
    let dir = temp_dir("l3");
    let src = dir.join("view_eq_arr.den");
    fs::write(
        &src,
        "\
const PNG_MAGIC: [8]u8 = [137, 80, 78, 71, 13, 10, 26, 10]

fn matches_magic(data: []u8) -> bool {
    if data.len < 8 {
        return false
    }
    return data[0..8] == PNG_MAGIC && PNG_MAGIC == data[0..8]
}

fn main() {
    full := [u8(137), 80, 78, 71, 13, 10, 26, 10, 1, 2]
    diff := [u8(137), 80, 78, 71, 13, 10, 26, 99]
    short := full[0..4]
    ok := matches_magic(full)
    neq := full[0..8] != diff && diff != full[0..8]
    diff_len := (short == PNG_MAGIC) == false && (PNG_MAGIC == short) == false && short != PNG_MAGIC
    lit := short == [137, 80, 78, 71] && full[0..0] == []
    print(\"{ok} {neq} {diff_len} {lit}\")
}
",
    )
    .expect("write view_eq_arr.den");

    let (_, run, san_run) = build_emit_and_run_san(&src, &dir, "view_eq_arr");
    assert!(run.status.success());
    assert!(san_run.status.success());
    assert_eq!(
        String::from_utf8_lossy(&run.stdout).trim(),
        "true true true true"
    );
    assert_eq!(
        String::from_utf8_lossy(&san_run.stdout).trim(),
        "true true true true"
    );
}

#[test]
fn l4_alias_and_distinct_under_san() {
    let dir = temp_dir("l4_ok");
    let src = dir.join("alias_distinct.den");
    fs::write(
        &src,
        "\
type RawId = u64
type UserId = distinct u64 {
    fn bump(self) -> UserId {
        return self + 1
    }
}
type Flags = distinct u32
type Port = distinct u16 in 1..=65535
type MyBytes = distinct [..]u8

fn accept_u64(x: u64) -> u64 {
    return x + 2
}

fn accept_raw_id(x: RawId) -> RawId {
    return accept_u64(x)
}

fn lookup(id: UserId) -> UserId {
    return id.bump()
}

fn prev_port(p: Port) -> Port {
    if p > 1 {
        return p - 1
    }
    return p
}

fn main() {
    alias_v := accept_raw_id(RawId(10))
    id := lookup(3)
    raw := u64(id)
    fl := Flags(1) << 3
    p := prev_port(80)
    mut bs := MyBytes{}
    bs.push(7)
    bs.push(9)
    bs2 := bs.clone()
    popped := bs.pop() or 0
    distinct := 5
    print(\"{alias_v} {raw} {fl} {p} {popped} {bs2.len} {distinct}\")
}
",
    )
    .expect("write alias_distinct.den");

    let (_, run, san_run) = build_emit_and_run_san(&src, &dir, "alias_distinct");
    assert!(run.status.success());
    assert!(san_run.status.success());
    assert_eq!(
        String::from_utf8_lossy(&run.stdout).trim(),
        "12 4 8 79 9 2 5"
    );
    assert_eq!(
        String::from_utf8_lossy(&san_run.stdout).trim(),
        "12 4 8 79 9 2 5"
    );

    // `prev_port`'s `p - 1` rule check is proved away when `p > 1`.
    let report = crate::common::denim_cmd()
        .args(["report", "--short"])
        .arg(&src)
        .output()
        .expect("denim report --short");
    assert!(report.status.success());
    let rep_out = String::from_utf8_lossy(&report.stdout);
    assert!(
        !rep_out.contains("fn prev_port"),
        "expected `prev_port` rule check to be proved away, got:\n{rep_out}"
    );
}

#[test]
fn l4_ruled_distinct_traps_under_san() {
    let dir = temp_dir("l4_trap");

    // Ruled distinct operator result traps (`a - Port(2)` with `a == 2` at runtime).
    let trap_src = dir.join("port_trap.den");
    fs::write(
        &trap_src,
        "\
use std.os

type Port = distinct u16 in 1..=65535

fn main() {
    a := Port(os.args().len + 1)
    p := a - Port(2)
    print(\"{p}\")
}
",
    )
    .expect("write port_trap.den");
    let (_, run, san_run) = build_emit_and_run_san(&trap_src, &dir, "port_trap");
    assert!(!run.status.success(), "a - Port(2) must trap");
    assert!(!san_run.status.success(), "a - Port(2) must trap under san");
    let trap_err = String::from_utf8_lossy(&san_run.stderr);
    assert!(
        trap_err.contains("rule failed: Port in 1..=65535"),
        "expected Port rule trap message, got:\n{trap_err}"
    );
}

#[test]
fn l4_reject_mixing_impl_on_alias_and_alias_error_name() {
    let dir = temp_dir("l4_bad");

    // 1. Reject mixing `UserId` and `u64`.
    let mix_src = dir.join("mix.den");
    fs::write(
        &mix_src,
        "\
type UserId = distinct u64
fn f(id: UserId, x: u64) -> UserId {
    return id + x
}
fn main() {
    _ := f(UserId(1), u64(2))
}
",
    )
    .expect("write mix.den");
    let mix_out = crate::common::denim_cmd()
        .args(["check"])
        .arg(&mix_src)
        .output()
        .expect("denim check mix");
    assert!(!mix_out.status.success());
    let mix_err = String::from_utf8_lossy(&mix_out.stderr);
    assert!(
        mix_err.contains("cannot mix `UserId` and `u64` with `+`"),
        "unexpected error:\n{mix_err}"
    );

    // 3. An alias cannot have methods.
    let impl_src = dir.join("impl_alias.den");
    fs::write(
        &impl_src,
        "\
struct Point {
    x: int
}
type Pt = Point {
    fn get(self) -> int {
        return self.x
    }
}
fn main() {
    _ := Point{ x: 1 }
}
",
    )
    .expect("write impl_alias.den");
    let impl_out = crate::common::denim_cmd()
        .args(["check"])
        .arg(&impl_src)
        .output()
        .expect("denim check impl_alias");
    assert!(!impl_out.status.success());
    let impl_err = String::from_utf8_lossy(&impl_out.stderr);
    assert!(
        impl_err.contains("`Pt` is an alias, so it cannot have methods")
            && impl_err.contains("write `type Pt = distinct ...`"),
        "expected the alias methods error, got:\n{impl_err}"
    );

    // 4. Errors print the alias name the source used (`Bytes`, not `[..]u8`).
    let alias_err_src = dir.join("alias_err.den");
    fs::write(
        &alias_err_src,
        "\
type Bytes = [..]u8
fn take(b: Bytes) {
    _ := b
}
fn main() {
    take(42)
}
",
    )
    .expect("write alias_err.den");
    let alias_out = crate::common::denim_cmd()
        .args(["check"])
        .arg(&alias_err_src)
        .output()
        .expect("denim check alias_err");
    assert!(!alias_out.status.success());
    let alias_err = String::from_utf8_lossy(&alias_out.stderr);
    assert!(
        alias_err.contains("expected `Bytes`, got `int`"),
        "expected alias name `Bytes` in error, got:\n{alias_err}"
    );
}

#[test]
fn l5_bracket_alias_conv_and_ruled_alias_trap_under_san() {
    let dir = temp_dir("l5_conv");

    // 1. `[..]int(own r)`, `Ints(own r)` into `own` param, `[4]u8(a)`, and `r[..]` into a view.
    let src = dir.join("l5_ok.den");
    fs::write(
        &src,
        "\
type Row = distinct [..]int
type Ints = [..]int
type Tag = distinct [4]u8

fn keep(own xs: [..]int) -> int {
    mut total := 0
    for v in xs {
        total += v
    }
    return total
}

fn sum_view(xs: []int) -> int {
    mut total := 0
    for v in xs {
        total += v
    }
    return total
}

fn head_byte(a: [4]u8) -> u8 {
    return a[0]
}

fn main() {
    mut r1 := Row([..]int{})
    r1.push(10)
    r1.push(20)
    v := sum_view(r1[..])
    s1 := keep([..]int(own r1))

    mut r2 := Row([..]int{})
    r2.push(3)
    r2.push(4)
    s2 := keep(Ints(own r2))

    t := Tag([u8(7), u8(8), u8(9), u8(10)])
    b := head_byte([4]u8(t))

    print(\"{s1} {s2} {b} {v}\")
}
",
    )
    .expect("write l5_ok.den");
    let (_, run, san_run) = build_emit_and_run_san(&src, &dir, "l5_ok");
    assert!(run.status.success(), "l5_ok failed");
    assert!(san_run.status.success(), "l5_ok failed under san");
    assert_eq!(String::from_utf8_lossy(&san_run.stdout), "30 7 7 30\n");

    // 2. Ruled alias return trap names `Percent in 0..=100`, not `result`.
    let trap_src = dir.join("l5_alias_trap.den");
    fs::write(
        &trap_src,
        "\
use std.os

type Percent = int in 0..=100

fn make(x: int) -> Percent {
    return x
}

fn main() {
    p := make(os.args().len * 101)
    print(\"{p}\")
}
",
    )
    .expect("write l5_alias_trap.den");
    let (_, trun, tsan) = build_emit_and_run_san(&trap_src, &dir, "l5_alias_trap");
    assert!(!trun.status.success(), "ruled alias return must trap");
    assert!(
        !tsan.status.success(),
        "ruled alias return must trap under san"
    );
    let terr = String::from_utf8_lossy(&tsan.stderr);
    assert!(
        terr.contains("rule failed: Percent in 0..=100") && !terr.contains("result"),
        "expected Percent alias name without `result`, got:\n{terr}"
    );
}

#[test]
fn l5_reject_inner_conv_and_use_after_move() {
    let dir = temp_dir("l5_bad_move");

    // 1. `[..]u64(ids)` for `ids: [..]UserId` stays rejected (outer type only).
    let inner_src = dir.join("inner_conv.den");
    fs::write(
        &inner_src,
        "\
type UserId = distinct u64
fn bad(own ids: [..]UserId) -> [..]u64 {
    return [..]u64(own ids)
}
fn main() {
    _ := bad([..]UserId{})
}
",
    )
    .expect("write inner_conv.den");
    let inner_out = crate::common::denim_cmd()
        .args(["check"])
        .arg(&inner_src)
        .output()
        .expect("denim check inner_conv");
    assert!(!inner_out.status.success());
    let inner_err = String::from_utf8_lossy(&inner_out.stderr);
    assert!(
        inner_err.contains("cannot convert `[..]UserId` to `[..]u64`"),
        "unexpected error:\n{inner_err}"
    );

    // 2. Use of `r` after `[..]int(own r)` move is rejected.
    let uam_src = dir.join("use_after_move.den");
    fs::write(
        &uam_src,
        "\
type Row = distinct [..]int
fn keep(own xs: [..]int) -> int {
    return xs.len
}
fn main() {
    mut r := Row([..]int{})
    r.push(1)
    _ := keep([..]int(own r))
    print(\"{r.len}\")
}
",
    )
    .expect("write use_after_move.den");
    let uam_out = crate::common::denim_cmd()
        .args(["check"])
        .arg(&uam_src)
        .output()
        .expect("denim check use_after_move");
    assert!(!uam_out.status.success());
    let uam_err = String::from_utf8_lossy(&uam_out.stderr);
    assert!(
        uam_err.contains("moved"),
        "expected move error, got:\n{uam_err}"
    );
}

#[test]
fn l5_reject_hints_ruled_alias_and_cycle() {
    let dir = temp_dir("l5_bad_msgs");

    // 1. Hints: `r[..]` for read-only view target, `[..]int(own r)` for owned target.
    let hints_src = dir.join("hints.den");
    fs::write(
        &hints_src,
        "\
type Row = distinct [..]int
fn take_view(xs: []int) -> int {
    return xs.len
}
fn keep(own xs: [..]int) -> int {
    return xs.len
}
fn main() {
    r := Row([..]int{})
    _ := take_view(r)
    _ := keep(own r)
}
",
    )
    .expect("write hints.den");
    let hints_out = crate::common::denim_cmd()
        .args(["check"])
        .arg(&hints_src)
        .output()
        .expect("denim check hints");
    assert!(!hints_out.status.success());
    let hints_err = String::from_utf8_lossy(&hints_out.stderr);
    assert!(
        hints_err.contains("r[..]") && hints_err.contains("[..]int(own r)"),
        "expected `r[..]` and `[..]int(own r)` hints, got:\n{hints_err}"
    );

    // 2. Literal outside ruled alias matches distinct wording, not `call violates requirement`.
    let lit_src = dir.join("ruled_alias_lit.den");
    fs::write(
        &lit_src,
        "\
type Percent = int in 0..=100
fn take(p: Percent) -> int {
    return p
}
fn main() {
    _ := take(101)
}
",
    )
    .expect("write ruled_alias_lit.den");
    let lit_out = crate::common::denim_cmd()
        .args(["check"])
        .arg(&lit_src)
        .output()
        .expect("denim check ruled_alias_lit");
    assert!(!lit_out.status.success());
    let lit_err = String::from_utf8_lossy(&lit_out.stderr);
    assert!(
        lit_err.contains("`101` does not satisfy `Percent` (`Percent in 0..=100`)")
            && !lit_err.contains("call violates requirement"),
        "expected ruled alias literal error, got:\n{lit_err}"
    );

    // 3. Alias cycle hint drops `use a struct with ref`.
    let cyc_src = dir.join("alias_cycle.den");
    fs::write(
        &cyc_src,
        "\
type A = B
type B = A
fn main() {
}
",
    )
    .expect("write alias_cycle.den");
    let cyc_out = crate::common::denim_cmd()
        .args(["check"])
        .arg(&cyc_src)
        .output()
        .expect("denim check alias_cycle");
    assert!(!cyc_out.status.success());
    let cyc_err = String::from_utf8_lossy(&cyc_out.stderr);
    assert!(
        cyc_err.contains("refers to itself in a cycle")
            && cyc_err.contains("break the cycle")
            && !cyc_err.contains("`struct`")
            && !cyc_err.contains("`ref`"),
        "expected alias cycle hint without struct/ref, got:\n{cyc_err}"
    );
}

#[test]
fn r4_view_conv_slice_hint_and_non_fn_call_message() {
    let dir = temp_dir("r4_msgs");

    // 1. `[]int(r)` for `r: Row` suggests `r[..]` instead of "expects a value with underlying type `[]int`".
    let view_conv_src = dir.join("view_conv.den");
    fs::write(
        &view_conv_src,
        "\
type Row = distinct [..]int
fn main() {
    r := Row([..]int{})
    _ := []int(r)
}
",
    )
    .expect("write view_conv.den");
    let out = crate::common::denim_cmd()
        .args(["check"])
        .arg(&view_conv_src)
        .output()
        .expect("denim check view_conv");
    assert!(!out.status.success());
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(
        err.contains("take a read-only view with `r[..]`")
            && !err.contains("expects a value with underlying type"),
        "expected `r[..]` hint for `[]int(r)`, got:\n{err}"
    );

    // 2. Calling a non-function says "only functions, closures, and conversions can be called".
    let non_fn_src = dir.join("non_fn.den");
    fs::write(
        &non_fn_src,
        "\
fn main() {
    x := 1
    _ := [1, 2](x)
}
",
    )
    .expect("write non_fn.den");
    let out = crate::common::denim_cmd()
        .args(["check"])
        .arg(&non_fn_src)
        .output()
        .expect("denim check non_fn");
    assert!(!out.status.success());
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(
        err.contains("only functions, closures, and conversions can be called")
            && !err.contains("integer conversions"),
        "expected updated conversions wording, got:\n{err}"
    );
}

#[test]
fn l6_list_try_list_view_clone_and_proved_index_under_san() {
    let dir = temp_dir("l6_run");
    let src = dir.join("l6_run.den");
    fs::write(
        &src,
        "\
use std.mem

fn keep(own xs: [..]int) -> int {
    mut s := 0
    for x in xs {
        s += x
    }
    return s
}

fn proved_idx() -> int {
    xs := [..]int{10, 20, 30}
    return xs[2]
}

fn try_ok() -> Result[int, _] {
    xs := [u8(0x89), 0x50][..].try_clone()?
    return Ok(int(xs[0]) + int(xs[1]))
}

fn main() {
    rows := [..][..]int{[..]int{4}, [..]int{5, 6}}
    a := [..]int{1, 2}
    b := [..]int{3}
    nested := [..][..]int{own a, own b}
    arr := [10, 20, 30]
    v := arr[0..2]
    k1 := keep(v.clone())
    t1 := v.try_clone() or [..]int{}
    arena := mem.Arena.new(4096)
    mut k2 := [..]int{}
    with Alloc = arena.alloc() {
        k2 = v.clone_in(mem.heap)
    }
    ok := try_ok() or 0
    print(\"{rows[1][1]} {nested[0].len} {k1} {t1.len} {k2.len} {ok} {proved_idx()}\")
}
",
    )
    .expect("write l6_run.den");

    let (_, run, san_run) = build_emit_and_run_san(&src, &dir, "l6_run");
    let expected = "6 2 30 2 2 217 30\n";
    assert!(run.status.success(), "binary failed");
    assert_eq!(String::from_utf8_lossy(&run.stdout), expected);
    assert!(san_run.status.success(), "san binary failed");
    assert_eq!(String::from_utf8_lossy(&san_run.stdout), expected);

    // Layer 1 proves `xs[2]` after `xs := list(10, 20, 30)` (`denim report --short`).
    let rep_out = crate::common::denim_cmd()
        .args(["report", "--short"])
        .arg(&src)
        .output()
        .expect("denim report l6_run");
    assert!(rep_out.status.success(), "denim report failed");
    let rep_txt = format!(
        "{}{}",
        String::from_utf8_lossy(&rep_out.stdout),
        String::from_utf8_lossy(&rep_out.stderr)
    );
    assert!(
        !rep_txt.contains("in proved_idx:"),
        "expected `xs[2]` in proved_idx to be proved away, got report:\n{rep_txt}"
    );
}

#[test]
fn l6_try_reserve_oom_frees_locals_under_san() {
    let dir = temp_dir("l6_try_oom");
    let src = dir.join("try_oom.den");
    fs::write(
        &src,
        "\
use std.mem

fn main() {
    lim := mem.Limit.new(64)
    mut failed := false
    with Alloc = lim.alloc() {
        a := [..]int{1, 2, 3}
        b := [..]int{4, 5}
        mut xs := [..][..]int{}
        res := xs.try_reserve(2)
        switch res {
            case Ok:
                xs.push(own a)
                xs.push(own b)
                failed = false
            case Err(_):
                failed = true
        }
    }
    print(\"{failed} {lim.used()}\")
}
",
    )
    .expect("write try_oom.den");

    let (_, run, san_run) = build_emit_and_run_san(&src, &dir, "try_oom");
    let expected = "true 0\n";
    assert!(run.status.success(), "binary failed");
    assert_eq!(String::from_utf8_lossy(&run.stdout), expected);
    assert!(san_run.status.success(), "san binary failed");
    assert_eq!(String::from_utf8_lossy(&san_run.stdout), expected);
}

#[test]
fn l6_reject_fixes_shadowing_and_alloc_none() {
    let dir = temp_dir("l6_rejects");

    let cases: [(&str, &str, &str); 8] = [
        (
            "empty_list.den",
            "fn main() {\n    _ := list()\n}\n",
            "hint: write the element type: `[..]T{}`",
        ),
        (
            "jagged.den",
            "fn main() {\n    _ := [[4], [5, 6]]\n}\n",
            "fix │ _ := [..][..]int{ {4}, {5, 6} }",
        ),
        (
            "bracket_for_list.den",
            "fn keep(own xs: [..]int) -> int {\n    return xs.len\n}\nfn main() {\n    _ := keep([1, 2])\n}\n",
            "fix │ _ := keep([..]int{1, 2})",
        ),
        (
            "empty_bracket_for_list.den",
            "fn keep(own xs: [..]int) -> int {\n    return xs.len\n}\nfn main() {\n    _ := keep([])\n}\n",
            "fix │ _ := keep([..]int{})",
        ),
        (
            "need_own.den",
            "fn main() {\n    a := [..]int{1, 2}\n    _ := [..][..]int{a}\n}\n",
            "fix │ _ := [..][..]int{own a}",
        ),
        (
            "shadow_err.den",
            "fn main() {\n    list := 42\n    _ := list(1)\n}\n",
            "cannot call value of type `int`",
        ),
        (
            "alloc_none_list.den",
            "use std.mem\nfn f() -> int {\n    with Alloc = mem.none {\n        xs := [..]int{1, 2}\n        return xs.len\n    }\n}\nfn main() {}\n",
            "`[..]T{...}` allocation",
        ),
        (
            "alloc_none_view_clone.den",
            "use std.mem\nfn f(v: []int) -> int {\n    with Alloc = mem.none {\n        c := v.clone()\n        return c.len\n    }\n}\nfn main() {}\n",
            "`.clone()` allocation",
        ),
    ];

    for (name, code, want) in cases {
        let p = dir.join(name);
        fs::write(&p, code).expect("write reject case");
        let out = crate::common::denim_cmd()
            .args(["check"])
            .arg(&p)
            .output()
            .expect("denim check");
        assert!(!out.status.success(), "{name} should fail");
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(err.contains(want), "{name}: expected `{want}` in:\n{err}");
    }
}

const R6_REJECT_CASES: &[(&str, &str, &[&str], &[&str])] = &[
    (
        "hide_print.den",
        "fn main() {\n    print := 5\n    print(\"hi\")\n}\n",
        &[
            "`print` here is the local from line 2, which hides the built-in",
            "hint: rename the local",
        ],
        &[],
    ),
    (
        "hide_pkg_call.den",
        "use std.os\nfn main() {\n    os := 5\n    _ := os.args()\n}\n",
        &[
            "`os` here is the local from line 3, which hides package `os`",
            "hint: rename the local",
        ],
        &["unused import"],
    ),
    (
        "hide_pkg_field.den",
        "use std.mem\nfn main() {\n    mem := 5\n    _ := mem.heap\n}\n",
        &[
            "`mem` here is the local from line 3, which hides package `mem`",
            "hint: rename the local",
        ],
        &["unused import"],
    ),
    (
        "unknown_type_case.den",
        "struct MachO {\n    a: int,\n}\nenum Fail {\n    Bad,\n}\nfn f(x: int) -> Result[Macho, Fail] {\n    if x > 1 {\n        return Ok(MachO{a: 1})\n    }\n    return Err(Fail.Bad)\n}\nfn main() {\n    _ := f(1)\n}\n",
        &[
            "unknown type `Macho`",
            "fix │ fn f(x: int) -> Result[MachO, Fail] {",
            "the type is `MachO`",
        ],
        &["cannot tell the", "check the spelling"],
    ),
    (
        "unknown_type_spelling.den",
        "enum Fail {\n    Bad,\n}\nfn f() -> Result[Nothing, Fail] {\n    return Err(Fail.Bad)\n}\nfn main() {\n    _ := f()\n}\n",
        &["unknown type `Nothing`", "check the spelling"],
        &["cannot tell the"],
    ),
    (
        "interp_escaped_quote.den",
        "fn f(s: string) -> string {\n    return s\n}\nfn main() {\n    print(\"{f(\\\"ab\\\")}\")\n}\n",
        &[
            "`\\\"` is not allowed inside `{}`",
            "inside `{}` write a string with plain quotes",
        ],
        &["unrecognized character", "unescaped `}`", "unclosed"],
    ),
    (
        "list_extend.den",
        "fn main() {\n    mut xs := [..]u8{}\n    ys := [..]u8{}\n    xs.extend(ys)\n    print(xs.len)\n}\n",
        &["`[..]u8` has no method `extend`", "fix │ xs.append(ys)"],
        &[],
    ),
    (
        "string_raw_str.den",
        "fn main() {\n    s := \"abc\"\n    print(s.raw_str())\n}\n",
        &[
            "`string` has no method `raw_str`",
            "a `string` already is text",
        ],
        &[],
    ),
    (
        "list_no_such_method.den",
        "fn main() {\n    mut xs := [..]u8{}\n    xs.grow(1)\n}\n",
        &["`[..]u8` has no method `grow`"],
        &["hint:", "fix"],
    ),
    (
        "hide_pkg_param.den",
        "use std.os\nfn pick(os: int) -> int {\n    _ := os.args()\n    return os\n}\nfn main() {\n    _ := pick(1)\n}\n",
        &[
            "`os` here is the parameter from line 2, which hides package `os`",
            "hint: rename the parameter",
        ],
        &["is the local", "rename the local"],
    ),
    (
        "hide_print_param.den",
        "fn pick(print: int) {\n    print(\"hi\")\n}\nfn main() {\n    pick(1)\n}\n",
        &[
            "`print` here is the parameter from line 1, which hides the built-in",
            "hint: rename the parameter",
        ],
        &["is the local", "rename the local"],
    ),
    (
        "empty_unknown.den",
        "fn main() {\n    _ := list()\n}\n",
        &["hint: write the element type: `[..]T{}`"],
        &["fix │", "[..]int{}"],
    ),
    (
        "empty_typed.den",
        "fn main() {\n    _ := list[u8]()\n}\n",
        &["fix │ _ := [..]u8{}"],
        &[],
    ),
    (
        "jagged_singular.den",
        "fn main() {\n    _ := [[4], [5, 6]]\n}\n",
        &[
            "expected 1 element, got 2",
            "fix │ _ := [..][..]int{ {4}, {5, 6} }",
        ],
        &["expected 1 elements"],
    ),
    (
        "two_move.den",
        "fn two(own x: [..]int, own y: [..]int) -> int {\n    return x.len + y.len\n}\nfn main() {\n    a := [..]int{1, 2}\n    _ := two(own a, own a)\n}\n",
        &["`a` is moved twice in this call"],
        &["previous pass of the loop"],
    ),
    (
        "list_two_move.den",
        "fn main() {\n    a := [..]int{1, 2}\n    _ := [..][..]int{own a, own a}\n}\n",
        &["`a` is moved twice in this call"],
        &["previous pass of the loop"],
    ),
    (
        "bare_list.den",
        "fn main() {\n    f := list\n    _ := f\n}\n",
        &["unknown variable `list`"],
        &[],
    ),
    (
        "bare_try_list.den",
        "fn main() {\n    f := try_list\n    _ := f\n}\n",
        &["unknown variable `try_list`"],
        &[],
    ),
];

#[test]
fn r6_messages_hiding_empty_list_double_move_and_bare_builtin() {
    let dir = temp_dir("r6_msgs");
    for (name, code, must_have, must_not) in R6_REJECT_CASES {
        let p = dir.join(name);
        fs::write(&p, code).expect("write r6 case");
        let out = crate::common::denim_cmd()
            .args(["check"])
            .arg(&p)
            .output()
            .expect("denim check");
        assert!(!out.status.success(), "{name} should fail");
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(!err.contains("note  "), "{name} emitted `note`:\n{err}");
        for w in *must_have {
            assert!(err.contains(w), "{name}: expected `{w}` in:\n{err}");
        }
        for b in *must_not {
            assert!(!err.contains(b), "{name}: unexpected `{b}` in:\n{err}");
        }
    }
}

#[test]
fn g5_interpolated_integer_literals_compile_cleanly_under_sanitizers() {
    let dir = temp_dir("g5-interp-lits");
    let src = dir.join("lits.den");
    fs::write(
        &src,
        r#"
const BIG_I64: i64 = 3000000000
const BIG_U64: u64 = 5000000000

fn main() {
    x := 9
    print("{1048576} {x}")
    print("{-42} {-2147483648}")
    print("{i64(3000000000)} {u32(3000000000)} {BIG_I64} {BIG_U64}")
}
"#,
    )
    .expect("write lits.den");

    let (_, run, san_run) = build_emit_and_run_san(&src, &dir, "lits");
    let expected = "1048576 9\n-42 -2147483648\n3000000000 3000000000 3000000000 5000000000\n";
    assert!(run.status.success(), "binary failed");
    assert_eq!(String::from_utf8_lossy(&run.stdout), expected);
    assert!(san_run.status.success(), "san binary failed");
    assert_eq!(String::from_utf8_lossy(&san_run.stdout), expected);
}

const R8_HIDDEN_BUILTIN_CASES: &[(&str, &str, &[&str])] = &[
    (
        "enum_err.den",
        "enum Err { Bad }\nfn f() -> Result[int, Err] {\n    return Err(Err.Bad)\n}\nfn main() {}\n",
        &[
            "`Err` is a reserved built-in name and cannot be declared as an enum",
            "fix │ enum MyErr { Bad }",
        ],
    ),
    (
        "enum_ok.den",
        "enum Ok { Yes }\nfn f() -> Result[Ok, int] {\n    return Ok(Ok.Yes)\n}\nfn main() {}\n",
        &[
            "`Ok` is a reserved built-in name and cannot be declared as an enum",
            "fix │ enum MyOk { Yes }",
        ],
    ),
    (
        "struct_some.den",
        "struct Some { v: int }\nfn f() -> Option[Some] {\n    return Some(Some{ v: 1 })\n}\nfn main() {}\n",
        &[
            "`Some` is a reserved built-in name and cannot be declared as a struct",
            "fix │ struct MySome { v: int }",
        ],
    ),
    (
        "enum_none.den",
        "enum None { Empty }\nfn f() -> Option[None] {\n    return None\n}\nfn main() {}\n",
        &[
            "`None` is a reserved built-in name and cannot be declared as an enum",
            "fix │ enum MyNone { Empty }",
        ],
    ),
    (
        "struct_none.den",
        "struct None { v: int }\nfn f() -> Option[int] {\n    return None\n}\nfn main() {}\n",
        &[
            "`None` is a reserved built-in name and cannot be declared as a struct",
            "fix │ struct MyNone { v: int }",
        ],
    ),
    (
        "enum_print.den",
        "enum print { Msg }\nfn main() {\n    print(\"hi\")\n}\n",
        &[
            "`print` is a reserved built-in name and cannot be declared as an enum",
            "fix │ enum my_print { Msg }",
        ],
    ),
    (
        "type_alias_err.den",
        "type Err = int\nfn f() -> Result[int, int] { return Err(1) }\nfn main() {}\n",
        &[
            "`Err` is a reserved built-in name and cannot be declared as a type",
            "fix │ type MyErr = int",
        ],
    ),
    (
        "type_distinct_err_lit.den",
        "type Err = distinct int\nfn f() -> Result[int, Err] { return Err(1) }\nfn main() {}\n",
        &[
            "`Err` is a reserved built-in name and cannot be declared as a type",
            "fix │ type MyErr = distinct int",
        ],
    ),
    (
        "type_distinct_err_var.den",
        "type Err = distinct int\nfn f(x: int) -> Result[int, Err] { return Err(x) }\nfn main() {}\n",
        &[
            "`Err` is a reserved built-in name and cannot be declared as a type",
            "fix │ type MyErr = distinct int",
        ],
    ),
    (
        "type_ruled_err.den",
        "type Err = int in 0..=10\nfn f() -> Result[int, int] { return Err(1) }\nfn main() {}\n",
        &[
            "`Err` is a reserved built-in name and cannot be declared as a type",
            "fix │ type MyErr = int in 0..=10",
        ],
    ),
    (
        "type_alias_some.den",
        "type Some = int\nfn f() -> Option[int] { return Some(1) }\nfn main() {}\n",
        &[
            "`Some` is a reserved built-in name and cannot be declared as a type",
            "fix │ type MySome = int",
        ],
    ),
    (
        "type_alias_ok.den",
        "type Ok = int\nfn f() -> Result[int, int] { return Ok(1) }\nfn main() {}\n",
        &[
            "`Ok` is a reserved built-in name and cannot be declared as a type",
            "fix │ type MyOk = int",
        ],
    ),
];

#[test]
fn r8_hidden_builtin_types_diagnostics() {
    let dir = temp_dir("r8_hidden_types");
    for (name, code, must_have) in R8_HIDDEN_BUILTIN_CASES {
        let p = dir.join(name);
        fs::write(&p, code).expect("write hidden builtin type case");
        let out = crate::common::denim_cmd()
            .args(["check"])
            .arg(&p)
            .output()
            .expect("denim check");
        assert!(!out.status.success(), "{name} should fail");
        let err = String::from_utf8_lossy(&out.stderr);
        for w in *must_have {
            assert!(err.contains(w), "{name}: expected `{w}` in:\n{err}");
        }
    }
}

#[test]
fn string_methods_and_cursors_under_san_and_unproved_error() {
    let dir = temp_dir("string_methods_cursors");
    let src = include_str!("../../../../tests/run/213_string_methods_and_cursors.den");
    assert_eq!(
        crate::common::compile_and_run_sanitized(&dir, src, false),
        "ok:true:true:true:true:2:6:hi:bar:foo:k=v:3:3:0:3:a:b:c"
    );

    let pkg_dir = dir.join("unproved_split_pkg");
    fs::create_dir_all(pkg_dir.join("src")).expect("mkdir pkg/src");
    fs::write(
        pkg_dir.join("package.toml"),
        "[package]\nname = \"splitcheck\"\nversion = \"0.1.0\"\n\n[checks]\nunproved = \"error\"\n",
    )
    .expect("write package.toml");
    fs::write(
        pkg_dir.join("src/main.den"),
        "\
fn main() {
    mut count := 0
    for part in \"a,b,c\".split(\",\") {
        if !part.is_empty() && count < 1000 {
            count += 1
        }
    }
    for _ in \"ab\".chars() {
        if count < 1000 {
            count += 1
        }
    }
    print(\"{count}\")
}
",
    )
    .expect("write main.den");

    let check_out = crate::common::denim_cmd()
        .current_dir(&pkg_dir)
        .args(["check", "."])
        .output()
        .expect("denim check under unproved = error");
    assert!(
        check_out.status.success(),
        "expected unproved = \"error\" to accept `for` over `split`, got:\n{}",
        String::from_utf8_lossy(&check_out.stderr)
    );

    let run_out = crate::common::denim_cmd()
        .current_dir(&pkg_dir)
        .args(["run", "."])
        .output()
        .expect("denim run under unproved = error");
    assert!(
        run_out.status.success(),
        "denim run failed:\n{}",
        String::from_utf8_lossy(&run_out.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run_out.stdout).trim(), "5");
}

#[test]
fn bytes_strings_and_path_under_san() {
    let dir = temp_dir("bytes_strings_path_san");
    for (name, src) in [
        (
            "bytes_utf8",
            include_str!("../../../../tests/run/214_bytes_utf8_raw_str_and_slice_conv.den"),
        ),
        (
            "std_strings",
            include_str!("../../../../tests/run/215_std_strings.den"),
        ),
        (
            "std_path",
            include_str!("../../../../tests/run/216_std_path.den"),
        ),
    ] {
        let sub = dir.join(name);
        fs::create_dir_all(&sub).expect("mkdir sub");
        assert_eq!(
            crate::common::compile_and_run_sanitized(&sub, src, false),
            "ok",
            "sanitized run failed for {name}"
        );
    }
}

#[test]
fn raw_string_crlf_file_matches_lf_len_under_san() {
    let dir = temp_dir("raw_string_crlf_san");
    let lf_src = "fn main() {\n    s := `first\n    second\nthird`\n    bs := []u8(s)\n    print(\"{s.len}:{bs[5]}\")\n}\n";
    let crlf_src = lf_src.replace('\n', "\r\n");

    let lf_dir = dir.join("lf");
    let crlf_dir = dir.join("crlf");
    fs::create_dir_all(&lf_dir).expect("mkdir lf");
    fs::create_dir_all(&crlf_dir).expect("mkdir crlf");

    let lf_out = crate::common::compile_and_run_sanitized(&lf_dir, lf_src, false);
    let crlf_out = crate::common::compile_and_run_sanitized(&crlf_dir, &crlf_src, false);
    assert_eq!(lf_out, "22:10");
    assert_eq!(crlf_out, lf_out);
}

#[test]
fn string_slice_byte_bounds_only_under_san() {
    let dir = temp_dir("string_slice_byte_bounds");
    let valid_src = dir.join("valid.den");
    fs::write(
        &valid_src,
        "\
use std.strings

fn whole(s: string) -> string {
    return s[..]
}

fn main() {
    s := \"héllo\"
    a := whole(s)
    b := s[0..1]
    c := s[1..3]
    d := s[3..6]
    e := s[0..=0]
    f := s[1..=2]
    mid := s[2..3]
    mb := []u8(mid)
    idx := s.index_of(\"o\") or -1
    sw := s.starts_with(\"ab\")
    ew := s.ends_with(\"abcd\")
    rep := strings.replace(s[0..3], \"\", \"-\")
    print(\"{a.len}|{b}|{c}|{d}|{e}|{f}|{mb[0]}|{idx}|{sw}|{ew}|{rep}\")
}
",
    )
    .expect("write valid.den");

    let (_, run, san_run) = build_emit_and_run_san(&valid_src, &dir, "valid");
    let expected = "6|h|é|llo|h|é|169|5|false|false|-h-é-\n";
    assert!(
        run.status.success(),
        "valid binary failed: {}",
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout), expected);
    assert!(
        san_run.status.success(),
        "valid san binary failed: {}",
        String::from_utf8_lossy(&san_run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&san_run.stdout), expected);

    // Prover removes all slice bounds checks when indices are within `0..=s.len`.
    let whole_src = dir.join("whole_only.den");
    fs::write(
        &whole_src,
        "fn whole(s: string) -> string {\n    return s[..]\n}\nfn mid() -> string {\n    s := \"héllo\"\n    return s[2..3]\n}\nfn main() {\n    _ := whole(\"ok\")\n    _ := mid()\n}\n",
    )
    .expect("write whole_only.den");
    let check_out = crate::common::denim_cmd()
        .args(["check"])
        .arg(&whole_src)
        .output()
        .expect("denim check whole_only");
    assert!(check_out.status.success());
    let check_txt = String::from_utf8_lossy(&check_out.stdout);
    assert!(
        check_txt.contains("0 run at runtime"),
        "expected in-bounds string slices to prove all checks, got:\n{check_txt}"
    );

    // Out-of-bounds byte slice still traps with exit 70.
    let oob_src = dir.join("oob.den");
    fs::write(
        &oob_src,
        "use std.os\nfn main() {\n    s := \"héllo\"\n    n := os.args().len + 7\n    print(s[0..n])\n}\n",
    )
    .expect("write oob.den");
    let (_, oob_run, oob_san) = build_emit_and_run_san(&oob_src, &dir, "oob");
    assert_eq!(oob_run.status.code(), Some(70));
    assert_eq!(oob_san.status.code(), Some(70));
    assert!(
        String::from_utf8_lossy(&oob_san.stderr)
            .contains("slice bounds 0..8 out of range for length 6"),
        "expected slice bounds trap, got:\n{}",
        String::from_utf8_lossy(&oob_san.stderr)
    );
}

#[test]
fn prover_length_facts_u8_view_and_list_field_unproved_error() {
    let dir = temp_dir("len_u8_list_field");
    fs::write(
        dir.join("package.toml"),
        "[package]\nname = \"lenfacts\"\nversion = \"0.1.0\"\n\n[checks]\nunproved = \"error\"\n",
    )
    .expect("write package.toml");
    let src_dir = dir.join("src");
    fs::create_dir_all(&src_dir).expect("mkdir src");
    let main_pk = src_dir.join("main.den");
    fs::write(
        &main_pk,
        "\
struct Holder {
    items: [..]int
}

fn byte_at(s: string, i: int) -> u8 {
    assert(i >= 0 && i < s.len)
    b := []u8(s)
    return b[i]
}

fn main() {
    h := Holder{ items: [..]int{10, 20, 30} }
    b := []u8(\"denim\")
    c := byte_at(\"hi\", 1)
    print(\"{h.items[0]} {h.items[2]} {b[4]} {c}\")
}
",
    )
    .expect("write main.den");

    let check_out = crate::common::denim_cmd()
        .args(["check"])
        .arg(&dir)
        .output()
        .expect("denim check lenfacts");
    assert!(
        check_out.status.success(),
        "expected unproved = \"error\" to pass, got:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&check_out.stdout),
        String::from_utf8_lossy(&check_out.stderr),
    );

    let (_, run, san_run) = build_emit_and_run_san(&main_pk, &dir, "lenfacts");
    let expected = "10 30 109 105\n";
    assert!(run.status.success());
    assert_eq!(String::from_utf8_lossy(&run.stdout), expected);
    assert!(san_run.status.success());
    assert_eq!(String::from_utf8_lossy(&san_run.stdout), expected);
}

const FORMAT_SPEC_E2E_SRC: &str = r#"
use std.mem
use std.strings

struct Boxed {
    v: int
}

enum Color {
    Red
}

fn main() {
    n := 42
    neg := -5
    neg2 := -255
    b := u8(10)
    bmax := u8(255)
    big := i64(3000000000)
    neg64 := i64(-255)
    min64 := i64(-9223372036854775807) - i64(1)
    name := "ada"
    cafe := "café"
    euro := "€"
    grin := "😀"
    t := true
    f := false

    // Compare built strings and print output for every spec on int, u8, i64, string, bool.
    l1 := "|{n:7}|{n:-7}|{n:04}|{n:x}|{n:X}|{n:b}|{n:08x}|{n:-8x}|{n:08b}|"
    assert(l1 == "|     42|42     |0042|2a|2A|101010|0000002a|2a      |00101010|")
    print("|{n:7}|{n:-7}|{n:04}|{n:x}|{n:X}|{n:b}|{n:08x}|{n:-8x}|{n:08b}|")

    l2 := "|{neg:04}|{neg:4}|{neg:-4}|{neg:b}|{neg:06b}|{neg2:x}|{neg2:X}|{neg2:05x}|"
    assert(l2 == "|-005|  -5|-5  |-101|-00101|-ff|-FF|-00ff|")
    print("|{neg:04}|{neg:4}|{neg:-4}|{neg:b}|{neg:06b}|{neg2:x}|{neg2:X}|{neg2:05x}|")

    l3 := "|{b:5}|{b:-5}|{b:04}|{b:x}|{b:X}|{b:b}|{b:08b}|{bmax:04x}|{bmax:X}|"
    assert(l3 == "|   10|10   |0010|a|A|1010|00001010|00ff|FF|")
    print("|{b:5}|{b:-5}|{b:04}|{b:x}|{b:X}|{b:b}|{b:08b}|{bmax:04x}|{bmax:X}|")

    l4 := "|{big:12}|{big:-12}|{big:012}|{big:x}|{big:X}|{neg64:x}|{neg64:05}|{min64:x}|"
    assert(l4 == "|  3000000000|3000000000  |003000000000|b2d05e00|B2D05E00|-ff|-0255|-8000000000000000|")
    print("|{big:12}|{big:-12}|{big:012}|{big:x}|{big:X}|{neg64:x}|{neg64:05}|{min64:x}|")

    l5 := "|{name:6}|{name:-6}|{name:2}|{cafe:6}|{cafe:-6}|{euro:3}|{grin:-3}|"
    assert(l5 == "|   ada|ada   |ada|  café|café  |  €|😀  |")
    print("|{name:6}|{name:-6}|{name:2}|{cafe:6}|{cafe:-6}|{euro:3}|{grin:-3}|")

    l6 := "|{t:6}|{t:-6}|{f:7}|{f:-7}|{Boxed{v: 15}.v:04x}|{Color.Red:12}|{Color.Red:-12}|"
    assert(l6 == "|  true|true  |  false|false  |000f|   Color.Red|Color.Red   |")
    print("|{t:6}|{t:-6}|{f:7}|{f:-7}|{Boxed{v: 15}.v:04x}|{Color.Red:12}|{Color.Red:-12}|")

    // Non-UTF-8 bytes each count as 1 character.
    mut b1 := strings.Builder{}
    b1.write([u8(0x61), u8(0xff), u8(0x62)][..])
    raw1 := b1.finish()
    r1 := "|{raw1:5}|{raw1:-5}|"
    // `raw1` is 3 bytes = 3 chars, so width 5 adds 2 spaces on each side: 3 + 2*(3+2) = 13 bytes.
    assert(r1.len == 13)
    rb1 := []u8(r1)
    assert(rb1[0] == '|' && rb1[1] == ' ' && rb1[2] == ' ' && rb1[3] == 'a' && rb1[4] == 0xff && rb1[5] == 'b')
    assert(rb1[6] == '|' && rb1[7] == 'a' && rb1[8] == 0xff && rb1[9] == 'b' && rb1[10] == ' ' && rb1[11] == ' ' && rb1[12] == '|')

    mut b2 := strings.Builder{}
    b2.write([u8(0xc3), u8(0xa9), u8(0xff)][..])
    raw2 := b2.finish()
    r2 := "|{raw2:4}|"
    // `é` (2 bytes, 1 char) + 0xff (1 byte, 1 char) = 2 chars -> 2 leading spaces; len = 1+2+3+1 = 7.
    assert(r2.len == 7)
    rb2 := []u8(r2)
    assert(rb2[1] == ' ' && rb2[2] == ' ' && rb2[3] == 0xc3 && rb2[4] == 0xa9 && rb2[5] == 0xff)

    mut b3 := strings.Builder{}
    b3.write([u8(0xe2), u8(0x82)][..])
    raw3 := b3.finish()
    r3 := "|{raw3:4}|"
    // Truncated 3-byte UTF-8 -> 2 invalid bytes = 2 chars -> 2 leading spaces; len = 1+2+2+1 = 6.
    assert(r3.len == 6)
    print("{r1.len} {r2.len} {r3.len}")
    print("|{raw1:5}|{raw1:-5}|")

    // `print` with specs works inside `with Alloc = mem.none` without allocating.
    with Alloc = mem.none {
        print("|{n:7}|{name:-6}|{t:6}|{neg:04}|{neg2:x}|")
    }
}
"#;

#[test]
fn format_spec_runtime_print_built_string_utf8_and_alloc_none() {
    let dir = temp_dir("fmt-spec-e2e");
    let src = dir.join("fmt_spec.den");
    fs::write(&src, FORMAT_SPEC_E2E_SRC).expect("write fmt_spec.den");

    let (_, run, san_run) = build_emit_and_run_san(&src, &dir, "fmt_spec");
    let mut expected = Vec::new();
    expected.extend_from_slice(
        concat!(
            "|     42|42     |0042|2a|2A|101010|0000002a|2a      |00101010|\n",
            "|-005|  -5|-5  |-101|-00101|-ff|-FF|-00ff|\n",
            "|   10|10   |0010|a|A|1010|00001010|00ff|FF|\n",
            "|  3000000000|3000000000  |003000000000|b2d05e00|B2D05E00|-ff|-0255|-8000000000000000|\n",
            "|   ada|ada   |ada|  café|café  |  €|😀  |\n",
            "|  true|true  |  false|false  |000f|   Color.Red|Color.Red   |\n",
            "13 7 6\n",
        )
        .as_bytes(),
    );
    expected.extend_from_slice(b"|  a\xffb|a\xffb  |\n");
    expected.extend_from_slice(b"|     42|ada   |  true|-005|-ff|\n");
    assert!(
        run.status.success(),
        "binary failed: {}",
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(run.stdout, expected);
    assert!(
        san_run.status.success(),
        "san binary failed: {}",
        String::from_utf8_lossy(&san_run.stderr)
    );
    assert_eq!(san_run.stdout, expected);
}

const STD_RAND_E2E_SRC: &str = r#"
use std.math
use std.mem
use std.rand

enum CheckFail {
    Mismatch
}

fn target_int_max() -> int {
    mut m := 1
    for _ in 0..70 {
        m = math.sat_mul(m, 2)
    }
    return m
}

fn check_rand() -> Result[void, CheckFail] {
    with Alloc = mem.none {
        // Pin the first six outputs of Pcg64.new(42) so the sequence can never drift.
        mut rng := rand.Pcg64.new(u64(42))
        v0 := rng.next_u64()
        v1 := rng.next_u64()
        v2 := rng.next_u64()
        v3 := rng.next_u64()
        v4 := rng.next_u64()
        v5 := rng.next_u64()
        if v0 != u64(7300106876089141621) || v1 != u64(2769834306095859105) {
            return Err(CheckFail.Mismatch)
        }
        if v2 != u64(w64(0xe19f13d2935b5cb6)) || v3 != u64(761262348246853872) {
            return Err(CheckFail.Mismatch)
        }
        if v4 != u64(1614268387396273644) || v5 != u64(3333269977112924024) {
            return Err(CheckFail.Mismatch)
        }

        // Same seed gives the exact same sequence.
        mut again := rand.Pcg64.new(u64(42))
        if again.next_u64() != v0 || again.next_u64() != v1 || again.next_u64() != v2 {
            return Err(CheckFail.Mismatch)
        }

        // Different seed or stream diverges.
        mut other_seed := rand.Pcg64.new(u64(43))
        if other_seed.next_u64() == v0 {
            return Err(CheckFail.Mismatch)
        }
        mut other_stream := rand.Pcg64.with_stream(u64(42), u64(99))
        if other_stream.next_u64() == v0 {
            return Err(CheckFail.Mismatch)
        }

        // Range bounds on single-element, positive, negative, and cross-zero intervals.
        for _ in 0..20 {
            if rng.range(7, 8) != 7 || rng.range(-5, -4) != -5 {
                return Err(CheckFail.Mismatch)
            }
            a := rng.range(0, 10)
            b := rng.range(-100, -50)
            c := rng.range(-5, 5)
            if a < 0 || a >= 10 || b < -100 || b >= -50 || c < -5 || c >= 5 {
                return Err(CheckFail.Mismatch)
            }
        }

        // Range bounds at the target's int limits.
        int_max := target_int_max()
        int_min := math.sat_sub(math.sat_sub(0, int_max), 1)
        if int_min < int_max {
            mut saw_neg := false
            mut saw_pos := false
            for _ in 0..100 {
                x := rng.range(int_min, int_max)
                if x < int_min || x >= int_max {
                    return Err(CheckFail.Mismatch)
                }
                if x < 0 {
                    saw_neg = true
                } else {
                    saw_pos = true
                }
            }
            if !saw_neg || !saw_pos {
                return Err(CheckFail.Mismatch)
            }
        }
        hi_low := math.sat_add(int_min, 2)
        if int_min < hi_low {
            mut saw_lo0 := false
            mut saw_lo1 := false
            for _ in 0..100 {
                x := rng.range(int_min, hi_low)
                if x == int_min {
                    saw_lo0 = true
                } else {
                    if x != math.sat_add(int_min, 1) {
                        return Err(CheckFail.Mismatch)
                    }
                    saw_lo1 = true
                }
            }
            if !saw_lo0 || !saw_lo1 {
                return Err(CheckFail.Mismatch)
            }
        }
        lo_high := math.sat_sub(int_max, 2)
        if lo_high < int_max {
            mut saw_hi0 := false
            mut saw_hi1 := false
            for _ in 0..100 {
                x := rng.range(lo_high, int_max)
                if x == lo_high {
                    saw_hi0 = true
                } else {
                    if x != math.sat_sub(int_max, 1) {
                        return Err(CheckFail.Mismatch)
                    }
                    saw_hi1 = true
                }
            }
            if !saw_hi0 || !saw_hi1 {
                return Err(CheckFail.Mismatch)
            }
        }

        // Uniform distribution check on a non-power-of-two span.
        mut b0 := 0
        mut b1 := 0
        mut b2 := 0
        for _ in 0..3000 {
            v := rng.range(0, 3)
            if v == 0 {
                b0 = math.sat_add(b0, 1)
            } else if v == 1 {
                b1 = math.sat_add(b1, 1)
            } else {
                b2 = math.sat_add(b2, 1)
            }
        }
        if b0 < 850 || b0 > 1150 || b1 < 850 || b1 > 1150 || b2 < 850 || b2 > 1150 {
            return Err(CheckFail.Mismatch)
        }
        return Ok()
    }
}

fn main() -> Result[u8, CheckFail] {
    check_rand()?
    print("rand-ok")
    return Ok(u8(0))
}
"#;

#[test]
fn std_rand_pcg64_pinned_sequence_range_and_contracts() {
    let dir = temp_dir("std-rand-e2e");
    let pkg = dir.join("rand_app");
    fs::create_dir_all(pkg.join("src")).expect("mkdir src");
    fs::write(
        pkg.join("package.toml"),
        "[package]\nname = \"rand_app\"\nversion = \"0.1.0\"\n\n[checks]\nunproved = \"error\"\n",
    )
    .expect("write package.toml");
    fs::write(pkg.join("src/main.den"), STD_RAND_E2E_SRC).expect("write src/main.den");

    let chk = crate::common::denim_cmd()
        .args(["check", pkg.to_str().unwrap()])
        .output()
        .expect("denim check");
    assert!(
        chk.status.success(),
        "denim check failed:\n{}",
        String::from_utf8_lossy(&chk.stderr)
    );

    let (_, run, san_run) = build_emit_and_run_san(&pkg.join("src/main.den"), &dir, "std_rand");
    assert!(
        run.status.success(),
        "run failed: {}",
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), "rand-ok");
    assert!(
        san_run.status.success(),
        "san failed: {}",
        String::from_utf8_lossy(&san_run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&san_run.stdout).trim(), "rand-ok");

    // Unseeded Pcg64{} must be rejected at compile time.
    fs::write(
        pkg.join("src/main.den"),
        "use std.rand\nfn main() {\n    mut r := rand.Pcg64{}\n    _ := r.next_u64()\n}\n",
    )
    .expect("write unseeded");
    let unseeded = crate::common::denim_cmd()
        .args(["check", pkg.to_str().unwrap()])
        .output()
        .expect("check unseeded");
    assert!(
        !unseeded.status.success(),
        "expected unseeded Pcg64{{}} rejection"
    );

    // Empty or inverted range must be rejected under unproved = "error".
    fs::write(
        pkg.join("src/main.den"),
        "use std.rand\nfn main() {\n    mut r := rand.Pcg64.new(u64(1))\n    _ := r.range(5, 5)\n}\n",
    )
    .expect("write bad range");
    let bad_range = crate::common::denim_cmd()
        .args(["check", pkg.to_str().unwrap()])
        .output()
        .expect("check bad range");
    assert!(
        !bad_range.status.success(),
        "expected range(5, 5) rejection"
    );
}

const INT_HELPERS_E2E_SRC: &str = r#"
use std.math
use std.mem

enum CheckFail {
    Mismatch
}

fn check(cond: bool) -> Result[void, CheckFail] {
    if !cond {
        return Err(CheckFail.Mismatch)
    }
    return Ok()
}

fn check_none_int(v: Option[int]) -> Result[void, CheckFail] {
    switch v {
    case Some(_):
        return Err(CheckFail.Mismatch)
    case None:
        return Ok()
    }
}

fn check_some_int(v: Option[int], want: int) -> Result[void, CheckFail] {
    switch v {
    case Some(x):
        return check(x == want)
    case None:
        return Err(CheckFail.Mismatch)
    }
}

fn check_none_i64(v: Option[i64]) -> Result[void, CheckFail] {
    switch v {
    case Some(_):
        return Err(CheckFail.Mismatch)
    case None:
        return Ok()
    }
}

fn check_some_i64(v: Option[i64], want: i64) -> Result[void, CheckFail] {
    switch v {
    case Some(x):
        return check(x == want)
    case None:
        return Err(CheckFail.Mismatch)
    }
}

fn check_none_u64(v: Option[u64]) -> Result[void, CheckFail] {
    switch v {
    case Some(_):
        return Err(CheckFail.Mismatch)
    case None:
        return Ok()
    }
}

fn check_some_u64(v: Option[u64], want: u64) -> Result[void, CheckFail] {
    switch v {
    case Some(x):
        return check(x == want)
    case None:
        return Err(CheckFail.Mismatch)
    }
}

fn check_none_u32(v: Option[u32]) -> Result[void, CheckFail] {
    switch v {
    case Some(_):
        return Err(CheckFail.Mismatch)
    case None:
        return Ok()
    }
}

fn check_some_u32(v: Option[u32], want: u32) -> Result[void, CheckFail] {
    switch v {
    case Some(x):
        return check(x == want)
    case None:
        return Err(CheckFail.Mismatch)
    }
}

fn check_none_u8(v: Option[u8]) -> Result[void, CheckFail] {
    switch v {
    case Some(_):
        return Err(CheckFail.Mismatch)
    case None:
        return Ok()
    }
}

fn check_some_u8(v: Option[u8], want: u8) -> Result[void, CheckFail] {
    switch v {
    case Some(x):
        return check(x == want)
    case None:
        return Err(CheckFail.Mismatch)
    }
}

fn test_int_limits() -> Result[int, CheckFail] {
    mut int_max := 1
    for _ in 0..70 {
        int_max = math.sat_mul(int_max, 2)
    }
    int_min := math.sat_sub(math.sat_sub(0, int_max), 1)
    check(int_max > 0 && int_min < 0)?

    // sat_add / checked_add
    check(math.sat_add(int_max, 1) == int_max)?
    check(math.sat_add(int_max, int_max) == int_max)?
    check(math.sat_add(int_min, -1) == int_min)?
    check(math.sat_add(int_min, int_min) == int_min)?
    check_none_int(math.checked_add(int_max, 1))?
    check_none_int(math.checked_add(int_min, -1))?
    check_some_int(math.checked_add(int_max, int_min), -1)?
    check_some_int(math.checked_add(int_min, int_max), -1)?

    // sat_sub / checked_sub
    check(math.sat_sub(int_min, 1) == int_min)?
    check(math.sat_sub(int_min, int_max) == int_min)?
    check(math.sat_sub(int_max, -1) == int_max)?
    check(math.sat_sub(int_max, int_min) == int_max)?
    check_none_int(math.checked_sub(int_min, 1))?
    check_none_int(math.checked_sub(int_max, -1))?
    check_some_int(math.checked_sub(int_min, int_min), 0)?
    check_some_int(math.checked_sub(int_max, int_max), 0)?

    // sat_mul / checked_mul
    check(math.sat_mul(int_min, -1) == int_max)?
    check(math.sat_mul(int_min, 2) == int_min)?
    check(math.sat_mul(int_min, -2) == int_max)?
    check(math.sat_mul(int_max, 2) == int_max)?
    check(math.sat_mul(int_max, -2) == int_min)?
    check(math.sat_mul(int_min, 0) == 0)?
    check_none_int(math.checked_mul(int_min, -1))?
    check_none_int(math.checked_mul(int_max, 2))?
    check_none_int(math.checked_mul(int_min, 2))?
    half := int_max / 2
    check_some_int(math.checked_mul(half, 2), math.sat_sub(int_max, 1))?
    check_none_int(math.checked_mul(math.sat_add(half, 1), 2))?
    check_some_int(math.checked_mul(-7, -6), 42)?
    return Ok(int_max)
}

fn test_fixed_sizes() -> Result[void, CheckFail] {
    // i64
    i64_max := i64(9223372036854775807)
    i64_min := i64(-9223372036854775807) - i64(1)
    check(math.sat_add(i64_max, i64(1)) == i64_max)?
    check(math.sat_add(i64_min, i64(-1)) == i64_min)?
    check(math.sat_sub(i64_min, i64(1)) == i64_min)?
    check(math.sat_sub(i64_max, i64(-1)) == i64_max)?
    check(math.sat_mul(i64_min, i64(-1)) == i64_max)?
    check(math.sat_mul(i64_max, i64(-2)) == i64_min)?
    check_none_i64(math.checked_add(i64_max, i64(1)))?
    check_none_i64(math.checked_sub(i64_min, i64(1)))?
    check_none_i64(math.checked_mul(i64_min, i64(-1)))?
    check_some_i64(math.checked_mul(i64(3037000499), i64(3037000499)), i64(9223372030926249001))?
    check_none_i64(math.checked_mul(i64(3037000500), i64(3037000500)))?
    check_some_i64(math.checked_mul(i64(-3037000499), i64(3037000499)), i64(-9223372030926249001))?
    check_none_i64(math.checked_mul(i64(-3037000500), i64(3037000500)))?
    check_some_i64(math.checked_mul(i64_min, i64(1)), i64_min)?

    // u64
    u64_max := u64(w64(0) - w64(1))
    check(math.sat_add(u64_max, u64(1)) == u64_max)?
    check(math.sat_sub(u64(0), u64(1)) == u64(0))?
    check(math.sat_mul(u64_max, u64(2)) == u64_max)?
    check_none_u64(math.checked_add(u64_max, u64(1)))?
    check_none_u64(math.checked_sub(u64(0), u64(1)))?
    check_some_u64(math.checked_mul(u64(4294967295), u64(4294967295)), u64(w64(0xfffffffe00000001)))?
    check_none_u64(math.checked_mul(u64(4294967296), u64(4294967296)))?

    // u32
    u32_max := u32(4294967295)
    check(math.sat_add(u32_max, u32(1)) == u32_max)?
    check(math.sat_sub(u32(0), u32(1)) == u32(0))?
    check(math.sat_mul(u32_max, u32(2)) == u32_max)?
    check_none_u32(math.checked_add(u32_max, u32(1)))?
    check_none_u32(math.checked_sub(u32(0), u32(1)))?
    check_some_u32(math.checked_mul(u32(65535), u32(65535)), u32(4294836225))?
    check_none_u32(math.checked_mul(u32(65536), u32(65536)))?

    // u8
    check(math.sat_add(u8(255), u8(1)) == u8(255))?
    check(math.sat_sub(u8(0), u8(1)) == u8(0))?
    check(math.sat_mul(u8(20), u8(20)) == u8(255))?
    check_none_u8(math.checked_add(u8(255), u8(1)))?
    check_none_u8(math.checked_sub(u8(0), u8(1)))?
    check_some_u8(math.checked_mul(u8(15), u8(17)), u8(255))?
    check_none_u8(math.checked_mul(u8(16), u8(16)))?
    return Ok()
}

fn main() -> Result[u8, CheckFail] {
    with Alloc = mem.none {
        int_max := test_int_limits()?
        test_fixed_sizes()?
        print("int-helpers-ok:{int_max}")
        return Ok(u8(0))
    }
}
"#;

#[test]
fn integer_sat_and_checked_helpers_at_limits() {
    let dir = temp_dir("int-helpers-e2e");
    let pkg = dir.join("int_helpers_app");
    fs::create_dir_all(pkg.join("src")).expect("mkdir src");
    fs::write(
        pkg.join("package.toml"),
        "[package]\nname = \"int_helpers_app\"\nversion = \"0.1.0\"\n\n[checks]\nunproved = \"error\"\n",
    )
    .expect("write package.toml");
    fs::write(pkg.join("src/main.den"), INT_HELPERS_E2E_SRC).expect("write src/main.den");

    let chk = crate::common::denim_cmd()
        .args(["check", pkg.to_str().unwrap()])
        .output()
        .expect("denim check");
    assert!(
        chk.status.success(),
        "denim check failed:\n{}",
        String::from_utf8_lossy(&chk.stderr)
    );

    let want = format!("int-helpers-ok:{}", isize::MAX);
    let (_, run, san_run) = build_emit_and_run_san(&pkg.join("src/main.den"), &dir, "int_helpers");
    assert!(
        run.status.success(),
        "run failed: {}",
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), want);
    assert!(
        san_run.status.success(),
        "san failed: {}",
        String::from_utf8_lossy(&san_run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&san_run.stdout).trim(), want);
}

#[test]
fn option_result_lifting_and_void_result_e2e_under_san() {
    let dir = temp_dir("lift_e2e");
    let src = dir.join("lift.den");
    fs::write(
        &src,
        "\
enum E {
    Bad
}

struct Holder {
    v: Option[u8]
}

fn deep(k: int) -> Result[Option[u8], E] {
    if k == 0 {
        return None
    }
    if k < 0 {
        return Err(E.Bad)
    }
    return 7
}

fn outer_none() -> Option[Option[int]] {
    return None
}

fn take(x: Option[int]) -> int {
    return x or 99
}

fn void_steps(stop_early: bool) -> Result[void, E] {
    if stop_early {
        return
    }
}

fn main() {
    d1 := deep(1) or Option[u8](None)
    d2 := deep(0) or Option[u8](None)
    h := Holder { v: 5 }
    mut slot := Option[int](None)
    slot = 12
    a := if true then 3 else None
    b := if false then None else 4
    c := if true then 8 else Err(E.Bad)
    sw := switch 2 {
        case 1: None
        default: 6
    }
    ok1 := void_steps(true)
    ok2 := void_steps(false)
    o_tag := switch outer_none() {
        case None: 1
        case Some(_): 2
    }
    _ := ok1
    _ := ok2
    print(\"{d1 or 0} {d2 or 0} {h.v or 0} {slot or 0} {take(11)} {a or 0} {b or 0} {c or 0} {sw or 0} {o_tag}\")
}
",
    )
    .expect("write lift.den");
    let (_, run, san_run) = build_emit_and_run_san(&src, &dir, "lift_e2e");
    let want = "7 0 5 12 11 3 4 8 6 1";
    assert!(
        run.status.success(),
        "run failed: {}",
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), want);
    assert!(
        san_run.status.success(),
        "san failed: {}",
        String::from_utf8_lossy(&san_run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&san_run.stdout).trim(), want);
}

#[test]
fn option_equality_with_value_and_none_e2e_under_san() {
    let dir = temp_dir("opt_eq_e2e");
    let src = dir.join("opt_eq.den");
    fs::write(
        &src,
        "\
fn peek(c: bool) -> Option[u8] {
    if c {
        return ':'
    }
    return None
}

fn name(c: bool) -> Option[string] {
    if c {
        return \"hello\"
    }
    return None
}

fn one() -> int { return 1 }

fn main() {
    s := \"hello\"
    o1 := name(true)
    o2 := name(false)
    cb := Option[fn() -> int](None)
    cb2 := Some(one)
    a := peek(true) == ':'
    b := peek(false) == ':'
    c := peek(false) != ':'
    d := ':' == peek(true)
    e := o1 == s
    f := o2 == s
    g := cb == None
    h := cb2 != None
    print(\"{a} {b} {c} {d} {e} {f} {g} {h} {s}\")
}
",
    )
    .expect("write opt_eq.den");
    let (_, run, san_run) = build_emit_and_run_san(&src, &dir, "opt_eq");
    let want = "true false true true true false true true hello";
    assert!(
        run.status.success(),
        "run failed: {}",
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), want);
    assert!(
        san_run.status.success(),
        "san failed: {}",
        String::from_utf8_lossy(&san_run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&san_run.stdout).trim(), want);
}

#[test]
fn if_bind_and_for_bind_option_e2e_under_san() {
    let dir = temp_dir("if_for_bind_e2e");
    let src = dir.join("if_for_bind.den");
    fs::write(
        &src,
        "\
struct Counter {
    n: int

    fn next(mut self) -> Option[int] {
        if self.n <= 0 {
            return None
        }
        v := self.n
        self.n -= 1
        return v
    }
}

fn head_view(xs: []int, want: bool) -> Option[[]int] {
    if want && xs.len > 0 {
        return xs[0..1]
    }
    return None
}

fn make_str(flag: bool) -> Option[string] {
    if flag {
        return \"hi\"
    }
    return None
}

fn main() {
    mut buf := [..]int{10, 20}
    mut got := 0
    if s := head_view(buf, true) {
        got = s[0]
    } else {
        buf.push(99)
    }
    if s := head_view(buf, false) {
        got += s[0]
    } else {
        buf.push(30)
    }
    mut owned_len := 0
    if txt := make_str(true) {
        owned_len = txt.len
    }
    mut c := Counter{n: 4}
    mut sum := 0
    for v := c.next() {
        sum += v
    }
    print(\"{got} {buf.len} {owned_len} {sum}\")
}
",
    )
    .expect("write if_for_bind.den");
    let (_, run, san_run) = build_emit_and_run_san(&src, &dir, "if_for_bind");
    let want = "10 3 2 10";
    assert!(
        run.status.success(),
        "run failed: {}",
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), want);
    assert!(
        san_run.status.success(),
        "san failed: {}",
        String::from_utf8_lossy(&san_run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&san_run.stdout).trim(), want);
}

#[test]
fn lifted_option_switch_patterns_e2e_under_san() {
    let dir = temp_dir("lifted_opt_pat");
    let src = dir.join("lifted_opt_pat.den");
    fs::write(
        &src,
        "\
fn kind(ch: Option[u8]) -> int {
    return switch ch {
    case ':': 1
    case '0'..='9': 2
    case None: 0
    default: 3
    }
}

fn main() {
    print(\"{kind(':')} {kind('5')} {kind('a')} {kind(None)}\")
}
",
    )
    .expect("write lifted_opt_pat.den");
    let (_, run, san_run) = build_emit_and_run_san(&src, &dir, "lifted_opt_pat");
    let want = "1 2 3 0";
    assert!(
        run.status.success(),
        "run failed: {}",
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), want);
    assert!(
        san_run.status.success(),
        "san failed: {}",
        String::from_utf8_lossy(&san_run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&san_run.stdout).trim(), want);
}

#[test]
fn print_and_eprint_any_printable_value_e2e_under_san() {
    let dir = temp_dir("print_any");
    let src = dir.join("print_any.den");
    fs::write(
        &src,
        "\
use std.mem

enum Mode {
    Fast
}

fn main() {
    with Alloc = mem.none {
        print(42)
        print(true)
        print(1.5)
        print(Mode.Fast)
        eprint(7)
    }
}
",
    )
    .expect("write print_any.den");
    let (_, run, san_run) = build_emit_and_run_san(&src, &dir, "print_any");
    let want_out = "42\ntrue\n1.5\nMode.Fast";
    assert!(run.status.success());
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), want_out);
    assert_eq!(String::from_utf8_lossy(&run.stderr).trim(), "7");
    assert!(san_run.status.success());
    assert_eq!(String::from_utf8_lossy(&san_run.stdout).trim(), want_out);
    assert_eq!(String::from_utf8_lossy(&san_run.stderr).trim(), "7");
}

#[test]
fn if_bind_then_else_e2e_under_san() {
    let dir = temp_dir("if_bind_then");
    let src = dir.join("if_bind_then.den");
    fs::write(
        &src,
        "\
fn label(own o1: Option[string], o2: Option[int]) -> int {
    return if s := o1 then s.len else if n := o2 then n * 10 else -1
}

fn main() {
    a := label(\"abc\", None)
    b := label(None, 4)
    c := label(None, None)
    print(\"{a} {b} {c}\")
}
",
    )
    .expect("write if_bind_then.den");
    let (_, run, san_run) = build_emit_and_run_san(&src, &dir, "if_bind_then");
    let want = "3 40 -1";
    assert!(run.status.success());
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), want);
    assert!(san_run.status.success());
    assert_eq!(String::from_utf8_lossy(&san_run.stdout).trim(), want);
}

#[test]
fn list_insert_and_try_insert_under_san() {
    let dir = temp_dir("list_insert_ok");
    let ok_src = dir.join("insert_ok.den");
    fs::write(
        &ok_src,
        "\
use std.mem

type Small = u8 in 0..=15

fn main() {
    mut xs := [..]int{10, 30}
    xs.insert(1, 20)
    xs.insert(0, 5)
    xs.insert(xs.len, 40)
    assert(xs.len == 5)

    mut ss := [..]string{\"a{1}\", \"c{3}\"}
    ss.insert(1, \"b{2}\")
    _ := ss.try_insert(0, \"z{0}\")

    lim := mem.Limit.new(0)
    mut oom_hit := false
    with Alloc = lim.alloc() {
        mut empty := [..]string{}
        r := empty.try_insert(0, \"drop_me\")
        switch r {
            case Ok:
            case Err(_): oom_hit = true
        }
    }

    mut ns := [..]Small{}
    ns.insert(0, u8(4))
    _ := ns.try_insert(1, u8(12))

    print(\"{xs[0]},{xs[1]},{xs[2]},{xs[3]},{xs[4]}|{ss[0]},{ss[1]},{ss[2]},{ss[3]}|{oom_hit}|{ns[0]},{ns[1]}\")
}
",
    )
    .expect("write insert_ok.den");
    let (_, run, san_run) = build_emit_and_run_san(&ok_src, &dir, "insert_ok");
    let want = "5,10,20,30,40|z0,a1,b2,c3|true|4,12";
    assert!(
        run.status.success(),
        "run failed:\n{}",
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), want);
    assert!(
        san_run.status.success(),
        "san run failed:\n{}",
        String::from_utf8_lossy(&san_run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&san_run.stdout).trim(), want);
}

#[test]
fn list_insert_traps_and_rejects() {
    let dir = temp_dir("list_insert_err");

    let bad_rule_src = dir.join("insert_bad_rule.den");
    fs::write(
        &bad_rule_src,
        "\
use std.os
type Small = u8 in 0..=15
fn big() -> u8 { if os.args().len > 0 { return u8(200) } else { return u8(1) } }
fn main() {
    mut ns := [..]Small{}
    ns.insert(0, big())
}
",
    )
    .expect("write insert_bad_rule.den");
    let (_, bad_rule_run, bad_rule_san) =
        build_emit_and_run_san(&bad_rule_src, &dir, "insert_bad_rule");
    assert_eq!(bad_rule_run.status.code(), Some(70));
    assert_eq!(bad_rule_san.status.code(), Some(70));
    assert!(
        String::from_utf8_lossy(&bad_rule_san.stderr).contains("trap: rule failed:"),
        "expected elem rule trap on insert, got:\n{}",
        String::from_utf8_lossy(&bad_rule_san.stderr)
    );

    let oob_src = dir.join("insert_oob.den");
    fs::write(
        &oob_src,
        "\
use std.os
fn main() {
    mut xs := [..]int{1, 2}
    i := os.args().len + 5
    xs.insert(i, 9)
}
",
    )
    .expect("write insert_oob.den");
    let (_, oob_run, oob_san) = build_emit_and_run_san(&oob_src, &dir, "insert_oob");
    assert_eq!(oob_run.status.code(), Some(70));
    assert_eq!(oob_san.status.code(), Some(70));

    let imm_src = dir.join("insert_imm.den");
    fs::write(
        &imm_src,
        "fn main() {\n    xs := [..]int{1}\n    xs.insert(0, 2)\n}\n",
    )
    .expect("write imm");
    let imm_out = crate::common::denim_cmd()
        .args(["check", imm_src.to_str().unwrap()])
        .output()
        .expect("check imm");
    assert!(!imm_out.status.success());

    let none_src = dir.join("insert_none.den");
    fs::write(
        &none_src,
        "use std.mem\nfn main() {\n    mut xs := [..]int{1}\n    with Alloc = mem.none {\n        xs.insert(0, 2)\n    }\n}\n",
    )
    .expect("write none");
    let none_out = crate::common::denim_cmd()
        .args(["check", none_src.to_str().unwrap()])
        .output()
        .expect("check none");
    assert!(!none_out.status.success());
    assert!(
        String::from_utf8_lossy(&none_out.stderr).contains(".insert()"),
        "expected .insert() alloc_none error, got:\n{}",
        String::from_utf8_lossy(&none_out.stderr)
    );

    let oom_pkg = dir.join("oom_pkg");
    fs::create_dir_all(oom_pkg.join("src")).expect("mkdir oom_pkg");
    fs::write(
        oom_pkg.join("package.toml"),
        "[package]\nname = \"oom_pkg\"\nversion = \"0.1.0\"\n\n[checks]\noom = \"error\"\n",
    )
    .expect("write package.toml");
    fs::write(
        oom_pkg.join("src/main.den"),
        "fn main() {\n    mut xs := [..]int{}\n    xs.insert(0, 1)\n}\n",
    )
    .expect("write main.den");
    let oom_out = crate::common::denim_cmd()
        .current_dir(&oom_pkg)
        .args(["check"])
        .output()
        .expect("check oom_pkg");
    assert!(!oom_out.status.success());
    assert!(
        String::from_utf8_lossy(&oom_out.stderr).contains(".try_insert(...)?"),
        "expected .try_insert(...)? fix under oom = error, got:\n{}",
        String::from_utf8_lossy(&oom_out.stderr)
    );
}

const STD_ARGS_PKG_SRC: &str = r#"
use std.cli
use std.mem

enum CheckFail {
    Mismatch
}

fn check(cond: bool) -> Result[void, CheckFail] {
    if !cond {
        return Err(CheckFail.Mismatch)
    }
    return Ok()
}

fn test_flags_and_values() -> Result[void, CheckFail] {
    argv := ["prog", "-h", "--copy", "--os", "macos", "--os=linux", "-", "--", "--x"]
    with Alloc = mem.none {
        mut a := cli.parser(argv[..])
        mut saw_h := false
        mut saw_copy := false
        mut os1 := ""
        mut os2 := ""
        mut dash := ""
        mut lit := ""
        for arg := a.next() or { return Err(CheckFail.Mismatch) } {
            switch arg {
                case cli.Arg.Flag(name):
                    switch name {
                        case "-h":
                            saw_h = true
                        case "--copy":
                            saw_copy = true
                        case "--os":
                            v := a.value() or { return Err(CheckFail.Mismatch) }
                            if os1.len == 0 {
                                os1 = v
                            } else {
                                os2 = v
                            }
                        default:
                            return Err(CheckFail.Mismatch)
                    }
                case cli.Arg.Word(text):
                    if dash.len == 0 {
                        dash = text
                    } else {
                        lit = text
                    }
            }
        }
        check(saw_h)?
        check(saw_copy)?
        check(os1 == "macos")?
        check(os2 == "linux")?
        check(dash == "-")?
        check(lit == "--x")?
        return Ok()
    }
}

fn test_missing_and_unexpected() -> Result[void, CheckFail] {
    miss_argv := ["prog", "--os"]
    mut a1 := cli.parser(miss_argv[..])
    switch a1.next() {
        case Ok(Some(cli.Arg.Flag(name))):
            check(name == "--os")?
        default:
            return Err(CheckFail.Mismatch)
    }
    switch a1.value() {
        case Err(e):
            switch e {
                case cli.Error.Missing(flag):
                    check(flag == "--os")?
                default:
                    return Err(CheckFail.Mismatch)
            }
            check("{e}" == "missing value for --os")?
        case Ok(_):
            return Err(CheckFail.Mismatch)
    }

    unexp_argv := ["prog", "--copy=yes", "-h"]
    mut a2 := cli.parser(unexp_argv[..])
    switch a2.next() {
        case Ok(Some(cli.Arg.Flag(name))):
            check(name == "--copy")?
        default:
            return Err(CheckFail.Mismatch)
    }
    switch a2.next() {
        case Err(e):
            switch e {
                case cli.Error.Unexpected(text):
                    check(text == "--copy=yes")?
                default:
                    return Err(CheckFail.Mismatch)
            }
            check("{e}" == "unexpected value: --copy=yes")?
        case Ok(_):
            return Err(CheckFail.Mismatch)
    }

    // Untaken `=` at the end of argv still reports Unexpected on the next `next()`.
    tail_argv := ["prog", "--copy=yes"]
    mut a3 := cli.parser(tail_argv[..])
    switch a3.next() {
        case Ok(Some(cli.Arg.Flag(name))):
            check(name == "--copy")?
        default:
            return Err(CheckFail.Mismatch)
    }
    switch a3.next() {
        case Err(cli.Error.Unexpected(text)):
            check(text == "--copy=yes")?
        default:
            return Err(CheckFail.Mismatch)
    }
    return Ok()
}

fn test_word_and_rest() -> Result[void, CheckFail] {
    argv := ["prog", "--copy", "first", "second", "--third"]
    with Alloc = mem.none {
        mut a := cli.parser(argv[..])
        switch a.next() {
            case Ok(Some(cli.Arg.Flag(name))):
                check(name == "--copy")?
            default:
                return Err(CheckFail.Mismatch)
        }
        w := a.word() or ""
        check(w == "first")?
        tail := a.rest()
        if tail.len != 2 {
            return Err(CheckFail.Mismatch)
        }
        check(tail[0] == "second")?
        check(tail[1] == "--third")?
        check(a.word() == None)?
        check(a.rest().len == 0)?
        switch a.next() {
            case Ok(None):
            default:
                return Err(CheckFail.Mismatch)
        }
        return Ok()
    }
}

fn test_edge_cases() -> Result[void, CheckFail] {
    // `--copy=yes` followed by `word()`: the next `next()` still reports `Unexpected("--copy=yes")`.
    word_argv := ["prog", "--copy=yes", "foo"]
    mut aw := cli.parser(word_argv[..])
    switch aw.next() {
        case Ok(Some(cli.Arg.Flag(name))):
            check(name == "--copy")?
        default:
            return Err(CheckFail.Mismatch)
    }
    check(aw.word() == "foo")?
    switch aw.next() {
        case Err(cli.Error.Unexpected(text)):
            check(text == "--copy=yes")?
        default:
            return Err(CheckFail.Mismatch)
    }

    // `--copy=yes` followed by `rest()`: the next `next()` still reports `Unexpected("--copy=yes")`.
    rest_argv := ["prog", "--copy=yes", "foo", "bar"]
    mut ar := cli.parser(rest_argv[..])
    switch ar.next() {
        case Ok(Some(cli.Arg.Flag(name))):
            check(name == "--copy")?
        default:
            return Err(CheckFail.Mismatch)
    }
    tail := ar.rest()
    if tail.len != 2 {
        return Err(CheckFail.Mismatch)
    }
    check(tail[0] == "foo")?
    check(tail[1] == "bar")?
    switch ar.next() {
        case Err(cli.Error.Unexpected(text)):
            check(text == "--copy=yes")?
        default:
            return Err(CheckFail.Mismatch)
    }

    // `--` as the last argument: `next()` returns `None`.
    end_dash := ["prog", "--"]
    mut ad := cli.parser(end_dash[..])
    switch ad.next() {
        case Ok(None):
        default:
            return Err(CheckFail.Mismatch)
    }

    // `--os=`: `value()` returns `""`.
    empty_val := ["prog", "--os="]
    mut av := cli.parser(empty_val[..])
    switch av.next() {
        case Ok(Some(cli.Arg.Flag(name))):
            check(name == "--os")?
        default:
            return Err(CheckFail.Mismatch)
    }
    switch av.value() {
        case Ok(v):
            check(v == "")?
        case Err(_):
            return Err(CheckFail.Mismatch)
    }

    // Empty `argv` (no program name): `next()` returns `None`.
    empty_argv := [..]string{}
    mut ae := cli.parser(empty_argv)
    switch ae.next() {
        case Ok(None):
        default:
            return Err(CheckFail.Mismatch)
    }

    return Ok()
}

test "std.cli flags, values, --, lone -, errors, word, rest, and edge cases" {
    test_flags_and_values()?
    test_missing_and_unexpected()?
    test_word_and_rest()?
    test_edge_cases()?
}

fn main() -> Result[u8, CheckFail] {
    test_flags_and_values()?
    test_missing_and_unexpected()?
    test_word_and_rest()?
    test_edge_cases()?
    print("args-ok")
    return Ok(u8(0))
}
"#;

#[test]
fn std_cli_package_tests() {
    let dir = temp_dir("std-cli-pkg");
    let pkg = dir.join("args_test");
    fs::create_dir_all(pkg.join("src")).expect("mkdir src");
    fs::write(
        pkg.join("package.toml"),
        "[package]\nname = \"args_test\"\nversion = \"0.1.0\"\n\n[checks]\nunproved = \"error\"\n",
    )
    .expect("write package.toml");
    fs::write(pkg.join("src/main.den"), STD_ARGS_PKG_SRC).expect("write src/main.den");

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

    let (_, run, san_run) = build_emit_and_run_san(&pkg.join("src/main.den"), &dir, "std_cli");
    assert!(
        run.status.success(),
        "run failed:\n{}",
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), "args-ok");
    assert!(
        san_run.status.success(),
        "san failed:\n{}",
        String::from_utf8_lossy(&san_run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&san_run.stdout).trim(), "args-ok");
}

#[test]
fn large_const_table_and_large_switch_check_quickly() {
    use std::fmt::Write as _;
    use std::time::Instant;

    let dir = temp_dir("large-table-and-switch");

    // 1. 1,500-entry constant table of structs holding strings.
    let mut table_src = String::from(
        "struct Pair {\n    cp: u32\n    to: string\n}\n\nconst TABLE: [1500]Pair = [\n",
    );
    for i in 0..1500u32 {
        let _ = writeln!(table_src, "    Pair{{cp: {}, to: \"x{i}\"}},", 192 + i);
    }
    table_src.push_str(
        "]\n\n\
         fn lookup_for(cp: u32) -> string {\n\
             for p in TABLE {\n\
                 if p.cp == cp {\n\
                     return p.to\n\
                 }\n\
             }\n\
             return \"\"\n\
         }\n\n\
         fn lookup_idx(i: int in 0..1500) -> u32 {\n\
             return TABLE[i].cp\n\
         }\n\n\
         fn main() {\n\
             print(\"{lookup_for(192)} {lookup_idx(1499)}\")\n\
         }\n",
    );
    let table_path = dir.join("big_table.den");
    fs::write(&table_path, &table_src).expect("write big_table.den");

    let t0 = Instant::now();
    let table_out = crate::common::denim_cmd()
        .args(["check"])
        .arg(&table_path)
        .output()
        .expect("denim check big_table");
    let table_elapsed = t0.elapsed();
    assert!(
        table_out.status.success(),
        "big_table check failed:\n{}",
        String::from_utf8_lossy(&table_out.stderr)
    );
    assert!(
        table_elapsed.as_secs() < 15,
        "1,500-entry const table took too long to check: {table_elapsed:?}"
    );

    // 2. 1,500-arm switch must check near-linearly (not O(N^3)).
    let mut switch_src = String::from("fn lookup(cp: u32) -> string {\n    switch cp {\n");
    for i in 0..1500u32 {
        let _ = writeln!(switch_src, "        case {}: return \"x{i}\"", 192 + i);
    }
    switch_src.push_str(
        "        default: return \"\"\n\
         }\n\
         }\n\n\
         fn main() {\n\
             print(\"{lookup(192)}\")\n\
         }\n",
    );
    let switch_path = dir.join("big_switch.den");
    fs::write(&switch_path, &switch_src).expect("write big_switch.den");

    let t1 = Instant::now();
    let switch_out = crate::common::denim_cmd()
        .args(["check"])
        .arg(&switch_path)
        .output()
        .expect("denim check big_switch");
    let switch_elapsed = t1.elapsed();
    assert!(
        switch_out.status.success(),
        "big_switch check failed:\n{}",
        String::from_utf8_lossy(&switch_out.stderr)
    );
    assert!(
        switch_elapsed.as_secs() < 15,
        "1,500-arm switch took too long to check: {switch_elapsed:?}"
    );
}

#[test]
fn deeply_nested_struct_parameter_checks_quickly() {
    use std::fmt::Write as _;
    use std::time::Instant;

    let dir = temp_dir("deep-struct-param");
    for levels in [13, 16] {
        let mut src = String::from("struct S0 {\n    a: int\n    b: int\n}\n");
        for i in 1..=levels {
            let inner = i - 1;
            let _ = writeln!(src, "struct S{i} {{\n    a: S{inner}\n    b: S{inner}\n}}");
        }
        let _ = write!(
            src,
            "fn f(x: S{levels}) -> bool {{\n    return true\n}}\n\nfn main() {{\n    print(1)\n}}\n"
        );
        let path = dir.join(format!("deep_{levels}.den"));
        fs::write(&path, &src).expect("write deep struct file");

        // About 0.1 s; 13 levels took 16 s while every nested struct had its address taken.
        let start = Instant::now();
        let out = crate::common::denim_cmd()
            .arg("check")
            .arg(&path)
            .output()
            .expect("denim check deep struct");
        let elapsed = start.elapsed();
        assert!(
            out.status.success(),
            "{levels} levels failed:\n{}",
            String::from_utf8_lossy(&out.stderr)
        );
        assert!(
            elapsed.as_secs() < 5,
            "{levels} levels of structs took too long to check: {elapsed:?}"
        );
    }
}

#[test]
fn for_range_literal_u8_inclusive_runs_256_passes_under_san() {
    let dir = temp_dir("for-range-u8-256");
    let src = dir.join("main.den");
    fs::write(
        &src,
        "\
fn id_u8(b: u8) -> u8 {
    return b
}

fn takes_i64(v: i64) -> bool {
    return v >= 0
}

fn main() {
    mut passes := 0
    mut sum := 0
    for i in u8(0)..=255 {
        sum += int(id_u8(i))
        passes += 1
    }

    mut ws_count := 0
    for i in u8(8)..33 {
        if id_u8(i) >= 8 {
            ws_count += 1
        }
    }

    xs := [10, 20, 30]
    mut xs_sum := 0
    for i in 0..3 {
        if takes_i64(i) {
            xs_sum += xs[i]
        }
    }

    print(\"{passes} {sum} {ws_count} {xs_sum}\")
}
",
    )
    .expect("write main.den");

    let (_, run, san_run) = build_emit_and_run_san(&src, &dir, "for_range_u8_256");
    assert!(run.status.success());
    assert!(san_run.status.success());
    assert_eq!(
        String::from_utf8_lossy(&run.stdout).trim(),
        "256 32640 25 60"
    );
    assert_eq!(
        String::from_utf8_lossy(&san_run.stdout).trim(),
        "256 32640 25 60"
    );
}

#[test]
fn m8_owning_reads_and_own_moves_under_san() {
    let dir = temp_dir("m8_owning_reads_san");
    let src = dir.join("main.den");
    fs::write(
        &src,
        r#"struct Row {
    name: string
    vals: [..]int
    opt: Option[[..]int]
}

struct Packet {
    buf: [..]u8
    tag: int
}

fn sum_row(r: Row) -> int {
    v := r.vals
    mut total := v.len
    if extra := r.opt {
        total += extra.len
    }
    switch r.opt {
        case Some(xs):
            total += xs[0]
        case None:
    }
    return total
}

fn take_buf(own p: Packet) -> [..]u8 {
    return p.buf
}

fn build_buf() -> [..]u8 {
    p := Packet{buf: [..]u8{4, 5, 6}, tag: 1}
    return p.buf
}

fn main() {
    rows := [..]Row{
        Row{name: "a", vals: [..]int{1, 2}, opt: Some([..]int{10, 20})},
        Row{name: "b", vals: [..]int{3}, opt: None},
    }
    r0 := rows[0]
    r1 := rows[1]
    s0 := sum_row(r0)
    s1 := sum_row(r1)
    mut p := Packet{buf: [..]u8{7, 8}, tag: 2}
    p2 := own p
    b1 := take_buf(own p2)
    b2 := build_buf()
    print("{s0}:{s1}:{b1.len}:{b2.len}")
}
"#,
    )
    .expect("write main.den");

    let (_, run, san_run) = build_emit_and_run_san(&src, &dir, "m8_owning_reads_san");
    assert!(
        run.status.success(),
        "run failed: {}",
        String::from_utf8_lossy(&run.stderr)
    );
    assert!(
        san_run.status.success(),
        "san run failed: {}",
        String::from_utf8_lossy(&san_run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), "14:1:2:3");
    assert_eq!(String::from_utf8_lossy(&san_run.stdout).trim(), "14:1:2:3");

    let defer_src = dir.join("defer_ret.den");
    fs::write(
        &defer_src,
        "struct Packet { buf: [..]u8, tag: int }\nfn bad() -> [..]u8 {\n    p := Packet{buf: [..]u8{1, 2}, tag: 9}\n    defer { print(\"{p.tag}\") }\n    return p.buf\n}\nfn main() { _ := bad() }\n",
    )
    .expect("write defer_ret.den");
    let defer_chk = crate::common::denim_cmd()
        .current_dir(&dir)
        .args(["check", "defer_ret.den"])
        .output()
        .expect("check defer_ret.den");
    assert!(
        !defer_chk.status.success(),
        "expected return of field while defer reads struct to fail"
    );

    let mut_src = dir.join("mut_place.den");
    fs::write(
        &mut_src,
        "fn main() {\n    xs := [..]int{1, 2}\n    mut y := xs\n    y.push(3)\n}\n",
    )
    .expect("write mut_place.den");
    let mut_chk = crate::common::denim_cmd()
        .current_dir(&dir)
        .args(["check", "mut_place.den"])
        .output()
        .expect("check mut_place.den");
    assert!(!mut_chk.status.success());
    let mut_err = String::from_utf8_lossy(&mut_chk.stderr);
    assert!(
        mut_err.contains("with mut y := xs { ... }")
            && mut_err.contains("mut y := own xs")
            && mut_err.contains("mut y := xs.clone()"),
        "expected three fixes for mut place read:\n{mut_err}"
    );
}

#[test]
fn int_min_max_bounds_and_const_pin64_under_san() {
    let dir = temp_dir("int-min-max-e2e");

    // 1. Portable package: fixed-width MIN/MAX work in const; int.MIN/int.MAX work at runtime;
    //    `const X: int = int.MIN` is rejected without `targets = ["64-bit"]`.
    let bad_const = dir.join("bad_const.den");
    fs::write(&bad_const, "const BAD: int = int.MIN\nfn main() {}\n").expect("write bad_const");
    let bad_chk = crate::common::denim_cmd()
        .current_dir(&dir)
        .args(["check", "bad_const.den"])
        .output()
        .expect("check bad_const.den");
    assert!(!bad_chk.status.success());
    let bad_err = String::from_utf8_lossy(&bad_chk.stderr);
    assert!(
        bad_err.contains("`int.MIN` depends on target pointer width"),
        "unexpected error:\n{bad_err}"
    );

    // 2. Portable package using fixed-width consts + generic T.MIN/T.MAX + runtime int.MIN/int.MAX.
    let src = dir.join("bounds.den");
    fs::write(
        &src,
        "\
use std.math

const I8_LO: i8 = i8.MIN
const I8_HI: i8 = i8.MAX
const U8_HI: u8 = u8.MAX
const W16_HI: w16 = w16.MAX

fn range_ok[T: Int](x: T) -> bool {
    return x >= T.MIN && x <= T.MAX
}

fn main() {
    ok := range_ok(i8(-1)) && range_ok(u64(0)) && range_ok(int.MIN) && range_ok(int.MAX)
    m1 := math.checked_mul(i8.MIN, i8(-1)) == None
    m2 := math.checked_mul(i8(-1), i8.MIN) == None
    m3 := math.checked_mul(i8(-127), i8(-1)) == i8(127)
    m4 := math.sat_mul(int.MIN, -1) == int.MAX
    m5 := math.sat_mul(int.MAX, -2) == int.MIN
    print(\"{I8_LO}:{I8_HI}:{U8_HI}:{W16_HI}:{ok}:{m1}:{m2}:{m3}:{m4}:{m5}\")
}
",
    )
    .expect("write bounds.den");
    let (_, run, san_run) = build_emit_and_run_san(&src, &dir, "bounds");
    assert!(
        run.status.success(),
        "run failed: {}",
        String::from_utf8_lossy(&run.stderr)
    );
    assert!(
        san_run.status.success(),
        "san failed: {}",
        String::from_utf8_lossy(&san_run.stderr)
    );
    let want = "-128:127:255:65535:true:true:true:true:true:true";
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), want);
    assert_eq!(String::from_utf8_lossy(&san_run.stdout).trim(), want);

    // 3. `targets = ["64-bit"]` allows `int.MIN`/`int.MAX` in `const`.
    let pin_pkg = dir.join("pin64_bounds");
    fs::create_dir_all(pin_pkg.join("src")).expect("mkdir pin64");
    fs::write(
        pin_pkg.join("package.toml"),
        "[package]\nname = \"pin64_bounds\"\nversion = \"0.1.0\"\ntargets = [\"64-bit\"]\n\n[checks]\nunproved = \"error\"\n",
    )
    .expect("write package.toml");
    fs::write(
        pin_pkg.join("src/main.den"),
        "const LO: int = int.MIN\nconst HI: int = int.MAX\nfn main() { print(\"{LO}:{HI}\") }\n",
    )
    .expect("write pin64 main.den");
    let pin_run = crate::common::denim_cmd()
        .args(["run", pin_pkg.to_str().unwrap()])
        .output()
        .expect("denim run pin64_bounds");
    assert!(
        pin_run.status.success(),
        "pin64 run failed:\n{}",
        String::from_utf8_lossy(&pin_run.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&pin_run.stdout).trim(),
        format!("{}:{}", i64::MIN, i64::MAX)
    );
}

#[test]
fn custom_eq_struct_enum_distinct_generic_and_key_under_san() {
    let dir = temp_dir("custom-eq-e2e");
    let src = dir.join("custom_eq.den");
    fs::write(
        &src,
        r#"
struct CaseKey {
    id: int
    tag: string

    fn eq(self, other: CaseKey) -> bool {
        return self.id == other.id
    }
    fn hash(self, mut h: Hasher) {
        self.id.hash(mut h)
    }
}

enum Shade {
    Light
    Pale
    Dark

    fn eq(self, other: Shade) -> bool {
        a := switch self {
            case .Dark: 1
            default: 0
        }
        b := switch other {
            case .Dark: 1
            default: 0
        }
        return a == b
    }
}

enum TaggedVal {
    Num(v: int, label: string)
    Empty

    fn eq(self, other: TaggedVal) -> bool {
        switch self {
            case .Num(v1, _):
                switch other {
                    case .Num(v2, _):
                        return v1 == v2
                    case .Empty:
                        return false
                }
            case .Empty:
                switch other {
                    case .Empty:
                        return true
                    case .Num(_, _):
                        return false
                }
        }
    }
}

type Mod10 = distinct int {
    fn eq(self, other: Mod10) -> bool {
        return int(self) % 10 == int(other) % 10
    }
    fn hash(self, mut h: Hasher) {
        (int(self) % 10).hash(mut h)
    }
}

struct WrapMod {
    m: Mod10
    n: int
}

enum ModOr {
    One(m: Mod10)
    Zero
}

struct Boxed[T: Key] {
    val: T
    meta: int

    fn eq(self, other: Boxed[T]) -> bool {
        return self.val == other.val
    }
    fn hash(self, mut h: Hasher) {
        self.val.hash(mut h)
    }
}

struct FnBox {
    id: int
    f: fn(int) -> int

    fn eq(self, other: FnBox) -> bool {
        return self.id == other.id
    }
    fn hash(self, mut h: Hasher) {
        self.id.hash(mut h)
    }
}

type NestedMod10 = distinct Mod10

fn inc(x: int) -> int {
    return x + 1
}

fn same[K: Key](a: K, b: K) -> bool {
    return a == b
}

fn main() {
    k1 := CaseKey{ id: 7, tag: "alpha" }
    k2 := CaseKey{ id: 7, tag: "beta" }
    k3 := CaseKey{ id: 8, tag: "alpha" }
    s_ok := k1 == k2 && k1 != k3 && same(k1, k2) && !same(k1, k3)

    // Option, list, view, array, and outer struct use custom struct eq
    ok1 := Some(CaseKey{ id: 7, tag: "alpha" })
    ok2 := Some(CaseKey{ id: 7, tag: "beta" })
    ok_opt := ok1 == ok2 && ok1 == k2 && ok1 != k3 && Option[CaseKey](None) != k1
    l1 := [..]CaseKey{CaseKey{ id: 1, tag: "a" }, CaseKey{ id: 2, tag: "b" }}
    l2 := [..]CaseKey{CaseKey{ id: 1, tag: "x" }, CaseKey{ id: 2, tag: "y" }}
    ok_list := l1 == l2 && l1[..] == l2[..]

    // Unit enum custom eq equating distinct variants + Option[Shade] niche
    e_ok := Shade.Light == Shade.Pale && Shade.Light != Shade.Dark &&
        Some(Shade.Light) == Some(Shade.Pale) &&
        Some(Shade.Light) == Shade.Pale &&
        Some(Shade.Light) != None &&
        Option[Shade](None) == None

    // Payload enum custom eq
    tv1 := TaggedVal.Num(42, "one")
    tv2 := TaggedVal.Num(42, "two")
    tv3 := TaggedVal.Num(99, "one")
    tv_ok := tv1 == tv2 && tv1 != tv3 && tv1 != TaggedVal.Empty && Some(own tv1) == Some(own tv2)

    // Distinct custom eq: direct, Option, list, view, array, struct, enum, Result, ref, Key
    m1 := Mod10(13)
    m2 := Mod10(23)
    m3 := Mod10(14)
    om1 := Option[Mod10](Some(m1))
    om2 := Option[Mod10](Some(m2))
    ml1 := [..]Mod10{Mod10(11), Mod10(22)}
    ml2 := [..]Mod10{Mod10(31), Mod10(42)}
    ma1 := [Mod10(5), Mod10(16)]
    ma2 := [Mod10(25), Mod10(36)]
    w1 := WrapMod{ m: m1, n: 1 }
    w2 := WrapMod{ m: m2, n: 1 }
    mo1 := ModOr.One(m1)
    mo2 := ModOr.One(m2)
    r1 := Result[Mod10, int](Ok(m1))
    r2 := Result[Mod10, int](Ok(m2))
    rf1 := ref(m1)
    rf2 := ref(m2)
    nm1 := NestedMod10(m1)
    nm2 := NestedMod10(m2)
    nm3 := NestedMod10(m3)
    onm1 := Option[NestedMod10](Some(nm1))
    onm2 := Option[NestedMod10](Some(nm2))
    nml1 := [..]NestedMod10{nm1}
    nml2 := [..]NestedMod10{nm2}
    d_ok := m1 == m2 && m1 != m3 && same(m1, m2) &&
        om1 == om2 && om1 == m2 && om1 != m3 &&
        ml1 == ml2 && ml1[..] == ml2[..] && ma1 == ma2 &&
        w1 == w2 && mo1 == mo2 && r1 == r2 && rf1 == rf2 &&
        nm1 == nm2 && nm1 != nm3 && same(nm1, nm2) &&
        onm1 == onm2 && onm1 == nm2 && nml1 == nml2

    // Generic struct with custom eq (including nested custom eq)
    b1 := Boxed[int]{ val: 5, meta: 1 }
    b2 := Boxed[int]{ val: 5, meta: 2 }
    b3 := Boxed[CaseKey]{ val: CaseKey{ id: 3, tag: "p" }, meta: 10 }
    b4 := Boxed[CaseKey]{ val: CaseKey{ id: 3, tag: "q" }, meta: 20 }
    g_ok := b1 == b2 && same(b1, b2) && b3 == b4 && same(b3, b4) && Some(own b3) == Some(own b4)

    // Struct holding a non-mut fn field with custom eq satisfies Key
    fb1 := FnBox{ id: 10, f: inc }
    fb2 := FnBox{ id: 10, f: inc }
    fb3 := FnBox{ id: 11, f: inc }
    fn_ok := fb1 == fb2 && fb1 != fb3 && same(fb1, fb2) && Some(own fb1) == Some(own fb2)

    print("{s_ok} {ok_opt} {ok_list} {e_ok} {tv_ok} {d_ok} {g_ok} {fn_ok}")
}
"#,
    )
    .expect("write custom_eq.den");

    let (_, run, san_run) = build_emit_and_run_san(&src, &dir, "custom_eq");
    let want = "true true true true true true true true";
    assert!(
        run.status.success(),
        "run failed: {}",
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), want);
    assert!(
        san_run.status.success(),
        "san failed: {}",
        String::from_utf8_lossy(&san_run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&san_run.stdout).trim(), want);
}

#[test]
fn custom_eq_reject_impure_and_invalid_signatures() {
    let dir = temp_dir("custom-eq-reject");

    let cases: &[(&str, &str, &str)] = &[
        (
            "impure_print.den",
            "struct S {\n    x: int\n\n    fn eq(self, other: S) -> bool {\n        print(\"hi\")\n        return self.x == other.x\n    }\n}\nfn main() { _ := S{x: 1} == S{x: 1} }\n",
            "must be pure",
        ),
        (
            "impure_global.den",
            "mut g := 0\nstruct S {\n    x: int\n\n    fn eq(self, other: S) -> bool {\n        return self.x == other.x && g == 0\n    }\n}\nfn main() { _ := S{x: 1} == S{x: 1} }\n",
            "must be pure",
        ),
        (
            "impure_transitive.den",
            "use std.os\nfn helper() -> int { return os.args().len }\nstruct S {\n    x: int\n\n    fn eq(self, other: S) -> bool {\n        return self.x == other.x && helper() >= 0\n    }\n}\nfn main() { _ := S{x: 1} == S{x: 1} }\n",
            "must be pure",
        ),
        (
            "impure_mut_fn.den",
            "struct S {\n    x: int\n    f: mut fn() -> int\n\n    fn eq(self, other: S) -> bool {\n        return self.f() == other.x\n    }\n}\nfn main() {}\n",
            "must be pure",
        ),
        (
            "impure_fn_value.den",
            "struct S {\n    x: int\n    f: fn(int) -> int\n\n    fn eq(self, other: S) -> bool {\n        return self.f(self.x) == other.f(other.x)\n    }\n}\nfn main() {}\n",
            "must be pure",
        ),
        (
            "bad_mut_self.den",
            "struct S {\n    x: int\n\n    fn eq(mut self, other: S) -> bool {\n        return self.x == other.x\n    }\n}\nfn main() {}\n",
            "must have signature `fn eq(self, other: S) -> bool`",
        ),
        (
            "bad_own_self.den",
            "struct S {\n    x: int\n\n    fn eq(own self, other: S) -> bool {\n        return self.x == other.x\n    }\n}\nfn main() {}\n",
            "must have signature `fn eq(self, other: S) -> bool`",
        ),
        (
            "bad_ret_type.den",
            "struct S {\n    x: int\n\n    fn eq(self, other: S) -> int {\n        return self.x - other.x\n    }\n}\nfn main() {}\n",
            "must have signature `fn eq(self, other: S) -> bool`",
        ),
        (
            "bad_param_type.den",
            "struct S {\n    x: int\n\n    fn eq(self, other: int) -> bool {\n        return self.x == other\n    }\n}\nfn main() {}\n",
            "must have signature `fn eq(self, other: S) -> bool`",
        ),
        (
            "bad_param_mode.den",
            "struct S {\n    x: int\n\n    fn eq(self, mut other: S) -> bool {\n        return self.x == other.x\n    }\n}\nfn main() {}\n",
            "must have signature `fn eq(self, other: S) -> bool`",
        ),
        (
            "bad_type_params.den",
            "struct S {\n    x: int\n\n    fn eq[T](self, other: S) -> bool {\n        return self.x == other.x\n    }\n}\nfn main() {}\n",
            "must have signature `fn eq(self, other: S) -> bool`",
        ),
        (
            "const_custom_eq.den",
            "struct S {\n    x: int\n\n    fn eq(self, other: S) -> bool {\n        return self.x == other.x\n    }\n}\nconst SAME: bool = S{ x: 1 } == S{ x: 1 }\nfn main() {}\n",
            "const",
        ),
        (
            "fn_field_no_eq.den",
            "struct NoEq { f: fn(int) -> int }\nfn id(x: int) -> int { return x }\nfn main() {\n    a := NoEq{ f: id }\n    b := NoEq{ f: id }\n    _ := a == b\n}\n",
            "cannot be compared",
        ),
    ];

    for (name, code, want) in cases {
        let p = dir.join(name);
        fs::write(&p, code).expect("write reject case");
        let out = crate::common::denim_cmd()
            .args(["check"])
            .arg(&p)
            .output()
            .expect("denim check");
        assert!(!out.status.success(), "{name} should fail");
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(
            err.to_lowercase().contains(&want.to_lowercase()),
            "{name}: expected `{want}` in:\n{err}"
        );
    }
}

#[test]
fn custom_eq_prover_never_concludes_field_equality() {
    let dir = temp_dir("custom-eq-prover");

    // 1. Struct with custom `eq` checking `self.x == other.x`:
    //    `if a == b` must NOT let the prover conclude `a.x == b.x` to prove `xs[b.x]`.
    let struct_pkg = dir.join("struct_prover");
    fs::create_dir_all(struct_pkg.join("src")).expect("mkdir struct_prover");
    fs::write(
        struct_pkg.join("package.toml"),
        "[package]\nname = \"struct_prover\"\nversion = \"0.1.0\"\n\n[checks]\nunproved = \"error\"\n",
    )
    .expect("write package.toml");
    fs::write(
        struct_pkg.join("src/main.den"),
        r#"
struct Pair {
    x: int
    y: int

    fn eq(self, other: Pair) -> bool {
        return self.x == other.x && self.y == other.y
    }
}

fn read_at_b(a: Pair, b: Pair, xs: []int) -> int {
    if a.x >= 0 && a.x < xs.len {
        if a == b {
            return xs[b.x]
        }
    }
    return 0
}

fn main() {
    xs := [10, 20, 30]
    print("{read_at_b(Pair{ x: 1, y: 2 }, Pair{ x: 1, y: 2 }, xs)}")
}
"#,
    )
    .expect("write struct main.den");

    let struct_out = crate::common::denim_cmd()
        .args(["check", struct_pkg.to_str().unwrap()])
        .output()
        .expect("denim check struct_prover");
    assert!(
        !struct_out.status.success(),
        "prover must NOT conclude a.x == b.x from custom struct `==`"
    );

    // 2. Distinct type with custom `eq` checking `int(self) == int(other)`:
    //    `if a == b` must NOT let the prover conclude `int(a) == int(b)` to prove `xs[int(b)]`.
    let dist_pkg = dir.join("distinct_prover");
    fs::create_dir_all(dist_pkg.join("src")).expect("mkdir distinct_prover");
    fs::write(
        dist_pkg.join("package.toml"),
        "[package]\nname = \"distinct_prover\"\nversion = \"0.1.0\"\n\n[checks]\nunproved = \"error\"\n",
    )
    .expect("write package.toml");
    fs::write(
        dist_pkg.join("src/main.den"),
        r#"
type Tag = distinct int {
    fn eq(self, other: Tag) -> bool {
        return int(self) == int(other)
    }
}

fn read_at_b(a: Tag, b: Tag, xs: []int) -> int {
    if int(a) >= 0 && int(a) < xs.len {
        if a == b {
            return xs[int(b)]
        }
    }
    return 0
}

fn main() {
    xs := [10, 20, 30]
    print("{read_at_b(Tag(1), Tag(1), xs)}")
}
"#,
    )
    .expect("write distinct main.den");

    let dist_out = crate::common::denim_cmd()
        .args(["check", dist_pkg.to_str().unwrap()])
        .output()
        .expect("denim check distinct_prover");
    assert!(
        !dist_out.status.success(),
        "prover must NOT conclude int(a) == int(b) from custom distinct `==`"
    );
}

#[test]
fn custom_eq_oom_error_rejects_allocating_eq() {
    let dir = temp_dir("custom-eq-oom");
    let pkg = dir.join("oom_eq");
    fs::create_dir_all(pkg.join("src")).expect("mkdir oom_eq");
    fs::write(
        pkg.join("package.toml"),
        "[package]\nname = \"oom_eq\"\nversion = \"0.1.0\"\n\n[checks]\noom = \"error\"\n",
    )
    .expect("write package.toml");
    fs::write(
        pkg.join("src/main.den"),
        r#"
struct Boxed[T: Key] {
    v: T

    fn eq(self, other: Boxed[T]) -> bool {
        tmp := [..]int{1}
        return self.v == other.v && tmp.len == 1
    }
}

fn main() {
    a := Boxed[int]{ v: 1 }
    b := Boxed[int]{ v: 1 }
    _ := a == b
}
"#,
    )
    .expect("write main.den");

    let out = crate::common::denim_cmd()
        .args(["check", pkg.to_str().unwrap()])
        .output()
        .expect("denim check oom_eq");
    assert!(
        !out.status.success(),
        "expected `[checks] oom = \"error\"` to reject allocating custom generic `eq`"
    );
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(
        err.contains("out-of-memory"),
        "expected out-of-memory diagnostic, got:\n{err}"
    );
}

#[test]
fn custom_drop_order_control_flow_containers_and_generics_under_san() {
    let dir = temp_dir("custom-drop-e2e");
    let src = dir.join("custom_drop.den");
    fs::write(
        &src,
        r#"
struct Res {
    id: int
    label: string
    nums: [..]int

    fn drop(mut self) {
        print("drop:Res:{self.id}:{self.label}:{self.nums.len}")
    }
}

enum TaggedRes {
    Held(id: int, text: string)
    Bare(id: int)

    fn drop(mut self) {
        switch self {
            case .Held(id, text):
                print("drop:Tagged:Held:{id}:{text}")
            case .Bare(id):
                print("drop:Tagged:Bare:{id}")
        }
    }
}

struct Outer {
    first: Res
    second: Res
}

enum Wrap {
    One(r: Res)
    Empty
}

struct Holder[T] {
    tag: int
    val: T

    fn drop(mut self) {
        print("drop:Holder:{self.tag}")
    }
}

fn make_res(id: int, label: string) -> Res {
    return Res{ id: id, label: "{label}", nums: [..]int{id, id + 1} }
}

fn early_return_test(flag: bool) {
    a := make_res(10, "er1")
    if flag {
        b := make_res(11, "er2")
        _ := b.id
        return
    }
    _ := a.id
}

enum Fail {
    Boom
}

fn maybe_fail(fail: bool) -> Result[int, Fail] {
    if fail {
        return Err(Fail.Boom)
    }
    return Ok(1)
}

fn try_op_test() -> Result[int, Fail] {
    r := make_res(20, "qmark")
    x := maybe_fail(true)?
    return Ok(r.id + x)
}

fn loop_test() {
    for i in 0..3 {
        r := make_res(30 + i, "loop")
        if i == 0 {
            continue
        }
        if i == 1 {
            break
        }
        _ := r.id
    }
}

fn scope_order_test() {
    a := make_res(1, "a")
    b := make_res(2, "b")
    _ := a.id + b.id
}

fn overwrite_test() {
    mut x := make_res(3, "old")
    x = make_res(4, "new")
    _ := x.id
}

fn container_test() {
    mut xs := [..]Res{make_res(40, "l0"), make_res(41, "l1")}
    popped := xs.pop()
    switch popped {
        case Some(p):
            print("popped:{p.id}")
        case None:
    }
    opt := Option[Res](Some(make_res(42, "opt")))
    res := Result[Res, int](Ok(make_res(43, "res")))
    out := Outer{ first: make_res(44, "o1"), second: make_res(45, "o2") }
    w := Wrap.One(make_res(46, "wrap"))
    _ := opt
    _ := res
    _ := out
    _ := w
}

fn enum_drop_test() {
    t1 := TaggedRes.Held(50, "hi{1}")
    t2 := TaggedRes.Bare(51)
    _ := t1
    _ := t2
}

fn generic_drop_test() {
    h1 := Holder[int]{ tag: 60, val: 99 }
    h2 := Holder[string]{ tag: 61, val: "owned{2}" }
    h3 := Holder[Res]{ tag: 62, val: make_res(63, "inner") }
    _ := h1.tag + h2.tag + h3.tag
}

fn main() {
    scope_order_test()
    overwrite_test()
    early_return_test(true)
    _ := try_op_test()
    loop_test()
    container_test()
    enum_drop_test()
    generic_drop_test()
}
"#,
    )
    .expect("write custom_drop.den");

    let (_, run, san_run) = build_emit_and_run_san(&src, &dir, "custom_drop");
    assert!(
        run.status.success(),
        "run failed:\n{}",
        String::from_utf8_lossy(&run.stderr)
    );
    assert!(
        san_run.status.success(),
        "san run failed:\n{}",
        String::from_utf8_lossy(&san_run.stderr)
    );
    let want = [
        // 1. Scope exit reverse order
        "drop:Res:2:b:2",
        "drop:Res:1:a:2",
        // 2. Overwrite
        "drop:Res:3:old:2",
        "drop:Res:4:new:2",
        // 3. Early return, ?, break/continue
        "drop:Res:11:er2:2",
        "drop:Res:10:er1:2",
        "drop:Res:20:qmark:2",
        "drop:Res:30:loop:2",
        "drop:Res:31:loop:2",
        // 4. Containers (reverse declaration order: w, out (second then first), res, opt, popped, xs)
        "popped:41",
        "drop:Res:46:wrap:2",
        "drop:Res:45:o2:2",
        "drop:Res:44:o1:2",
        "drop:Res:43:res:2",
        "drop:Res:42:opt:2",
        "drop:Res:41:l1:2",
        "drop:Res:40:l0:2",
        // 5. Enum custom drop (reverse order)
        "drop:Tagged:Bare:51",
        "drop:Tagged:Held:50:hi1",
        // 6. Generic Holder[T] (h3's user drop runs before its Res field drops)
        "drop:Holder:62",
        "drop:Res:63:inner:2",
        "drop:Holder:61",
        "drop:Holder:60",
    ]
    .join("\n");
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), want);
    assert_eq!(String::from_utf8_lossy(&san_run.stdout).trim(), want);
}

#[test]
fn custom_clone_try_clone_clone_in_composites_and_generics_under_san() {
    let dir = temp_dir("custom-clone-e2e");
    let src = dir.join("custom_clone.den");
    fs::write(
        &src,
        r#"
use std.mem

struct Bump {
    v: int

    fn clone(self) -> Bump {
        return Bump{ v: self.v + 1 }
    }
}

struct Buf {
    gen: int
    name: string
    items: [..]int

    fn drop(mut self) {
        _ := self.gen
    }

    fn clone(self) -> Buf {
        return Buf{
            gen: self.gen + 1,
            name: self.name.clone(),
            items: self.items.clone(),
        }
    }

    fn try_clone(self) -> Result[Buf, AllocError] {
        n := self.name.try_clone()?
        xs := self.items.try_clone()?
        return Ok(Buf{ gen: self.gen + 10, name: own n, items: own xs })
    }
}

enum CloneEnum {
    Val(n: int, s: string)
    NoneVal

    fn clone(self) -> CloneEnum {
        switch self {
            case .Val(n, s):
                return CloneEnum.Val(n + 100, s.clone())
            case .NoneVal:
                return CloneEnum.NoneVal
        }
    }
}

struct Pair {
    a: Buf
    b: Buf
}

enum BoxOr {
    One(b: Buf)
    Empty
}

struct GenBox[T] {
    ver: int
    inner: T

    fn drop(mut self) {
        _ := self.ver
    }

    fn clone(self) -> GenBox[T] {
        return GenBox[T]{ ver: self.ver + 1, inner: self.inner.clone() }
    }

    fn try_clone(self) -> Result[GenBox[T], AllocError] {
        v := self.inner.try_clone()?
        return Ok(GenBox[T]{ ver: self.ver + 10, inner: own v })
    }
}

fn make_buf(gen: int, tag: string) -> Buf {
    return Buf{ gen: gen, name: "buf-{tag}", items: [..]int{1, 2, 3} }
}

fn main() {
    // 1. Copy struct with custom clone
    b1 := Bump{ v: 5 }
    b2 := b1.clone()
    b3 := b1.try_clone() or Bump{ v: 0 }

    // 2. Custom-drop struct with custom clone / try_clone / clone_in / try_clone_in
    buf := make_buf(1, "x")
    c1 := buf.clone()
    c2 := buf.try_clone() or make_buf(0, "err")

    arena := mem.Arena.new(4096)
    mut c3 := make_buf(0, "init")
    mut c4 := make_buf(0, "init2")
    with Alloc = arena.alloc() {
        c3 = buf.clone_in(mem.heap)
        switch buf.try_clone_in(mem.heap) {
            case Ok(v): c4 = own v
            case Err(_):
        }
    }

    // 3. Composites holding Buf: list, Option, Result, struct, enum, fixed array
    xs := [..]Buf{make_buf(1, "a"), make_buf(2, "b")}
    xs2 := xs.clone()
    opt := Option[Buf](Some(make_buf(3, "o")))
    opt2 := opt.clone()
    opt_gen := switch opt2 {
        case Some(v): v.gen
        case None: -1
    }
    res := Result[Buf, int](Ok(make_buf(4, "r")))
    res2 := res.clone()
    res_gen := switch res2 {
        case Ok(v): v.gen
        case Err(_): -1
    }
    pair := Pair{ a: make_buf(5, "p1"), b: make_buf(6, "p2") }
    pair2 := pair.clone()
    bo := BoxOr.One(make_buf(7, "bo"))
    bo2 := bo.clone()
    bo_gen := switch bo2 {
        case .One(v): v.gen
        case .Empty: -1
    }
    arr := [make_buf(8, "ar0"), make_buf(9, "ar1")]
    arr2 := arr.clone()

    // 4. Custom clone on enum
    ce := CloneEnum.Val(7, "e{1}")
    ce2 := ce.clone()
    ce_n := switch ce2 {
        case .Val(n, _): n
        case .NoneVal: -1
    }

    // 5. Generic GenBox[T]
    gb := GenBox[Buf]{ ver: 1, inner: make_buf(2, "g") }
    gb2 := gb.clone()
    gb3 := gb.try_clone() or GenBox[Buf]{ ver: 0, inner: make_buf(0, "ge") }

    // 6. Tight mem.Limit causes try_clone to return Err(Oom) with zero leaks
    lim := mem.Limit.new(0)
    mut oom_ok := false
    with Alloc = lim.alloc() {
        tc := buf.try_clone()
        switch tc {
            case Ok(_): oom_ok = false
            case Err(_): oom_ok = true
        }
    }

    // 7. std resource types (Arena, FixedBuf, Limit) work and drop cleanly
    fb := mem.FixedBuf.new(256)
    with Alloc = fb.alloc() {
        tmp := [..]int{10, 20}
        assert(tmp.len == 2)
    }

    print("{b2.v} {b3.v} {c1.gen} {c2.gen} {c3.gen} {c4.gen} {xs2[0].gen},{xs2[1].gen} {opt_gen} {res_gen} {pair2.a.gen},{pair2.b.gen} {bo_gen} {arr2[0].gen},{arr2[1].gen} {ce_n} {gb2.ver},{gb2.inner.gen} {gb3.ver},{gb3.inner.gen} {oom_ok} {lim.used()}")
}
"#,
    )
    .expect("write custom_clone.den");

    let (_, run, san_run) = build_emit_and_run_san(&src, &dir, "custom_clone");
    assert!(
        run.status.success(),
        "run failed:\n{}",
        String::from_utf8_lossy(&run.stderr)
    );
    assert!(
        san_run.status.success(),
        "san run failed:\n{}",
        String::from_utf8_lossy(&san_run.stderr)
    );
    let want = "6 6 2 11 2 11 11,12 13 14 15,16 17 18,19 107 2,3 11,12 true 0";
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), want);
    assert_eq!(String::from_utf8_lossy(&san_run.stdout).trim(), want);
}

#[test]
fn custom_drop_and_clone_rejects_mem_none_and_oom_error() {
    let dir = temp_dir("custom-drop-clone-reject");

    let cases: &[(&str, &str, &str)] = &[
        (
            "clone_drop_struct.den",
            "struct R {\n    x: int\n\n    fn drop(mut self) {}\n}\nfn main() {\n    r := R{ x: 1 }\n    _ := r.clone()\n}\n",
            "cannot clone",
        ),
        (
            "try_clone_drop_struct.den",
            "struct R {\n    x: int\n\n    fn drop(mut self) {}\n}\nfn main() {\n    r := R{ x: 1 }\n    _ := r.try_clone()\n}\n",
            "cannot clone",
        ),
        (
            "clone_in_drop_struct.den",
            "use std.mem\nstruct R {\n    x: int\n\n    fn drop(mut self) {}\n}\nfn main() {\n    r := R{ x: 1 }\n    _ := r.clone_in(mem.heap)\n}\n",
            "cannot clone",
        ),
        (
            "clone_outer_holding_drop.den",
            "struct R {\n    x: int\n\n    fn drop(mut self) {}\n}\nstruct Wrap { r: R }\nfn main() {\n    w := Wrap{ r: R{ x: 1 } }\n    _ := w.clone()\n}\n",
            "cannot clone",
        ),
        (
            "clone_list_holding_drop.den",
            "struct R {\n    x: int\n\n    fn drop(mut self) {}\n}\nfn main() {\n    xs := [..]R{R{ x: 1 }}\n    _ := xs.clone()\n}\n",
            "cannot clone",
        ),
        (
            "clone_std_arena.den",
            "use std.mem\nfn main() {\n    a := mem.Arena.new(64)\n    _ := a.clone()\n}\n",
            "cannot clone",
        ),
        (
            "clone_std_fixed_buf.den",
            "use std.mem\nfn main() {\n    fb := mem.FixedBuf.new(64)\n    _ := fb.clone()\n}\n",
            "cannot clone",
        ),
        (
            "clone_std_limit.den",
            "use std.mem\nfn main() {\n    l := mem.Limit.new(64)\n    _ := l.clone()\n}\n",
            "cannot clone",
        ),
        (
            "clone_std_disk.den",
            "use std.sim\nfn main() {\n    d := sim.Disk.new()\n    _ := d.clone()\n}\n",
            "cannot clone",
        ),
        (
            "clone_std_stream.den",
            "use std.io\nfn f(s: io.Input) {\n    _ := s.clone()\n}\nfn main() {}\n",
            "cannot clone",
        ),
        (
            "clone_std_dir.den",
            "use std.fs\nfn f(d: fs.Dir) {\n    _ := d.clone()\n}\nfn main() {}\n",
            "has no method `clone`",
        ),
        (
            "partial_move_drop_struct.den",
            "struct R {\n    s: string, x: int\n\n    fn drop(mut self) {}\n}\nfn take(own s: string) -> int { return s.len }\nfn main() {\n    r := R{ s: \"hi\", x: 1 }\n    _ := take(own r.s)\n}\n",
            "cannot move",
        ),
        (
            "direct_drop_call.den",
            "struct R {\n    x: int\n\n    fn drop(mut self) {}\n}\nfn main() {\n    mut r := R{ x: 1 }\n    r.drop()\n}\n",
            "drop",
        ),
        (
            "bad_drop_sig_self.den",
            "struct R {\n    x: int\n\n    fn drop(self) {}\n}\nfn main() {}\n",
            "fn drop(mut self)",
        ),
        (
            "bad_drop_sig_ret.den",
            "struct R {\n    x: int\n\n    fn drop(mut self) -> int { return 0 }\n}\nfn main() {}\n",
            "fn drop(mut self)",
        ),
        (
            "bad_drop_sig_param.den",
            "struct R {\n    x: int\n\n    fn drop(mut self, x: int) { _ := x }\n}\nfn main() {}\n",
            "fn drop(mut self)",
        ),
        (
            "bad_drop_sig_tparam.den",
            "struct R {\n    x: int\n\n    fn drop[T](mut self) {}\n}\nfn main() {}\n",
            "fn drop(mut self)",
        ),
        (
            "bad_clone_sig_mut.den",
            "struct S {\n    x: int\n\n    fn clone(mut self) -> S { return S{ x: self.x } }\n}\nfn main() {}\n",
            "fn clone(self) -> S",
        ),
        (
            "bad_clone_sig_ret.den",
            "struct S {\n    x: int\n\n    fn clone(self) -> int { return self.x }\n}\nfn main() {}\n",
            "fn clone(self) -> S",
        ),
        (
            "bad_try_clone_sig_ret.den",
            "struct S {\n    x: int\n\n    fn try_clone(self) -> S { return S{ x: self.x } }\n}\nfn main() {}\n",
            "fn try_clone(self) -> Result[S, AllocError]",
        ),
        (
            "const_drop_struct.den",
            "struct R {\n    x: int\n\n    fn drop(mut self) {}\n}\nconst C: R = R{ x: 1 }\nfn main() {}\n",
            "const",
        ),
        (
            "zero_init_drop_struct.den",
            "struct R {\n    x: int\n\n    fn drop(mut self) {}\n}\nstruct Outer { r: R }\nfn main() {\n    _ := Outer{}\n}\n",
            "no empty value",
        ),
        (
            "alloc_none_custom_clone.den",
            "use std.mem\nstruct S {\n    x: int\n\n    fn clone(self) -> S {\n        xs := [..]int{self.x}\n        return S{ x: xs.len }\n    }\n}\nfn main() {\n    s := S{ x: 1 }\n    with Alloc = mem.none {\n        _ := s.clone()\n    }\n}\n",
            "mem.none",
        ),
    ];

    for (name, code, want) in cases {
        let p = dir.join(name);
        fs::write(&p, code).expect("write reject case");
        let out = crate::common::denim_cmd()
            .args(["check"])
            .arg(&p)
            .output()
            .expect("denim check");
        assert!(!out.status.success(), "{name} should fail");
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(
            err.to_lowercase().contains(&want.to_lowercase()),
            "{name}: expected `{want}` in:\n{err}"
        );
    }

    // `[checks] oom = "error"` rejects allocating custom `clone` (direct and generic).
    let oom_pkg = dir.join("oom_clone");
    fs::create_dir_all(oom_pkg.join("src")).expect("mkdir oom_clone");
    fs::write(
        oom_pkg.join("package.toml"),
        "[package]\nname = \"oom_clone\"\nversion = \"0.1.0\"\n\n[checks]\noom = \"error\"\n",
    )
    .expect("write package.toml");
    fs::write(
        oom_pkg.join("src/main.den"),
        r#"
struct S {
    x: int

    fn clone(self) -> S {
        xs := [..]int{self.x}
        return S{ x: xs.len }
    }
}

fn main() {
    s := S{ x: 1 }
    _ := s.clone()
}
"#,
    )
    .expect("write main.den");
    let oom_out = crate::common::denim_cmd()
        .args(["check", oom_pkg.to_str().unwrap()])
        .output()
        .expect("denim check oom_clone");
    assert!(
        !oom_out.status.success(),
        "expected `[checks] oom = \"error\"` to reject allocating custom `clone`"
    );
    let oom_err = String::from_utf8_lossy(&oom_out.stderr);
    assert!(
        oom_err.contains("out-of-memory"),
        "expected out-of-memory diagnostic, got:\n{oom_err}"
    );
}

#[test]
fn custom_clone_prover_does_not_assume_field_equality() {
    let dir = temp_dir("custom-clone-prover");
    let pkg = dir.join("clone_prover");
    fs::create_dir_all(pkg.join("src")).expect("mkdir clone_prover");
    fs::write(
        pkg.join("package.toml"),
        "[package]\nname = \"clone_prover\"\nversion = \"0.1.0\"\n\n[checks]\nunproved = \"error\"\n",
    )
    .expect("write package.toml");
    fs::write(
        pkg.join("src/main.den"),
        r#"
struct Idx {
    i: int

    fn clone(self) -> Idx {
        return Idx{ i: self.i + 1 }
    }
}

fn read_cloned(a: Idx, xs: []int) -> int {
    if a.i >= 0 && a.i < xs.len {
        b := a.clone()
        return xs[b.i]
    }
    return 0
}

fn main() {
    xs := [10, 20, 30]
    print("{read_cloned(Idx{ i: 0 }, xs)}")
}
"#,
    )
    .expect("write main.den");

    let out = crate::common::denim_cmd()
        .args(["check", pkg.to_str().unwrap()])
        .output()
        .expect("denim check clone_prover");
    assert!(
        !out.status.success(),
        "prover must NOT assume b.i == a.i after custom `clone`"
    );
}

#[test]
fn custom_clone_ref_make_mut_arena_limit_and_copy_under_san() {
    let dir = temp_dir("custom-clone-ref-make-mut");
    let src = dir.join("ref_make_mut.den");
    fs::write(
        &src,
        r#"
use std.mem

struct CopyBump {
    v: int

    fn clone(self) -> CopyBump {
        return CopyBump{ v: self.v + 1 }
    }
}

struct CopyDual {
    v: int

    fn clone(self) -> CopyDual {
        return CopyDual{ v: self.v + 1 }
    }

    fn try_clone(self) -> Result[CopyDual, AllocError] {
        return Ok(CopyDual{ v: self.v + 10 })
    }
}

struct Tracked {
    gen: int
    xs: [..]int

    fn drop(mut self) {
        _ := self.gen
    }

    fn clone(self) -> Tracked {
        return Tracked{ gen: self.gen + 1, xs: self.xs.clone() }
    }

    fn try_clone(self) -> Result[Tracked, AllocError] {
        c := self.xs.try_clone()?
        return Ok(Tracked{ gen: self.gen + 10, xs: own c })
    }
}

fn try_bump_copy(mut r: ref CopyBump) -> Result[int, AllocError] {
    with mut g := r.try_clone_mut()? {
        return g.v
    }
}

fn try_bump_dual(mut r: ref CopyDual) -> Result[int, AllocError] {
    with mut g := r.try_clone_mut()? {
        return g.v
    }
}

fn try_tracked_gen(mut r: ref Tracked) -> Result[int, AllocError] {
    with mut g := r.try_clone_mut()? {
        return g.gen
    }
}

fn main() {
    // 1. Copy types with custom clone / try_clone must not be bypassed by make_mut / try_make_mut.
    cb1 := ref(CopyBump{ v: 5 })
    mut cb2 := cb1.clone()
    mut cb3 := cb1.clone()
    with mut g := cb2.clone_mut() {
        g.v += 100
    }
    cb3_v := try_bump_copy(mut cb3) or -1

    cd1 := ref(CopyDual{ v: 5 })
    mut cd2 := cd1.clone()
    mut cd3 := cd1.clone()
    with mut g := cd2.clone_mut() {
        g.v += 100
    }
    cd3_v := try_bump_dual(mut cd3) or -1

    // 2. ref.make_mut / try_make_mut on a custom-clone type inside mem.Arena.
    arena := mem.Arena.new(8192)
    mut arena_g1 := -1
    mut arena_g2 := -1
    with Alloc = arena.alloc() {
        r1 := ref(Tracked{ gen: 1, xs: [..]int{10, 20, 30} })
        mut r2 := r1.clone()
        mut r3 := r1.clone()
        with mut g := r2.clone_mut() {
            arena_g1 = g.gen
        }
        arena_g2 = try_tracked_gen(mut r3) or -1
    }

    // 3. ref.make_mut / try_make_mut inside mem.Limit tracks the clone allocation via the Limit vtable.
    lim := mem.Limit.new(4096)
    mut lim_grew := false
    mut lim_gen := -1
    with Alloc = lim.alloc() {
        r1 := ref(Tracked{ gen: 2, xs: [..]int{1, 2, 3, 4} })
        mut r2 := r1.clone()
        before := lim.used()
        with mut g := r2.clone_mut() {
            lim_gen = g.gen
        }
        after := lim.used()
        lim_grew = after > before
    }

    // 4. Tight mem.Limit causes try_make_mut on a shared ref to fail cleanly with zero leaks.
    tight := mem.Limit.new(192)
    mut tight_oom := false
    with Alloc = tight.alloc() {
        r1 := ref(Tracked{ gen: 3, xs: [..]int{1, 2, 3, 4, 5, 6, 7, 8} })
        mut r2 := r1.clone()
        switch try_tracked_gen(mut r2) {
            case Ok(_):
                tight_oom = false
            case Err(_):
                tight_oom = true
        }
    }

    print("{cb1.v} {cb2.v} {cb3_v} {cd1.v} {cd2.v} {cd3_v} {arena_g1} {arena_g2} {lim_gen} {lim_grew} {lim.used()} {tight_oom} {tight.used()}")
}
"#,
    )
    .expect("write ref_make_mut.den");

    let (_, run, san_run) = build_emit_and_run_san(&src, &dir, "ref_make_mut");
    assert!(
        run.status.success(),
        "run failed:\n{}",
        String::from_utf8_lossy(&run.stderr)
    );
    assert!(
        san_run.status.success(),
        "san run failed:\n{}",
        String::from_utf8_lossy(&san_run.stderr)
    );
    let want = "5 106 6 5 106 15 2 11 3 true 0 true 0";
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), want);
    assert_eq!(String::from_utf8_lossy(&san_run.stdout).trim(), want);
}

#[test]
fn custom_clone_sema_cgen_dispatch_consistency() {
    let dir = temp_dir("custom-clone-dispatch");

    let dual_def = r#"
use std.mem

struct Dual {
    x: int

    fn clone(self) -> Dual {
        return Dual{ x: self.x + 1 }
    }

    fn try_clone(self) -> Result[Dual, AllocError] {
        xs := [self.x][..].try_clone()?
        return Dual{ x: xs.len }
    }
}

struct Wrap {
    d: Dual
}
"#;

    // 1. Top-level `clone_in` dispatches to non-allocating `clone`: allowed under mem.none and oom = error.
    let ok_pkg = dir.join("dual_ok");
    fs::create_dir_all(ok_pkg.join("src")).expect("mkdir dual_ok");
    fs::write(
        ok_pkg.join("package.toml"),
        "[package]\nname = \"dual_ok\"\nversion = \"0.1.0\"\n\n[checks]\noom = \"error\"\n",
    )
    .expect("write package.toml");
    fs::write(
        ok_pkg.join("src/main.den"),
        format!(
            "{dual_def}
fn main() {{
    d := Dual{{ x: 1 }}
    with Alloc = mem.none {{
        c1 := d.clone()
        c2 := d.clone_in(mem.heap)
        _ := c1.x + c2.x
    }}
}}
"
        ),
    )
    .expect("write dual_ok main.den");
    let ok_out = crate::common::denim_cmd()
        .args(["check", ok_pkg.to_str().unwrap()])
        .output()
        .expect("check dual_ok");
    assert!(
        ok_out.status.success(),
        "expected non-allocating top-level clone / clone_in to pass:\n{}",
        String::from_utf8_lossy(&ok_out.stderr)
    );

    // 2. Composite `Wrap.clone()` and `list(d).clone()` dispatch to allocating `try_clone`: rejected under mem.none.
    for (name, body) in [
        (
            "wrap_mem_none.den",
            "fn main() {
    w := Wrap{ d: Dual{ x: 1 } }
    with Alloc = mem.none {
        _ := w.clone()
    }
}
",
        ),
        (
            "list_mem_none.den",
            "fn main() {
    xs := [..]Dual{Dual{ x: 1 }}
    with Alloc = mem.none {
        _ := xs.clone()
    }
}
",
        ),
    ] {
        let p = dir.join(name);
        fs::write(&p, format!("{dual_def}\n{body}")).expect("write mem_none case");
        let out = crate::common::denim_cmd()
            .args(["check", p.to_str().unwrap()])
            .output()
            .expect("check mem_none case");
        assert!(!out.status.success(), "{name} should fail under mem.none");
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(
            err.contains("mem.none"),
            "{name}: expected mem.none error, got:\n{err}"
        );
    }

    // 3. Composite `Wrap.clone()` is also rejected under `[checks] oom = "error"`.
    let bad_oom = dir.join("dual_wrap_oom");
    fs::create_dir_all(bad_oom.join("src")).expect("mkdir dual_wrap_oom");
    fs::write(
        bad_oom.join("package.toml"),
        "[package]\nname = \"dual_wrap_oom\"\nversion = \"0.1.0\"\n\n[checks]\noom = \"error\"\n",
    )
    .expect("write package.toml");
    fs::write(
        bad_oom.join("src/main.den"),
        format!(
            "{dual_def}
fn main() {{
    w := Wrap{{ d: Dual{{ x: 1 }} }}
    _ := w.clone()
}}
"
        ),
    )
    .expect("write dual_wrap_oom main.den");
    let bad_oom_out = crate::common::denim_cmd()
        .args(["check", bad_oom.to_str().unwrap()])
        .output()
        .expect("check dual_wrap_oom");
    assert!(
        !bad_oom_out.status.success(),
        "expected Wrap.clone() to fail under oom = error"
    );
    let bad_oom_err = String::from_utf8_lossy(&bad_oom_out.stderr);
    assert!(
        bad_oom_err.contains("out-of-memory"),
        "expected out-of-memory error, got:\n{bad_oom_err}"
    );
}

#[test]
fn custom_clone_assert_purity_and_custom_drop_checks() {
    let dir = temp_dir("custom-drop-clone-checks");

    let reject_cases: &[(&str, &str, &str)] = &[
        // Finding 4: impure custom clone / try_clone inside assert(...)
        (
            "impure_clone_in_assert.den",
            "struct S {\n    x: int\n\n    fn clone(self) -> S {\n        print(\"side effect\")\n        return S{ x: self.x }\n    }\n}\nfn main() {\n    s := S{ x: 1 }\n    assert(s.clone().x == 1)\n}\n",
            "impure",
        ),
        // Finding 5a: allocating custom drop inside with Alloc = mem.none
        (
            "alloc_drop_in_mem_none.den",
            "use std.mem\nstruct R {\n    x: int\n\n    fn drop(mut self) {\n        tmp := [..]int{self.x}\n        _ := tmp.len\n    }\n}\nfn main() {\n    with Alloc = mem.none {\n        r := R{ x: 1 }\n        _ := r.x\n    }\n}\n",
            "mem.none",
        ),
        // Finding 5b: impure custom drop inside assert(...)
        (
            "impure_drop_in_assert.den",
            "struct R {\n    x: int\n\n    fn drop(mut self) {\n        print(\"dropping\")\n    }\n}\nfn make_r(x: int) -> R { return R{ x: x } }\nfn main() {\n    assert(make_r(1).x == 1)\n}\n",
            "impure",
        ),
        // Finding 5c: impure custom drop inside pure fn eq
        (
            "impure_drop_in_eq.den",
            "struct R {\n    x: int\n\n    fn drop(mut self) {\n        print(\"dropping\")\n    }\n}\nstruct K {\n    x: int\n\n    fn eq(self, other: K) -> bool {\n        r := R{ x: self.x }\n        return r.x == other.x\n    }\n}\nfn main() {\n    _ := K{ x: 1 } == K{ x: 1 }\n}\n",
            "must be pure",
        ),
    ];

    for (name, code, want) in reject_cases {
        let p = dir.join(name);
        fs::write(&p, code).expect("write reject case");
        let out = crate::common::denim_cmd()
            .args(["check", p.to_str().unwrap()])
            .output()
            .expect("denim check");
        assert!(!out.status.success(), "{name} should fail");
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(
            err.to_lowercase().contains(&want.to_lowercase()),
            "{name}: expected `{want}` in:\n{err}"
        );
    }

    // Finding 5d: OOM-stopping custom drop (direct + generic) rejected under `[checks] oom = "error"`.
    let oom_drop_pkg = dir.join("oom_drop");
    fs::create_dir_all(oom_drop_pkg.join("src")).expect("mkdir oom_drop");
    fs::write(
        oom_drop_pkg.join("package.toml"),
        "[package]\nname = \"oom_drop\"\nversion = \"0.1.0\"\n\n[checks]\noom = \"error\"\n",
    )
    .expect("write package.toml");
    fs::write(
        oom_drop_pkg.join("src/main.den"),
        r#"
struct DropBox[T] {
    v: T

    fn drop(mut self) {
        xs := [..]int{1, 2}
        _ := xs.len
    }
}

fn main() {
    b := DropBox[int]{ v: 7 }
    _ := b.v
}
"#,
    )
    .expect("write oom_drop main.den");
    let oom_drop_out = crate::common::denim_cmd()
        .args(["check", oom_drop_pkg.to_str().unwrap()])
        .output()
        .expect("check oom_drop");
    assert!(
        !oom_drop_out.status.success(),
        "expected OOM-stopping custom drop to fail under oom = error"
    );
    let oom_drop_err = String::from_utf8_lossy(&oom_drop_out.stderr);
    assert!(
        oom_drop_err.contains("out-of-memory"),
        "expected out-of-memory diagnostic, got:\n{oom_drop_err}"
    );

    // Positive control: pure, non-allocating `fn drop(mut self)` passes mem.none, oom = error, and assert(...).
    let pure_drop_pkg = dir.join("pure_drop_ok");
    fs::create_dir_all(pure_drop_pkg.join("src")).expect("mkdir pure_drop_ok");
    fs::write(
        pure_drop_pkg.join("package.toml"),
        "[package]\nname = \"pure_drop_ok\"\nversion = \"0.1.0\"\n\n[checks]\noom = \"error\"\n",
    )
    .expect("write package.toml");
    fs::write(
        pure_drop_pkg.join("src/main.den"),
        r#"
use std.mem

struct PureDrop {
    x: int

    fn drop(mut self) {
        self.x = 0
    }
}

fn make_pd(x: int) -> PureDrop {
    return PureDrop{ x: x }
}

fn main() {
    with Alloc = mem.none {
        p := PureDrop{ x: 5 }
        assert(make_pd(5).x == p.x)
    }
}
"#,
    )
    .expect("write pure_drop_ok main.den");
    let pure_drop_out = crate::common::denim_cmd()
        .args(["check", pure_drop_pkg.to_str().unwrap()])
        .output()
        .expect("check pure_drop_ok");
    assert!(
        pure_drop_out.status.success(),
        "expected pure non-allocating drop to pass mem.none, oom = error, and assert:\n{}",
        String::from_utf8_lossy(&pure_drop_out.stderr)
    );
}

#[test]
fn std_math_bitcast_under_san_and_unproved_error() {
    let dir = temp_dir("std-math-bitcast-e2e");
    let pkg = dir.join("bitcast_app");
    fs::create_dir_all(pkg.join("src")).expect("mkdir src");
    fs::write(
        pkg.join("package.toml"),
        "[package]\nname = \"bitcast_app\"\nversion = \"0.1.0\"\n\n[checks]\nunproved = \"error\"\n",
    )
    .expect("write package.toml");
    let src = include_str!("../../../../tests/run/m8_std_math_bitcast.den");
    let main_den = pkg.join("src/main.den");
    fs::write(&main_den, src).expect("write src/main.den");

    let chk = crate::common::denim_cmd()
        .args(["check", pkg.to_str().unwrap()])
        .output()
        .expect("denim check");
    assert!(
        chk.status.success(),
        "denim check failed:\n{}",
        String::from_utf8_lossy(&chk.stderr)
    );

    let (_, run, san_run) = build_emit_and_run_san(&main_den, &dir, "std_math_bitcast");
    assert!(
        run.status.success(),
        "run failed: {}",
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), "ok");
    assert!(
        san_run.status.success(),
        "san failed: {}",
        String::from_utf8_lossy(&san_run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&san_run.stdout).trim(), "ok");
}

const KEY_HASH_E2E_SRC: &str = r#"
use std.mem

struct Point {
    x: int
    y: string
}

struct OuterPoint {
    p: Point
    count: int
}

enum Kind {
    A
    B
    C
}

enum Payload {
    First(v: int)
    Second(v: int)
    Empty
}

enum NestedEnum {
    Wrap(p: Payload)
    Plain(k: Kind)
}

struct IgnoreTag {
    id: int
    tag: string

    fn eq(self, other: IgnoreTag) -> bool {
        return self.id == other.id
    }
    fn hash(self, mut h: Hasher) {
        self.id.hash(mut h)
    }
}

struct TagWrap {
    item: IgnoreTag
    extra: int
}

enum TagChoice {
    Has(item: IgnoreTag)
    NoneTag
}

type TagAlias = distinct IgnoreTag

enum Parity {
    Even(n: int)
    Odd(n: int)

    fn eq(self, other: Parity) -> bool {
        a := switch self {
            case .Even(n): n % 2 == 0
            case .Odd(n): n % 2 == 0
        }
        b := switch other {
            case .Even(n): n % 2 == 0
            case .Odd(n): n % 2 == 0
        }
        return a == b
    }
    fn hash(self, mut h: Hasher) {
        even := switch self {
            case .Even(n): n % 2 == 0
            case .Odd(n): n % 2 == 0
        }
        even.hash(mut h)
    }
}

type UserId = distinct u64
type Mod7 = distinct int {
    fn eq(self, other: Mod7) -> bool {
        return int(self) % 7 == int(other) % 7
    }
    fn hash(self, mut h: Hasher) {
        (int(self) % 7).hash(mut h)
    }
}

type DerivedMod7 = distinct Mod7

struct Entry[K: Key, V] {
    key: K
    val: V
}

struct MiniTable[K: Key, V] {
    seed: u64
    entries: [..]Entry[K, V]

    fn new(seed: u64) -> MiniTable[K, V] {
        return MiniTable[K, V]{ seed: seed, entries: [..]Entry[K, V]{} }
    }

    fn key_hash(self, k: K) -> u64 {
        mut h := Hasher.new(self.seed)
        k.hash(mut h)
        return h.finish()
    }

    fn put(mut self, own k: K, own v: V) {
        self.entries.push(Entry[K, V]{ key: own k, val: own v })
    }

    fn find_hash(self, k: K) -> Option[u64] {
        kh := self.key_hash(k)
        for e in self.entries {
            if self.key_hash(e.key) == kh && e.key == k {
                return kh
            }
        }
        return None
    }

    fn reset(mut self, new_seed: u64) -> int {
        old := mem.replace(mut self, MiniTable[K, V]{ seed: new_seed, entries: [..]Entry[K, V]{} })
        return old.entries.len
    }
}

fn hash_of[K: Key](k: K, seed: u64) -> u64 {
    mut h := Hasher.new(seed)
    k.hash(mut h)
    return h.finish()
}

fn same_hash[K: Key](a: K, b: K) -> bool {
    return hash_of(a, u64(42)) == hash_of(b, u64(42))
}

fn ptr_hash(p: Ptr[int], seed: u64) -> u64 {
    mut h := Hasher.new(seed)
    p.hash(mut h)
    return h.finish()
}

fn main() {
    seed := u64(42)
    // Primitives, signed/unsigned/wrapping ints, bool under mem.none
    mut prim_ok := false
    with Alloc = mem.none {
        prim_ok = same_hash(0, 0) &&
            same_hash(-1, -1) &&
            hash_of(-1, seed) != hash_of(1, seed) &&
            same_hash(i8(-128), i8(-128)) &&
            same_hash(i16(-1000), i16(-1000)) &&
            same_hash(i32(-50000), i32(-50000)) &&
            same_hash(i64(-9000000000), i64(-9000000000)) &&
            same_hash(u8(200), u8(200)) &&
            same_hash(u16(50000), u16(50000)) &&
            same_hash(u32(3000000000), u32(3000000000)) &&
            same_hash(u64(9000000000), u64(9000000000)) &&
            same_hash(w8(7), w8(7)) &&
            same_hash(w16(8), w16(8)) &&
            same_hash(w32(9), w32(9)) &&
            same_hash(w64(10), w64(10)) &&
            same_hash(true, true) &&
            same_hash(false, false) &&
            hash_of(true, seed) != hash_of(false, seed) &&
            hash_of(42, u64(1)) != hash_of(42, u64(2))
    }

    // Strings: empty, short, exact 8 bytes, long, dynamic vs literal
    n := 99
    dyn_s := "hello-{n}-world"
    lit_s := "hello-99-world"
    str_ok := same_hash("", "") &&
        same_hash("abc", "abc") &&
        same_hash("12345678", "12345678") &&
        same_hash(dyn_s, lit_s) &&
        hash_of("abc", seed) != hash_of("abd", seed)

    // Boundary delimiting: ["ab", "c"] != ["a", "bc"] for arrays and lists
    arr_a := ["ab", "c"]
    arr_b := ["a", "bc"]
    list_a := [..]string{"ab", "c"}
    list_b := [..]string{"a", "bc"}
    delim_ok := hash_of(arr_a, seed) != hash_of(arr_b, seed) &&
        hash_of(list_a, seed) != hash_of(list_b, seed) &&
        same_hash(list_a, [..]string{"ab", "c"}) &&
        hash_of([..]u8{u8(1), u8(2)}, seed) != hash_of([..]u8{u8(1), u8(2), u8(3)}, seed) &&
        same_hash([u8(1), u8(2), u8(3), u8(4), u8(5), u8(6), u8(7), u8(8), u8(9)], [u8(1), u8(2), u8(3), u8(4), u8(5), u8(6), u8(7), u8(8), u8(9)])

    // Views
    va := [1, 2, 3]
    vb := [1, 2, 3]
    mut vh1 := Hasher.new(seed)
    va[..].hash(mut vh1)
    mut vh2 := Hasher.new(seed)
    vb[..].hash(mut vh2)
    view_ok := vh1.finish() == vh2.finish()

    // Option, Result, ref, Ptr, struct, enum, distinct, custom eq+hash
    opt_ok := same_hash(Option[int](Some(5)), Option[int](Some(5))) &&
        same_hash(Option[int](None), Option[int](None)) &&
        hash_of(Option[int](Some(0)), seed) != hash_of(Option[int](None), seed)
    res_ok := same_hash(Result[int, string](Ok(7)), Result[int, string](Ok(7))) &&
        same_hash(Result[int, string](Err("e")), Result[int, string](Err("e"))) &&
        hash_of(Result[int, int](Ok(0)), seed) != hash_of(Result[int, int](Err(0)), seed)
    r1 := ref("same")
    r2 := ref("same")
    ref_ok := same_hash(r1, r2)
    pv := 123
    ptr_ok := ptr_hash(pv, seed) == hash_of(123, seed)
    agg_ok := same_hash(Point{ x: 1, y: "hi" }, Point{ x: 1, y: "hi" }) &&
        same_hash(Kind.B, Kind.B) &&
        hash_of(Kind.A, seed) != hash_of(Kind.B, seed) &&
        same_hash(Payload.First(5), Payload.First(5)) &&
        hash_of(Payload.First(5), seed) != hash_of(Payload.Second(5), seed) &&
        same_hash(UserId(99), UserId(99)) &&
        same_hash(IgnoreTag{ id: 7, tag: "a" }, IgnoreTag{ id: 7, tag: "b" }) &&
        same_hash(Parity.Even(2), Parity.Odd(4)) &&
        same_hash(Mod7(10), Mod7(17))

    // Nested structs/enums and composites holding custom-eq+hash types with differing ignored fields
    op1 := OuterPoint{ p: Point{ x: 3, y: "ok" }, count: 1 }
    op2 := OuterPoint{ p: Point{ x: 3, y: "ok" }, count: 1 }
    op3 := OuterPoint{ p: Point{ x: 3, y: "no" }, count: 1 }
    ne1 := NestedEnum.Wrap(Payload.First(9))
    ne2 := NestedEnum.Wrap(Payload.First(9))
    ne3 := NestedEnum.Wrap(Payload.Second(9))
    comp_ok := same_hash(op1, op2) &&
        hash_of(op1, seed) != hash_of(op3, seed) &&
        same_hash(ne1, ne2) &&
        hash_of(ne1, seed) != hash_of(ne3, seed) &&
        same_hash(TagWrap{ item: IgnoreTag{ id: 7, tag: "a" }, extra: 1 }, TagWrap{ item: IgnoreTag{ id: 7, tag: "b" }, extra: 1 }) &&
        same_hash(TagChoice.Has(IgnoreTag{ id: 7, tag: "a" }), TagChoice.Has(IgnoreTag{ id: 7, tag: "b" })) &&
        same_hash(Option[IgnoreTag](Some(IgnoreTag{ id: 7, tag: "a" })), Option[IgnoreTag](Some(IgnoreTag{ id: 7, tag: "b" }))) &&
        same_hash(Result[IgnoreTag, int](Ok(IgnoreTag{ id: 7, tag: "a" })), Result[IgnoreTag, int](Ok(IgnoreTag{ id: 7, tag: "b" }))) &&
        same_hash([..]IgnoreTag{IgnoreTag{ id: 7, tag: "a" }}, [..]IgnoreTag{IgnoreTag{ id: 7, tag: "b" }}) &&
        same_hash([IgnoreTag{ id: 7, tag: "a" }, IgnoreTag{ id: 8, tag: "x" }], [IgnoreTag{ id: 7, tag: "b" }, IgnoreTag{ id: 8, tag: "y" }]) &&
        same_hash(ref(IgnoreTag{ id: 7, tag: "a" }), ref(IgnoreTag{ id: 7, tag: "b" })) &&
        same_hash(TagAlias(IgnoreTag{ id: 7, tag: "a" }), TagAlias(IgnoreTag{ id: 7, tag: "b" })) &&
        same_hash(Option[Parity](Some(Parity.Even(2))), Option[Parity](Some(Parity.Odd(4)))) &&
        same_hash([..]Mod7{Mod7(10), Mod7(17)}, [..]Mod7{Mod7(3), Mod7(24)}) &&
        same_hash(DerivedMod7(Mod7(10)), DerivedMod7(Mod7(17)))

    // Custom generic container outside std/ using [K: Key], k.hash(mut h), and mem.replace(mut self, ...)
    mut tbl := MiniTable[string, int].new(u64(777))
    tbl.put("alpha", 1)
    tbl.put("beta", 2)
    found_a := tbl.find_hash("alpha")
    found_z := tbl.find_hash("zeta")
    old_len := tbl.reset(u64(888))
    cont_ok := found_a != None && found_z == None && old_len == 2 && tbl.entries.len == 0

    print("{prim_ok} {str_ok} {delim_ok} {view_ok} {opt_ok} {res_ok} {ref_ok} {ptr_ok} {agg_ok} {comp_ok} {cont_ok}")
}
"#;

#[test]
fn key_hash_all_types_delimiters_custom_container_and_mem_replace_under_san() {
    let dir = temp_dir("key-hash-e2e");
    let pkg = dir.join("key_hash_app");
    fs::create_dir_all(pkg.join("src")).expect("mkdir src");
    fs::write(
        pkg.join("package.toml"),
        "[package]\nname = \"key_hash_app\"\nversion = \"0.1.0\"\n\n[checks]\nunproved = \"error\"\n",
    )
    .expect("write package.toml");
    let main_den = pkg.join("src/main.den");
    fs::write(&main_den, KEY_HASH_E2E_SRC).expect("write src/main.den");

    let chk = crate::common::denim_cmd()
        .args(["check", pkg.to_str().unwrap()])
        .output()
        .expect("denim check key_hash_app");
    assert!(
        chk.status.success(),
        "denim check under unproved = error failed:\n{}",
        String::from_utf8_lossy(&chk.stderr)
    );

    let (_, run, san_run) = build_emit_and_run_san(&main_den, &dir, "key_hash_e2e");
    let want = "true true true true true true true true true true true";
    assert!(
        run.status.success(),
        "run failed: {}",
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), want);
    assert!(
        san_run.status.success(),
        "san failed: {}",
        String::from_utf8_lossy(&san_run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&san_run.stdout).trim(), want);

    // `Hasher` and `k.hash(mut h)` pass under `[checks] oom = "error"` and `unproved = "error"`.
    let oom_pkg = dir.join("key_hash_oom_ok");
    fs::create_dir_all(oom_pkg.join("src")).expect("mkdir oom src");
    fs::write(
        oom_pkg.join("package.toml"),
        "[package]\nname = \"key_hash_oom_ok\"\nversion = \"0.1.0\"\n\n[checks]\noom = \"error\"\nunproved = \"error\"\n",
    )
    .expect("write oom package.toml");
    fs::write(
        oom_pkg.join("src/main.den"),
        r#"
struct CustomKey {
    id: int
    tag: string

    fn eq(self, other: CustomKey) -> bool {
        return self.id == other.id
    }
    fn hash(self, mut h: Hasher) {
        self.id.hash(mut h)
    }
}

fn hash_it[K: Key](k: K, seed: u64) -> u64 {
    mut h := Hasher.new(seed)
    k.hash(mut h)
    return h.finish()
}

fn main() {
    a := hash_it(42, u64(1))
    b := hash_it("hello", u64(1))
    c := hash_it(CustomKey{ id: 7, tag: "x" }, u64(1))
    d := hash_it(Option[CustomKey](Some(CustomKey{ id: 7, tag: "y" })), u64(1))
    _ := a ^ b ^ c ^ d
}
"#,
    )
    .expect("write oom main.den");
    let oom_chk = crate::common::denim_cmd()
        .args(["check", oom_pkg.to_str().unwrap()])
        .output()
        .expect("denim check key_hash_oom_ok");
    assert!(
        oom_chk.status.success(),
        "expected Hasher and k.hash(mut h) to pass under oom = error:\n{}",
        String::from_utf8_lossy(&oom_chk.stderr)
    );
}

#[test]
fn key_hash_reject_missing_hash_impure_alloc_and_bad_signatures() {
    let dir = temp_dir("key-hash-reject");

    // 1. Custom eq without hash still allows `==`, but is refused as `Key` with a message naming `hash`.
    let eq_only_ok = dir.join("eq_only_ok.den");
    fs::write(
        &eq_only_ok,
        "struct S {\n    x: int\n\n    fn eq(self, other: S) -> bool { return self.x == other.x }\n}\nfn main() { _ := S{ x: 1 } == S{ x: 1 } }\n",
    )
    .expect("write eq_only_ok.den");
    let ok_out = crate::common::denim_cmd()
        .args(["check", eq_only_ok.to_str().unwrap()])
        .output()
        .expect("check eq_only_ok");
    assert!(
        ok_out.status.success(),
        "custom eq without hash should still allow ==:\n{}",
        String::from_utf8_lossy(&ok_out.stderr)
    );

    let cases: &[(&str, &str, &str)] = &[
        (
            "struct_eq_no_hash_key.den",
            "struct S {\n    x: int\n\n    fn eq(self, other: S) -> bool { return self.x == other.x }\n}\nfn same[K: Key](a: K, b: K) -> bool { return a == b }\nfn main() { _ := same(S{ x: 1 }, S{ x: 1 }) }\n",
            "hash",
        ),
        (
            "enum_eq_no_hash_key.den",
            "enum E {\n    A, B\n\n    fn eq(self, other: E) -> bool { return true }\n}\nfn same[K: Key](a: K, b: K) -> bool { return a == b }\nfn main() { _ := same(E.A, E.B) }\n",
            "hash",
        ),
        (
            "distinct_eq_no_hash_key.den",
            "type D = distinct int {\n    fn eq(self, other: D) -> bool { return int(self) == int(other) }\n}\nfn same[K: Key](a: K, b: K) -> bool { return a == b }\nfn main() { _ := same(D(1), D(1)) }\n",
            "hash",
        ),
        (
            "impure_print_hash.den",
            "struct S {\n    x: int\n\n    fn hash(self, mut h: Hasher) {\n        print(\"hi\")\n        self.x.hash(mut h)\n    }\n}\nfn main() {}\n",
            "must be pure",
        ),
        (
            "impure_global_hash.den",
            "mut g := 0\nstruct S {\n    x: int\n\n    fn hash(self, mut h: Hasher) {\n        (self.x + g).hash(mut h)\n    }\n}\nfn main() {}\n",
            "must be pure",
        ),
        (
            "impure_fn_call_hash.den",
            "struct S {\n    x: int, f: fn(int) -> int\n\n    fn hash(self, mut h: Hasher) {\n        self.f(self.x).hash(mut h)\n    }\n}\nfn main() {}\n",
            "must be pure",
        ),
        (
            "alloc_list_hash.den",
            "struct S {\n    x: int\n\n    fn hash(self, mut h: Hasher) {\n        xs := [..]int{self.x}\n        xs.len.hash(mut h)\n    }\n}\nfn main() {}\n",
            "cannot allocate",
        ),
        (
            "alloc_interp_hash.den",
            "struct S {\n    x: int\n\n    fn hash(self, mut h: Hasher) {\n        s := \"{self.x}\"\n        s.hash(mut h)\n    }\n}\nfn main() {}\n",
            "cannot allocate",
        ),
        (
            "bad_sig_mut_self.den",
            "struct S {\n    x: int\n\n    fn hash(mut self, mut h: Hasher) { self.x.hash(mut h) }\n}\nfn main() {}\n",
            "fn hash(self, mut h: Hasher)",
        ),
        (
            "bad_sig_non_mut_h.den",
            "struct S {\n    x: int\n\n    fn hash(self, h: Hasher) { _ := h }\n}\nfn main() {}\n",
            "fn hash(self, mut h: Hasher)",
        ),
        (
            "bad_sig_ret.den",
            "struct S {\n    x: int\n\nfn hash(self, mut h: Hasher) -> u64 { self.x.hash(mut h)\n return h.finish() }\n}\nfn main() {}\n",
            "fn hash(self, mut h: Hasher)",
        ),
        (
            "bad_sig_param_ty.den",
            "struct S {\n    x: int\n\n    fn hash(self, mut h: int) { _ := h }\n}\nfn main() {}\n",
            "fn hash(self, mut h: Hasher)",
        ),
        (
            "bad_sig_tparams.den",
            "struct S {\n    x: int\n\n    fn hash[T](self, mut h: Hasher) { self.x.hash(mut h) }\n}\nfn main() {}\n",
            "fn hash(self, mut h: Hasher)",
        ),
        (
            "non_key_float_hash.den",
            "fn main() {\n    mut h := Hasher.new(u64(1))\n    x := 1.5\n    x.hash(mut h)\n}\n",
            "Key",
        ),
    ];

    for (name, code, want) in cases {
        let p = dir.join(name);
        fs::write(&p, code).expect("write reject case");
        let out = crate::common::denim_cmd()
            .args(["check", p.to_str().unwrap()])
            .output()
            .expect("denim check");
        assert!(!out.status.success(), "{name} should fail");
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(
            err.to_lowercase().contains(&want.to_lowercase()),
            "{name}: expected `{want}` in:\n{err}"
        );
    }
}

#[test]
fn key_hash_reject_nested_wrappers_and_generic_hash() {
    let dir = temp_dir("key-hash-reject-nested-generic");

    let cases: &[(&str, &str, &str)] = &[
        (
            "wrap_struct_eq_no_hash.den",
            "struct S {\n    x: int\n\n    fn eq(self, other: S) -> bool { return self.x == other.x }\n}\nstruct Wrap { s: S }\nfn same[K: Key](a: K, b: K) -> bool { return a == b }\nfn main() { _ := same(Wrap{ s: S{ x: 1 } }, Wrap{ s: S{ x: 1 } }) }\n",
            "hash",
        ),
        (
            "wrap_enum_eq_no_hash.den",
            "struct S {\n    x: int\n\n    fn eq(self, other: S) -> bool { return self.x == other.x }\n}\nenum WrapE { One(s: S), Empty }\nfn same[K: Key](a: K, b: K) -> bool { return a == b }\nfn main() { _ := same(WrapE.One(S{ x: 1 }), WrapE.Empty) }\n",
            "hash",
        ),
        (
            "wrap_option_eq_no_hash.den",
            "struct S {\n    x: int\n\n    fn eq(self, other: S) -> bool { return self.x == other.x }\n}\nfn same[K: Key](a: K, b: K) -> bool { return a == b }\nfn main() { _ := same(Option[S](Some(S{ x: 1 })), Option[S](None)) }\n",
            "hash",
        ),
        (
            "wrap_result_eq_no_hash.den",
            "struct S {\n    x: int\n\n    fn eq(self, other: S) -> bool { return self.x == other.x }\n}\nfn same[K: Key](a: K, b: K) -> bool { return a == b }\nfn main() { _ := same(Result[S, int](Ok(S{ x: 1 })), Result[S, int](Err(0))) }\n",
            "hash",
        ),
        (
            "wrap_list_eq_no_hash.den",
            "struct S {\n    x: int\n\n    fn eq(self, other: S) -> bool { return self.x == other.x }\n}\nfn same[K: Key](a: K, b: K) -> bool { return a == b }\nfn main() { _ := same([..]S{S{ x: 1 }}, [..]S{S{ x: 1 }}) }\n",
            "hash",
        ),
        (
            "wrap_distinct_over_struct_eq_no_hash.den",
            "struct S {\n    x: int\n\n    fn eq(self, other: S) -> bool { return self.x == other.x }\n}\ntype DS = distinct S\nfn same[K: Key](a: K, b: K) -> bool { return a == b }\nfn main() { _ := same(DS(S{ x: 1 }), DS(S{ x: 1 })) }\n",
            "hash",
        ),
        (
            "outer_distinct_over_inner_eq_no_hash.den",
            "type Inner = distinct int {\n    fn eq(self, other: Inner) -> bool { return int(self) == int(other) }\n}\ntype Outer = distinct Inner\nfn same[K: Key](a: K, b: K) -> bool { return a == b }\nfn main() { _ := same(Outer(Inner(1)), Outer(Inner(1))) }\n",
            "hash",
        ),
        (
            "derived_distinct_eq_no_hash_over_hash_struct.den",
            "struct Base {\n    x: int\n\n    fn eq(self, other: Base) -> bool { return self.x == other.x }\n    fn hash(self, mut h: Hasher) { self.x.hash(mut h) }\n}\ntype Derived = distinct Base {\n    fn eq(self, other: Derived) -> bool { return Base(self).x == Base(other).x }\n}\nfn same[K: Key](a: K, b: K) -> bool { return a == b }\nfn main() { _ := same(Derived(Base{ x: 1 }), Derived(Base{ x: 1 })) }\n",
            "hash",
        ),
        (
            "derived_distinct_eq_no_hash_over_hash_distinct.den",
            "type Base = distinct int {\n    fn eq(self, other: Base) -> bool { return int(self) == int(other) }\n    fn hash(self, mut h: Hasher) { int(self).hash(mut h) }\n}\ntype Derived = distinct Base {\n    fn eq(self, other: Derived) -> bool { return int(Base(self)) == int(Base(other)) }\n}\nfn same[K: Key](a: K, b: K) -> bool { return a == b }\nfn main() { _ := same(Derived(Base(1)), Derived(Base(1))) }\n",
            "hash",
        ),
        (
            "generic_hash_alloc_helper.den",
            "fn alloc_helper[T](x: T) -> int {\n    _ := x\n    xs := [..]int{1}\n    return xs.len\n}\nstruct Boxed[T: Key] {\n    v: T\n\n    fn eq(self, other: Boxed[T]) -> bool { return self.v == other.v }\n    fn hash(self, mut h: Hasher) {\n        alloc_helper(self.v).hash(mut h)\n    }\n}\nfn main() {\n    mut h := Hasher.new(u64(1))\n    b := Boxed[int]{ v: 5 }\n    b.hash(mut h)\n}\n",
            "cannot allocate",
        ),
        (
            "generic_hash_alloc_concept_method.den",
            "concept Tag {\n    fn tag_id(self) -> int\n}\nstruct Bad {\n    x: int\n\n    fn tag_id(self) -> int {\n        xs := [..]int{self.x}\n        return xs.len\n    }\n}\nstruct Boxed[T: Tag] {\n    v: T\n\n    fn hash(self, mut h: Hasher) {\n        self.v.tag_id().hash(mut h)\n    }\n}\nfn main() {\n    mut h := Hasher.new(u64(1))\n    b := Boxed[Bad]{ v: Bad{ x: 1 } }\n    b.hash(mut h)\n}\n",
            "cannot allocate",
        ),
        (
            "generic_hash_impure_concept_method.den",
            "concept Tag {\n    fn tag_id(self) -> int\n}\nstruct Bad {\n    x: int\n\n    fn tag_id(self) -> int {\n        print(\"side effect\")\n        return self.x\n    }\n}\nstruct Boxed[T: Tag] {\n    v: T\n\n    fn hash(self, mut h: Hasher) {\n        self.v.tag_id().hash(mut h)\n    }\n}\nfn main() {\n    mut h := Hasher.new(u64(1))\n    b := Boxed[Bad]{ v: Bad{ x: 1 } }\n    b.hash(mut h)\n}\n",
            "must be pure",
        ),
        (
            "generic_hash_alloc_t_drop.den",
            "struct AllocDrop {\n    x: int\n\n    fn drop(mut self) {\n        xs := [..]int{self.x}\n        _ := xs.len\n    }\n    fn clone(self) -> AllocDrop { return AllocDrop{ x: self.x } }\n}\nstruct Boxed[T] {\n    v: T\n\n    fn hash(self, mut h: Hasher) {\n        tmp := self.v.clone()\n        _ := tmp\n        h.write_u64(u64(1))\n    }\n}\nfn main() {\n    mut h := Hasher.new(u64(1))\n    b := Boxed[AllocDrop]{ v: AllocDrop{ x: 1 } }\n    b.hash(mut h)\n}\n",
            "cannot allocate",
        ),
        (
            "generic_hash_impure_t_drop.den",
            "struct ImpureDrop {\n    x: int\n\n    fn drop(mut self) {\n        print(\"drop\")\n    }\n    fn clone(self) -> ImpureDrop { return ImpureDrop{ x: self.x } }\n}\nstruct Boxed[T] {\n    v: T\n\n    fn hash(self, mut h: Hasher) {\n        tmp := self.v.clone()\n        _ := tmp\n        h.write_u64(u64(1))\n    }\n}\nfn main() {\n    mut h := Hasher.new(u64(1))\n    b := Boxed[ImpureDrop]{ v: ImpureDrop{ x: 1 } }\n    b.hash(mut h)\n}\n",
            "must be pure",
        ),
    ];

    for (name, code, want) in cases {
        let p = dir.join(name);
        fs::write(&p, code).expect("write reject case");
        let out = crate::common::denim_cmd()
            .args(["check", p.to_str().unwrap()])
            .output()
            .expect("denim check");
        assert!(!out.status.success(), "{name} should fail");
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(
            err.to_lowercase().contains(&want.to_lowercase()),
            "{name}: expected `{want}` in:\n{err}"
        );
    }
}

#[test]
fn m8_no_shadowing_allowed_under_san() {
    let dir = temp_dir("m8_no_shadowing_san");
    let src = include_str!("../../../../tests/run/m8_no_shadowing_allowed.den");
    let main_den = dir.join("main.den");
    fs::write(&main_den, src).expect("write main.den");

    let (_, run, san_run) = build_emit_and_run_san(&main_den, &dir, "m8_no_shadowing_allowed");
    assert!(
        run.status.success(),
        "run failed: {}",
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout).trim(), "ok");
    assert!(
        san_run.status.success(),
        "san failed: {}",
        String::from_utf8_lossy(&san_run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&san_run.stdout).trim(), "ok");
}

#[test]
fn entry8b_list_literal_asan_reject_and_fix() {
    let dir = temp_dir("entry8b_list_lit");

    // 1. ASan run covering every required value/type/position/generic/user-list case.
    let run_src = dir.join("run_all.den");
    fs::write(
        &run_src,
        r#"struct Pt {
    x: int
    y: int
}

struct Bag {
    items: [..]int
}

fn wrap_one[T](own x: T) -> [..]T {
    return [..]T{own x}
}

fn sum_list(xs: [..]int) -> int {
    mut s := 0
    for x in xs {
        s += x
    }
    return s
}

fn make_pair() -> [..]int {
    return [..]int{7, 8}
}

fn list(x: int) -> int {
    return x * 10
}

fn main() {
    empty := [..]int{}
    one := [..]int{42}
    nested := [..][..]int{[..]int{1, 2}, [..]int{3}}
    multi := [..]int{
        10,
        20,
        30,
    }
    s1 := "hi-{1}"
    s2 := "yo-{2}"
    strs := [..]string{own s1, own s2}
    pts := [..]Pt{Pt{x: 1, y: 2}, Pt{x: 3, y: 4}}
    vecs := [..][2]f32{[f32(1.0), f32(2.0)], [f32(3.0), f32(4.0)]}
    backing := [9, 8, 7]
    views := [..][]int{backing[0..2], backing[1..3]}
    n := 55
    ptrs := [..]Ptr[int]{Ptr(n)}
    fns := [..]fn() -> int{() => 5, () => 6}
    bag := Bag{items: [..]int{4, 5}}
    arg_sum := sum_list([..]int{1, 2, 3})
    ret_pair := make_pair()
    mut hdr_sum := 0
    for x in [..]int{2, 4, 6} {
        hdr_sum += x
    }
    gs := "gen-{9}"
    gen_list := wrap_one(own gs)
    fn_res := list(3)
    list := 77
    user_var := list
    print("{empty.len}|{one[0]}|{nested[0][1]}|{multi.len}|{strs[1]}|{pts[1].y}|{vecs[0][0]}|{views[1][0]}|{ptrs[0]}|{fns[1]()}|{bag.items[1]}|{arg_sum}|{ret_pair[1]}|{hdr_sum}|{gen_list[0]}|{fn_res}|{user_var}")
}
"#,
    )
    .expect("write run_all.den");

    let (_, run, san_run) = build_emit_and_run_san(&run_src, &dir, "entry8b_run");
    let expected = "0|42|2|3|yo-2|4|1|8|55|6|5|6|8|12|gen-9|30|77\n";
    assert!(
        run.status.success(),
        "run failed:\n{}",
        String::from_utf8_lossy(&run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&run.stdout), expected);
    assert!(
        san_run.status.success(),
        "san run failed:\n{}",
        String::from_utf8_lossy(&san_run.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&san_run.stdout), expected);

    // 2. Reject cases.
    let rejects: [(&str, &str, &str); 8] = [
        (
            "wrong_item.den",
            "fn main() {\n    _ := [..]int{\"bad\"}\n}\n",
            "expected `int`, got `string`",
        ),
        (
            "out_of_range.den",
            "fn main() {\n    _ := [..]u8{300}\n}\n",
            "does not fit in `u8`",
        ),
        (
            "missing_own.den",
            "fn main() {\n    a := [..]int{1}\n    _ := [..][..]int{a}\n}\n",
            "list literal moves `a`, so mark it `own` here",
        ),
        (
            "untyped_list_lit.den",
            "fn main() {\n    _ := [..]{1}\n}\n",
            "fix │ _ := [..]int{1}",
        ),
        (
            "sized_array_braces.den",
            "fn main() {\n    _ := [3]int{1}\n}\n",
            "fix │ _ := [1]",
        ),
        (
            "old_list_call.den",
            "fn main() {\n    _ := list(1)\n}\n",
            "fix │ _ := [..]int{1}",
        ),
        (
            "undecided_empty_list.den",
            "fn main() {\n    _ := list()\n}\n",
            "write the element type: `[..]T{}`",
        ),
        (
            "mem_none_list.den",
            "use std.mem\nfn f() -> int {\n    with Alloc = mem.none {\n        xs := [..]int{1, 2}\n        return xs.len\n    }\n}\nfn main() {}\n",
            "`[..]T{...}` allocation",
        ),
    ];
    for (name, code, want) in rejects {
        let p = dir.join(name);
        fs::write(&p, code).expect("write reject");
        let out = crate::common::denim_cmd()
            .args(["check"])
            .arg(&p)
            .output()
            .expect("denim check reject");
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(
            !out.status.success(),
            "expected {name} to fail, succeeded with:\n{stderr}"
        );
        assert!(
            stderr.contains(want),
            "{name}: expected `{want}` in stderr:\n{stderr}"
        );
    }

    entry8b_check_denim_fix(&dir);
}

fn entry8b_check_denim_fix(dir: &std::path::Path) {
    // 3. denim fix rewrites, refusals, idempotency, and denim fmt --check.
    let fix_pkg = dir.join("fix_pkg");
    fs::create_dir_all(fix_pkg.join("src")).expect("mkdir fix_pkg");
    fs::write(
        fix_pkg.join("package.toml"),
        "[package]\nname = \"fix_pkg\"\nversion = \"0.1.0\"\n",
    )
    .expect("write package.toml");
    let fix_main = fix_pkg.join("src/main.den");
    fs::write(
        &fix_main,
        r#"use std.os

type Num = int
type Tag = distinct int

fn generic_wrap[T](own x: T) -> [..]T {
    return list(own x)
}

fn empty_ret() -> [..]int {
    return list()
}

fn try_copy() -> Result[[..]u8, AllocError] {
    return try_list[u8](0x89, 0x50)
}

fn my_own_list() -> int {
    list := 7
    return list
}

fn main() {
    a := list(1, 2, 3)
    b := list[u8](0x89, 0x50)
    n := list(list(1), list(2, 3))
    ev := list(os.Var{name: "K", value: "V"})
    al := list[Num](1, 2)
    dt := list(Tag(4), Tag(5))
    g := generic_wrap(9)
    e := empty_ret()
    tc := try_copy() or [..]u8{}
    u := my_own_list()
    print("{a.len}{b.len}{n.len}{ev.len}{al.len}{dt.len}{g.len}{e.len}{tc.len}{u}")
}
"#,
    )
    .expect("write fix_pkg main.den");

    let fix1 = crate::common::denim_cmd()
        .args(["fix", fix_pkg.to_str().unwrap()])
        .output()
        .expect("denim fix 1");
    assert!(
        fix1.status.success(),
        "denim fix 1 failed:\n{}",
        String::from_utf8_lossy(&fix1.stderr)
    );
    let after1 = fs::read_to_string(&fix_main).expect("read after fix 1");
    assert!(after1.contains("[..]T{own x}"), "generic T:\n{after1}");
    assert!(after1.contains("return [..]int{}"), "empty_ret:\n{after1}");
    assert!(
        after1.contains("[u8(0x89), 0x50][..].try_clone()"),
        "try_copy:\n{after1}"
    );
    assert!(
        after1.contains("list := 7"),
        "user local untouched:\n{after1}"
    );
    assert!(after1.contains("[..]int{1, 2, 3}"), "plain list:\n{after1}");
    assert!(
        after1.contains("[..]u8{0x89, 0x50}"),
        "typed list:\n{after1}"
    );
    assert!(
        after1.contains("[..][..]int{ {1}, {2, 3} }"),
        "nested list:\n{after1}"
    );
    assert!(after1.contains("[..]os.Var{"), "pkg.Type:\n{after1}");
    assert!(after1.contains("[..]Num{1, 2}"), "alias kept:\n{after1}");
    assert!(after1.contains("[..]Tag{"), "distinct kept:\n{after1}");

    // Second run changes nothing (idempotent) and passes denim fmt --check.
    let fix2 = crate::common::denim_cmd()
        .args(["fix", fix_pkg.to_str().unwrap()])
        .output()
        .expect("denim fix 2");
    assert!(fix2.status.success(), "denim fix 2 failed");
    let after2 = fs::read_to_string(&fix_main).expect("read after fix 2");
    assert_eq!(after1, after2, "denim fix must be idempotent");

    let fmt_out = crate::common::denim_cmd()
        .args(["fmt", "--check", fix_main.to_str().unwrap()])
        .output()
        .expect("denim fmt --check");
    assert!(
        fmt_out.status.success(),
        "denim fmt --check failed:\n{}",
        String::from_utf8_lossy(&fmt_out.stderr)
    );

    // Refusal cases: undecided list(), owning try_list(...), and user fn list().
    let refuse_cases: [(&str, &str); 3] = [
        ("refuse_undecided.den", "fn main() {\n    _ := list()\n}\n"),
        (
            "refuse_owning_try.den",
            "fn f() -> Result[[..][..]int, AllocError] {\n    a := [..]int{1}\n    return try_list(own a)\n}\nfn main() { _ := f() }\n",
        ),
        (
            "keep_user_fn.den",
            "fn list(x: int) -> int {\n    return x + 1\n}\n\nfn main() {\n    print(\"{list(2)}\")\n}\n",
        ),
    ];
    for (name, src) in refuse_cases {
        let p = dir.join(name);
        fs::write(&p, src).expect("write refuse case");
        let _ = crate::common::denim_cmd()
            .args(["fix", p.to_str().unwrap()])
            .output()
            .expect("denim fix refuse");
        let after = fs::read_to_string(&p).expect("read refuse after");
        assert_eq!(after, src, "denim fix must not rewrite {name}");
    }
}

#[test]
fn ref_drop_chain_debug_release_and_san() {
    let dir = temp_dir("ref_drop_chain");
    let src =
        std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/run/ref_drop_chain.den");
    let expected = "\
shapes=ok
shared=5
weak_gone=true
alloc_freed=0
order_node_drop:
C2
C1
C0
order_after_guard:
A2
A1
A0
order_before_guard:
B0
B1
B2
order_both:
N2
G2
N1
G1
N0
G0
";
    for mode in ["--debug", "--release"] {
        let out = crate::common::denim_cmd()
            .args(["run", mode, src.to_str().unwrap()])
            .output()
            .expect("denim run ref_drop_chain");
        assert!(
            out.status.success(),
            "ref_drop_chain failed in {mode}:\nstdout: {}\nstderr: {}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        assert_eq!(
            String::from_utf8_lossy(&out.stdout),
            expected,
            "stdout mismatch in {mode}"
        );
    }

    let (_, run, san_run) = build_emit_and_run_san(&src, &dir, "ref_drop_chain");
    assert!(run.status.success(), "run failed");
    assert!(san_run.status.success(), "san_run failed");
    assert_eq!(String::from_utf8_lossy(&san_run.stdout), expected);
}
