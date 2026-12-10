//! Language features checked under sanitizers: subset types, string views, view equality, alias/distinct, literals.

use crate::common::{build_emit_and_run_san, temp_dir};
use std::fs;

#[test]
fn l1_subset_convert_proved_under_san() {
    let dir = temp_dir("l1-proved");

    let proved_src = dir.join("proved.pk");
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
    .expect("write proved.pk");

    let report = crate::common::proto_cmd()
        .args(["report", proved_src.to_str().unwrap()])
        .output()
        .expect("proto report");
    assert!(
        report.status.success(),
        "proto report failed:\n{}",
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
    let trap_src = dir.join("trap.pk");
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
    .expect("write trap.pk");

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
    let bad_const = dir.join("bad_const.pk");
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
    .expect("write bad_const.pk");
    let bad_build = crate::common::proto_cmd()
        .args(["build", bad_const.to_str().unwrap()])
        .output()
        .expect("proto build bad_const");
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

    let ok_src = dir.join("str_view.pk");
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
    .expect("write str_view.pk");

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
    let bad_src = dir.join("str_mut_view.pk");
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
    .expect("write str_mut_view.pk");
    let bad = crate::common::proto_cmd()
        .args(["build", bad_src.to_str().unwrap()])
        .output()
        .expect("proto build bad");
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
    let src = dir.join("view_eq_arr.pk");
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
    .expect("write view_eq_arr.pk");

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
    let src = dir.join("alias_distinct.pk");
    fs::write(
        &src,
        "\
type RawId = u64
type UserId = distinct u64
type Flags = distinct u32
type Port = distinct u16 in 1..=65535
type MyBytes = distinct [..]u8

impl UserId {
    fn bump(self) -> UserId {
        return self + 1
    }
}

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
    .expect("write alias_distinct.pk");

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
    let report = crate::common::proto_cmd()
        .args(["report", "--short"])
        .arg(&src)
        .output()
        .expect("proto report --short");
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

    // Ruled distinct operator result traps (`Port(1) - Port(1)`).
    let trap_src = dir.join("port_trap.pk");
    fs::write(
        &trap_src,
        "\
type Port = distinct u16 in 1..=65535

fn main() {
    p := Port(1) - Port(1)
    print(\"{p}\")
}
",
    )
    .expect("write port_trap.pk");
    let (_, run, san_run) = build_emit_and_run_san(&trap_src, &dir, "port_trap");
    assert!(!run.status.success(), "Port(1) - Port(1) must trap");
    assert!(
        !san_run.status.success(),
        "Port(1) - Port(1) must trap under san"
    );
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
    let mix_src = dir.join("mix.pk");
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
    .expect("write mix.pk");
    let mix_out = crate::common::proto_cmd()
        .args(["check"])
        .arg(&mix_src)
        .output()
        .expect("proto check mix");
    assert!(!mix_out.status.success());
    let mix_err = String::from_utf8_lossy(&mix_out.stderr);
    assert!(
        mix_err.contains("cannot mix `UserId` and `u64` with `+`"),
        "unexpected error:\n{mix_err}"
    );

    // 3. Reject `impl` on an alias with `fix │ impl Point {`.
    let impl_src = dir.join("impl_alias.pk");
    fs::write(
        &impl_src,
        "\
struct Point {
    x: int
}
type Pt = Point
impl Pt {
    fn get(self) -> int {
        return self.x
    }
}
fn main() {
    _ := Point{ x: 1 }
}
",
    )
    .expect("write impl_alias.pk");
    let impl_out = crate::common::proto_cmd()
        .args(["check"])
        .arg(&impl_src)
        .output()
        .expect("proto check impl_alias");
    assert!(!impl_out.status.success());
    let impl_err = String::from_utf8_lossy(&impl_out.stderr);
    assert!(
        impl_err.contains("cannot add `impl` methods to type alias `Pt`")
            && impl_err.contains("fix │ impl Point {"),
        "expected alias impl error with `impl Point` fix, got:\n{impl_err}"
    );

    // 4. Errors print the alias name the source used (`Bytes`, not `[..]u8`).
    let alias_err_src = dir.join("alias_err.pk");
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
    .expect("write alias_err.pk");
    let alias_out = crate::common::proto_cmd()
        .args(["check"])
        .arg(&alias_err_src)
        .output()
        .expect("proto check alias_err");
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
    let src = dir.join("l5_ok.pk");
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
    .expect("write l5_ok.pk");
    let (_, run, san_run) = build_emit_and_run_san(&src, &dir, "l5_ok");
    assert!(run.status.success(), "l5_ok failed");
    assert!(san_run.status.success(), "l5_ok failed under san");
    assert_eq!(String::from_utf8_lossy(&san_run.stdout), "30 7 7 30\n");

    // 2. Ruled alias return trap names `Percent in 0..=100`, not `result`.
    let trap_src = dir.join("l5_alias_trap.pk");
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
    .expect("write l5_alias_trap.pk");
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
    let inner_src = dir.join("inner_conv.pk");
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
    .expect("write inner_conv.pk");
    let inner_out = crate::common::proto_cmd()
        .args(["check"])
        .arg(&inner_src)
        .output()
        .expect("proto check inner_conv");
    assert!(!inner_out.status.success());
    let inner_err = String::from_utf8_lossy(&inner_out.stderr);
    assert!(
        inner_err.contains("cannot convert `[..]UserId` to `[..]u64`"),
        "unexpected error:\n{inner_err}"
    );

    // 2. Use of `r` after `[..]int(own r)` move is rejected.
    let uam_src = dir.join("use_after_move.pk");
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
    .expect("write use_after_move.pk");
    let uam_out = crate::common::proto_cmd()
        .args(["check"])
        .arg(&uam_src)
        .output()
        .expect("proto check use_after_move");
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
    let hints_src = dir.join("hints.pk");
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
    .expect("write hints.pk");
    let hints_out = crate::common::proto_cmd()
        .args(["check"])
        .arg(&hints_src)
        .output()
        .expect("proto check hints");
    assert!(!hints_out.status.success());
    let hints_err = String::from_utf8_lossy(&hints_out.stderr);
    assert!(
        hints_err.contains("r[..]") && hints_err.contains("[..]int(own r)"),
        "expected `r[..]` and `[..]int(own r)` hints, got:\n{hints_err}"
    );

    // 2. Literal outside ruled alias matches distinct wording, not `call violates requirement`.
    let lit_src = dir.join("ruled_alias_lit.pk");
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
    .expect("write ruled_alias_lit.pk");
    let lit_out = crate::common::proto_cmd()
        .args(["check"])
        .arg(&lit_src)
        .output()
        .expect("proto check ruled_alias_lit");
    assert!(!lit_out.status.success());
    let lit_err = String::from_utf8_lossy(&lit_out.stderr);
    assert!(
        lit_err.contains("`101` does not satisfy `Percent` (`Percent in 0..=100`)")
            && !lit_err.contains("call violates requirement"),
        "expected ruled alias literal error, got:\n{lit_err}"
    );

    // 3. Alias cycle hint drops `use a struct with ref`.
    let cyc_src = dir.join("alias_cycle.pk");
    fs::write(
        &cyc_src,
        "\
type A = B
type B = A
fn main() {
}
",
    )
    .expect("write alias_cycle.pk");
    let cyc_out = crate::common::proto_cmd()
        .args(["check"])
        .arg(&cyc_src)
        .output()
        .expect("proto check alias_cycle");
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
    let view_conv_src = dir.join("view_conv.pk");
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
    .expect("write view_conv.pk");
    let out = crate::common::proto_cmd()
        .args(["check"])
        .arg(&view_conv_src)
        .output()
        .expect("proto check view_conv");
    assert!(!out.status.success());
    let err = String::from_utf8_lossy(&out.stderr);
    assert!(
        err.contains("take a read-only view with `r[..]`")
            && !err.contains("expects a value with underlying type"),
        "expected `r[..]` hint for `[]int(r)`, got:\n{err}"
    );

    // 2. Calling a non-function says "only functions, closures, and conversions can be called".
    let non_fn_src = dir.join("non_fn.pk");
    fs::write(
        &non_fn_src,
        "\
fn main() {
    x := 1
    _ := [1, 2](x)
}
",
    )
    .expect("write non_fn.pk");
    let out = crate::common::proto_cmd()
        .args(["check"])
        .arg(&non_fn_src)
        .output()
        .expect("proto check non_fn");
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
    let src = dir.join("l6_run.pk");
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
    xs := list(10, 20, 30)
    return xs[2]
}

fn try_ok() -> Result[int, _] {
    xs := try_list[u8](0x89, 0x50)?
    return Ok(int(xs[0]) + int(xs[1]))
}

fn main() {
    rows := list(list(4), list(5, 6))
    a := list(1, 2)
    b := list(3)
    nested := list(own a, own b)
    arr := [10, 20, 30]
    v := arr[0..2]
    k1 := keep(v.clone())
    t1 := v.try_clone() or [..]int{}
    arena := mem.Arena.new(4096)
    mut k2 := [..]int{}
    with Alloc = arena {
        k2 = v.clone_in(mem.heap)
    }
    ok := try_ok() or 0
    print(\"{rows[1][1]} {nested[0].len} {k1} {t1.len} {k2.len} {ok} {proved_idx()}\")
}
",
    )
    .expect("write l6_run.pk");

    let (_, run, san_run) = build_emit_and_run_san(&src, &dir, "l6_run");
    let expected = "6 2 30 2 2 217 30\n";
    assert!(run.status.success(), "binary failed");
    assert_eq!(String::from_utf8_lossy(&run.stdout), expected);
    assert!(san_run.status.success(), "san binary failed");
    assert_eq!(String::from_utf8_lossy(&san_run.stdout), expected);

    // Layer 1 proves `xs[2]` after `xs := list(10, 20, 30)` (`proto report --short`).
    let rep_out = crate::common::proto_cmd()
        .args(["report", "--short"])
        .arg(&src)
        .output()
        .expect("proto report l6_run");
    assert!(rep_out.status.success(), "proto report failed");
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
fn l6_try_list_oom_frees_moved_args_under_san() {
    let dir = temp_dir("l6_try_oom");
    let src = dir.join("try_oom.pk");
    // Allocate two owned lists `a` and `b` from a tight `mem.Limit` so `a` (24 B) + `b` (16 B)
    // succeed (40 B used), while `try_list(own a, own b)` needs 2 * sizeof(List) = 64 B and fails.
    // On OOM, `try_list` must free both moved arguments in reverse order so `lim.used() == 0`
    // and ASan/UBSan report zero leaks or memory errors.
    fs::write(
        &src,
        "\
use std.mem

fn main() {
    lim := mem.Limit.new(64)
    mut failed := false
    with Alloc = lim {
        a := list(1, 2, 3)
        b := list(4, 5)
        res := try_list(own a, own b)
        switch res {
            case Ok(_): failed = false
            case Err(_): failed = true
        }
    }
    print(\"{failed} {lim.used()}\")
}
",
    )
    .expect("write try_oom.pk");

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
            "empty_list.pk",
            "fn main() {\n    _ := list()\n}\n",
            "hint: write the element type: `[..]int{}`",
        ),
        (
            "jagged.pk",
            "fn main() {\n    _ := [[4], [5, 6]]\n}\n",
            "fix │ _ := list(list(4), list(5, 6))",
        ),
        (
            "bracket_for_list.pk",
            "fn keep(own xs: [..]int) -> int {\n    return xs.len\n}\nfn main() {\n    _ := keep([1, 2])\n}\n",
            "fix │ _ := keep(list(1, 2))",
        ),
        (
            "empty_bracket_for_list.pk",
            "fn keep(own xs: [..]int) -> int {\n    return xs.len\n}\nfn main() {\n    _ := keep([])\n}\n",
            "fix │ _ := keep([..]int{})",
        ),
        (
            "need_own.pk",
            "fn main() {\n    a := list(1, 2)\n    _ := list(a)\n}\n",
            "fix │ _ := list(own a)",
        ),
        (
            "shadow_err.pk",
            "fn main() {\n    list := 42\n    _ := list(1)\n}\n",
            "`list` here is the local from line 2, which hides the built-in",
        ),
        (
            "alloc_none_list.pk",
            "use std.mem\nfn f() -> int {\n    with Alloc = mem.none {\n        xs := list(1, 2)\n        return xs.len\n    }\n}\nfn main() {}\n",
            "`list(...)` allocation",
        ),
        (
            "alloc_none_view_clone.pk",
            "use std.mem\nfn f(v: []int) -> int {\n    with Alloc = mem.none {\n        c := v.clone()\n        return c.len\n    }\n}\nfn main() {}\n",
            "`.clone()` allocation",
        ),
    ];

    for (name, code, want) in cases {
        let p = dir.join(name);
        fs::write(&p, code).expect("write reject case");
        let out = crate::common::proto_cmd()
            .args(["check"])
            .arg(&p)
            .output()
            .expect("proto check");
        assert!(!out.status.success(), "{name} should fail");
        let err = String::from_utf8_lossy(&out.stderr);
        assert!(err.contains(want), "{name}: expected `{want}` in:\n{err}");
    }
}

const R6_REJECT_CASES: &[(&str, &str, &[&str], &[&str])] = &[
    (
        "hide_list.pk",
        "fn main() {\n    list := 5\n    _ := list(1, 2)\n}\n",
        &[
            "`list` here is the local from line 2, which hides the built-in",
            "hint: rename the local",
        ],
        &["only functions, closures, and conversions"],
    ),
    (
        "hide_print.pk",
        "fn main() {\n    print := 5\n    print(\"hi\")\n}\n",
        &[
            "`print` here is the local from line 2, which hides the built-in",
            "hint: rename the local",
        ],
        &[],
    ),
    (
        "hide_pkg_call.pk",
        "use std.os\nfn main() {\n    os := 5\n    _ := os.args()\n}\n",
        &[
            "`os` here is the local from line 3, which hides package `os`",
            "hint: rename the local",
        ],
        &["unused import"],
    ),
    (
        "hide_pkg_field.pk",
        "use std.mem\nfn main() {\n    mem := 5\n    _ := mem.heap\n}\n",
        &[
            "`mem` here is the local from line 3, which hides package `mem`",
            "hint: rename the local",
        ],
        &["unused import"],
    ),
    (
        "empty_unknown.pk",
        "fn main() {\n    _ := list()\n}\n",
        &["hint: write the element type: `[..]int{}`"],
        &["fix │", "[..]T{}"],
    ),
    (
        "empty_known.pk",
        "fn keep(own xs: [..]int) -> int {\n    return xs.len\n}\nfn main() {\n    _ := keep(list())\n}\n",
        &["fix │ _ := keep([..]int{})"],
        &[],
    ),
    (
        "empty_typed.pk",
        "fn main() {\n    _ := list[u8]()\n}\n",
        &["fix │ _ := [..]u8{}"],
        &[],
    ),
    (
        "jagged_singular.pk",
        "fn main() {\n    _ := [[4], [5, 6]]\n}\n",
        &[
            "expected 1 element, got 2",
            "fix │ _ := list(list(4), list(5, 6))",
        ],
        &["expected 1 elements"],
    ),
    (
        "two_move.pk",
        "fn two(own x: [..]int, own y: [..]int) -> int {\n    return x.len + y.len\n}\nfn main() {\n    a := list(1, 2)\n    _ := two(own a, own a)\n}\n",
        &["`a` is moved twice in this call"],
        &["previous pass of the loop"],
    ),
    (
        "list_two_move.pk",
        "fn main() {\n    a := list(1, 2)\n    _ := list(own a, own a)\n}\n",
        &["`a` is moved twice in this call"],
        &["previous pass of the loop"],
    ),
    (
        "bare_list.pk",
        "fn main() {\n    f := list\n    _ := f\n}\n",
        &["`list` is built in and can only be called: `list(...)`"],
        &["declare it with"],
    ),
    (
        "bare_try_list.pk",
        "fn main() {\n    f := try_list\n    _ := f\n}\n",
        &["`try_list` is built in and can only be called: `try_list(...)`"],
        &["declare it with"],
    ),
];

#[test]
fn r6_messages_hiding_empty_list_double_move_and_bare_builtin() {
    let dir = temp_dir("r6_msgs");
    for (name, code, must_have, must_not) in R6_REJECT_CASES {
        let p = dir.join(name);
        fs::write(&p, code).expect("write r6 case");
        let out = crate::common::proto_cmd()
            .args(["check"])
            .arg(&p)
            .output()
            .expect("proto check");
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
    let src = dir.join("lits.pk");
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
    .expect("write lits.pk");

    let (_, run, san_run) = build_emit_and_run_san(&src, &dir, "lits");
    let expected = "1048576 9\n-42 -2147483648\n3000000000 3000000000 3000000000 5000000000\n";
    assert!(run.status.success(), "binary failed");
    assert_eq!(String::from_utf8_lossy(&run.stdout), expected);
    assert!(san_run.status.success(), "san binary failed");
    assert_eq!(String::from_utf8_lossy(&san_run.stdout), expected);
}

const R8_HIDDEN_BUILTIN_CASES: &[(&str, &str, &[&str])] = &[
    (
        "enum_err.pk",
        "enum Err { Bad }\nfn f() -> Result[int, Err] {\n    return Err(Err.Bad)\n}\nfn main() {}\n",
        &[
            "expected `Result[int, Err]`, got `Err`",
            "`Err` here is the enum from line 1, which hides `Err(...)`",
            "hint: rename the enum",
        ],
    ),
    (
        "enum_ok.pk",
        "enum Ok { Yes }\nfn f() -> Result[Ok, int] {\n    return Ok(Ok.Yes)\n}\nfn main() {}\n",
        &[
            "expected `Result[Ok, int]`, got `Ok`",
            "`Ok` here is the enum from line 1, which hides `Ok(...)`",
            "hint: rename the enum",
        ],
    ),
    (
        "struct_some.pk",
        "struct Some { v: int }\nfn f() -> Option[Some] {\n    return Some(Some{ v: 1 })\n}\nfn main() {}\n",
        &[
            "expected `Option[Some]`, got `Some`",
            "`Some` here is the struct from line 1, which hides `Some(...)`",
            "hint: rename the struct",
        ],
    ),
    (
        "enum_none.pk",
        "enum None { Empty }\nfn f() -> Option[None] {\n    return None\n}\nfn main() {}\n",
        &[
            "`None` is an enum type, not a value",
            "`None` here is the enum from line 1, which hides `None`",
            "hint: rename the enum",
        ],
    ),
    (
        "struct_none.pk",
        "struct None { v: int }\nfn f() -> Option[int] {\n    return None\n}\nfn main() {}\n",
        &[
            "`None` is a type, not a value",
            "`None` here is the struct from line 1, which hides `None`",
            "hint: rename the struct",
        ],
    ),
    (
        "struct_list.pk",
        "struct list { v: int }\nfn main() {\n    _ := list(1, 2)\n}\n",
        &[
            "`list` here is the struct from line 1, which hides `list(...)`",
            "hint: rename the struct",
        ],
    ),
    (
        "struct_list_generic.pk",
        "struct list { v: int }\nfn main() {\n    _ := list[int](1, 2)\n}\n",
        &[
            "`list` here is the struct from line 1, which hides `list(...)`",
            "hint: rename the struct",
        ],
    ),
    (
        "enum_print.pk",
        "enum print { Msg }\nfn main() {\n    print(\"hi\")\n}\n",
        &[
            "`print` here is the enum from line 1, which hides `print(...)`",
            "hint: rename the enum",
        ],
    ),
    (
        "type_try_list.pk",
        "type try_list = distinct int\nfn main() {\n    _ := try_list(1, 2)\n}\n",
        &[
            "`try_list` here is the type from line 1, which hides `try_list(...)`",
            "hint: rename the type",
        ],
    ),
    (
        "type_alias_err.pk",
        "type Err = int\nfn f() -> Result[int, int] { return Err(1) }\nfn main() {}\n",
        &[
            "expected `Result[int, int]`, got `Err`",
            "────── expected `Result[int, int]` here; `Err` here is the type from line 1, which hides `Err(...)`",
            "hint: rename the type",
        ],
    ),
    (
        "type_distinct_err_lit.pk",
        "type Err = distinct int\nfn f() -> Result[int, Err] { return Err(1) }\nfn main() {}\n",
        &[
            "expected `Result[int, Err]`, got `Err`",
            "────── expected `Result[int, Err]` here; `Err` here is the type from line 1, which hides `Err(...)`",
            "hint: rename the type",
        ],
    ),
    (
        "type_distinct_err_var.pk",
        "type Err = distinct int\nfn f(x: int) -> Result[int, Err] { return Err(x) }\nfn main() {}\n",
        &[
            "expected `Result[int, Err]`, got `Err`",
            "────── expected `Result[int, Err]` here; `Err` here is the type from line 1, which hides `Err(...)`",
            "hint: rename the type",
        ],
    ),
    (
        "type_ruled_err.pk",
        "type Err = int in 0..=10\nfn f() -> Result[int, int] { return Err(1) }\nfn main() {}\n",
        &[
            "expected `Result[int, int]`, got `Err`",
            "────── expected `Result[int, int]` here; `Err` here is the type from line 1, which hides `Err(...)`",
            "hint: rename the type",
        ],
    ),
    (
        "type_alias_some.pk",
        "type Some = int\nfn f() -> Option[int] { return Some(1) }\nfn main() {}\n",
        &[
            "expected `Option[int]`, got `Some`",
            "─────── expected `Option[int]` here; `Some` here is the type from line 1, which hides `Some(...)`",
            "hint: rename the type",
        ],
    ),
    (
        "type_alias_ok.pk",
        "type Ok = int\nfn f() -> Result[int, int] { return Ok(1) }\nfn main() {}\n",
        &[
            "expected `Result[int, int]`, got `Ok`",
            "───── expected `Result[int, int]` here; `Ok` here is the type from line 1, which hides `Ok(...)`",
            "hint: rename the type",
        ],
    ),
];

#[test]
fn r8_hidden_builtin_types_diagnostics() {
    let dir = temp_dir("r8_hidden_types");
    for (name, code, must_have) in R8_HIDDEN_BUILTIN_CASES {
        let p = dir.join(name);
        fs::write(&p, code).expect("write hidden builtin type case");
        let out = crate::common::proto_cmd()
            .args(["check"])
            .arg(&p)
            .output()
            .expect("proto check");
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
    let src = include_str!("../../../../tests/run/213_string_methods_and_cursors.pk");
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
        pkg_dir.join("src/main.pk"),
        "\
fn main() {
    mut count := 0
    for part in \"a,b,c\".split(\",\") {
        if !part.is_empty() && count < 1000 {
            count += 1
        }
    }
    for _ in \"ab\".split(\"\") {
        if count < 1000 {
            count += 1
        }
    }
    print(\"{count}\")
}
",
    )
    .expect("write main.pk");

    let check_out = crate::common::proto_cmd()
        .current_dir(&pkg_dir)
        .args(["check", "."])
        .output()
        .expect("proto check under unproved = error");
    assert!(
        check_out.status.success(),
        "expected unproved = \"error\" to accept `for` over `split`, got:\n{}",
        String::from_utf8_lossy(&check_out.stderr)
    );

    let run_out = crate::common::proto_cmd()
        .current_dir(&pkg_dir)
        .args(["run", "."])
        .output()
        .expect("proto run under unproved = error");
    assert!(
        run_out.status.success(),
        "proto run failed:\n{}",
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
            include_str!("../../../../tests/run/214_bytes_utf8_raw_str_and_slice_conv.pk"),
        ),
        (
            "std_strings",
            include_str!("../../../../tests/run/215_std_strings.pk"),
        ),
        (
            "std_path",
            include_str!("../../../../tests/run/216_std_path.pk"),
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
    let valid_src = dir.join("valid.pk");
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
    .expect("write valid.pk");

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
    let whole_src = dir.join("whole_only.pk");
    fs::write(
        &whole_src,
        "fn whole(s: string) -> string {\n    return s[..]\n}\nfn mid() -> string {\n    s := \"héllo\"\n    return s[2..3]\n}\nfn main() {\n    _ := whole(\"ok\")\n    _ := mid()\n}\n",
    )
    .expect("write whole_only.pk");
    let check_out = crate::common::proto_cmd()
        .args(["check"])
        .arg(&whole_src)
        .output()
        .expect("proto check whole_only");
    assert!(check_out.status.success());
    let check_txt = String::from_utf8_lossy(&check_out.stdout);
    assert!(
        check_txt.contains("0 run at runtime"),
        "expected in-bounds string slices to prove all checks, got:\n{check_txt}"
    );

    // Out-of-bounds byte slice still traps with exit 70.
    let oob_src = dir.join("oob.pk");
    fs::write(
        &oob_src,
        "use std.os\nfn main() {\n    s := \"héllo\"\n    n := os.args().len + 7\n    print(s[0..n])\n}\n",
    )
    .expect("write oob.pk");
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
    let main_pk = src_dir.join("main.pk");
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
    h := Holder{ items: list(10, 20, 30) }
    b := []u8(\"proto\")
    c := byte_at(\"hi\", 1)
    print(\"{h.items[0]} {h.items[2]} {b[4]} {c}\")
}
",
    )
    .expect("write main.pk");

    let check_out = crate::common::proto_cmd()
        .args(["check"])
        .arg(&dir)
        .output()
        .expect("proto check lenfacts");
    assert!(
        check_out.status.success(),
        "expected unproved = \"error\" to pass, got:\nstdout: {}\nstderr: {}",
        String::from_utf8_lossy(&check_out.stdout),
        String::from_utf8_lossy(&check_out.stderr),
    );

    let (_, run, san_run) = build_emit_and_run_san(&main_pk, &dir, "lenfacts");
    let expected = "10 30 111 105\n";
    assert!(run.status.success());
    assert_eq!(String::from_utf8_lossy(&run.stdout), expected);
    assert!(san_run.status.success());
    assert_eq!(String::from_utf8_lossy(&san_run.stdout), expected);
}
