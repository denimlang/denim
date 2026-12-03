use crate::hir::{
    HirExprKind, HirField, HirForKind, HirMethod, HirModule, HirStmtKind, HirStringPart,
};
use crate::{IntKind, Type, check, render_errors};

fn check_ok(src: &str) -> HirModule {
    let res = check(src);
    assert!(
        res.errors.is_empty(),
        "expected no errors for:\n{src}\ngot:\n{}",
        render_errors("test.nk", src, &res.errors)
    );
    res.module
}

fn check_single_error(src: &str) -> String {
    let res = check(src);
    let rendered = render_errors("test.nk", src, &res.errors);
    assert_eq!(
        res.errors.len(),
        1,
        "expected exactly 1 error for:\n{src}\ngot {}:\n{rendered}",
        res.errors.len()
    );
    assert!(
        rendered.contains("test.nk:"),
        "expected file:line:col in:\n{rendered}"
    );
    rendered.trim_end().to_string() + "\n"
}

// ===========================================================================
// Run (accept) tests
// ===========================================================================

#[test]
fn accepts_m1_target_main_program_and_builds_typed_hir() {
    let src = "\
fn main(env: Env) {
    mut total := 0
    for i in 0..10 {
        total += i
    }
    env.out.print(\"sum is {total}\")
}
";
    let module = check_ok(src);
    assert_eq!(module.functions.len(), 1);
    let main_fn = &module.functions[0];
    assert_eq!(main_fn.name, "main");
    assert_eq!(main_fn.return_type, Type::Void);
    assert_eq!(main_fn.params.len(), 1);
    assert_eq!(main_fn.params[0].ty, Type::Env);
    assert_eq!(main_fn.body.stmts.len(), 3);

    // 1. `mut total := 0` -> `int`
    match &main_fn.body.stmts[0].kind {
        HirStmtKind::LocalDecl {
            local,
            mutable,
            value,
        } => {
            assert!(*mutable);
            assert_eq!(main_fn.locals[local.0].ty, Type::Int(IntKind::Int));
            assert_eq!(value.ty, Type::Int(IntKind::Int));
        }
        other => panic!("expected LocalDecl, got {other:?}"),
    }

    // 2. `for i in 0..10` -> ForRange
    match &main_fn.body.stmts[1].kind {
        HirStmtKind::For {
            kind:
                HirForKind::ForRange {
                    binding,
                    start,
                    end,
                    inclusive,
                },
            ..
        } => {
            assert!(!*inclusive);
            assert_eq!(main_fn.locals[binding.0].ty, Type::Int(IntKind::Int));
            assert_eq!(start.ty, Type::Int(IntKind::Int));
            assert_eq!(end.ty, Type::Int(IntKind::Int));
        }
        other => panic!("expected ForRange, got {other:?}"),
    }

    // 3. `env.out.print("sum is {total}")`
    match &main_fn.body.stmts[2].kind {
        HirStmtKind::Expr(expr) => {
            assert_eq!(expr.ty, Type::Void);
            match &expr.kind {
                HirExprKind::MethodCall {
                    receiver,
                    method,
                    args,
                } => {
                    assert_eq!(*method, HirMethod::OutPrint);
                    assert_eq!(receiver.ty, Type::Out);
                    assert!(matches!(
                        receiver.kind,
                        HirExprKind::Field {
                            field: HirField::EnvOut,
                            ..
                        }
                    ));
                    assert_eq!(args.len(), 1);
                    assert_eq!(args[0].value.ty, Type::String);
                    match &args[0].value.kind {
                        HirExprKind::StringInterp(parts) => {
                            assert_eq!(parts.len(), 2);
                            assert_eq!(parts[0], HirStringPart::Literal("sum is ".into()));
                            assert!(matches!(
                                &parts[1],
                                HirStringPart::Expr(e) if e.ty == Type::Int(IntKind::Int)
                            ));
                        }
                        other => panic!("expected StringInterp, got {other:?}"),
                    }
                }
                other => panic!("expected MethodCall, got {other:?}"),
            }
        }
        other => panic!("expected Expr stmt, got {other:?}"),
    }
}

#[test]
fn destination_widening_before_shift_and_wrapping_mix() {
    // Direct examples from principles.md §6:
    //   `self.hold |= input[pos] << count` (u8 widened to u32 before shift)
    //   `h = (h ^ b) * 16777619` (u8 mixed automatically into w32)
    let src = "\
struct Reader {
    hold: u32
    pos: int
}

impl Reader {
    fn feed(mut self, input: []u8, count: int) {
        self.hold |= input[self.pos] << count
    }
}

fn fnv1a(bytes: []u8) -> u32 {
    mut h := w32(2166136261)
    for b in bytes {
        h = (h ^ b) * 16777619
    }
    return u32(h)
}

fn sum_bytes(a: u8, b: u8) -> int {
    return a + b
}

fn mix_to_i64(a: i32, b: u32) -> i64 {
    return a + b
}
";
    let module = check_ok(src);

    // Verify `input[self.pos]` was explicitly widened from `u8` to `u32` BEFORE `<<`.
    let feed = module
        .functions
        .iter()
        .find(|f| f.name == "feed")
        .expect("feed");
    match &feed.body.stmts[0].kind {
        HirStmtKind::Assign { value, .. } => {
            assert_eq!(value.ty, Type::Int(IntKind::U32));
            match &value.kind {
                HirExprKind::Binary { lhs, .. } => {
                    assert!(matches!(
                        lhs.kind,
                        HirExprKind::Widen {
                            from: IntKind::U8,
                            to: IntKind::U32,
                            ..
                        }
                    ));
                }
                other => panic!("expected shift Binary, got {other:?}"),
            }
        }
        other => panic!("expected Assign, got {other:?}"),
    }

    // Verify `sum_bytes` widened both `a` and `b` to `int` BEFORE `+`.
    let sum_bytes = module
        .functions
        .iter()
        .find(|f| f.name == "sum_bytes")
        .expect("sum_bytes");
    match &sum_bytes.body.stmts[0].kind {
        HirStmtKind::Return(Some(expr)) => match &expr.kind {
            HirExprKind::Binary { lhs, rhs, .. } => {
                assert!(matches!(
                    lhs.kind,
                    HirExprKind::Widen {
                        from: IntKind::U8,
                        to: IntKind::Int,
                        ..
                    }
                ));
                assert!(matches!(
                    rhs.kind,
                    HirExprKind::Widen {
                        from: IntKind::U8,
                        to: IntKind::Int,
                        ..
                    }
                ));
            }
            other => panic!("expected Binary, got {other:?}"),
        },
        other => panic!("expected Return, got {other:?}"),
    }
}

#[test]
fn accepts_all_m1_constructs_end_to_end() {
    let src = "\
const SIZE = MAX_BITS + 1
const MAX_BITS = 15
const TABLE: [3]u8 = [1, 2, 3]

pub struct Counter {
    pub value: int
    buf: [SIZE]u16
}

impl Counter {
    fn zero() -> Counter {
        return Counter{}
    }

    pub fn get(self) -> int {
        return self.value
    }

    pub fn inc(mut self, by: int) {
        self.value += by
    }
}

impl Counter {
    fn reset(mut self) {
        self.value = 0
    }
}

fn sum_view(xs: []int) -> int {
    mut acc := 0
    for x in xs {
        acc += x
    }
    return acc
}

fn bump(mut x: int, mut buf: []u8) {
    x += 1
    for mut b in buf {
        b = 0
    }
}

fn classify(n: int) -> int {
    if n < 0 {
        return -1
    } else if n == 0 {
        return 0
    } else {
        return 1
    }
}

fn loop_forever() -> int {
    for {
        return 42
    }
}

fn main(env: Env) {
    mut c := Counter.zero()
    c.inc(5)
    c.reset()
    _ := c.get()
    _ := classify(1)

    mut arr := [10, 20, 30, 40]
    arr[0] = 1
    sub := arr[1..3]
    total := sum_view(arr) + sum_view(sub) + arr.len + sub.len

    mut bytes := [4]u8{}
    mut n := 0
    bump(mut n, mut bytes)

    min_i8 := i8(-128)
    max_u8 := u8(255)
    trunc := u8((total >> 8) & 0xFF)
    flag := (n == 1) && !false
    bits := ~max_u8

    mut k := 3
    for k > 0 {
        k -= 1
        if k == 1 {
            continue
        }
        if k == 0 {
            break
        }
    }

    env.out.print(\"total={total}, min={min_i8}, trunc={trunc}, flag={flag}, bits={bits}, loop={loop_forever()}\")
}
";
    let module = check_ok(src);
    assert_eq!(module.structs.len(), 1);
    // `SIZE` was evaluated from forward-referenced `MAX_BITS + 1 = 16`.
    assert_eq!(
        module.structs[0].fields[1].ty,
        Type::Array {
            len: 16,
            elem: Box::new(Type::Int(IntKind::U16)),
        }
    );
}

#[test]
fn accepts_zero_values_and_partial_struct_literals() {
    let src = "\
struct Reader {
    pos: int
    hold: u32
}

fn make() -> Reader {
    mut grid := [4][4]int{}
    grid[0][1] = 7
    r := Reader{pos: 2}
    _ := Reader{}
    return r
}
";
    let _ = check_ok(src);
}

// ===========================================================================
// Reject tests: mutability & call-site mut
// ===========================================================================

#[test]
fn rejects_mutating_immutable_variable_with_exact_rendered_error() {
    let src = "\
fn main() {
    x := 1
    x = 2
}
";
    let rendered = check_single_error(src);
    assert_eq!(
        rendered,
        "\
error: cannot mutate immutable variable `x`
  ┌─ test.nk:3:5
  │
2 │     x := 1
  │     - declared immutable here
3 │     x = 2
  │     ^
  │
  = fix: declare `x` with `mut`
"
    );
}

#[test]
fn rejects_mutating_through_immutable_self() {
    let src = "\
struct Counter { n: int }

impl Counter {
    fn bad(self) {
        self.n += 1
    }
}
";
    let rendered = check_single_error(src);
    assert_eq!(
        rendered,
        "\
error: cannot mutate through immutable `self`
  ┌─ test.nk:5:9
  │
4 │     fn bad(self) {
  │            ---- receiver is immutable here
5 │         self.n += 1
  │         ^^^^
  │
  = fix: change the receiver to `mut self`
"
    );
}

#[test]
fn rejects_calling_mut_self_method_on_immutable_value() {
    let src = "\
struct Counter { n: int }
impl Counter {
    fn inc(mut self) {
        self.n += 1
    }
}
fn main() {
    c := Counter{}
    c.inc()
}
";
    let rendered = check_single_error(src);
    assert!(rendered.contains("cannot mutate immutable variable `c`"));
    assert!(rendered.contains("method `inc` requires `mut self`"));
    assert!(rendered.contains("fix: declare `c` with `mut`"));
}

#[test]
fn rejects_call_site_mut_mismatches() {
    // Missing `mut` at call site
    let missing_mut = "\
fn inc(mut x: int) {
    x += 1
}
fn main() {
    mut n := 0
    inc(n)
}
";
    let rendered = check_single_error(missing_mut);
    assert_eq!(
        rendered,
        "\
error: parameter `x` of `inc` is `mut`; mark it at the call site
  ┌─ test.nk:6:9
  │
1 │ fn inc(mut x: int) {
  │        ---------- parameter declared `mut` here
  ·
6 │     inc(n)
  │         ^
  │
  = fix: write `mut n`
"
    );

    // Extra `mut` at call site
    let extra_mut = "\
fn read(x: int) -> int {
    return x
}
fn main() {
    mut n := 0
    _ := read(mut n)
}
";
    let rendered_extra = check_single_error(extra_mut);
    assert!(rendered_extra.contains("parameter `x` of `read` is not `mut`"));
    assert!(rendered_extra.contains("fix: write `n` without `mut`"));

    // Passing immutable variable as `mut`
    let imm_mut = "\
fn inc(mut x: int) {
    x += 1
}
fn main() {
    n := 0
    inc(mut n)
}
";
    let rendered_imm = check_single_error(imm_mut);
    assert!(rendered_imm.contains("cannot mutate immutable variable `n`"));

    // Passing temporary as `mut`
    let temp_mut = "\
fn inc(mut x: int) {
    x += 1
}
fn main() {
    inc(mut 1)
}
";
    let rendered_temp = check_single_error(temp_mut);
    assert!(rendered_temp.contains("cannot mutate a temporary expression"));

    // Widening rejected for `mut` argument
    let widen_mut = "\
fn inc(mut x: int) {
    x += 1
}
fn main() {
    mut b := u8(0)
    inc(mut b)
}
";
    let rendered_widen = check_single_error(widen_mut);
    assert!(rendered_widen.contains("mismatched types for `mut` argument"));
}

#[test]
fn rejects_mutating_const_len_or_immutable_view() {
    assert!(check_single_error("const N = 1\nfn main() {\n    N = 2\n}\n").contains("cannot mutate constant `N`"));
    assert!(check_single_error("fn f(xs: []int) {\n    xs.len = 0\n}\n").contains("cannot assign to `.len`"));
    assert!(check_single_error("fn f(xs: []u8) {\n    xs[0] = 1\n}\n").contains("cannot mutate immutable variable `xs`"));
}

// ===========================================================================
// Reject tests: integer widening, narrowing, wrapping, and conversions
// ===========================================================================

#[test]
fn rejects_narrowing_and_lossy_integer_conversions() {
    // i64 -> i32 requires explicit conversion
    let narrow = "\
fn f(x: i64) -> i32 {
    return x
}
";
    let rendered = check_single_error(narrow);
    assert_eq!(
        rendered,
        "\
error: mismatched types: expected `i32`, found `i64`
  ┌─ test.nk:2:12
  │
2 │     return x
  │            ^
  │
  = fix: write `i32(x)` for a checked conversion
"
    );

    // u32 -> int is not lossless on 32-bit targets
    assert!(
        check_single_error("fn f(x: u32) -> int {\n    return x\n}\n")
            .contains("fix: write `int(x)`")
    );

    // signed -> unsigned is never automatic
    assert!(
        check_single_error("fn f(x: i32) -> u32 {\n    return x\n}\n")
            .contains("fix: write `u32(x)`")
    );

    // wrapping -> plain unsigned is explicit (`u32(h)`)
    assert!(
        check_single_error("fn f(h: w32) -> u32 {\n    return h\n}\n")
            .contains("fix: write `u32(h)`")
    );

    // Incompatible mixed integers without a wider destination
    assert!(
        check_single_error("fn f(a: u32, b: i32) {\n    _ := a + b\n}\n")
            .contains("cannot combine `u32` and `i32`")
    );

    // Literal out of range
    assert!(
        check_single_error("fn main() {\n    _ := u8(256)\n}\n")
            .contains("does not fit in `u8`")
    );
    assert!(
        check_single_error("fn main() {\n    _ := i8(-129)\n}\n")
            .contains("does not fit in `i8`")
    );
    assert!(
        check_single_error("fn main() {\n    _ := u32(-1)\n}\n")
            .contains("cannot use negative literal `-1` with unsigned type `u32`")
    );

    // Negating unsigned variable
    assert!(
        check_single_error("fn f(x: u32) -> u32 {\n    return -x\n}\n")
            .contains("cannot negate unsigned integer type `u32`")
    );

    // Converting non-integer
    assert!(
        check_single_error("fn main() {\n    _ := u16(true)\n}\n")
            .contains("cannot convert `bool` to `u16`")
    );
}

// ===========================================================================
// Reject tests: bool, control flow, loops, UFCS, structs, arrays, capabilities
// ===========================================================================

#[test]
fn rejects_non_bool_conditions_and_wrong_not_operators() {
    let rendered = check_single_error("fn f(x: int) {\n    if x {\n    }\n}\n");
    assert_eq!(
        rendered,
        "\
error: `if` condition must be `bool`, found `int`
  ┌─ test.nk:2:8
  │
2 │     if x {
  │        ^
  │
  = fix: write `if x != 0`
"
    );

    assert!(
        check_single_error("fn f(x: int) {\n    for x {\n    }\n}\n")
            .contains("fix: write `for x != 0`")
    );
    assert!(
        check_single_error("fn f(x: int) {\n    _ := !x\n}\n")
            .contains("unary `!` requires `bool`, found `int`")
    );
    assert!(
        check_single_error("fn f(b: bool) {\n    _ := ~b\n}\n")
            .contains("fix: write `!b` for boolean NOT")
    );
    assert!(
        check_single_error("fn main() {\n    _ := 1 == true\n}\n")
            .contains("cannot compare `int` and `bool`")
    );
}

#[test]
fn rejects_ufcs_and_suggests_free_function_call() {
    let src = "\
struct Point { x: int }
fn double(p: Point) -> int {
    return p.x * 2
}
fn main() {
    p := Point{x: 3}
    _ := p.double()
}
";
    let rendered = check_single_error(src);
    assert_eq!(
        rendered,
        "\
error: no method `double` on `Point` (UFCS is not supported)
  ┌─ test.nk:7:12
  │
7 │     _ := p.double()
  │            ^^^^^^
  │
  = fix: write `double(p)`
"
    );
}

#[test]
fn rejects_forged_capabilities_and_invalid_main() {
    let forged_env = "\
fn main() {
    e := Env{}
    e.out.print(\"hi\")
}
";
    let rendered = check_single_error(forged_env);
    assert_eq!(
        rendered,
        "\
error: cannot construct capability type `Env` directly
  ┌─ test.nk:2:10
  │
2 │     e := Env{}
  │          ^^^^^
  │
  = code can only affect capabilities it was handed
  = fix: pass capabilities down from `main(env: Env)`
"
    );

    // Struct with omitted capability field cannot zero-init
    assert!(
        check_single_error("struct Holder { o: Out }\nfn main() {\n    _ := Holder{}\n}\n")
            .contains("holds a capability and cannot be zero-initialized")
    );

    // Invalid `main` signature
    assert!(
        check_single_error("fn main(x: int) {}\n")
            .contains("fix: write `fn main(env: Env)` or `fn main()`")
    );
    assert!(
        check_single_error("fn main() -> string {\n    return \"hi\"\n}\n")
            .contains("`main` cannot return `string`")
    );

    // Unknown field on Env / unknown method on Out
    assert!(
        check_single_error("fn main(env: Env) {\n    _ := env.fs\n}\n")
            .contains("unknown field `fs` on `Env`")
    );
    assert!(
        check_single_error("fn main(env: Env) {\n    env.out.write(\"hi\")\n}\n")
            .contains("fix: write `env.out.print(...)`")
    );
}

#[test]
fn rejects_control_flow_and_return_errors() {
    assert!(
        check_single_error("fn main() {\n    break\n}\n")
            .contains("`break` can only be used inside a `for` loop")
    );
    assert!(
        check_single_error("fn main() {\n    continue\n}\n")
            .contains("`continue` can only be used inside a `for` loop")
    );
    assert!(
        check_single_error("fn f(x: int) -> int {\n    if x > 0 {\n        return 1\n    }\n}\n")
            .contains("not all paths in `f` return a value of type `int`")
    );
    assert!(
        check_single_error("fn f() {\n    return 1\n}\n")
            .contains("cannot return a value from a function with no return type")
    );
    assert!(
        check_single_error("fn f() -> int {\n    return\n}\n")
            .contains("missing return value of type `int`")
    );
    assert!(
        check_single_error("fn main() {\n    for mut i in 0..10 {\n    }\n}\n")
            .contains("cannot use `mut` on a range loop variable")
    );
    assert!(
        check_single_error("fn main() {\n    for i in 0.. {\n    }\n}\n")
            .contains("range in `for` loop must have both a start and an end")
    );
    assert!(
        check_single_error("fn main() {\n    for x in 42 {\n    }\n}\n")
            .contains("cannot iterate over value of type `int`")
    );
}

#[test]
fn rejects_struct_array_const_and_interpolation_errors() {
    // Recursive infinite-size struct
    assert!(
        check_single_error("struct Node {\n    next: Node\n}\n")
            .contains("recursive struct `Node` has infinite size")
    );

    // Duplicate declarations
    assert!(
        check_single_error("struct A { x: int }\nstruct A { y: int }\n")
            .contains("duplicate struct `A`")
    );
    assert!(
        check_single_error("struct A {\n    x: int\n    x: int\n}\n")
            .contains("duplicate field `x` in struct `A`")
    );
    assert!(
        check_single_error("fn f() {\n    x := 1\n    x := 2\n}\n")
            .contains("variable `x` is already declared in this scope")
    );

    // Unknown impl target & field/method collision
    assert!(
        check_single_error("impl Missing {}\n")
            .contains("cannot implement methods on unknown type `Missing`")
    );
    assert!(
        check_single_error("struct S { x: int }\nimpl S {\n    fn x(self) {}\n}\n")
            .contains("method `x` conflicts with field `x` on `S`")
    );

    // Array & const errors
    assert!(
        check_single_error("const A = B\nconst B = A\n")
            .contains("cyclic constant definition")
    );
    assert!(
        check_single_error("fn f(x: [-1]int) {}\n")
            .contains("array length cannot be negative")
    );
    assert!(
        check_single_error("const A: [3]int = [1, 2]\n")
            .contains("array literal has 2 elements, expected 3")
    );
    assert!(
        check_single_error("fn main() {\n    _ := []\n}\n")
            .contains("cannot infer element type of empty array literal")
    );
    assert!(
        check_single_error("fn main() {\n    _ := [4]int{x: 1}\n}\n")
            .contains("array zero-value literal cannot have named fields")
    );
    assert!(
        check_single_error("fn main() {\n    a := [1, 2]\n    _ := a[true]\n}\n")
            .contains("mismatched types: expected `int`, found `bool`")
    );

    // Non-printable type in string interpolation
    assert!(
        check_single_error("struct P { x: int }\nfn main(env: Env) {\n    p := P{}\n    env.out.print(\"{p}\")\n}\n")
            .contains("cannot interpolate value of type `P` in string")
    );

    // Undefined variable inside interpolation produces 1 error, no cascade
    assert!(
        check_single_error("fn main(env: Env) {\n    env.out.print(\"val={missing}\")\n}\n")
            .contains("undefined variable `missing`")
    );
}

#[test]
fn errors_are_sorted_in_line_order() {
    let src = "\
fn main() {
    a := unknown_first
    b := unknown_second
}
";
    let res = check(src);
    assert_eq!(res.errors.len(), 2);
    assert!(res.errors[0].span.start < res.errors[1].span.start);
    let rendered = render_errors("test.nk", src, &res.errors);
    let first_idx = rendered.find("unknown_first").expect("first");
    let second_idx = rendered.find("unknown_second").expect("second");
    assert!(first_idx < second_idx);
}

// ===========================================================================
// Compile-time checks: overflow, 32-bit int, shifts, div-zero, array bounds, unused expr
// ===========================================================================

#[test]
fn rejects_constant_overflow_and_int_above_32_bits() {
    // Literal above 2^31 - 1 as `int` -> suggests `i64`
    let rendered = check_single_error("fn main() {\n    x := 2147483648\n}\n");
    assert_eq!(
        rendered,
        "\
error: integer literal `2147483648` does not fit in `int` (-2147483648..=2147483647)
  ┌─ test.nk:2:10
  │
2 │     x := 2147483648
  │          ^^^^^^^^^^
  │
  = `int` is only guaranteed to be 32 bits
  = fix: use `i64`, e.g. `i64(2147483648)`
"
    );

    // Constant expression overflowing 32-bit `int`
    let sum_overflow = check_single_error("const BIG = 2000000000 + 2000000000\n");
    assert_eq!(
        sum_overflow,
        "\
error: constant expression overflows `int` (-2147483648..=2147483647)
  ┌─ test.nk:1:13
  │
1 │ const BIG = 2000000000 + 2000000000
  │             ^^^^^^^^^^^^^^^^^^^^^^^
  │
  = `int` is only guaranteed to be 32 bits
  = fix: use `i64`
"
    );

    // Constant overflow on fixed-width `u8`, unary `-` on `i8::MIN`, constant conversion, and `1 << 31` on `int`
    assert!(
        check_single_error("const BAD: u8 = 200 + 100\n")
            .contains("constant expression overflows `u8`")
    );
    assert!(
        check_single_error("const MIN: i8 = -128\nfn f() -> i8 {\n    return -MIN\n}\n")
            .contains("constant expression overflows `i8`")
    );
    assert!(
        check_single_error("const BIG = 300\nfn f() -> u8 {\n    return u8(BIG)\n}\n")
            .contains("constant `300` does not fit in `u8`")
    );
    assert!(
        check_single_error("fn f() -> int {\n    return 1 << 31\n}\n")
            .contains("fix: use `i64`")
    );

    // Positive boundaries: 32-bit int extremes, i64 above 2^31 - 1, wrapping w8 constant rollover, u32(1) << 31
    let ok_src = "\
const MAX_I32 = 2147483647
const MIN_I32 = -2147483648
const BIG: i64 = 2000000000 + 2000000000
const WRAP: w8 = 200 + 100

fn main() {
    _ := i64(2147483648)
    _ := u32(1) << 31
    _ := MAX_I32
    _ := MIN_I32
    _ := BIG
    _ := WRAP
}
";
    let _ = check_ok(ok_src);
}

#[test]
fn rejects_constant_shift_counts_out_of_range() {
    let rendered = check_single_error("fn f(x: int) -> int {\n    return x << 32\n}\n");
    assert_eq!(
        rendered,
        "\
error: shift count `32` is out of range for `int` (width is 32 bits)
  ┌─ test.nk:2:17
  │
2 │     return x << 32
  │                 ^^
  │
  = `int` is only guaranteed to be 32 bits
  = fix: use a shift count in `0..32`, or use `i64`
"
    );

    assert!(
        check_single_error("fn f(b: u8) -> u8 {\n    return b << 8\n}\n")
            .contains("shift count `8` is out of range for `u8` (width is 8 bits)")
    );
    assert!(
        check_single_error("fn f(x: i64) -> i64 {\n    return x >> 64\n}\n")
            .contains("shift count `64` is out of range for `i64` (width is 64 bits)")
    );
    assert!(
        check_single_error("fn f(x: int) -> int {\n    return x << -1\n}\n")
            .contains("negative shift count `-1`")
    );
    assert!(
        check_single_error("fn f(mut x: u16) {\n    x <<= 16\n}\n")
            .contains("shift count `16` is out of range for `u16` (width is 16 bits)")
    );

    // Valid shifts at `width - 1`
    let _ = check_ok(
        "\
fn ok(b: u8, x: int, y: i64) {
    _ := b << 7
    _ := x >> 31
    _ := y >> 63
}
",
    );
}

#[test]
fn rejects_division_or_remainder_by_constant_zero() {
    let rendered = check_single_error("fn f(x: int) -> int {\n    return x / 0\n}\n");
    assert_eq!(
        rendered,
        "\
error: division by zero
  ┌─ test.nk:2:16
  │
2 │     return x / 0
  │                ^
  │
  = fix: ensure the divisor is non-zero
"
    );

    assert!(
        check_single_error("fn f(x: int) -> int {\n    return x % 0\n}\n")
            .contains("remainder by zero")
    );
    assert!(
        check_single_error("fn f(x: int) -> int {\n    return x / (2 - 2)\n}\n")
            .contains("division by zero")
    );
    assert!(
        check_single_error("const Z = 0\nfn f(x: int) -> int {\n    return x % Z\n}\n")
            .contains("remainder by zero")
    );
    assert!(
        check_single_error("fn f(mut x: int) {\n    x /= 0\n}\n")
            .contains("division by zero")
    );
    assert!(
        check_single_error("fn f(mut x: int) {\n    x %= 0\n}\n")
            .contains("remainder by zero")
    );
}

#[test]
fn rejects_constant_index_and_slice_out_of_fixed_array_bounds() {
    let rendered = check_single_error("fn f() -> int {\n    a := [10, 20, 30]\n    return a[3]\n}\n");
    assert_eq!(
        rendered,
        "\
error: index `3` is out of bounds for array of length 3
  ┌─ test.nk:3:14
  │
3 │     return a[3]
  │              ^
  │
  = fix: use an index in `0..3`
"
    );

    assert!(
        check_single_error("fn f() -> int {\n    a := [10, 20, 30]\n    return a[-1]\n}\n")
            .contains("index `-1` is out of bounds for array of length 3")
    );
    assert!(
        check_single_error("const IDX = 4\nfn f() -> int {\n    a := [4]int{}\n    return a[IDX]\n}\n")
            .contains("index `4` is out of bounds for array of length 4")
    );
    assert!(
        check_single_error("fn f() {\n    a := [10, 20, 30]\n    _ := a[0..4]\n}\n")
            .contains("slice end `4` is out of bounds for array of length 3")
    );
    assert!(
        check_single_error("fn f() {\n    a := [10, 20, 30]\n    _ := a[0..=3]\n}\n")
            .contains("slice end `3` is out of bounds for array of length 3")
    );
    assert!(
        check_single_error("fn f() {\n    a := [10, 20, 30]\n    _ := a[2..1]\n}\n")
            .contains("slice start `2` is greater than slice end `1`")
    );

    // Valid edge indices & slices
    let _ = check_ok(
        "\
fn ok() {
    a := [10, 20, 30]
    _ := a[0]
    _ := a[2]
    _ := a[0..3]
    _ := a[0..=2]
    _ := a[3..3]
}
",
    );
}

#[test]
fn rejects_unused_expression_statements() {
    let rendered = check_single_error("fn main() {\n    1 + 2\n}\n");
    assert_eq!(
        rendered,
        "\
error: unused expression value; only calls and assignments may stand alone
  ┌─ test.nk:2:5
  │
2 │     1 + 2
  │     ^^^^^
  │
  = fix: bind it with `_ := 1 + 2` or remove it
"
    );

    assert!(
        check_single_error("fn main() {\n    x := 1\n    x\n}\n")
            .contains("unused expression value")
    );
    assert!(
        check_single_error("fn main() {\n    x := 1\n    u16(x)\n}\n")
            .contains("unused expression value")
    );
    assert!(
        check_single_error("struct P { x: int }\nfn main() {\n    P{}\n}\n")
            .contains("unused expression value")
    );
    assert!(
        check_single_error("fn main() {\n    a := [1, 2]\n    a[0]\n}\n")
            .contains("unused expression value")
    );

    // Calls (free & method) and assignments may stand alone.
    let _ = check_ok(
        "\
fn compute() -> int {
    return 42
}
fn main(env: Env) {
    mut x := 0
    x += 1
    compute()
    env.out.print(\"ok\")
}
",
    );
}
