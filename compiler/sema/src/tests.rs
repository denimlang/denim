use crate::hir::{
    HirExprKind, HirField, HirForKind, HirMethod, HirModule, HirStmtKind, HirStringPart,
};
use crate::{DiagnosticKind, IntKind, SemaError, Span, Type, check, render_error, render_errors};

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
error: `x` is fixed and cannot be changed
  ┌─ test.nk:3:5
  │
2 │     x := 1
  │     - declared without `mut` here
3 │     x = 2
  │     ^
  │
  = fix: declare it with `mut x := ...`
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
error: `self` is fixed and cannot be changed
  ┌─ test.nk:5:9
  │
4 │     fn bad(self) {
  │            ---- declared as `self` without `mut` here
5 │         self.n += 1
  │         ^^^^
  │
  = fix: change the parameter to `mut self`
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
    assert!(rendered.contains("`c` is fixed and cannot be changed"));
    assert!(rendered.contains("method `inc` changes `self` and needs `mut self`"));
    assert!(rendered.contains("fix: declare it with `mut c := ...`"));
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
error: `inc` changes its argument `x`, so mark it `mut` here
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
    assert!(rendered_extra.contains("`read` does not change `x`, so remove `mut` here"));
    assert!(rendered_extra.contains("fix: write `n`"));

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
    assert!(rendered_imm.contains("`n` is fixed and cannot be changed"));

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
    assert!(rendered_temp.contains("cannot assign to this expression; only a `mut` variable, field, or array element can be changed"));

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
    assert!(rendered_widen.contains("`mut` argument expects exact type `int`, got `u8`"));
}

#[test]
fn rejects_mutating_const_len_or_immutable_view() {
    assert!(
        check_single_error("const N = 1\nfn main() {\n    N = 2\n}\n")
            .contains("constant `N` cannot be changed")
    );
    assert!(
        check_single_error("fn f(xs: []int) {\n    xs.len = 0\n}\n")
            .contains("`.len` is read-only and cannot be changed")
    );
    let param_err = check_single_error("fn f(xs: []u8) {\n    xs[0] = 1\n}\n");
    assert!(param_err.contains("`xs` is fixed and cannot be changed"));
    assert!(param_err.contains("fix: mark the parameter `mut xs: []u8`"));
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
error: expected `i32`, got `i64`
  ┌─ test.nk:2:12
  │
2 │     return x
  │            ^ expected `i32` here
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
            .contains("cannot mix `u32` and `i32`")
    );

    // Literal out of range
    assert!(
        check_single_error("fn main() {\n    _ := u8(256)\n}\n")
            .contains("`256` does not fit in `u8`")
    );
    assert!(
        check_single_error("fn main() {\n    _ := i8(-129)\n}\n")
            .contains("`-129` does not fit in `i8`")
    );
    assert!(
        check_single_error("fn main() {\n    _ := u32(-1)\n}\n")
            .contains("negative number `-1` cannot be `u32`")
    );

    // Negating unsigned variable
    assert!(
        check_single_error("fn f(x: u32) -> u32 {\n    return -x\n}\n")
            .contains("cannot negate unsigned `u32`")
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
error: `if` condition must be `bool`, got `int`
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
            .contains("`!` expects `bool`, got `int`")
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
error: `Point` has no method `double`, but a function `double(...)` exists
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
error: cannot create `Env` directly
  ┌─ test.nk:2:10
  │
2 │     e := Env{}
  │          ^^^^^
  │
  = code can only use capabilities it was handed
  = fix: pass capabilities down from `main(env: Env)`
"
    );

    // Struct with omitted capability field cannot zero-init
    assert!(
        check_single_error("struct Holder { o: Out }\nfn main() {\n    _ := Holder{}\n}\n")
            .contains("holds a capability and must be set explicitly")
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
            .contains("`Env` has no field `fs`")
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
            .contains("`f` can reach the end without returning a `int`")
    );
    assert!(
        check_single_error("fn f() {\n    return 1\n}\n")
            .contains("this function does not return a value")
    );
    assert!(
        check_single_error("fn f() -> int {\n    return\n}\n")
            .contains("`return` needs a `int` value")
    );
    assert!(
        check_single_error("fn main() {\n    for mut i in 0..10 {\n    }\n}\n")
            .contains("cannot mark range loop variable `i` as `mut`")
    );
    assert!(
        check_single_error("fn main() {\n    for i in 0.. {\n    }\n}\n")
            .contains("`for` range needs both a start and an end")
    );
    assert!(
        check_single_error("fn main() {\n    for x in 42 {\n    }\n}\n")
            .contains("cannot loop over `int`")
    );
}

#[test]
fn rejects_struct_array_const_and_interpolation_errors() {
    // Recursive infinite-size struct
    assert!(
        check_single_error("struct Node {\n    next: Node\n}\n")
            .contains("struct `Node` contains itself directly and would have infinite size")
    );

    // Duplicate declarations
    assert!(
        check_single_error("struct A { x: int }\nstruct A { y: int }\n")
            .contains("`A` is already defined as a struct")
    );
    assert!(
        check_single_error("struct A {\n    x: int\n    x: int\n}\n")
            .contains("field `x` is already defined on struct `A`")
    );
    assert!(
        check_single_error("fn f() {\n    x := 1\n    x := 2\n}\n")
            .contains("`x` is already declared in this scope")
    );

    // Unknown impl target & field/method collision
    assert!(
        check_single_error("impl Missing {}\n")
            .contains("cannot add methods to unknown type `Missing`")
    );
    assert!(
        check_single_error("struct S { x: int }\nimpl S {\n    fn x(self) {}\n}\n")
            .contains("method `x` has the same name as field `x` on `S`")
    );

    // Array & const errors
    assert!(
        check_single_error("const A = B\nconst B = A\n")
            .contains("refers to itself in a cycle")
    );
    assert!(
        check_single_error("fn f(x: [-1]int) {}\n")
            .contains("array length cannot be negative")
    );
    assert!(
        check_single_error("const A: [3]int = [1, 2]\n")
            .contains("expected 3 elements, got 2")
    );
    assert!(
        check_single_error("fn main() {\n    _ := []\n}\n")
            .contains("cannot tell the element type of empty array `[]`")
    );
    assert!(
        check_single_error("fn main() {\n    _ := [4]int{x: 1}\n}\n")
            .contains("array zero-value literal cannot have fields")
    );
    assert!(
        check_single_error("fn main() {\n    a := [1, 2]\n    _ := a[true]\n}\n")
            .contains("expected `int`, got `bool`")
    );

    // Non-printable type in string interpolation
    assert!(
        check_single_error("struct P { x: int }\nfn main(env: Env) {\n    p := P{}\n    env.out.print(\"{p}\")\n}\n")
            .contains("cannot format `P` inside a string")
    );

    // Undefined variable inside interpolation produces 1 error, no cascade
    assert!(
        check_single_error("fn main(env: Env) {\n    env.out.print(\"val={missing}\")\n}\n")
            .contains("unknown variable `missing`")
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
error: `2147483648` does not fit in `int` (-2147483648..=2147483647)
  ┌─ test.nk:2:10
  │
2 │     x := 2147483648
  │          ^^^^^^^^^^
  │
  = `int` is only guaranteed to be 32 bits
  = fix: write `i64(2147483648)`
"
    );

    // Constant expression overflowing 32-bit `int`
    let sum_overflow = check_single_error("const BIG = 2000000000 + 2000000000\n");
    assert_eq!(
        sum_overflow,
        "\
error: constant overflows `int` (-2147483648..=2147483647)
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
            .contains("constant overflows `u8`")
    );
    assert!(
        check_single_error("const MIN: i8 = -128\nfn f() -> i8 {\n    return -MIN\n}\n")
            .contains("constant overflows `i8`")
    );
    assert!(
        check_single_error("const BIG = 300\nfn f() -> u8 {\n    return u8(BIG)\n}\n")
            .contains("`300` does not fit in `u8`")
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
error: shift count `32` is too large for `int` (32 bits)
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
            .contains("shift count `8` is too large for `u8` (8 bits)")
    );
    assert!(
        check_single_error("fn f(x: i64) -> i64 {\n    return x >> 64\n}\n")
            .contains("shift count `64` is too large for `i64` (64 bits)")
    );
    assert!(
        check_single_error("fn f(x: int) -> int {\n    return x << -1\n}\n")
            .contains("shift count `-1` cannot be negative")
    );
    assert!(
        check_single_error("fn f(mut x: u16) {\n    x <<= 16\n}\n")
            .contains("shift count `16` is too large for `u16` (16 bits)")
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
  = fix: use a non-zero divisor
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
error: index `3` is past the end of this array (length 3)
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
            .contains("index `-1` cannot be negative")
    );
    assert!(
        check_single_error("const IDX = 4\nfn f() -> int {\n    a := [4]int{}\n    return a[IDX]\n}\n")
            .contains("index `4` is past the end of this array (length 4)")
    );
    assert!(
        check_single_error("fn f() {\n    a := [10, 20, 30]\n    _ := a[0..4]\n}\n")
            .contains("slice end `4` is past the end of this array (length 3)")
    );
    assert!(
        check_single_error("fn f() {\n    a := [10, 20, 30]\n    _ := a[0..=3]\n}\n")
            .contains("slice end `3` is past the end of this array (length 3)")
    );
    assert!(
        check_single_error("fn f() {\n    a := [10, 20, 30]\n    _ := a[2..1]\n}\n")
            .contains("slice start `2` is after slice end `1`")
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
error: this value is computed and never used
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
            .contains("this value is computed and never used")
    );
    assert!(
        check_single_error("fn main() {\n    x := 1\n    u16(x)\n}\n")
            .contains("this value is computed and never used")
    );
    assert!(
        check_single_error("struct P { x: int }\nfn main() {\n    P{}\n}\n")
            .contains("this value is computed and never used")
    );
    assert!(
        check_single_error("fn main() {\n    a := [1, 2]\n    a[0]\n}\n")
            .contains("this value is computed and never used")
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

// ===========================================================================
// M2 accept & reject tests: enum, match, Option, Result, ?, or, panic
// ===========================================================================

#[test]
fn accepts_all_m2_constructs() {
    let src = "\
enum Shape {
    Point
    Circle(r: int)
    Rect(w: int, h: int)
}

impl Shape {
    fn area(self) -> int {
        return switch self {
        case Shape.Point: 0
        case Shape.Circle(r): r * r * 3
        case Shape.Rect(w, h): w * h
        }
    }
}

enum ParseErr {
    Empty
    Bad(code: int)
}

fn find(xs: []int, target: int) -> Option[int] {
    for i in 0..xs.len {
        if xs[i] == target {
            return Some(i)
        }
    }
    return None
}

fn find_doubled(xs: []int, target: int) -> Option[int] {
    idx := find(xs, target)?
    return Some(idx * 2)
}

fn check_positive(x: int) -> Result[void, ParseErr] {
    if x <= 0 {
        return Err(ParseErr.Bad(x))
    }
    return Ok()
}

fn parse_and_check(x: int) -> Result[int, ParseErr] {
    check_positive(x)?
    return Ok(x + 1)
}

fn main(env: Env) {
    s := Shape.Rect(3, 4)
    a := s.area()
    arr := [10, 20, 30]
    p := find_doubled(arr, 20) or 99
    q := find(arr, 99) or {
        env.out.print(\"not found\")
        return
    }
    mut count := 0
    for i in -1..2 {
        v := parse_and_check(i) or e {
            switch e {
            case ParseErr.Empty:
                break
            case ParseErr.Bad(_):
                continue
            }
        }
        count += v
    }
    _ := check_positive(-5)
    check_positive(1) or {
        panic(\"unreachable\")
    }
    env.out.print(\"a={a} p={p} q={q} count={count}\")
}
";
    let module = check_ok(src);
    assert_eq!(module.enums.len(), 2);
}

#[test]
fn rejects_non_exhaustive_switch_naming_missing_cases() {
    let err_enum = check_single_error(
        "\
enum Shape {
    Point
    Circle(r: int)
    Rect(w: int, h: int)
}
fn f(s: Shape) -> int {
    return switch s {
    case Shape.Circle(r): r
    }
}
",
    );
    assert!(
        err_enum.contains("`switch` does not cover all cases: missing `Shape.Point`, `Shape.Rect(_, _)`"),
        "unexpected error:\n{err_enum}"
    );
    assert!(
        err_enum.contains("fix: add `case Shape.Point:`, `case Shape.Rect(_, _):`, or `default:`"),
        "missing concrete case stubs:\n{err_enum}"
    );

    let err_opt = check_single_error(
        "\
fn f(x: Option[int]) -> int {
    return switch x {
    case Some(v): v
    }
}
",
    );
    assert!(
        err_opt.contains("`switch` does not cover all cases: missing `None`"),
        "unexpected error:\n{err_opt}"
    );

    let err_res = check_single_error(
        "\
fn f(r: Result[int, string]) -> int {
    return switch r {
    case Ok(v): v
    }
}
",
    );
    assert!(
        err_res.contains("`switch` does not cover all cases: missing `Err(_)`"),
        "unexpected error:\n{err_res}"
    );
    assert!(
        err_res.contains("fix: add `case Err(_):`, or `default:`"),
        "missing concrete case stub:\n{err_res}"
    );
}

#[test]
fn rejects_invalid_try_operator_and_suggests_or_conversion() {
    let err_diff_e = check_single_error(
        "\
enum ErrA { A }
enum ErrB { B }

fn inner() -> Result[int, ErrA] {
    return Err(ErrA.A)
}

fn outer() -> Result[int, ErrB] {
    x := inner()?
    return Ok(x)
}
",
    );
    assert!(
        err_diff_e.contains("`?` cannot return error `ErrA` from a function returning `ErrB`"),
        "unexpected error:\n{err_diff_e}"
    );
    assert!(
        err_diff_e.contains("inner() or e { return Err(...) }"),
        "missing conversion fix:\n{err_diff_e}"
    );

    let err_opt_in_res = check_single_error(
        "\
fn maybe() -> Option[int] {
    return None
}

fn caller() -> Result[int, string] {
    x := maybe()?
    return Ok(x)
}
",
    );
    assert!(
        err_opt_in_res.contains("`?` on `Option` requires this function to return `Option[...]`"),
        "unexpected error:\n{err_opt_in_res}"
    );

    let err_non_try = check_single_error(
        "\
fn caller() -> Option[int] {
    x := 42?
    return Some(x)
}
",
    );
    assert!(
        err_non_try.contains("`?` only works on `Option` or `Result`, got `int`"),
        "unexpected error:\n{err_non_try}"
    );
}

#[test]
fn rejects_invalid_or_blocks_and_or_misuses() {
    let err_no_leave = check_single_error(
        "\
fn f(opt: Option[int]) -> int {
    mut y := 0
    x := opt or {
        y = 1
    }
    return x + y
}
",
    );
    assert!(
        err_no_leave.contains("`or` block must leave with `return`, `break`, `continue`, or `panic`"),
        "unexpected error:\n{err_no_leave}"
    );

    let err_no_leave_e = check_single_error(
        "\
fn f(res: Result[int, string]) -> int {
    mut y := 0
    x := res or e {
        _ := e
        y = 1
    }
    return x + y
}
",
    );
    assert!(
        err_no_leave_e.contains("`or` block must leave"),
        "unexpected error:\n{err_no_leave_e}"
    );

    let err_opt_binding = check_single_error(
        "\
fn f(opt: Option[int]) -> int {
    x := opt or e {
        return 0
    }
    return x
}
",
    );
    assert!(
        err_opt_binding.contains("`Option` has no error value to bind to `e`"),
        "unexpected error:\n{err_opt_binding}"
    );

    let err_bool_or = check_single_error(
        "\
fn f(a: bool, b: bool) -> bool {
    return a or b
}
",
    );
    assert!(
        err_bool_or.contains("for booleans write `||`"),
        "unexpected error:\n{err_bool_or}"
    );

    let err_void_default = check_single_error(
        "\
fn step() -> Result[void, string] {
    return Ok()
}
fn main() {
    step() or 0
}
",
    );
    assert!(
        err_void_default.contains("`Result[void, E]` has no success value for a default"),
        "unexpected error:\n{err_void_default}"
    );
}

#[test]
fn rejects_unused_result_and_allows_discard_with_underscore() {
    let err_unused_val = check_single_error(
        "\
fn parse() -> Result[int, string] {
    return Ok(1)
}
fn main() {
    parse()
}
",
    );
    assert!(
        err_unused_val.contains("this `Result` is ignored and its error would be lost"),
        "unexpected error:\n{err_unused_val}"
    );
    assert!(
        err_unused_val.contains("_ := parse()"),
        "missing `_ :=` fix:\n{err_unused_val}"
    );

    let err_unused_void = check_single_error(
        "\
fn step() -> Result[void, string] {
    return Ok()
}
fn main() {
    step()
}
",
    );
    assert!(
        err_unused_void.contains("this `Result` is ignored and its error would be lost"),
        "unexpected error:\n{err_unused_void}"
    );

    let err_mut_discard = check_single_error(
        "\
fn step() -> Result[void, string] {
    return Ok()
}
fn main() {
    mut _ := step()
}
",
    );
    assert!(
        err_mut_discard.contains("cannot mark `_` as `mut`"),
        "unexpected error:\n{err_mut_discard}"
    );

    // `_ :=` discards both `Result[int, E]` and `Result[void, E]`.
    let _ = check_ok(
        "\
fn parse() -> Result[int, string] {
    return Ok(1)
}
fn step() -> Result[void, string] {
    return Ok()
}
fn main() {
    _ := parse()
    _ := step()
}
",
    );
}

#[test]
fn rejects_enum_and_prelude_type_errors() {
    assert!(
        check_single_error(
            "\
fn step() -> Result[void, string] {
    return Ok(1)
}
"
        )
        .contains("`Ok()` takes no arguments for `Result[void, string]`, but got 1")
    );
    assert!(
        check_single_error("fn main() {\n    _ := None\n}\n")
            .contains("cannot tell what `Option` type `None` has here")
    );
    assert!(
        check_single_error("fn main() {\n    _ := Ok(1)\n}\n")
            .contains("cannot tell the error type for `Ok` here")
    );
    assert!(
        check_single_error("fn main() {\n    _ := Err(\"x\")\n}\n")
            .contains("cannot tell the success type for `Err` here")
    );
    assert!(
        check_single_error("enum E {\n    SelfRef(next: E)\n}\n")
            .contains("enum `E` contains itself directly and would have infinite size")
    );
    let err_enum_zero =
        check_single_error("enum Color {\n    Red\n}\nfn main() {\n    _ := Color{}\n}\n");
    assert!(err_enum_zero.contains("cannot create enum `Color` with `Color{}`"));
    assert!(err_enum_zero.contains("fix: pick a variant, e.g. `Color.Red`"));
}

#[test]
fn accepts_and_checks_nested_patterns() {
    let _ = check_ok(
        "\
enum Shape {
    Point
    Circle(r: int)
    Rect(w: int, h: int)
}

enum E {
    Empty
    Bad(code: int)
}

fn describe_opt(x: Option[Shape]) -> int {
    return switch x {
    case Some(Shape.Point): 0
    case Some(Shape.Circle(r)): r
    case Some(Shape.Rect(w, h)): w * h
    case None: -1
    }
}

fn describe_res(r: Result[int, E]) -> int {
    return switch r {
    case Ok(v): v
    case Err(E.Empty): 0
    case Err(E.Bad(c)): c
    }
}
",
    );

    // Non-exhaustive nested switch names the exact missing nested cases.
    let err_nested_res = check_single_error(
        "\
enum E {
    Empty
    Bad(code: int)
}
fn f(r: Result[int, E]) -> int {
    return switch r {
    case Ok(v): v
    case Err(E.Bad(c)): c
    }
}
",
    );
    assert!(
        err_nested_res.contains("`switch` does not cover all cases: missing `Err(E.Empty)`"),
        "unexpected error:\n{err_nested_res}"
    );

    let err_nested_opt = check_single_error(
        "\
enum Shape {
    Point
    Circle(r: int)
    Rect(w: int, h: int)
}
fn f(x: Option[Shape]) -> int {
    return switch x {
    case Some(Shape.Circle(r)): r
    case None: 0
    }
}
",
    );
    assert!(
        err_nested_opt.contains("Some(Shape.Point)")
            && err_nested_opt.contains("Some(Shape.Rect(_, _))"),
        "unexpected error:\n{err_nested_opt}"
    );
}

#[test]
fn rejects_duplicate_cases_and_cases_after_default() {
    let err_after_default = check_single_error(
        "\
fn f(x: Option[int]) -> int {
    return switch x {
    default: 0
    case None: 1
    }
}
",
    );
    assert!(
        err_after_default.contains("unreachable switch case"),
        "unexpected error:\n{err_after_default}"
    );
    assert!(
        err_after_default.contains("`default:`"),
        "missing default note:\n{err_after_default}"
    );

    let err_dup = check_single_error(
        "\
enum Color {
    Red
    Blue
}
fn f(c: Color) -> int {
    return switch c {
    case Color.Red: 1
    case Color.Red: 2
    case Color.Blue: 3
    }
}
",
    );
    assert!(
        err_dup.contains("unreachable switch case"),
        "unexpected error:\n{err_dup}"
    );

    let err_nested_dup = check_single_error(
        "\
enum E {
    Empty
    Bad(c: int)
}
fn f(r: Result[int, E]) -> int {
    return switch r {
    case Ok(v): v
    case Err(_): 0
    case Err(E.Bad(c)): c
    }
}
",
    );
    assert!(
        err_nested_dup.contains("unreachable switch case"),
        "unexpected error:\n{err_nested_dup}"
    );
}

#[test]
fn rejects_unused_locals_match_bindings_and_or_bindings() {
    let err_local = check_single_error(
        "\
fn main() {
    x := 42
}
",
    );
    assert!(
        err_local.contains("unused local variable `x`"),
        "unexpected error:\n{err_local}"
    );
    assert!(
        err_local.contains("fix: name it `_`"),
        "missing fix:\n{err_local}"
    );

    let err_write_only = check_single_error(
        "\
fn main() {
    mut x := 1
    x = 2
}
",
    );
    assert!(
        err_write_only.contains("unused local variable `x`"),
        "unexpected error:\n{err_write_only}"
    );

    let err_switch_bind = check_single_error(
        "\
fn f(x: Option[int]) -> int {
    return switch x {
    case Some(h): 1
    case None: 0
    }
}
",
    );
    assert!(
        err_switch_bind.contains("unused local variable `h`"),
        "unexpected error:\n{err_switch_bind}"
    );
    assert!(
        err_switch_bind.contains("fix: name it `_`"),
        "missing fix:\n{err_switch_bind}"
    );

    let err_or_bind = check_single_error(
        "\
fn f(r: Result[int, string]) -> int {
    v := r or e {
        return 0
    }
    return v
}
",
    );
    assert!(
        err_or_bind.contains("unused local variable `e`"),
        "unexpected error:\n{err_or_bind}"
    );
    assert!(
        err_or_bind.contains("fix: name it `_`"),
        "missing fix:\n{err_or_bind}"
    );
}

#[test]
fn skips_match_exhaustiveness_when_arm_pattern_has_error() {
    let err_arity = check_single_error(
        "\
enum Shape {
    Point
    Circle(r: int)
    Rect(w: int, h: int)
}

fn area(s: Shape) -> int {
    return switch s {
    case Shape.Point: 0
    case Shape.Circle(r): r
    case Shape.Rect(w): w
    }
}
",
    );
    assert!(
        err_arity.contains("`Shape.Rect` has 2 field(s), but got 1"),
        "unexpected error:\n{err_arity}"
    );
    assert!(
        err_arity.contains("fix: write `Shape.Rect(_, _)`"),
        "missing real-code fix:\n{err_arity}"
    );
    assert!(
        !err_arity.contains("does not cover all cases"),
        "should not cascade missing-case error:\n{err_arity}"
    );

    // Unused functions are still checked by sema.
    let err_unused_fn = check_single_error(
        "\
fn dead_helper() -> int {
    return true
}

fn main(env: Env) {
    env.out.print(\"ok\")
}
",
    );
    assert!(
        err_unused_fn.contains("expected `int`, got `bool`"),
        "expected sema to check unused functions:\n{err_unused_fn}"
    );
}

#[test]
fn sema_hints_render_as_hint_and_never_warning() {
    let src = "fn count_lines(t: []u8) -> int {\n    return t.len\n}\n";
    let hint = SemaError::hint(
        "`count_lines` always returns a value in `0..=t.len` (proved)",
        Span::new(0, 30),
    )
    .with_fix("write `-> int in 0..=t.len` so callers can use it");
    assert_eq!(hint.kind, DiagnosticKind::Hint);
    assert!(hint.is_hint());
    assert!(!hint.is_error());
    assert!(hint.to_string().starts_with("hint: "));

    let rendered = render_error("test.pk", src, &hint);
    assert!(
        rendered.starts_with("hint: `count_lines` always returns a value in `0..=t.len`"),
        "expected `hint:` prefix:\n{rendered}"
    );
    assert!(
        !rendered.contains("warning:") && !rendered.contains("help:"),
        "must never emit `warning:` or `help:`:\n{rendered}"
    );
    assert!(rendered.contains("= fix: write `-> int in 0..=t.len` so callers can use it"));
}

#[test]
fn single_sema_mistakes_do_not_cascade() {
    // Returning an unknown name from a void function -> 1 error (no `<error>` return fix cascade)
    let err_ret = check_single_error("fn f() {\n    return missing\n}\n");
    assert!(err_ret.contains("unknown variable `missing`"));
    assert!(!err_ret.contains("<error>"));

    // Calling a Result-returning function with wrong args as a statement -> 1 error (no ignored Result cascade)
    let err_res_call = check_single_error(
        "fn parse() -> Result[int, string] {\n    return Ok(1)\n}\nfn main() {\n    parse(1, 2)\n}\n",
    );
    assert!(err_res_call.contains("`parse` takes 0 arguments, but got 2"));

    // Errored boolean expression as a statement -> 1 error (no unused expression cascade)
    let err_bool_stmt = check_single_error("fn main() {\n    true && missing\n}\n");
    assert!(err_bool_stmt.contains("unknown variable `missing`"));

    // `Option` with `or e` that reads `e` -> 1 error (no unknown `e` cascade)
    let err_opt_or_e = check_single_error(
        "fn f(opt: Option[int]) -> int {\n    x := opt or e {\n        _ := e\n        return 0\n    }\n    return x\n}\n",
    );
    assert!(err_opt_or_e.contains("`Option` has no error value to bind to `e`"));

    // Switching on an unswitchable type (struct) with bound pattern vars -> 1 error (no unknown `v` cascade)
    let err_switch_struct = check_single_error(
        "struct S { a: int }\nfn f(x: S) -> int {\n    switch x {\n    case Some(v):\n        return v\n    }\n}\n",
    );
    assert!(err_switch_struct.contains("cannot `switch` on `S`"));

    // `for mut` over non-iterable -> 1 error (no secondary mutability cascade)
    let err_for_mut = check_single_error("fn main() {\n    for mut x in 42 {\n    }\n}\n");
    assert!(err_for_mut.contains("cannot loop over `int`"));

    // `switch` expression on unknown scrutinee assigned to local -> 1 error (no unused local / unknown binding cascade)
    let err_switch_unknown = check_single_error(
        "fn main() {\n    x := switch missing {\n    case Some(v): v\n    case None: 0\n    }\n}\n",
    );
    assert!(err_switch_unknown.contains("unknown variable `missing`"));

    // Unknown parameter type used in return -> 1 error (no type mismatch cascade)
    let err_unknown_param_ty =
        check_single_error("fn f(x: Missing) -> int {\n    return x\n}\n");
    assert!(err_unknown_param_ty.contains("unknown type `Missing`"));
}

#[test]
fn string_interp_outside_print_or_panic_follows_contract_voice() {
    let rendered = check_single_error("fn main() {\n    x := 42\n    s := \"val={x}\"\n    _ := s\n}\n");
    assert_eq!(
        rendered,
        "\
error: `{...}` inside text only works in `env.out.print` and `panic` for now
  ┌─ test.nk:3:10
  │
3 │     s := \"val={x}\"
  │          ^^^^^^^^^ cannot build formatted text into a value yet
  │
  = fix: pass it directly to `env.out.print(\"val={x}\")` or `panic(\"val={x}\")`
"
    );
}

#[test]
fn rejects_omitted_enum_fields_with_all_cases_and_keeps_plain_zero_values() {
    // 1. Direct S{} omitting enum field matches exact contracts.md §5 shape.
    let rendered = check_single_error(
        "\
enum Mode {
    Fast
    Slow
}
struct S {
    mode: Mode
}
fn main() {
    s := S{}
    _ := s
}
",
    );
    assert_eq!(
        rendered,
        "\
error: `mode` has no value
  ┌─ test.nk:9:10
  │
9 │     s := S{}
  │          ^^^ `mode` is a `Mode`, and a `Mode` has no empty value
  │
  = fix: give it one of:
           S{ mode: Mode.Fast }
           S{ mode: Mode.Slow }
"
    );

    // 2. Partial struct literal keeps already-specified fields in fix suggestions.
    let partial = check_single_error(
        "\
enum Mode {
    Fast
    Slow
}
struct S {
    n: int
    mode: Mode
}
fn main() {
    s := S{ n: 3 }
    _ := s
}
",
    );
    assert!(partial.contains("S{ n: 3, mode: Mode.Fast }"), "{partial}");
    assert!(partial.contains("S{ n: 3, mode: Mode.Slow }"), "{partial}");

    // 3. Array zero-init `[N]S{}` rejects structs with enum fields.
    let arr = check_single_error(
        "\
enum Mode {
    Fast
    Slow
}
struct S {
    mode: Mode
}
fn main() {
    xs := [2]S{}
    _ := xs
}
",
    );
    assert!(arr.contains("error: `[2]S{}` has no empty value"), "{arr}");
    assert!(arr.contains("[S{ mode: Mode.Fast }, S{ mode: Mode.Fast }]"), "{arr}");
    assert!(arr.contains("[S{ mode: Mode.Slow }, S{ mode: Mode.Slow }]"), "{arr}");

    // 4. Nested struct and Option/Result payloads.
    let nested = check_single_error(
        "\
enum Mode {
    Fast
    Slow
}
struct Inner {
    mode: Mode
}
struct Outer {
    inner: Inner
}
fn main() {
    o := Outer{}
    _ := o
}
",
    );
    assert!(nested.contains("Outer{ inner: Inner{ mode: Mode.Fast } }"), "{nested}");
    assert!(nested.contains("Outer{ inner: Inner{ mode: Mode.Slow } }"), "{nested}");

    // TYP-20: Option fields (even Option[Enum]) default to None and zero-initialize cleanly.
    let _ = check_ok(
        "\
enum Mode {
    Fast
    Slow
}
struct W {
    m: Option[Mode]
}
fn main() {
    w := W{}
    o := Option[Mode]{}
    arr := [2]Option[Mode]{}
    _ := w
    _ := o
    _ := arr
}
",
    );

    let res_payload = check_single_error(
        "\
enum Mode {
    Fast
    Slow
}
struct W {
    r: Result[Mode, int]
}
fn main() {
    w := W{}
    _ := w
}
",
    );
    assert!(res_payload.contains("W{ r: Ok(Mode.Fast) }"), "{res_payload}");
    assert!(res_payload.contains("W{ r: Ok(Mode.Slow) }"), "{res_payload}");
    assert!(res_payload.contains("W{ r: Err(_) }"), "{res_payload}");

    // 5. Structs and arrays made of ints, bools, strings zero-initialize; view structs zero-init in `with`.
    let _ = check_ok(
        "\
struct Plain {
    n: int
    ok: bool
    name: string
}
struct ViewPlain {
    view: []int
}
struct Holder {
    p: Plain
    arr: [2]Plain
}
fn main() {
    h := Holder{}
    xs := [3]Plain{}
    with vp := ViewPlain{} {
        _ := vp.view.len
    }
    _ := h
    _ := xs
}
",
    );
}

#[test]
fn checks_stm14_switch_constants_ranges_and_strings() {
    // Exhaustive u8 without default
    let _ = check_ok(
        "\
const MID: u8 = 128
fn f(c: u8) -> int {
    return switch c {
    case 0..128: 1
    case MID..=255: 2
    }
}
",
    );

    // Exhaustive i8 without default
    let _ = check_ok(
        "\
fn sign(x: i8) -> int {
    return switch x {
    case -128..0: -1
    case 0: 0
    case 1..=127: 1
    }
}
",
    );

    // Character literals and ranges on u8 with default
    let _ = check_ok(
        "\
fn kind(c: u8) -> int {
    return switch c {
    case '0'..='9': 1
    case 'a'..='z', 'A'..='Z': 2
    case '\\n', '\\r', '\\t', ' ': 3
    default: 0
    }
}
",
    );

    // String switch with const and default
    let _ = check_ok(
        "\
const QUIT = \"quit\"
fn cmd(s: string) -> int {
    return switch s {
    case \"help\", \"h\": 1
    case QUIT: 2
    default: 0
    }
}
",
    );

    // Overlapping range error
    let ov = check_single_error(
        "\
fn f(c: u8) -> int {
    return switch c {
    case 0..=10: 1
    case 5..=20: 2
    default: 0
    }
}
",
    );
    assert!(ov.contains("overlapping switch case"), "{ov}");

    // Non-exhaustive u8 names missing range
    let miss_u8 = check_single_error(
        "\
fn f(c: u8) -> int {
    return switch c {
    case 0..=100: 1
    }
}
",
    );
    assert!(miss_u8.contains("missing `101..=255`"), "{miss_u8}");

    // Switch on int requires default
    let miss_int = check_single_error(
        "\
fn f(x: int) -> int {
    return switch x {
    case 0: 1
    }
}
",
    );
    assert!(miss_int.contains("add `default:`"), "{miss_int}");

    // Switch on string requires default
    let miss_str = check_single_error(
        "\
fn f(s: string) -> int {
    return switch s {
    case \"a\": 1
    }
}
",
    );
    assert!(miss_str.contains("add `default:`"), "{miss_str}");

    // Duplicate string case is unreachable
    let dup_str = check_single_error(
        "\
fn f(s: string) -> int {
    return switch s {
    case \"a\": 1
    case \"a\": 2
    default: 0
    }
}
",
    );
    assert!(dup_str.contains("unreachable switch case"), "{dup_str}");
}

#[test]
fn checks_stm15_defer_control_flow_rules() {
    // Valid defer with inner loop break/continue
    let _ = check_ok(
        "\
fn f() {
    defer {
        for i in 0..5 {
            if i == 3 { break }
        }
    }
}
",
    );

    let err_ret = check_single_error("fn f() {\n    defer { return }\n}\n");
    assert!(err_ret.contains("`return` is not allowed inside `defer`"), "{err_ret}");

    let err_brk = check_single_error("fn f() {\n    for i in 0..3 {\n        _ := i\n        defer break\n    }\n}\n");
    assert!(err_brk.contains("`break` is not allowed inside `defer`"), "{err_brk}");

    let err_cnt = check_single_error("fn f() {\n    for i in 0..3 {\n        _ := i\n        defer continue\n    }\n}\n");
    assert!(err_cnt.contains("`continue` is not allowed inside `defer`"), "{err_cnt}");

    let err_try = check_single_error(
        "fn g() -> Option[int] { return None }\nfn f() -> Option[int] {\n    defer { _ := g()? }\n    return Some(1)\n}\n",
    );
    assert!(err_try.contains("`?` is not allowed inside `defer`"), "{err_try}");
}

#[test]
fn one_mistake_one_message_m3_wrapup() {
    let missing_ret = check_single_error(
        "\
enum Shape {
    Rect(w: int, h: int)
    Circle(r: int)
    Point
}

fn shape_area(o: Option[Shape]) -> int {
    switch o {
        case Some(e):
            switch e {
                case Shape.Rect(w, h):
                    w*h
                case Shape.Circle(r):
                    r * r * 3
            }
        case None:
            0
    }
}
",
    );
    assert!(
        missing_ret.contains("`w*h` is computed but not returned")
            && missing_ret.contains("return w*h"),
        "{missing_ret}"
    );

    let leading_under = check_single_error("fn main() {\n    x := 1\n    _test := x\n}\n");
    assert!(
        leading_under.contains("only `_` discards; a leading `_` is part of the name"),
        "{leading_under}"
    );

    let view_lit = check_single_error("fn main() {\n    mut list := []int{}\n    _ := list.len\n}\n");
    assert!(
        view_lit.contains("`[]int` is a view and can't hold its own numbers")
            && view_lit.contains("[..]int{}"),
        "{view_lit}"
    );

    let tuple_err = check_single_error("fn main() {\n    values := (2, 4)\n    _ := values\n}\n");
    assert!(
        tuple_err.contains("there are no tuples; use a struct"),
        "{tuple_err}"
    );
}
