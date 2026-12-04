use super::{build_and_run_c, compile_to_c};

#[test]
fn end_to_end_m2_enums_and_match() {
    let src = "\
enum Color {
    Red
    Green
    Blue
}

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

fn color_code(c: Color) -> int {
    switch c {
    case Color.Red:
        return 1
    case Color.Green:
        return 2
    default:
        return 3
    }
}

fn main(env: Env) {
    p := Shape.Point
    c := Shape.Circle(4)
    r := Shape.Rect(3, 5)
    same := Color.Green == Color.Green
    diff := Color.Red != Color.Blue
    eq_shape := r == Shape.Rect(3, 5)
    neq_shape := r != Shape.Rect(3, 6)
    env.out.print(\"p={p.area()} c={c.area()} r={r.area()} col={color_code(Color.Blue)} flags={same},{diff},{eq_shape},{neq_shape}\")
}
";
    let c = compile_to_c("enums.pk", src);
    let Some(out) = build_and_run_c("m2-enums", &c) else {
        return;
    };
    assert!(
        out.status.success(),
        "program failed:\nstderr: {}\nC:\n{c}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&out.stdout),
        "p=0 c=48 r=15 col=3 flags=true,true,true,true\n"
    );
}

#[test]
fn end_to_end_m2_option_result_try_and_void_ok() {
    let src = "\
enum MathErr {
    DivZero
    Negative(v: int)
}

fn find(xs: []int, target: int) -> Option[int] {
    for i in 0..xs.len {
        if xs[i] == target {
            return Some(i)
        }
    }
    return None
}

fn find_plus_ten(xs: []int, target: int) -> Option[int] {
    idx := find(xs, target)?
    return Some(idx + 10)
}

fn check_non_neg(x: int) -> Result[void, MathErr] {
    if x < 0 {
        return Err(MathErr.Negative(x))
    }
    return Ok()
}

fn safe_div(a: int, b: int) -> Result[int, MathErr] {
    check_non_neg(a)?
    if b == 0 {
        return Err(MathErr.DivZero)
    }
    return Ok(a / b)
}

fn describe_res(r: Result[int, MathErr]) -> int {
    return switch r {
    case Ok(v): v
    case Err(e): switch e {
        case MathErr.DivZero: -1
        case MathErr.Negative(v): v
    }
    }
}

fn main(env: Env) {
    arr := [5, 15, 25]
    a := switch find_plus_ten(arr, 15) {
    case Some(v): v
    case None: -1
    }
    b := switch find_plus_ten(arr, 99) {
    case Some(v): v
    case None: -1
    }
    r1 := describe_res(safe_div(20, 4))
    r2 := describe_res(safe_div(20, 0))
    r3 := describe_res(safe_div(-7, 2))
    _ := check_non_neg(-9)
    env.out.print(\"a={a} b={b} r1={r1} r2={r2} r3={r3}\")
}
";
    let c = compile_to_c("try_opt_res.pk", src);
    let Some(out) = build_and_run_c("m2-try", &c) else {
        return;
    };
    assert!(
        out.status.success(),
        "program failed:\nstderr: {}\nC:\n{c}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&out.stdout),
        "a=11 b=-1 r1=5 r2=-1 r3=-7\n"
    );
}

#[test]
fn end_to_end_m2_or_default_and_or_blocks() {
    let src = "\
enum InnerErr {
    Bad(n: int)
}

enum OuterErr {
    Wrapped(code: int)
}

fn maybe(flag: bool) -> Option[int] {
    if flag {
        return Some(7)
    }
    return None
}

fn parse_pos(x: int) -> Result[int, InnerErr] {
    if x <= 0 {
        return Err(InnerErr.Bad(x))
    }
    return Ok(x * 10)
}

fn convert_err(x: int) -> Result[int, OuterErr] {
    v := parse_pos(x) or e {
        switch e {
        case InnerErr.Bad(n):
            return Err(OuterErr.Wrapped(n - 100))
        }
    }
    return Ok(v)
}

fn early_opt(flag: bool) -> int {
    v := maybe(flag) or {
        return -42
    }
    return v + 1
}

fn main(env: Env) {
    d1 := maybe(true) or 99
    d2 := maybe(false) or 99
    e1 := early_opt(true)
    e2 := early_opt(false)

    mut sum := 0
    mut errs := 0
    for i in -1..=2 {
        val := parse_pos(i) or _ {
            errs += 1
            continue
        }
        sum += val
    }

    conv := switch convert_err(-3) {
    case Ok(v): v
    case Err(e): switch e {
        case OuterErr.Wrapped(c): c
    }
    }

    env.out.print(\"d={d1},{d2} e={e1},{e2} sum={sum} errs={errs} conv={conv}\")
}
";
    let c = compile_to_c("or_forms.pk", src);
    let Some(out) = build_and_run_c("m2-or", &c) else {
        return;
    };
    assert!(
        out.status.success(),
        "program failed:\nstderr: {}\nC:\n{c}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&out.stdout),
        "d=7,99 e=8,-42 sum=30 errs=2 conv=-103\n"
    );
}

#[test]
fn end_to_end_m2_unused_match_binding_and_try_followed_by_print() {
    let src = "\
enum Shape {
    Point
    Rect(w: int, h: int)
}

fn f(ok: bool) -> Result[int, string] {
    if ok {
        return Ok(42)
    }
    return Err(\"nope\")
}

fn run(env: Env, ok: bool) -> Result[void, string] {
    x := f(ok)?
    env.out.print(\"x={x}\")
    return Ok()
}

fn width_only(s: Shape) -> int {
    return switch s {
    case Shape.Point: 0
    case Shape.Rect(w, _): w
    }
}

fn is_some(o: Option[int]) -> bool {
    return switch o {
    case Some(_): true
    case None: false
    }
}

fn main(env: Env) {
    _ := run(env, true)
    _ := run(env, false)
    w := width_only(Shape.Rect(9, 99))
    has := is_some(Some(123))
    mut ticks := 0
    for _ in 0..3 {
        ticks += 1
    }
    env.out.print(\"w={w} has={has} ticks={ticks}\")
}
";
    let c = compile_to_c("try_print_wildcard.pk", src);
    let Some(out) = build_and_run_c("m2-try-print-wildcard", &c) else {
        return;
    };
    assert!(
        out.status.success(),
        "program failed:\nstderr: {}\nC:\n{c}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&out.stdout),
        "x=42\nw=9 has=true ticks=3\n"
    );
}

#[test]
fn end_to_end_m2_nested_patterns() {
    let src = "\
enum E {
    Empty
    Bad(code: int)
}

enum Shape {
    Point
    Circle(r: int)
    Rect(w: int, h: int)
}

fn score_result(r: Result[int, E]) -> int {
    return switch r {
    case Ok(v): v
    case Err(E.Empty): -1
    case Err(E.Bad(c)): -c
    }
}

fn shape_area(o: Option[Shape]) -> int {
    switch o {
    case Some(Shape.Rect(w, h)):
        return w * h
    case Some(Shape.Circle(r)):
        return r * r * 3
    case Some(Shape.Point):
        return 1
    case None:
        return 0
    }
}

fn main(env: Env) {
    r1 := score_result(Ok(10))
    r2 := score_result(Err(E.Empty))
    r3 := score_result(Err(E.Bad(7)))
    s1 := shape_area(Some(Shape.Rect(4, 6)))
    s2 := shape_area(Some(Shape.Circle(3)))
    s3 := shape_area(Some(Shape.Point))
    s4 := shape_area(None)
    env.out.print(\"r={r1},{r2},{r3} s={s1},{s2},{s3},{s4}\")
}
";
    let c = compile_to_c("nested_patterns.pk", src);
    let Some(out) = build_and_run_c("m2-nested-patterns", &c) else {
        return;
    };
    assert!(
        out.status.success(),
        "program failed:\nstderr: {}\nC:\n{c}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&out.stdout),
        "r=10,-1,-7 s=24,27,1,0\n"
    );
}
