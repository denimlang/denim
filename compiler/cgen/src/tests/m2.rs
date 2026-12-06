//! End-to-end C11 codegen tests for M2 enums, `Option`/`Result`, `?`/`or`, nested patterns, and niches.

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

fn main() {
    p := Shape.Point
    c := Shape.Circle(4)
    r := Shape.Rect(3, 5)
    same := Color.Green == Color.Green
    diff := Color.Red != Color.Blue
    eq_shape := r == Shape.Rect(3, 5)
    neq_shape := r != Shape.Rect(3, 6)
    print(\"p={p.area()} c={c.area()} r={r.area()} col={color_code(Color.Blue)} flags={same},{diff},{eq_shape},{neq_shape}\")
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

fn main() {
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
    print(\"a={a} b={b} r1={r1} r2={r2} r3={r3}\")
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

fn main() {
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

    print(\"d={d1},{d2} e={e1},{e2} sum={sum} errs={errs} conv={conv}\")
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

fn run(ok: bool) -> Result[void, string] {
    x := f(ok)?
    print(\"x={x}\")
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

fn main() {
    _ := run(true)
    _ := run(false)
    w := width_only(Shape.Rect(9, 99))
    has := is_some(Some(123))
    mut ticks := 0
    for _ in 0..3 {
        ticks += 1
    }
    print(\"w={w} has={has} ticks={ticks}\")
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

fn main() {
    r1 := score_result(Ok(10))
    r2 := score_result(Err(E.Empty))
    r3 := score_result(Err(E.Bad(7)))
    s1 := shape_area(Some(Shape.Rect(4, 6)))
    s2 := shape_area(Some(Shape.Circle(3)))
    s3 := shape_area(Some(Shape.Point))
    s4 := shape_area(None)
    print(\"r={r1},{r2},{r3} s={s1},{s2},{s3},{s4}\")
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

const OPTION_NICHES_PROGRAM: &str = "\
enum Shape {
    Point
    Circle(r: int)
    Rect(w: int, h: int)
}

enum OwnedItem {
    Empty
    Bag(xs: [..]int)
}

struct WrapShape { v: Shape }
struct WrapOptShape { v: Option[Shape] }
struct WrapOptRef { v: Option[ref int] }
struct WrapOptWeak { v: Option[weak int] }
struct WrapView { v: []int }
struct WrapOptView { v: Option[[]int] }
struct WrapFn { v: fn(int) -> int }
struct WrapOptFn { v: Option[fn(int) -> int] }

const C_NONE: Option[Shape] = None
const C_PT: Option[Shape] = Some(Shape.Point)
const C_CIR: Option[Shape] = Some(Shape.Circle(4))

fn inc(x: int) -> int {
    return x + 1
}

fn try_shape(o: Option[Shape]) -> Option[int] {
    s := o?
    return switch s {
    case Shape.Point: Some(1)
    case Shape.Circle(r): Some(r * 10)
    case Shape.Rect(w, h): Some(w + h)
    }
}

fn try_ref(own o: Option[ref int]) -> Option[int] {
    r := o?
    return Some(r.get())
}

fn try_owned_item(own o: Option[OwnedItem]) -> Option[int] {
    it := o?
    return switch it {
    case OwnedItem.Empty: Some(0)
    case OwnedItem.Bag(xs): Some(xs.len)
    }
}

fn use_view_opt(ov: Option[[]int]) -> int {
    return switch ov {
    case Some(v): v.len
    case None: -1
    }
}

fn use_fn_opt(of: Option[fn(int) -> int], x: int) -> int {
    return switch of {
    case Some(f): f(x)
    case None: -1
    }
}

fn none_ref() -> Option[ref int] {
    return None
}

fn none_view() -> Option[[]int] {
    return None
}

fn some_view(v: []int) -> Option[[]int] {
    return Some(v)
}

fn main() {
    r0 := ref(42)
    w0 := weak(r0)
    arr := [10, 20]
    empty_arr := [0]int{}

    // 1. Option[Shape]: consts, switch, ?, or, ==
    a1 := try_shape(C_NONE) or -1
    a2 := try_shape(C_PT) or -1
    a3 := try_shape(C_CIR) or -1
    eq_shape := (C_NONE == None) && (C_PT == Some(Shape.Point)) && (C_PT != C_NONE)

    // 2. Option[ref T] & Option[weak T]: upgrade, ?, or, ==
    r1 := try_ref(own w0.upgrade()) or -1
    r2 := try_ref(own None) or -1
    eq_ref := (Some(r0.clone()) == Some(ref(42))) && (Some(r0.clone()) != none_ref())

    // 3. Option[[]T]: Some(empty) must NOT be confused with None!
    empty_list := [..]int{}
    v_none := use_view_opt(None)
    v_empty_arr := use_view_opt(Some(empty_arr))
    v_empty_slice := use_view_opt(Some(arr[1..1]))
    v_empty_list := use_view_opt(Some(empty_list))
    v_nonempty := use_view_opt(Some(arr))
    eq_view := (some_view(empty_arr) != none_view()) && (some_view(empty_arr) == some_view(arr[0..0]))

    // 4. Option[fn ...]: Some(fn) and None
    f_some := use_fn_opt(Some(inc), 9)
    f_none := use_fn_opt(None, 9)

    // 5. Owned niche enum: move-out via ?, list.pop(), clone, drop
    mut bag := [..]int{}
    bag.push(1)
    bag.push(2)
    bag.push(3)
    mut items := [..]OwnedItem{}
    items.push(OwnedItem.Bag(bag))
    items.push(OwnedItem.Empty)
    mut items_copy := items.clone()
    pop1 := try_owned_item(own items.pop()) or -1
    pop2 := try_owned_item(own items.pop()) or -1
    pop3 := try_owned_item(own items.pop()) or -1
    pop_copy := try_owned_item(own items_copy.pop()) or -1

    print(\"{a1},{a2},{a3},{eq_shape} {r1},{r2},{eq_ref} {v_none},{v_empty_arr},{v_empty_slice},{v_empty_list},{v_nonempty},{eq_view} {f_some},{f_none} {pop1},{pop2},{pop3},{pop_copy}\")
}
";

#[test]
fn option_niches_sizeof_and_semantics_all_types() {
    let mut c = super::compile_m3_to_c("option_niches.pk", OPTION_NICHES_PROGRAM, false);
    assert!(
        !c.contains("proto_rt_opt_e0_Shape"),
        "Option[Shape] must not emit a wrapper typedef:\n{c}"
    );
    assert!(
        !c.contains("proto_rt_opt_ref_"),
        "Option[ref T] must not emit a wrapper typedef:\n{c}"
    );
    assert!(
        !c.contains("proto_rt_opt_weak_"),
        "Option[weak T] must not emit a wrapper typedef:\n{c}"
    );
    assert!(
        !c.contains("proto_rt_opt_view_"),
        "Option[[]T] must not emit a wrapper typedef:\n{c}"
    );
    assert!(
        !c.contains("proto_rt_opt_fn_"),
        "Option[fn ...] must not emit a wrapper typedef:\n{c}"
    );

    // Compile-time layout proofs checked by clang.
    c.push_str(
        "\n_Static_assert(sizeof(proto_ty_WrapOptShape) == sizeof(proto_ty_WrapShape), \"sizeof(Option[Shape]) == sizeof(Shape)\");\n\
         _Static_assert(sizeof(proto_ty_WrapOptRef) == sizeof(void *), \"sizeof(Option[ref T]) == sizeof(void *)\");\n\
         _Static_assert(sizeof(proto_ty_WrapOptWeak) == sizeof(void *), \"sizeof(Option[weak T]) == sizeof(void *)\");\n\
         _Static_assert(sizeof(proto_ty_WrapOptView) == sizeof(proto_ty_WrapView), \"sizeof(Option[[]T]) == sizeof([]T)\");\n\
         _Static_assert(sizeof(proto_ty_WrapOptFn) == sizeof(proto_ty_WrapFn), \"sizeof(Option[fn]) == sizeof(fn)\");\n\
         _Static_assert(sizeof(((proto_ty_Shape *)0)->tag) == sizeof(uint8_t), \"enum tag fits in uint8_t\");\n",
    );

    let Some(out) = super::build_and_run_c_mode("option-niches", &c, true) else {
        return;
    };
    assert!(
        out.status.success(),
        "option_niches failed:\nstderr: {}\nC:\n{c}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(
        String::from_utf8_lossy(&out.stdout),
        "-1,1,40,true 42,-1,true -1,0,0,0,2,true 10,-1 0,3,-1,0\n"
    );
}

#[test]
fn measure_shape_area_o2_instructions() {
    if !super::clang_available() {
        return;
    }
    let path = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/run/39_match_nested_patterns.pk");
    let src = std::fs::read_to_string(&path).expect("read 39_match_nested_patterns.pk");
    let (c, _) = super::compile_to_c_proved("39_match_nested_patterns.pk", &src);
    let exposed = c.replace(
        "static intptr_t proto_fn_shape_area(",
        "intptr_t proto_fn_shape_area(",
    );
    let dir = std::env::temp_dir().join(format!("proto-shape-bench-{}", std::process::id()));
    let _ = std::fs::create_dir_all(&dir);
    let c_path = dir.join("shape.c");
    let s_path = dir.join("shape.s");
    std::fs::write(&c_path, &exposed).expect("write shape.c");
    let status = std::process::Command::new("clang")
        .args(["-std=c11", "-O2", "-fno-strict-aliasing", "-S"])
        .arg(&c_path)
        .arg("-o")
        .arg(&s_path)
        .status()
        .expect("run clang -S");
    assert!(status.success(), "clang -O2 -S failed");
    let asm = std::fs::read_to_string(&s_path).expect("read shape.s");
    let _ = std::fs::remove_dir_all(&dir);
    let mut in_fn = false;
    let mut insns = Vec::new();
    for line in asm.lines() {
        let trimmed = line.trim();
        if trimmed.starts_with("_proto_fn_shape_area:")
            || trimmed.starts_with("proto_fn_shape_area:")
        {
            in_fn = true;
            continue;
        }
        if in_fn {
            if trimmed.starts_with(".cfi_endproc") || trimmed.starts_with(".size") {
                break;
            }
            if trimmed.is_empty()
                || trimmed.starts_with('.')
                || trimmed.starts_with(';')
                || trimmed.starts_with("//")
                || trimmed.starts_with('#')
                || trimmed.ends_with(':')
                || !line.starts_with('\t')
            {
                continue;
            }
            insns.push(trimmed.to_string());
        }
    }
    eprintln!("shape_area -O2 (with checks): {} instructions", insns.len());
    // Value-bearing overflow traps pass both operands into the 3 cold trap blocks (hot path unchanged).
    assert!(
        !insns.is_empty() && insns.len() <= 44,
        "expected shape_area -O2 <= 44 instructions with checks on, got {}:\n{}",
        insns.len(),
        insns.join("\n")
    );
}
