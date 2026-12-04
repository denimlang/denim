use crate::hir::{HirExprKind, HirField, HirForKind, HirMethod, HirStmtKind, HirStringPart};
use crate::{IntKind, Type};

use super::check_ok;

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
