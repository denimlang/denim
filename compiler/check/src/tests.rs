//! Ownership, move, view/loan, aliasing, ghost, and diagnostic snapshot tests for `proto-check`.

use proto_mir::{CheckKind, MirStmt};

use crate::{check_module, render_errors};

fn check_src(src: &str) -> (proto_mir::MirModule, Vec<crate::CheckError>, String) {
    let sema = proto_sema::check(src);
    assert!(
        sema.errors.is_empty(),
        "unexpected sema errors:\n{}",
        proto_sema::render_errors("test.pk", src, &sema.errors)
    );
    let mut mir = proto_mir::lower("test.pk", src, &sema.module);
    let errs = check_module(src, &mut mir);
    let rendered = render_errors("test.pk", src, &errs);
    (mir, errs, rendered)
}

// spec: TYP-18
#[test]
fn rejects_use_after_move_with_move_line() {
    let src = "\
fn consume(own xs: [..]int) -> int {
    return xs.len
}

fn main() {
    mut a := [..]int{}
    a.push(1)
    _ := consume(own a)
    _ := a.len
}
";
    let (_, errs, rendered) = check_src(src);
    assert!(!errs.is_empty(), "expected use-after-move error");
    assert!(
        rendered.contains("use of moved value `a`") && rendered.contains("moved on line 8"),
        "unexpected error:\n{rendered}"
    );
}

// spec: TYP-22, TYP-18
#[test]
fn allows_copy_types_and_reinit_after_move() {
    let src = "\
struct Pair { x: int, y: int }

fn take_pair(own p: Pair) -> int {
    return p.x + p.y
}

fn consume(own xs: [..]int) -> int {
    return xs.len
}

fn main() {
    p := Pair{x: 1, y: 2}
    _ := take_pair(p)
    _ := p.x

    mut a := [..]int{}
    a.push(10)
    _ := consume(own a)
    a = [..]int{}
    a.push(20)
    _ := a.len
}
";
    let (_, errs, rendered) = check_src(src);
    assert!(errs.is_empty(), "unexpected errors:\n{rendered}");
}

#[test]
fn rejects_conditional_move_then_use() {
    let src = "\
fn consume(own xs: [..]int) -> int {
    return xs.len
}

fn test_branch(flag: bool) -> int {
    mut a := [..]int{}
    a.push(1)
    if flag {
        _ := consume(own a)
    }
    return a.len
}
";
    let (_, errs, rendered) = check_src(src);
    assert!(!errs.is_empty(), "expected conditional move error");
    assert!(
        rendered.contains("use of moved value `a`"),
        "unexpected error:\n{rendered}"
    );
}

// spec: TYP-09
#[test]
fn rejects_view_struct_outside_with_and_returning_view_struct() {
    let src = "\
struct Reader {
    buf: []int
    pos: int
}

fn bad_return(data: []int) -> Reader {
    return Reader{buf: data, pos: 0}
}

fn bad_local(data: []int) -> int {
    r := Reader{buf: data, pos: 0}
    return r.pos
}
";
    let (_, errs, rendered) = check_src(src);
    assert!(
        errs.len() >= 2,
        "expected 2 view struct errors, got:\n{rendered}"
    );
    assert!(
        rendered.contains("cannot return view type `Reader`"),
        "got:\n{rendered}"
    );
    assert!(
        rendered.contains("view struct `Reader` cannot be stored in ordinary local `r`"),
        "got:\n{rendered}"
    );
}

// spec: TYP-09
#[test]
fn allows_view_struct_in_with_and_returned_param_view() {
    let src = "\
struct Parser {
    text: []u8
    pos: int
}

impl Parser {
    fn next_slice(mut self) -> []u8 {
        return self.text[0..self.pos]
    }
}

fn first_two(data: []u8) -> Option[[]u8] {
    if data.len < 2 {
        return None
    }
    return Some(data[0..2])
}

fn run(data: []u8) -> int {
    with mut p := Parser{text: data, pos: 0} {
        s := p.next_slice()
        return s.len
    }
}
";
    let (_, errs, rendered) = check_src(src);
    assert!(errs.is_empty(), "unexpected errors:\n{rendered}");
}

// spec: TYP-09
#[test]
fn rejects_returning_view_of_local_array() {
    let src = "\
fn dangling() -> []int {
    arr := [1, 2, 3]
    return arr[0..2]
}
";
    let (_, errs, rendered) = check_src(src);
    assert!(!errs.is_empty(), "expected dangling local view error");
    assert!(
        rendered.contains("cannot return a view borrowing local `arr`"),
        "got:\n{rendered}"
    );
}

// spec: EXP-14
#[test]
fn rejects_escaping_borrowing_closure_and_allows_own_closure() {
    let src = "\
struct Boxed {
    cb: fn(int) -> int
}

fn bad_return(k: int) -> fn(int) -> int {
    return x => x + k
}

fn bad_store(k: int) -> Boxed {
    f := (x: int) => x + k
    return Boxed{cb: f}
}

fn good_own(k: int) -> fn(int) -> int {
    return own (x: int) => x + k
}
";
    let (_, errs, rendered) = check_src(src);
    assert!(
        errs.len() >= 2,
        "expected 2 borrowing closure errors:\n{rendered}"
    );
    assert!(
        rendered.contains("cannot return a borrowing closure"),
        "got:\n{rendered}"
    );
    assert!(
        rendered.contains("cannot store a borrowing closure"),
        "got:\n{rendered}"
    );
}

// spec: STM-09
#[test]
fn enforces_with_mut_one_writer_and_call_aliasing() {
    let src = "\
fn swap(mut a: int, mut b: int) {
    tmp := a
    a = b
    b = tmp
}

fn bad_with() {
    mut xs := [..]int{}
    xs.push(1)
    with mut s := xs {
        xs.push(2)
        _ := s.len
    }
}

fn bad_call() {
    mut x := 1
    swap(mut x, mut x)
}
";
    let (_, errs, rendered) = check_src(src);
    assert!(errs.len() >= 2, "expected loan + alias errors:\n{rendered}");
    assert!(
        rendered.contains("cannot mutate `xs` while it is mutably borrowed by `s`"),
        "got:\n{rendered}"
    );
    assert!(
        rendered.contains("cannot pass `x` as `mut` more than once"),
        "got:\n{rendered}"
    );
}

// spec: CHK-08
#[test]
fn emits_and_proves_chk08_borrow_distinct_for_indexed_swap() {
    let src = "\
fn swap(mut a: int, mut b: int) {
    tmp := a
    a = b
    b = tmp
}

fn swap_proved(mut xs: []int, i: int, j: int) {
    if i >= 0 && j >= 0 && i < xs.len && j < xs.len && i != j {
        swap(mut xs[i], mut xs[j])
    }
}

fn swap_unproved(mut xs: []int, i: int, j: int) {
    if i >= 0 && j >= 0 && i < xs.len && j < xs.len {
        swap(mut xs[i], mut xs[j])
    }
}
";
    let (mut mir, errs, rendered) = check_src(src);
    assert!(errs.is_empty(), "unexpected errors:\n{rendered}");

    let (_, cert) = proto_prove::prove_module_with_cert(&mut mir);
    let report = proto_certify::certify_module(&mut mir, &cert);
    assert_eq!(
        report.rejected_checks, 0,
        "certify rejected checks: {:?}",
        report.rejections
    );
    let proved_fn = mir
        .functions
        .iter()
        .find(|f| f.name == "swap_proved")
        .unwrap();
    let unproved_fn = mir
        .functions
        .iter()
        .find(|f| f.name == "swap_unproved")
        .unwrap();

    let proved_chk08: Vec<bool> = proved_fn
        .blocks
        .iter()
        .flat_map(|b| &b.stmts)
        .filter_map(|s| match s {
            MirStmt::Check {
                kind: CheckKind::BorrowDistinct,
                proved,
                ..
            } => Some(*proved),
            _ => None,
        })
        .collect();
    let unproved_chk08: Vec<bool> = unproved_fn
        .blocks
        .iter()
        .flat_map(|b| &b.stmts)
        .filter_map(|s| match s {
            MirStmt::Check {
                kind: CheckKind::BorrowDistinct,
                proved,
                ..
            } => Some(*proved),
            _ => None,
        })
        .collect();

    assert_eq!(proved_chk08, vec![true], "i != j guard must prove CHK-08");
    assert_eq!(
        unproved_chk08,
        vec![false],
        "missing i != j guard must leave CHK-08 as runtime check"
    );
}

// spec: CNT-05
#[test]
fn detects_ghost_locals_and_rejects_impure_ghosts() {
    let good = "\
fn f(xs: []int) -> int {
    n := xs.len
    assert(n >= 0)
    return 1
}
";
    let (mir, errs, rendered) = check_src(good);
    assert!(errs.is_empty(), "unexpected errors:\n{rendered}");
    let f = &mir.functions[0];
    let n_loc = f.locals.iter().find(|l| l.name == "n").unwrap();
    assert!(
        n_loc.is_ghost,
        "local `n` read only by assert must be marked ghost"
    );

    let bad = "\
fn bump(mut x: int) -> int {
    x += 1
    return x
}

fn g() -> int {
    mut x := 0
    ghost_v := bump(mut x)
    assert(ghost_v > 0)
    return x
}
";
    let (_, bad_errs, bad_rendered) = check_src(bad);
    assert!(!bad_errs.is_empty(), "expected impure ghost error");
    assert!(
        bad_rendered.contains("ghost variable `ghost_v`"),
        "got:\n{bad_rendered}"
    );
}

// spec: CNT-07
#[test]
fn plain_assert_proves_downstream_but_test_assert_never_does() {
    let src = "\
fn with_assert(xs: []int, i: int) -> int {
    assert(i >= 0 && i < xs.len)
    return xs[i]
}

fn with_test_assert(xs: []int, i: int) -> int {
    test assert(i >= 0 && i < xs.len)
    return xs[i]
}
";
    let (mut mir, errs, rendered) = check_src(src);
    assert!(errs.is_empty(), "unexpected errors:\n{rendered}");
    let (_, cert) = proto_prove::prove_module_with_cert(&mut mir);
    let report = proto_certify::certify_module(&mut mir, &cert);
    assert_eq!(
        report.rejected_checks, 0,
        "certify rejected checks: {:?}",
        report.rejections
    );

    let f_assert = mir
        .functions
        .iter()
        .find(|f| f.name == "with_assert")
        .unwrap();
    let f_test = mir
        .functions
        .iter()
        .find(|f| f.name == "with_test_assert")
        .unwrap();

    let bounds_after_assert: Vec<bool> = f_assert
        .blocks
        .iter()
        .flat_map(|b| &b.stmts)
        .filter_map(|s| match s {
            MirStmt::Check {
                kind: CheckKind::Bounds,
                proved,
                ..
            } => Some(*proved),
            _ => None,
        })
        .collect();
    let bounds_after_test_assert: Vec<bool> = f_test
        .blocks
        .iter()
        .flat_map(|b| &b.stmts)
        .filter_map(|s| match s {
            MirStmt::Check {
                kind: CheckKind::Bounds,
                proved,
                ..
            } => Some(*proved),
            _ => None,
        })
        .collect();

    assert_eq!(
        bounds_after_assert,
        vec![true],
        "plain assert must prove downstream index"
    );
    assert_eq!(
        bounds_after_test_assert,
        vec![false],
        "test assert MUST NEVER prove downstream index"
    );
}

#[test]
fn snapshot_check_use_after_move() {
    let src = "\
fn consume(own xs: [..]int) -> int {
    return xs.len
}

fn main() {
    mut a := [..]int{}
    a.push(1)
    _ := consume(own a)
    _ := a.len
}
";
    let (_, errs, rendered) = check_src(src);
    assert!(!errs.is_empty());
    insta::assert_snapshot!(rendered);
}

#[test]
fn snapshot_check_use_after_move_in_loop() {
    let src = "\
fn take(own xs: [..]int) -> int {
    return xs.len
}

fn main() {
    mut xs := [..]int{}
    xs.push(1)
    for _ in 0..3 {
        _ := take(own xs)
    }
}
";
    let (_, errs, rendered) = check_src(src);
    assert!(!errs.is_empty());
    insta::assert_snapshot!(rendered);
}

#[test]
fn snapshot_check_move_out_of_borrowed_param() {
    let src = "\
fn consume(own xs: [..]int) -> int {
    return xs.len
}

fn bad(xs: [..]int) -> int {
    return consume(own xs)
}
";
    let (_, errs, rendered) = check_src(src);
    assert!(!errs.is_empty());
    insta::assert_snapshot!(rendered);
}

#[test]
fn snapshot_check_move_out_of_borrowed_binding() {
    let src = "\
fn consume(own xs: [..]int) -> int {
    return xs.len
}

fn main() {
    mut xs := [..]int{}
    xs.push(1)
    with b := xs {
        _ := consume(own b)
    }
}
";
    let (_, errs, rendered) = check_src(src);
    assert!(!errs.is_empty());
    insta::assert_snapshot!(rendered);
}

#[test]
fn snapshot_check_move_out_of_field() {
    let src = "\
struct Boxed {
    xs: [..]int
}

fn consume(own xs: [..]int) -> int {
    return xs.len
}

fn main() {
    b := Boxed{xs: [..]int{}}
    _ := consume(own b.xs)
}
";
    let (_, errs, rendered) = check_src(src);
    assert!(!errs.is_empty());
    insta::assert_snapshot!(rendered);
}

#[test]
fn snapshot_check_move_while_loaned() {
    let src = "\
fn consume(own xs: [..]int) -> int {
    return xs.len
}

fn main() {
    mut xs := [..]int{}
    xs.push(1)
    v := xs[0..1]
    _ := consume(own xs)
    _ := v[0]
}
";
    let (_, errs, rendered) = check_src(src);
    assert!(!errs.is_empty());
    insta::assert_snapshot!(rendered);
}

#[test]
fn snapshot_check_call_alias_mut_and_read() {
    let src = "\
fn f(mut a: [..]int, b: []int) -> int {
    a.push(1)
    return b[0]
}

fn main() {
    mut xs := [..]int{}
    xs.push(42)
    _ := f(mut xs, xs)
}
";
    let (_, errs, rendered) = check_src(src);
    assert!(!errs.is_empty());
    insta::assert_snapshot!(rendered);
}

#[test]
fn snapshot_check_call_alias_mut_self_and_field() {
    let src = "\
struct S {
    xs: [..]int
}

impl S {
    fn grow(mut self, b: []int) -> int {
        self.xs.push(1)
        return b[0]
    }
}

fn main() {
    mut s := S{xs: [..]int{}}
    s.xs.push(7)
    _ := s.grow(s.xs)
}
";
    let (_, errs, rendered) = check_src(src);
    assert!(!errs.is_empty());
    insta::assert_snapshot!(rendered);
}

#[test]
fn snapshot_check_call_alias_mut_and_mut() {
    let src = "\
fn swap_int(mut a: int, mut b: int) {
    t := a
    a = b
    b = t
}

fn main() {
    mut x := 1
    swap_int(mut x, mut x)
}
";
    let (_, errs, rendered) = check_src(src);
    assert!(!errs.is_empty());
    insta::assert_snapshot!(rendered);
}

#[test]
fn snapshot_check_call_alias_same_index() {
    let src = "\
fn swap_int(mut a: int, mut b: int) {
    t := a
    a = b
    b = t
}

fn bad(mut a: [4]int, i: int) {
    if i >= 0 && i < 4 {
        swap_int(mut a[i], mut a[i])
    }
}
";
    let (_, errs, rendered) = check_src(src);
    assert!(!errs.is_empty());
    insta::assert_snapshot!(rendered);
}

#[test]
fn snapshot_check_active_view_loan_still_used() {
    let src = "\
fn main() {
    mut xs := [..]int{}
    xs.push(1)
    xs.push(2)
    v := xs[0..2]
    xs.push(3)
    _ := v[0]
}
";
    let (_, errs, rendered) = check_src(src);
    assert!(!errs.is_empty());
    insta::assert_snapshot!(rendered);
}

#[test]
fn snapshot_check_inline_closure_loan() {
    let src = "\
fn mutate(mut a: [..]int) -> int {
    a.push(20)
    return a.len
}

fn combine(f: fn() -> int, n: int) -> int {
    return f() + n
}

fn main() {
    mut xs := [..]int{}
    xs.push(10)
    _ := combine(() => xs.len, mutate(mut xs))
}
";
    let (_, errs, rendered) = check_src(src);
    assert!(!errs.is_empty());
    insta::assert_snapshot!(rendered);
}

#[test]
fn snapshot_check_with_mut_loan_conflict() {
    let src = "\
fn main() {
    mut a := [1, 2, 3]
    with mut x := a[0] {
        x = 9
        _ := a[0]
    }
}
";
    let (_, errs, rendered) = check_src(src);
    assert!(!errs.is_empty());
    insta::assert_snapshot!(rendered);
}

#[test]
fn snapshot_check_return_local_view() {
    let src = "\
fn bad() -> []int {
    a := [1, 2, 3]
    return a[0..2]
}
";
    let (_, errs, rendered) = check_src(src);
    assert!(!errs.is_empty());
    insta::assert_snapshot!(rendered);
}

#[test]
fn snapshot_check_view_struct_outside_with() {
    let src = "\
struct Reader {
    buf: []int
    pos: int
}

fn bad_return(data: []int) -> Reader {
    return Reader{buf: data, pos: 0}
}

fn bad_local(data: []int) -> int {
    r := Reader{buf: data, pos: 0}
    return r.pos
}
";
    let (_, errs, rendered) = check_src(src);
    assert!(!errs.is_empty());
    insta::assert_snapshot!(rendered);
}

#[test]
fn snapshot_check_escape_borrowing_closure() {
    let src = "\
fn bad() -> fn() -> int {
    x := 10
    return () => x + 1
}
";
    let (_, errs, rendered) = check_src(src);
    assert!(!errs.is_empty());
    insta::assert_snapshot!(rendered);
}

#[test]
fn snapshot_check_escape_view_into_mut_param() {
    let src = "\
fn bad(mut out: []int) {
    mut local := [1, 2, 3]
    out = local[0..2]
}
";
    let (_, errs, rendered) = check_src(src);
    assert!(!errs.is_empty());
    insta::assert_snapshot!(rendered);
}

// spec: CNT-05
#[test]
fn snapshot_check_impure_ghost() {
    let src = "\
fn bump(mut x: int) -> int {
    x += 1
    return x
}

fn bad() -> int {
    mut x := 0
    ghost_v := bump(mut x)
    assert(ghost_v > 0)
    return x
}
";
    let (_, errs, rendered) = check_src(src);
    assert!(!errs.is_empty());
    insta::assert_snapshot!(rendered);
}

// spec: TYP-22, TYP-18
#[test]
fn struct_holding_list_in_option_in_array_is_move_everywhere() {
    // 1. Sema rejects passing `Bag` without `own` (proves sema sees `Bag` as non-copy).
    let missing_own_src = "\
struct Bag {
    items: [2]Option[[..]int]
}

fn take(own b: Bag) {
    _ := b
}

fn main() {
    b := Bag{}
    take(b)
}
";
    let sema_err = proto_sema::check(missing_own_src);
    assert!(
        sema_err.errors.iter().any(|e| e
            .message
            .contains("takes ownership of `b`, so mark it `own`")),
        "expected sema missing-`own` error for Bag, got: {:?}",
        sema_err.errors
    );
    assert!(
        !sema_err.module.structs[0].is_copy,
        "HirStruct.is_copy must be false for Bag"
    );

    // 2. Valid move + use-after-move: verify HIR, MIR (`MirStruct.is_copy`, `mir.is_copy_type`,
    //    `Operand::Move` emitted by lowering), and `proto-check` (rejects use after move).
    let use_after_move_src = "\
struct Bag {
    items: [2]Option[[..]int]
}

fn take(own b: Bag) {
    _ := b
}

fn main() {
    b := Bag{}
    take(own b)
    take(own b)
}
";
    let sema = proto_sema::check(use_after_move_src);
    assert!(sema.errors.is_empty(), "sema errors: {:?}", sema.errors);
    assert!(!sema.module.structs[0].is_copy);
    assert!(!proto_sema::is_copy_type(
        &proto_sema::Type::Struct(sema.module.structs[0].id),
        &sema.module.structs,
        &sema.module.enums,
        &sema.module.distincts,
    ));

    let mut mir = proto_mir::lower("bag.pk", use_after_move_src, &sema.module);
    assert!(!mir.structs[0].is_copy, "MirStruct.is_copy must be false");
    assert!(
        !mir.is_copy_type(&proto_mir::MirType::Struct(mir.structs[0].id)),
        "MirModule::is_copy_type must be false for Bag"
    );

    let main_fn = mir
        .functions
        .iter()
        .find(|f| f.name == "main")
        .expect("main fn");
    let has_move_arg = main_fn.blocks.iter().any(|bb| {
        bb.stmts.iter().any(|stmt| {
            matches!(
                stmt,
                proto_mir::MirStmt::Call { args, .. }
                    if args.iter().any(|a| matches!(a, proto_mir::Operand::Move(_)))
            )
        })
    });
    assert!(has_move_arg, "MIR lowering must emit Operand::Move for Bag");

    let errs = check_module(use_after_move_src, &mut mir);
    assert!(
        errs.iter()
            .any(|e| e.message.contains("use of moved value `b`")),
        "proto-check must reject use-after-move for Bag, got: {errs:?}"
    );
}
