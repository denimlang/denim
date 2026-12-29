//! Ownership, move, view/loan, aliasing, ghost, and diagnostic snapshot tests for `denim-check`.

use denim_mir::{CheckKind, MirStmt};

use crate::{CheckFix, check_module, render_errors};

fn check_src(src: &str) -> (denim_mir::MirModule, Vec<crate::CheckError>, String) {
    let sema = denim_sema::check(src);
    assert!(
        sema.errors.is_empty(),
        "unexpected sema errors:\n{}",
        denim_sema::render_errors("test.den", src, &sema.errors)
    );
    let mut mir = denim_mir::lower("test.den", src, &sema.module);
    let errs = check_module(src, &mut mir);
    let rendered = render_errors("test.den", src, &errs);
    (mir, errs, rendered)
}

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

#[test]
fn allows_readonly_view_struct_in_local_and_param_return_and_rejects_local_borrow() {
    let src = "\
struct Reader {
    buf: []int
    pos: int
}

fn ok_return(data: []int) -> Reader {
    return Reader{buf: data, pos: 0}
}

fn ok_local(data: []int) -> int {
    r := Reader{buf: data, pos: 0}
    return r.pos
}

fn bad_return() -> Reader {
    local := [1, 2, 3]
    return Reader{buf: local[..], pos: 0}
}
";
    let (_, errs, rendered) = check_src(src);
    assert_eq!(
        errs.len(),
        1,
        "expected 1 local borrow escape error, got:\n{rendered}"
    );
    assert!(
        rendered.contains("cannot return") && rendered.contains("local"),
        "got:\n{rendered}"
    );
}

#[test]
fn allows_view_struct_in_with_and_returned_param_view() {
    let src = "\
struct Parser {
    text: []u8
    pos: int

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
    return Boxed{cb: own f}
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

    let (_, cert) = denim_prove::prove_module_with_cert(&mut mir);
    let report = denim_certify::certify_module(&mut mir, &cert);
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

    assert_eq!(
        proved_chk08,
        vec![true],
        "i != j guard must prove distinct-index check"
    );
    assert_eq!(
        unproved_chk08,
        vec![false],
        "missing i != j guard must leave distinct-index check at runtime"
    );
}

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
    let f = mir.functions.iter().find(|f| f.name == "f").unwrap();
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
    let (_, cert) = denim_prove::prove_module_with_cert(&mut mir);
    let report = denim_certify::certify_module(&mut mir, &cert);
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
    xs: [..][..]int
}

fn consume(own xs: [..]int) -> int {
    return xs.len
}

fn main() {
    b := Boxed{xs: [..][..]int{[..]int{1, 2}}}
    _ := consume(own b.xs[0])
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
    let sema_err = denim_sema::check(missing_own_src);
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
    //    `Operand::Move` emitted by lowering), and `denim-check` (rejects use after move).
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
    let sema = denim_sema::check(use_after_move_src);
    assert!(sema.errors.is_empty(), "sema errors: {:?}", sema.errors);
    assert!(!sema.module.structs[0].is_copy);
    assert!(!denim_sema::is_copy_type(
        &denim_sema::Type::Struct(sema.module.structs[0].id),
        &sema.module.structs,
        &sema.module.enums,
        &sema.module.distincts,
    ));

    let mut mir = denim_mir::lower("bag.den", use_after_move_src, &sema.module);
    assert!(!mir.structs[0].is_copy, "MirStruct.is_copy must be false");
    assert!(
        !mir.is_copy_type(&denim_mir::MirType::Struct(mir.structs[0].id)),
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
                denim_mir::MirStmt::Call { args, .. }
                    if args.iter().any(|a| matches!(a, denim_mir::Operand::Move(_)))
            )
        })
    });
    assert!(has_move_arg, "MIR lowering must emit Operand::Move for Bag");

    let errs = check_module(use_after_move_src, &mut mir);
    assert!(
        errs.iter()
            .any(|e| e.message.contains("use of moved value `b`")),
        "denim-check must reject use-after-move for Bag, got: {errs:?}"
    );
}

#[test]
fn r11_part1_decl_depth_and_temp_view() {
    // 1. Rebinding a `mut` view after another owning local compiles cleanly, while
    //    borrowing a statement temporary (`v := list(1, 2)[..]`) is rejected.
    let valid_rebind = "\
fn main() {
    mut xs := [..]int{1}
    mut v := xs[..]
    mut ys := [..]int{2}
    v = ys[..]
    _ := v[0]
}
";
    let (mir_ok, errs_ok, rendered_ok) = check_src(valid_rebind);
    assert!(
        errs_ok.is_empty(),
        "expected valid rebind, got:\n{rendered_ok}"
    );
    let main_fn = mir_ok
        .functions
        .iter()
        .find(|f| f.name == "main")
        .expect("main");
    let depth_of = |name: &str| -> u32 {
        main_fn
            .locals
            .iter()
            .find(|l| !l.is_temp && l.name == name)
            .expect(name)
            .decl_depth
    };
    assert_eq!(depth_of("xs"), 1);
    assert_eq!(depth_of("v"), 2);
    assert_eq!(depth_of("ys"), 2);

    let temp_view = "\
fn main() {
    v := [..]int{1, 2}[..]
    _ := v[0]
}
";
    let (_, errs_tv, rendered_tv) = check_src(temp_view);
    assert!(!errs_tv.is_empty(), "expected temp view error");
    assert!(
        rendered_tv.contains("cannot hold a view of a temporary value"),
        "unexpected temp view message:\n{rendered_tv}"
    );
}

#[test]
fn r11_part1_probes_p4_p4b_p4c_p4d_option_and_defer() {
    let p4 = "\
fn main() {
    mut f := () => 0
    defer { print(\"{f()}\") }
    xs := [..]int{99}
    f = () => xs[0]
}
";
    let (_, e4, r4) = check_src(p4);
    assert!(!e4.is_empty(), "p4 must be rejected");
    assert!(
        r4.contains("borrowing closure cannot escape into outer variable `f`") && r4.contains("xs"),
        "unexpected p4 message:\n{r4}"
    );

    let p4b = "\
struct S { x: int }
fn main() {
    mut f := () => 0
    defer { print(\"{f()}\") }
    r := ref S{ x: 7 }
    f = () => r.x
}
";
    let (_, e4b, r4b) = check_src(p4b);
    assert!(!e4b.is_empty(), "p4b must be rejected");
    assert!(
        r4b.contains("borrowing closure cannot escape into outer variable `f`")
            && r4b.contains("r"),
        "unexpected p4b message:\n{r4b}"
    );

    let p4c = "\
fn main() {
    mut f := () => 0
    defer { print(\"{f()}\") }
    xs := [..]int{5, 6, 7}
    v := xs[0..3]
    f = () => v[2]
}
";
    let (_, e4c, r4c) = check_src(p4c);
    assert!(!e4c.is_empty(), "p4c must be rejected");
    assert!(
        r4c.contains("borrowing closure cannot escape into outer variable `f`")
            && r4c.contains("v"),
        "unexpected p4c message:\n{r4c}"
    );

    let p4d = "\
fn main() {
    mut n := 0
    defer { print(\"{n}\") }
    s := \"{12345}\"
    f := () => s.len
    n = f()
}
";
    let (_, e4d, r4d) = check_src(p4d);
    assert!(e4d.is_empty(), "p4d must pass, got:\n{r4d}");

    // 3. Rule 2 rejects borrowing closure in `Option[fn()]`, while `Option[[]int]` stays allowed.
    let opt_closure = "\
fn bad(k: int) -> int {
    f := (x: int) => x + k
    mut opt := Some(own f)
    _ := opt
    return 0
}
";
    let (_, e_opt, r_opt) = check_src(opt_closure);
    assert!(!e_opt.is_empty(), "Option[borrowing closure] must fail");
    assert!(
        r_opt.contains("cannot store a borrowing closure"),
        "unexpected Option[fn] error:\n{r_opt}"
    );

    // 4. `defer` block mutating an outer closure with a `defer`-local is rejected.
    let defer_mut = "\
fn main() {
    mut f := () => 0
    defer {
        xs := [..]int{1}
        f = () => xs[0]
    }
    _ := f()
}
";
    let (_, e_def, r_def) = check_src(defer_mut);
    assert!(!e_def.is_empty(), "defer-local escape must fail");
    assert!(
        r_def.contains("borrowing closure cannot escape into outer variable `f`"),
        "unexpected defer escape error:\n{r_def}"
    );
}

fn mir_local(
    id: usize,
    name: &str,
    ty: denim_mir::MirType,
    is_param: bool,
    decl_depth: u32,
) -> denim_mir::MirLocal {
    denim_mir::MirLocal {
        id: denim_mir::MirLocalId(id),
        name: name.to_string(),
        ty,
        is_param,
        is_temp: false,
        is_mut: false,
        mode: denim_mir::ParamMode::Read,
        is_ghost: false,
        is_with_loan: false,
        is_borrowed: false,
        decl_depth,
        source_expr: None,
        elem_rule: None,
        decl_span: denim_mir::Span::new(0, 0),
        decl_line: 1,
    }
}

fn wrap_single_fn_mir(func: denim_mir::MirFn) -> denim_mir::MirModule {
    denim_mir::MirModule {
        file_name: "raw.den".to_string(),
        source: String::new(),
        source_files: Vec::new(),
        structs: Vec::new(),
        enums: vec![denim_mir::MirEnum {
            id: denim_mir::EnumId(0),
            pkg: None,
            name: "AllocError".to_string(),
            is_generic_template: false,
            c_name: None,
            variants: vec![denim_mir::MirEnumVariant {
                name: "OutOfMemory".to_string(),
                fields: Vec::new(),
            }],
            is_error_set: false,
            is_copy: true,
            needs_drop: false,
            eq_fn: None,
            drop_fn: None,
            declares_drop: false,
            clone_fn: None,
            try_clone_fn: None,
        }],
        distincts: Vec::new(),
        consts: Vec::new(),
        globals: Vec::new(),
        functions: vec![func],
        tests: Vec::new(),
        entry_fn: None,
        test_harness: false,
        pin_64_bit: false,
        unsafe_sites: Vec::new(),
        c_bindings: Default::default(),
        exposure: Default::default(),
    }
}

fn build_raw_clone_in_mir(
    src_ty: denim_mir::MirType,
    structs: Vec<denim_mir::MirStruct>,
    is_try: bool,
) -> denim_mir::MirModule {
    use denim_mir::{
        BasicBlock, BlockId, EnumId, FnId, MirFn, MirLocalId, MirStmt, MirType, Operand, ParamMode,
        Place, Rvalue, Span, Terminator,
    };

    let (src_id, out_id) = (MirLocalId(0), MirLocalId(1));
    let out_ty = if is_try {
        MirType::Result {
            ok: Box::new(src_ty.clone()),
            err: Box::new(MirType::Enum(EnumId(0))),
        }
    } else {
        src_ty.clone()
    };
    let clone_rv = if is_try {
        Rvalue::TryCloneIn {
            place: Place::local(src_id, src_ty.clone()),
            ty: src_ty.clone(),
            err_enum: EnumId(0),
        }
    } else {
        Rvalue::CloneIn {
            place: Place::local(src_id, src_ty.clone()),
            ty: src_ty.clone(),
        }
    };
    let func = MirFn {
        id: FnId(0),
        vis_pub: false,
        pkg: None,
        name: "copy_raw".to_string(),
        owner: None,
        type_params: Vec::new(),
        is_generic_template: false,
        c_name: None,
        instantiated_from: None,
        params: vec![src_id],
        param_modes: vec![ParamMode::Read],
        param_enters_type_param: vec![false],
        return_type: out_ty.clone(),
        returns_type_param: false,
        has_declared_return_rule: false,
        return_elem_rule: None,
        is_std: false,
        int_width: denim_sema::IntWidth::Portable32Or64,
        is_test: false,
        locals: vec![
            mir_local(0, "x", src_ty, true, 0),
            mir_local(1, "out", out_ty.clone(), false, 1),
        ],
        blocks: vec![BasicBlock {
            id: BlockId(0),
            stmts: vec![MirStmt::Assign {
                place: Place::local(out_id, out_ty.clone()),
                rvalue: Box::new(clone_rv),
                span: Span::new(0, 10),
                line: 2,
            }],
            terminator: Terminator::Return(Some(Operand::Move(Place::local(out_id, out_ty)))),
            term_line: 3,
            term_span: Span::new(0, 10),
            alloc_holder: None,
            in_alloc_none: false,
        }],
        is_closure: false,
        is_own_closure: false,
        closure_captures: Vec::new(),
        is_global_init: false,
        rule_check_struct: None,
        rule_check_elem: None,
        rule_check_coll: None,
        test_assert_regions: Vec::new(),
        entry_assume_regions: Vec::new(),
        entry_facts: Vec::new(),
        written_reqs: Vec::new(),
        span: Span::new(0, 10),
        decl_line: 1,
    };
    let mut mir = wrap_single_fn_mir(func);
    mir.structs = structs;
    mir
}

#[test]
fn rejects_raw_mir_clone_in_weak_without_sema() {
    use denim_mir::{MirField, MirStruct, MirType};
    use denim_sema::{IntKind, StructId};

    let src = "fn copy_raw() {}\n\n\n";
    let int_ty = MirType::Int(IntKind::Int);
    let weak_int = MirType::Weak {
        inner: Box::new(int_ty.clone()),
    };

    // 1. Direct `weak` in raw MIR `CloneIn` is rejected by `denim-check` alone.
    let mut mir_direct = build_raw_clone_in_mir(weak_int.clone(), Vec::new(), false);
    let errs_direct = check_module(src, &mut mir_direct);
    assert!(
        errs_direct.iter().any(|e| e.message.contains("weak")),
        "expected `weak` heap-copy error from `denim-check`, got: {errs_direct:?}"
    );

    let mk_struct = |name: &str, fields: Vec<MirField>| MirStruct {
        id: StructId(0),
        pkg: None,
        name: name.to_string(),
        is_generic_template: false,
        c_name: None,
        fields,
        is_copy: false,
        needs_drop: true,
        is_resource: false,
        rule_check_fn: None,
        rules: Vec::new(),
        ruled_fields: Vec::new(),
        cross_ruled_fields: Vec::new(),
        eq_fn: None,
        drop_fn: None,
        declares_drop: false,
        clone_fn: None,
        try_clone_fn: None,
    };

    let mk_field = |name: &str, ty: MirType| MirField {
        name: name.to_string(),
        ty,
        elem_rule: None,
        enters_type_param: false,
    };

    // 2. Nested `weak` inside `[..]Holder` in raw MIR `TryCloneIn` is rejected.
    let holder = mk_struct("Holder", vec![mk_field("w", weak_int)]);
    let list_holder = MirType::List {
        elem: Box::new(MirType::Struct(StructId(0))),
    };
    let mut mir_nested = build_raw_clone_in_mir(list_holder, vec![holder], true);
    let errs_nested = check_module(src, &mut mir_nested);
    assert!(
        errs_nested.iter().any(|e| e.message.contains("weak")),
        "expected nested `weak` heap-copy error from `denim-check`, got: {errs_nested:?}"
    );

    // 3. Recursive `ref Node` holding `Lock[Option[weak Node]]` in raw MIR `CloneIn` is rejected.
    let node = mk_struct(
        "Node",
        vec![
            mk_field(
                "kids",
                MirType::List {
                    elem: Box::new(MirType::Ref {
                        inner: Box::new(MirType::Struct(StructId(0))),
                    }),
                },
            ),
            mk_field(
                "parent",
                MirType::Lock {
                    inner: Box::new(MirType::Option(Box::new(MirType::Weak {
                        inner: Box::new(MirType::Struct(StructId(0))),
                    }))),
                },
            ),
        ],
    );
    let ref_node = MirType::Ref {
        inner: Box::new(MirType::Struct(StructId(0))),
    };
    let mut mir_rec = build_raw_clone_in_mir(ref_node, vec![node], false);
    let errs_rec = check_module(src, &mut mir_rec);
    assert!(
        errs_rec.iter().any(|e| e.message.contains("weak")),
        "expected recursive `ref`/`weak` heap-copy error from `denim-check`, got: {errs_rec:?}"
    );

    // 4. Positive controls: `ref Clean` (no `weak`) and `string` pass `denim-check`.
    let clean = mk_struct(
        "Clean",
        vec![mk_field(
            "xs",
            MirType::List {
                elem: Box::new(int_ty),
            },
        )],
    );
    let ref_clean = MirType::Ref {
        inner: Box::new(MirType::Struct(StructId(0))),
    };
    let mut mir_ok_ref = build_raw_clone_in_mir(ref_clean, vec![clean], false);
    let errs_ok_ref = check_module(src, &mut mir_ok_ref);
    assert!(
        errs_ok_ref.is_empty(),
        "expected `ref Clean` heap copy to pass, got: {errs_ok_ref:?}"
    );

    let mut mir_ok_str = build_raw_clone_in_mir(MirType::String, Vec::new(), true);
    let errs_ok_str = check_module(src, &mut mir_ok_str);
    assert!(
        errs_ok_str.is_empty(),
        "expected `string` try heap copy to pass, got: {errs_ok_str:?}"
    );
}

#[test]
fn rejects_copied_option_view_escape_and_keeps_borrow() {
    // 1. Probe: returning `o.clone()` where `o: Option[[]int]` borrows local `ys`.
    let clone_ret = "\
fn f() -> Option[[]int] {
    ys := [..]int{1, 2, 3}
    o := Some(ys[..])
    return o.clone()
}
";
    let (_, errs, rendered) = check_src(clone_ret);
    assert!(!errs.is_empty(), "expected clone return escape error");
    assert!(
        rendered.contains("a copy of an `Option` holding a view still borrows local `ys`")
            && matches!(
                errs[0].check_fix,
                Some(crate::CheckFix::CopyViewEscape {
                    site: crate::CopyViewSite::Return,
                    clone_in: false,
                    ..
                })
            ),
        "unexpected error:\n{rendered}"
    );

    // 2. Probe: returning `o.clone_in(mem.heap)` where `o: Option[[]int]` borrows local `ys`.
    let clone_in_ret = "\
use std.mem
fn f() -> Option[[]int] {
    ys := [..]int{1, 2, 3}
    o := Some(ys[..])
    return o.clone_in(mem.heap)
}
";
    let (_, errs2, rendered2) = check_src(clone_in_ret);
    assert!(!errs2.is_empty(), "expected clone_in return escape error");
    assert!(
        rendered2.contains("a copy of an `Option` holding a view still borrows local `ys`")
            && matches!(
                errs2[0].check_fix,
                Some(crate::CheckFix::CopyViewEscape {
                    site: crate::CopyViewSite::Return,
                    clone_in: true,
                    ..
                })
            ),
        "unexpected error:\n{rendered2}"
    );

    // 3. Local-binding indirection (`c := o.clone(); return c`) and array-backed `Option[[]int]`.
    let indirect_and_array = "\
fn via_local() -> Option[[]int] {
    ys := [..]int{1, 2, 3}
    o := Some(ys[..])
    c := o.clone()
    return c
}
fn from_array() -> Option[[]int] {
    arr := [1, 2, 3]
    o := Some(arr[..])
    return o.clone()
}
";
    let (_, errs3, rendered3) = check_src(indirect_and_array);
    assert!(
        errs3.len() >= 2
            && rendered3.contains("a copy of an `Option` holding a view still borrows local `ys`")
            && rendered3.contains("a copy of an `Option` holding a view still borrows local `arr`")
            && errs3
                .iter()
                .all(|e| matches!(e.check_fix, Some(crate::CheckFix::CopyViewEscape { .. }))),
        "expected indirect/array copy escape errors, got:\n{rendered3}"
    );
}

#[test]
fn copied_option_view_keeps_same_scope_borrow_and_allows_local_and_top_copy() {
    // 1. Same-scope list mutation while a copied `Option[[]int]` is still live is rejected.
    let same_scope_mut = "\
fn main() {
    mut ys := [..]int{1, 2, 3}
    o := Some(ys[..])
    c := o.clone()
    ys.push(4)
    switch c {
    case Some(v): print(\"{v[0]}\")
    default:
    }
}
";
    let (_, errs4, rendered4) = check_src(same_scope_mut);
    assert!(
        !errs4.is_empty() && rendered4.contains("cannot mutate `ys` while it is borrowed"),
        "expected borrow conflict on `ys.push(4)`, got:\n{rendered4}"
    );

    // 2. Same-call aliasing with `o.clone()` alongside `mut ys` is rejected.
    let same_call_alias = "\
fn touch(mut xs: [..]int, o: Option[[]int]) {
    xs.push(9)
    switch o {
    case Some(v): print(\"{v[0]}\")
    default:
    }
}
fn main() {
    mut ys := [..]int{1, 2, 3}
    o := Some(ys[..])
    touch(mut ys, o.clone())
}
";
    let (_, errs5, rendered5) = check_src(same_call_alias);
    assert!(
        !errs5.is_empty(),
        "expected same-call aliasing error for `touch(mut ys, o.clone())`, got:\n{rendered5}"
    );

    // 3. Positive controls: local copy in same scope, param-borrowed copy returned,
    //    and top-level view `.clone()` / `.clone_in(mem.heap)` returning `[..]int`.
    let allowed = "\
use std.mem
fn keep_param(xs: []int) -> Option[[]int] {
    o := Some(xs)
    return o.clone()
}
fn copy_top() -> [..]int {
    ys := [..]int{1, 2, 3}
    v := ys[..]
    return v.clone()
}
fn copy_top_heap() -> [..]int {
    ys := [..]int{1, 2, 3}
    v := ys[..]
    return v.clone_in(mem.heap)
}
fn local_ok() {
    ys := [..]int{1, 2, 3}
    o := Some(ys[..])
    c1 := o.clone()
    c2 := o.clone_in(mem.heap)
    switch c1 {
    case Some(v): print(\"{v[0]}\")
    default:
    }
    switch c2 {
    case Some(v): print(\"{v[1]}\")
    default:
    }
}
";
    let (_, ok_errs, ok_rendered) = check_src(allowed);
    assert!(
        ok_errs.is_empty(),
        "expected valid local/param/top-level copies to pass, got:\n{ok_rendered}"
    );
}

fn build_raw_option_view_copy_mir(use_clone_in: bool) -> denim_mir::MirModule {
    use denim_mir::{
        BasicBlock, BlockId, FnId, MirFn, MirLocalId, MirStmt, MirType, Operand, Place, Rvalue,
        Span, Terminator,
    };
    use denim_sema::IntKind;

    let int_ty = MirType::Int(IntKind::Int);
    let list_int = MirType::List {
        elem: Box::new(int_ty.clone()),
    };
    let view_int = MirType::View {
        elem: Box::new(int_ty),
    };
    let opt_view = MirType::Option(Box::new(view_int.clone()));
    let (ys_id, v_id, o_id, c_id) = (MirLocalId(0), MirLocalId(1), MirLocalId(2), MirLocalId(3));
    let copy_rv = if use_clone_in {
        Rvalue::CloneIn {
            place: Place::local(o_id, opt_view.clone()),
            ty: opt_view.clone(),
        }
    } else {
        Rvalue::ValueClone {
            place: Place::local(o_id, opt_view.clone()),
            ty: opt_view.clone(),
        }
    };
    wrap_single_fn_mir(MirFn {
        id: FnId(0),
        vis_pub: false,
        pkg: None,
        name: "raw".to_string(),
        owner: None,
        type_params: Vec::new(),
        is_generic_template: false,
        c_name: None,
        instantiated_from: None,
        params: Vec::new(),
        param_modes: Vec::new(),
        param_enters_type_param: Vec::new(),
        return_type: opt_view.clone(),
        returns_type_param: false,
        has_declared_return_rule: false,
        return_elem_rule: None,
        is_std: false,
        int_width: denim_sema::IntWidth::Portable32Or64,
        is_test: false,
        locals: vec![
            mir_local(0, "ys", list_int.clone(), false, 1),
            mir_local(1, "v", view_int.clone(), false, 2),
            mir_local(2, "o", opt_view.clone(), false, 2),
            mir_local(3, "c", opt_view.clone(), false, 2),
        ],
        blocks: vec![BasicBlock {
            id: BlockId(0),
            stmts: vec![
                MirStmt::Assign {
                    place: Place::local(v_id, view_int.clone()),
                    rvalue: Box::new(Rvalue::ListToView {
                        place: Place::local(ys_id, list_int),
                        elem_ty: MirType::Int(IntKind::Int),
                    }),
                    span: Span::new(0, 5),
                    line: 2,
                },
                MirStmt::Assign {
                    place: Place::local(o_id, opt_view.clone()),
                    rvalue: Box::new(Rvalue::OptionSome(Operand::Copy(Place::local(
                        v_id, view_int,
                    )))),
                    span: Span::new(0, 5),
                    line: 3,
                },
                MirStmt::Assign {
                    place: Place::local(c_id, opt_view.clone()),
                    rvalue: Box::new(copy_rv),
                    span: Span::new(0, 5),
                    line: 4,
                },
            ],
            terminator: Terminator::Return(Some(Operand::Copy(Place::local(c_id, opt_view)))),
            term_line: 4,
            term_span: Span::new(0, 5),
            alloc_holder: None,
            in_alloc_none: false,
        }],
        is_closure: false,
        is_own_closure: false,
        closure_captures: Vec::new(),
        is_global_init: false,
        rule_check_struct: None,
        rule_check_elem: None,
        rule_check_coll: None,
        test_assert_regions: Vec::new(),
        entry_assume_regions: Vec::new(),
        entry_facts: Vec::new(),
        written_reqs: Vec::new(),
        span: Span::new(0, 5),
        decl_line: 1,
    })
}

#[test]
fn rejects_raw_mir_clone_and_clone_in_nested_view_without_sema() {
    let src = "fn raw() {}\n\n\n\n";

    let mut mir_clone = build_raw_option_view_copy_mir(false);
    let errs_clone = check_module(src, &mut mir_clone);
    assert!(
        errs_clone
            .iter()
            .any(|e| e.message.contains("still borrows local `ys`")),
        "expected raw MIR `ValueClone` of `Option[[]int]` to be rejected, got: {errs_clone:?}"
    );

    let mut mir_clone_in = build_raw_option_view_copy_mir(true);
    let errs_clone_in = check_module(src, &mut mir_clone_in);
    assert!(
        errs_clone_in
            .iter()
            .any(|e| e.message.contains("still borrows local `ys`")),
        "expected raw MIR `CloneIn` of `Option[[]int]` to be rejected, got: {errs_clone_in:?}"
    );
}

#[test]
fn own_param_depth_and_view_escapes() {
    let cases = [
        (
            "direct",
            "fn bad(own xs: [..]int) -> []int {\n    return xs[..]\n}\n",
            CheckFix::OwnParamViewReturn,
        ),
        (
            "option",
            "fn bad(own xs: [..]int) -> Option[[]int] {\n    return Some(xs[..])\n}\n",
            CheckFix::OwnParamViewReturn,
        ),
        (
            "field",
            "struct W { xs: [..]int }\nfn bad(own w: W) -> []int {\n    return w.xs[..]\n}\n",
            CheckFix::OwnParamViewReturn,
        ),
        (
            "own_self",
            "struct B {\n    xs: [..]int\n\n    fn bad(own self) -> []int {\n        return self.xs[..]\n    }\n}\n",
            CheckFix::OwnParamViewReturn,
        ),
        (
            "closure_own_param",
            "fn main() {\n    f := (own xs: [..]int) => xs[..]\n    _ := f([..]int{1, 2})\n}\n",
            CheckFix::OwnParamViewReturn,
        ),
        (
            "mut_param_store",
            "struct S { v: []int }\nfn bad(own xs: [..]int, mut out: S) {\n    out = S{ v: xs[..] }\n}\n",
            CheckFix::OwnParamViewStore,
        ),
    ];
    for (name, src, expected_fix) in cases {
        let (mir, errs, rendered) = check_src(src);
        assert!(
            errs.iter().any(|e| e.check_fix == Some(expected_fix)
                && e.message
                    .contains("the parameter is dropped when the function returns")),
            "{name}: expected {expected_fix:?}, got:\n{rendered}"
        );
        let own_param = mir
            .functions
            .iter()
            .flat_map(|f| f.locals.iter())
            .find(|l| l.is_param && l.mode == denim_mir::ParamMode::Own)
            .unwrap_or_else(|| panic!("{name}: missing own param"));
        assert_eq!(own_param.decl_depth, 1, "{name}: own param depth must be 1");
    }

    let ok_src = "\
fn pass(own xs: [..]int, ys: []int) -> [..]int {
    _ := ys
    v := xs[..]
    _ := v[0]
    return xs
}
";
    let (mir_ok, errs_ok, rendered_ok) = check_src(ok_src);
    assert!(
        errs_ok.is_empty(),
        "expected pass to succeed:\n{rendered_ok}"
    );
    let f = mir_ok.functions.iter().find(|f| f.name == "pass").unwrap();
    let xs = f
        .locals
        .iter()
        .find(|l| l.is_param && l.name == "xs")
        .unwrap();
    let ys = f
        .locals
        .iter()
        .find(|l| l.is_param && l.name == "ys")
        .unwrap();
    assert_eq!(xs.decl_depth, 1);
    assert_eq!(ys.decl_depth, 0);
}

#[test]
fn r11_part2_summaries_closures_locks_and_adversarial_cases() {
    let reject_cases = [
        (
            "p2b",
            "use std.mem\nfn main() {\n    mut outer := \"ok\"\n    mut set2 := mut (own s: string) => { outer = s }\n    arena := mem.Arena.new(4096)\n    with Alloc = arena.alloc() { set2(\"{99}\") }\n    print(outer)\n}\n",
            "value cannot leave the arena block",
        ),
        (
            "p6",
            "use std.mem\nstruct Shared { name: Lock[string] }\nfn remember(s: ref Shared, n: int) { s.name.set(\"{n}\") }\nfn main() {\n    sh := ref Shared{ name: Lock.new(\"start\") }\n    arena := mem.Arena.new(4096)\n    with Alloc = arena.alloc() { remember(sh.clone(), 42) }\n    print(sh.name.replace(\"x\"))\n}\n",
            "value cannot leave the arena block",
        ),
        (
            "mutual_recursion_lock",
            "use std.mem\nmut NAME: Lock[string] = Lock.new(\"a\")\nfn a(n: int) { if n > 0 { b(n - 1) } }\nfn b(n: int) { if n == 0 { NAME.set(\"{n}\") } else { a(n - 1) } }\nfn main() {\n    arena := mem.Arena.new(4096)\n    with Alloc = arena.alloc() { a(2) }\n}\n",
            "value cannot leave the arena block",
        ),
        (
            "stored_fn_via_helper",
            "use std.mem\nmut NAME: Lock[string] = Lock.new(\"a\")\nstruct H { cb: fn(int) }\nfn run(h: H) { h.cb(1) }\nfn keep(x: int) { NAME.set(\"{x}\") }\nfn main() {\n    h := H{ cb: keep }\n    arena := mem.Arena.new(4096)\n    with Alloc = arena.alloc() { run(h) }\n}\n",
            "value cannot leave the arena block",
        ),
        (
            "fnref_lock_callback",
            "use std.mem\nmut NAME: Lock[string] = Lock.new(\"a\")\nfn remember(n: int) { NAME.set(\"{n}\") }\nfn apply(n: int, cb: fn(int)) { cb(n) }\nfn main() {\n    arena := mem.Arena.new(4096)\n    with Alloc = arena.alloc() { apply(7, remember) }\n}\n",
            "value cannot leave the arena block",
        ),
        (
            "callee_local_list_view_callback",
            "struct V { v: []int }\nfn with_local(mut cb: mut fn([..]int)) {\n    xs := [..]int{1, 2}\n    cb(xs)\n}\nfn bad(mut outer: V) {\n    mut stash := mut (xs: [..]int) => { outer = V{ v: xs[..] } }\n    with_local(mut stash)\n}\n",
            "callback cannot store a value from `with_local`'s local scope",
        ),
        (
            "two_hop_callee_arena_callback",
            "use std.mem\nfn inner(n: int, mut cb: mut fn(int)) {\n    arena := mem.Arena.new(4096)\n    with Alloc = arena.alloc() { cb(n) }\n}\nfn outer(n: int, mut cb: mut fn(int)) { inner(n, mut cb) }\nfn main() {\n    mut saved := [..]string{\"a\"}\n    mut add := mut (i: int) => { saved.push(\"{i}\") }\n    outer(1, mut add)\n}\n",
            "value cannot leave the arena block in `inner`",
        ),
        (
            "own_closure_returning_view_of_capture",
            "fn bad() -> []int {\n    xs := [..]int{1, 2, 3}\n    f := own () => xs[..]\n    return f()\n}\n",
            "cannot return a view borrowing local `f`",
        ),
        (
            "pick_first_local",
            "fn pick_first(a: []int, b: []int) -> []int {\n    _ := b\n    return a\n}\nfn bad(p: []int) -> []int {\n    local := [1, 2]\n    return pick_first(local[..], p)\n}\n",
            "cannot return a view borrowing local `local`",
        ),
        (
            "captured_closure_mut_arg_callee_arena",
            "use std.mem\nfn run(cb: mut fn()) {\n    arena := mem.Arena.new(4096)\n    with Alloc = arena.alloc() {\n        cb()\n    }\n}\nfn main() {\n    mut saved := [..]string{\"start\"}\n    inner := (mut xs: [..]string) => { xs.push(\"v{1}\") }\n    run(mut () => { inner(mut saved) })\n    print(saved[1])\n}\n",
            "value cannot leave the arena block in `run` (stored into `saved`)",
        ),
        (
            "captured_closure_forwarded_mut_param_caller_has_other_mut_param",
            "use std.mem\nfn run(cb: mut fn(mut [..]string), mut dst: [..]string) {\n    arena := mem.Arena.new(4096)\n    with Alloc = arena.alloc() {\n        cb(mut dst)\n    }\n}\nfn bad(mut unrelated: [..]string) {\n    _ := unrelated\n    mut saved := [..]string{\"start\"}\n    inner := (mut xs: [..]string) => { xs.push(\"v{1}\") }\n    run(mut (mut ys: [..]string) => { inner(mut ys) }, mut saved)\n}\n",
            "value cannot leave the arena block in `run` (stored into `saved`)",
        ),
        (
            "nested_closures_with_captures_no_wrong_capture_index",
            "use std.mem\nfn run(cb: mut fn()) {\n    arena := mem.Arena.new(4096)\n    with Alloc = arena.alloc() {\n        cb()\n    }\n}\nfn main() {\n    mut decoy := [..]string{\"decoy\"}\n    mut saved := [..]string{\"start\"}\n    inner := (mut xs: [..]string) => { xs.push(\"v{1}\") }\n    mut outer := mut () => {\n        _ := decoy.len\n        run(mut () => { inner(mut saved) })\n    }\n    outer()\n}\n",
            "value cannot leave the arena block in `run` (stored into `saved`)",
        ),
        (
            "captured_closure_mut_arg_local_then_outer_assign",
            "use std.mem\nfn main() {\n    mut saved := [..]string{\"start\"}\n    arena := mem.Arena.new(4096)\n    with Alloc = arena.alloc() {\n        mut tmp := [..]string{\"a\"}.clone_in(mem.heap)\n        inner := (mut xs: [..]string) => { xs.push(\"v{1}\") }\n        mut call_inner := mut () => { inner(mut tmp) }\n        call_inner()\n        saved = own tmp\n    }\n    print(saved[1])\n}\n",
            "value cannot leave the arena block",
        ),
    ];
    for (name, src, needle) in reject_cases {
        let (_, errs, rendered) = check_src(src);
        assert!(
            errs.iter().any(|e| e.message.contains(needle)),
            "{name}: expected `{needle}`, got:\n{rendered}"
        );
    }

    let ok_cases = [
        (
            "pick_first_param",
            "fn pick_first(a: []int, b: []int) -> []int {\n    _ := b\n    return a\n}\nfn ok(p: []int) -> []int {\n    local := [1, 2]\n    return pick_first(p, local[..])\n}\n",
        ),
        (
            "copy_out_and_own_closure_clone_in",
            "use std.mem\nfn copy_out(s: string) -> string { return s.clone_in(mem.heap) }\nfn main() {\n    mut saved := \"\"\n    mut keep := [..]string{}\n    arena := mem.Arena.new(4096)\n    with Alloc = arena.alloc() {\n        s := \"{1}\"\n        saved = copy_out(s)\n        f := own () => s.clone_in(mem.heap)\n        keep.push(own f())\n    }\n    _ := saved\n    _ := keep\n}\n",
        ),
        (
            "two_hop_int_callback_and_fnref_noop",
            "use std.mem\nfn inner(n: int, mut cb: mut fn(int)) {\n    arena := mem.Arena.new(4096)\n    with Alloc = arena.alloc() { cb(n) }\n}\nfn outer(n: int, mut cb: mut fn(int)) { inner(n, mut cb) }\nfn noop(x: int) { _ := x }\nfn apply(n: int, cb: fn(int)) { cb(n) }\nfn main() {\n    mut nums := [..]int{}\n    mut push_int := mut (i: int) => { nums.push(i) }\n    outer(1, mut push_int)\n    arena := mem.Arena.new(4096)\n    with Alloc = arena.alloc() { apply(1, noop) }\n}\n",
        ),
        (
            "captured_closure_mut_param_does_not_taint_caller_unrelated_mut_param",
            "use std.mem\nfn run_on_local(cb: mut fn(mut [..]string)) {\n    arena := mem.Arena.new(4096)\n    with Alloc = arena.alloc() {\n        mut local := [..]string{\"a\"}\n        cb(mut local)\n    }\n}\nfn ok_helper(mut unrelated: [..]string) {\n    _ := unrelated\n    inner := (mut xs: [..]string) => { xs.push(\"v{1}\") }\n    run_on_local(mut (mut ys: [..]string) => { inner(mut ys) })\n}\nfn main() {\n    mut keep := [..]string{\"x\"}\n    arena := mem.Arena.new(4096)\n    with Alloc = arena.alloc() {\n        ok_helper(mut keep)\n    }\n    print(keep[0])\n}\n",
        ),
    ];
    for (name, src) in ok_cases {
        let (_, errs, rendered) = check_src(src);
        assert!(errs.is_empty(), "{name}: expected pass, got:\n{rendered}");
    }
}

fn check_src_with_str_view(src: &str) -> (denim_mir::MirModule, Vec<crate::CheckError>, String) {
    let sema = denim_sema::check(src);
    assert!(
        sema.errors.is_empty(),
        "unexpected sema errors:\n{}",
        denim_sema::render_errors("test.den", src, &sema.errors)
    );
    let mut mir = denim_mir::lower("test.den", src, &sema.module);
    let helper_id = mir
        .functions
        .iter()
        .position(|f| f.name == "__str_view")
        .expect("test must define fn __str_view(s: string) -> string");
    for func in &mut mir.functions {
        for bb in &mut func.blocks {
            for stmt in &mut bb.stmts {
                if let denim_mir::MirStmt::Call {
                    dest: Some(d),
                    callee,
                    args,
                    span,
                    line,
                    ..
                } = stmt
                    && callee.0 == helper_id
                    && let Some(
                        denim_mir::Operand::Copy(p)
                        | denim_mir::Operand::Move(p)
                        | denim_mir::Operand::AddrOf(p),
                    ) = args.first()
                {
                    *stmt = denim_mir::MirStmt::Assign {
                        place: d.clone(),
                        rvalue: Box::new(denim_mir::Rvalue::Slice {
                            place: p.clone(),
                            start: denim_mir::Operand::ConstInt(0, denim_sema::IntKind::Int),
                            end: denim_mir::Operand::ConstInt(1, denim_sema::IntKind::Int),
                            inclusive: false,
                            container: denim_mir::IndexContainer::List,
                            elem_ty: denim_mir::MirType::Int(denim_sema::IntKind::U8),
                        }),
                        span: *span,
                        line: *line,
                    };
                }
            }
        }
    }
    let errs = check_module(src, &mut mir);
    let rendered = render_errors("test.den", src, &errs);
    (mir, errs, rendered)
}

#[test]
fn summaries_carry_views_through_own_params_and_owned_slot_handles() {
    let reject_cases = [
        (
            "store_in_ref",
            "fn __str_view(s: string) -> string { return s.clone() }\nfn store_ref(own s: string) -> ref string { return ref s }\nfn main() {\n    text := \"hello\"\n    v := __str_view(text)\n    _ := store_ref(own v)\n}\n",
            "cannot pass a view to `store_ref`",
        ),
        (
            "store_in_ref_transitive",
            "fn __str_view(s: string) -> string { return s.clone() }\nfn store_ref(own s: string) -> ref string { return ref s }\nfn wrap(own s: string) -> ref string { return store_ref(own s) }\nfn main() {\n    text := \"hello\"\n    v := __str_view(text)\n    _ := wrap(own v)\n}\n",
            "cannot pass a view to `wrap`",
        ),
        (
            "store_in_lock",
            "fn __str_view(s: string) -> string { return s.clone() }\nmut G: Lock[string] = Lock.new(\"a\")\nfn store_lock(own s: string) { G.set(own s) }\nfn main() {\n    text := \"hello\"\n    v := __str_view(text)\n    store_lock(own v)\n}\n",
            "cannot pass a view to `store_lock`",
        ),
        (
            "set_name_on_make_mut_handle",
            "fn __str_view(s: string) -> string { return s.clone() }\nstruct User { name: string }\nfn set_name(mut u: User, own name: string) { u.name = own name }\nfn main() {\n    text := \"hello\"\n    mut r := ref User{ name: \"init\" }\n    v := __str_view(text)\n    with mut h := r.make_mut() {\n        set_name(mut h, own v)\n    }\n}\n",
            "cannot store a view in a `ref`, `Lock`, or other owned slot",
        ),
        (
            "set_name_local_locks_source",
            "fn __str_view(s: string) -> string { return s.clone() }\nstruct User { name: string }\nfn set_name(mut u: User, own name: string) { u.name = own name }\nfn main() {\n    mut text := \"hello\"\n    mut u := User{ name: \"init\" }\n    v := __str_view(text)\n    set_name(mut u, own v)\n    text = \"other\"\n    print(u.name)\n}\n",
            "cannot mutate `text` while it is borrowed by `u`",
        ),
        (
            "set_name_local_pairwise_alias",
            "fn __str_view(s: string) -> string { return s.clone() }\nstruct User { name: string }\nfn set_name(mut u: User, own name: string) { u.name = own name }\nfn clash(mut s: string, u: User) {\n    s = \"x\"\n    print(u.name)\n}\nfn main() {\n    mut text := \"hello\"\n    mut u := User{ name: \"init\" }\n    v := __str_view(text)\n    set_name(mut u, own v)\n    clash(mut text, u)\n}\n",
            "cannot both read and mutate `text` in the same call",
        ),
        (
            "list_push_view_locks_source",
            "fn __str_view(s: string) -> string { return s.clone() }\nfn main() {\n    mut text := \"hello\"\n    mut parts := [..]string{}\n    v := __str_view(text)\n    parts.push(own v)\n    text = \"other\"\n    print(parts[0])\n}\n",
            "cannot mutate `text` while it is borrowed by `parts`",
        ),
        (
            "list_push_view_pairwise_alias",
            "fn __str_view(s: string) -> string { return s.clone() }\nfn clash(mut s: string, parts: [..]string) {\n    s = \"x\"\n    print(parts[0])\n}\nfn main() {\n    mut text := \"hello\"\n    mut parts := [..]string{}\n    v := __str_view(text)\n    parts.push(own v)\n    clash(mut text, parts)\n}\n",
            "cannot both read and mutate `text` in the same call",
        ),
        (
            "list_lit_view_pairwise_alias",
            "fn __str_view(s: string) -> string { return s.clone() }\nfn clash(mut s: string, parts: [..]string) {\n    s = \"x\"\n    print(parts[0])\n}\nfn main() {\n    mut text := \"hello\"\n    v := __str_view(text)\n    parts := [..]string{own v}\n    clash(mut text, parts)\n}\n",
            "cannot both read and mutate `text` in the same call",
        ),
        (
            "make_mut_list_push_view_rejected",
            "fn __str_view(s: string) -> string { return s.clone() }\nstruct Bag { items: [..]string }\nfn main() {\n    text := \"hello\"\n    mut r := ref Bag{ items: [..]string{} }\n    v := __str_view(text)\n    with mut h := r.make_mut() {\n        h.items.push(own v)\n    }\n}\n",
            "cannot store a view in a `ref`, `Lock`, or other owned slot",
        ),
        (
            "callback_view_forbidden_rejected",
            "fn __str_view(s: string) -> string { return s.clone() }\nfn store_ref_void(own s: string) { _ := ref s }\nfn apply(cb: fn(own string), own s: string) { cb(own s) }\nfn main() {\n    text := \"hello\"\n    v := __str_view(text)\n    apply(store_ref_void, own v)\n}\n",
            "cannot pass a view to `store_ref_void`",
        ),
    ];
    for (name, src, needle) in reject_cases {
        let (_, errs, rendered) = check_src_with_str_view(src);
        assert!(
            errs.iter().any(|e| e.message.contains(needle)),
            "{name}: expected `{needle}`, got:\n{rendered}"
        );
    }

    let ok_cases = [
        (
            "set_name_local_and_mutate_after_last_use",
            "fn __str_view(s: string) -> string { return s.clone() }\nstruct User { name: string }\nfn set_name(mut u: User, own name: string) { u.name = own name }\nfn main() {\n    mut text := \"hello\"\n    mut u := User{ name: \"init\" }\n    v := __str_view(text)\n    set_name(mut u, own v)\n    print(u.name)\n    text = \"other\"\n    print(text)\n}\n",
        ),
        (
            "list_push_and_lit_view_mutate_after_last_use",
            "fn __str_view(s: string) -> string { return s.clone() }\nfn main() {\n    mut text := \"hello\"\n    mut parts := [..]string{}\n    v := __str_view(text)\n    parts.push(own v)\n    print(parts[0])\n    text = \"other\"\n    print(text)\n}\n",
        ),
        (
            "callback_read_only_allows_view",
            "fn __str_view(s: string) -> string { return s.clone() }\nfn just_read(own s: string) { print(s) }\nfn apply(cb: fn(own string), own s: string) { cb(own s) }\nfn main() {\n    text := \"hello\"\n    v := __str_view(text)\n    apply(just_read, own v)\n}\n",
        ),
    ];
    for (name, src) in ok_cases {
        let (_, errs, rendered) = check_src_with_str_view(src);
        assert!(errs.is_empty(), "{name}: expected pass, got:\n{rendered}");
    }
}

#[test]
fn move_field_out_of_stream_holding_drop_action_struct_rejected() {
    let src = "\
use std.io

struct DropHolder {
    s: io.Output
    tag: string
}

struct Outer {
    h: DropHolder
}

fn direct() -> io.Output {
    h := DropHolder{s: io.stdout(), tag: \"a\"}
    return h.s
}

fn nested() -> io.Output {
    o := Outer{h: DropHolder{s: io.stdout(), tag: \"b\"}}
    return o.h.s
}

fn main() {}
";
    let sema = denim_sema::check(src);
    assert!(
        sema.errors.is_empty(),
        "unexpected sema errors:\n{}",
        denim_sema::render_errors("test.den", src, &sema.errors)
    );
    let mut mir = denim_mir::lower("test.den", src, &sema.module);
    let holder = mir
        .structs
        .iter_mut()
        .find(|s| s.name == "DropHolder")
        .expect("DropHolder struct");
    holder.is_resource = true;
    let errs = check_module(src, &mut mir);
    let rendered = render_errors("test.den", src, &errs);
    assert_eq!(
        errs.len(),
        2,
        "expected both direct and nested drop-action field moves to fail, got:\n{rendered}"
    );
    for err in &errs {
        assert!(
            err.message.contains(
                "cannot move a field out of `DropHolder` because it has its own drop action"
            ),
            "unexpected error:\n{rendered}"
        );
    }
}

#[test]
fn mut_lend_of_rule_field_inserts_check_only_for_mut_rule_fields() {
    let count_struct_inv_checks = |src: &str| -> usize {
        let sema = denim_sema::check(src);
        assert!(
            sema.errors.is_empty(),
            "unexpected sema errors:\n{}",
            denim_sema::render_errors("test.den", src, &sema.errors)
        );
        let mut mir = denim_mir::lower("test.den", src, &sema.module);
        let errs = check_module(src, &mut mir);
        assert!(
            errs.is_empty(),
            "unexpected check errors:\n{}",
            render_errors("test.den", src, &errs)
        );
        let main_fn = &mir.functions[mir.entry_fn.expect("main").0];
        let inline_checks = main_fn
            .blocks
            .iter()
            .flat_map(|b| b.stmts.iter())
            .filter(|s| {
                matches!(
                    s,
                    denim_mir::MirStmt::Check { fact, .. }
                        if matches!(
                            fact.as_ref(),
                            denim_mir::CheckFact::Assert {
                                origin: denim_mir::AssertOrigin::StructInvariant { .. },
                                ..
                            }
                        )
                )
            })
            .count();
        let rule_fn_calls = main_fn
            .blocks
            .iter()
            .flat_map(|b| b.stmts.iter())
            .filter(|s| {
                matches!(
                    s,
                    denim_mir::MirStmt::Call { callee, .. }
                        if mir
                            .functions
                            .get(callee.0)
                            .is_some_and(|f| f.rule_check_struct.is_some())
                )
            })
            .count();
        inline_checks + rule_fn_calls
    };

    let base = "fn ok(xs: []int) -> bool { return xs.len > 0 }\n\
struct Mix {\n\
    items: [..]int\n\
    other: [..]int\n\
    assert(ok(items))\n\
}\n\
fn touch(mut xs: []int) { if xs.len > 0 { xs[0] = 1 } }\n";

    let mut_rule = format!(
        "{base}fn main() {{\n\
    mut m := Mix{{ items: [..]int{{1, 2}}, other: [..]int{{3, 4}} }}\n\
    mut sub := m.items[0..m.items.len]\n\
    touch(mut sub)\n\
    print(\"{{m.items[0]}}\")\n\
}}\n"
    );
    let ro_rule = format!(
        "{base}fn main() {{\n\
    m := Mix{{ items: [..]int{{1, 2}}, other: [..]int{{3, 4}} }}\n\
    sub := m.items[0..m.items.len]\n\
    print(\"{{sub[0]}}\")\n\
}}\n"
    );
    let mut_non_rule = format!(
        "{base}fn main() {{\n\
    mut m := Mix{{ items: [..]int{{1, 2}}, other: [..]int{{3, 4}} }}\n\
    mut sub := m.other[0..m.other.len]\n\
    touch(mut sub)\n\
    print(\"{{m.other[0]}}\")\n\
}}\n"
    );

    assert_eq!(count_struct_inv_checks(&ro_rule), 1);
    assert_eq!(count_struct_inv_checks(&mut_non_rule), 1);
    assert_eq!(count_struct_inv_checks(&mut_rule), 2);
}

#[test]
fn struct_rule_tampered_mir_missing_check_call_rejected() {
    let src = "\
struct Range {
    lo: int
    hi: int >= lo
}
fn read_range(r: Range) -> int {
    return r.hi
}
fn bump(mut r: Range) -> int {
    r.lo = 10
    return read_range(r)
}
";
    let sema = denim_sema::check(src);
    assert!(sema.errors.is_empty(), "sema errors: {:?}", sema.errors);
    let mut ok_mir = denim_mir::lower("struct_tamper.den", src, &sema.module);
    let ok_errs = check_module(src, &mut ok_mir);
    assert!(ok_errs.is_empty(), "valid MIR should pass: {ok_errs:?}");

    let mut tampered = denim_mir::lower("struct_tamper.den", src, &sema.module);
    let rule_fns: std::collections::HashSet<denim_mir::FnId> = tampered
        .functions
        .iter()
        .filter(|f| f.rule_check_struct.is_some())
        .map(|f| f.id)
        .collect();
    assert!(!rule_fns.is_empty(), "expected __check_rule_Range function");
    for f in &mut tampered.functions {
        if f.name == "bump" {
            for bb in &mut f.blocks {
                bb.stmts.retain(
                    |s| !matches!(s, MirStmt::Call { callee, .. } if rule_fns.contains(callee)),
                );
            }
        }
    }
    let bad_errs = check_module(src, &mut tampered);
    assert!(
        bad_errs
            .iter()
            .any(|e| e.message.contains("must reach its rule check")),
        "expected tampered MIR without __check_rule_Range call to be rejected, got: {bad_errs:?}"
    );
}

#[test]
fn elem_rule_tampered_mir_rejected() {
    let strip_asserts = |mir: &mut denim_mir::MirModule| {
        for f in &mut mir.functions {
            for bb in &mut f.blocks {
                bb.stmts.retain(|s| {
                    !matches!(
                        s,
                        MirStmt::Check {
                            kind: CheckKind::Assert,
                            ..
                        }
                    )
                });
            }
        }
    };

    let cases = [
        (
            "direct_elem_write",
            "type Small = u8 in 0..=13\nfn f(mut xs: [..]Small, v: u8) {\n    if xs.len > 0 { xs[0] = v }\n}\n",
        ),
        (
            "list_push",
            "type Small = u8 in 0..=13\nfn f(mut xs: [..]Small, v: u8) {\n    xs.push(v)\n}\n",
        ),
        (
            "for_mut_lend",
            "type Small = u8 in 0..=13\nfn f(mut xs: [..]Small) {\n    for mut x in xs { x = u8(2) }\n}\n",
        ),
        (
            "with_mut_lend",
            "type Small = u8 in 0..=13\nfn f(mut xs: [..]Small) {\n    if xs.len > 0 {\n        with mut x := xs[0] { x = u8(2) }\n    }\n}\n",
        ),
        (
            "mut_arg_lend",
            "type Small = u8 in 0..=13\nfn bump(mut x: u8) { x = u8(2) }\nfn f(mut xs: [..]Small) {\n    if xs.len > 0 { bump(mut xs[0]) }\n}\n",
        ),
    ];

    for (name, src) in cases {
        let sema = denim_sema::check(src);
        assert!(
            sema.errors.is_empty(),
            "{name}: unexpected sema errors:\n{}",
            denim_sema::render_errors("test.den", src, &sema.errors)
        );
        let mut ok_mir = denim_mir::lower("test.den", src, &sema.module);
        let ok_errs = check_module(src, &mut ok_mir);
        assert!(
            ok_errs.is_empty(),
            "{name}: lowered MIR should pass denim-check, got:\n{}",
            render_errors("test.den", src, &ok_errs)
        );

        let mut tampered = denim_mir::lower("test.den", src, &sema.module);
        strip_asserts(&mut tampered);
        let bad_errs = check_module(src, &mut tampered);
        assert!(
            !bad_errs.is_empty(),
            "{name}: denim-check must reject tampered MIR with stripped element rule check"
        );
    }
}

#[test]
fn elem_rule_tampered_mir_missing_check_call_rejected() {
    let src = "\
type Small = u8 in 0..=13
fn f(mut xs: [..]Small, v: u8) {
    if xs.len > 0 { xs[0] = v }
}
";
    let sema = denim_sema::check(src);
    assert!(sema.errors.is_empty(), "sema errors: {:?}", sema.errors);
    let mut ok_mir = denim_mir::lower("elem_tamper.den", src, &sema.module);
    let ok_errs = check_module(src, &mut ok_mir);
    assert!(ok_errs.is_empty(), "valid MIR should pass: {ok_errs:?}");

    let mut tampered = denim_mir::lower("elem_tamper.den", src, &sema.module);
    let rule_fns: std::collections::HashSet<denim_mir::FnId> = tampered
        .functions
        .iter()
        .filter(|f| f.rule_check_elem.is_some())
        .map(|f| f.id)
        .collect();
    assert!(!rule_fns.is_empty(), "expected __check_elem_rule function");
    for f in &mut tampered.functions {
        if f.name == "f" {
            for bb in &mut f.blocks {
                bb.stmts.retain(
                    |s| !matches!(s, MirStmt::Call { callee, .. } if rule_fns.contains(callee)),
                );
            }
        }
    }
    let bad_errs = check_module(src, &mut tampered);
    assert!(
        bad_errs.iter().any(|e| e
            .message
            .contains("element rule check missing for write on line 3")),
        "expected tampered MIR without element-rule check call to name line 3, got: {bad_errs:?}"
    );
}

#[test]
fn elem_rule_tampered_mir_missing_coll_check_call_rejected() {
    let src = "\
type Small = u8 in 0..=13
fn f(mut xs: [..]Small, own raw: [..]u8) {
    xs = own raw
}
";
    let sema = denim_sema::check(src);
    assert!(sema.errors.is_empty(), "sema errors: {:?}", sema.errors);
    let mut ok_mir = denim_mir::lower("coll_tamper.den", src, &sema.module);
    let ok_errs = check_module(src, &mut ok_mir);
    assert!(ok_errs.is_empty(), "valid MIR should pass: {ok_errs:?}");

    let mut tampered = denim_mir::lower("coll_tamper.den", src, &sema.module);
    let coll_fns: std::collections::HashSet<denim_mir::FnId> = tampered
        .functions
        .iter()
        .filter(|f| f.rule_check_coll.is_some())
        .map(|f| f.id)
        .collect();
    assert!(!coll_fns.is_empty(), "expected __check_coll_rule function");
    for f in &mut tampered.functions {
        if f.name == "f" {
            for bb in &mut f.blocks {
                bb.stmts.retain(
                    |s| !matches!(s, MirStmt::Call { callee, .. } if coll_fns.contains(callee)),
                );
            }
        }
    }
    let bad_errs = check_module(src, &mut tampered);
    assert!(
        bad_errs.iter().any(|e| e
            .message
            .contains("element rule check missing for write on line 3")),
        "expected tampered MIR without collection-rule check call to name line 3, got: {bad_errs:?}"
    );
}

#[test]
fn check_fn_tampered_coll_only_checks_first_elem_rejected() {
    let src = "\
type Small = u8 in 0..=13
fn f(mut xs: [..]Small, own raw: [..]u8) {
    xs = own raw
}
";
    let sema = denim_sema::check(src);
    assert!(sema.errors.is_empty(), "sema errors: {:?}", sema.errors);
    let mut ok_mir = denim_mir::lower("coll_only_first.den", src, &sema.module);
    let ok_errs = check_module(src, &mut ok_mir);
    assert!(ok_errs.is_empty(), "valid MIR should pass: {ok_errs:?}");

    let mut tampered = denim_mir::lower("coll_only_first.den", src, &sema.module);
    let coll_fn = tampered
        .functions
        .iter_mut()
        .find(|f| f.rule_check_coll.is_some())
        .expect("expected __check_coll_rule function");
    coll_fn.blocks[2].terminator = denim_mir::Terminator::Goto(denim_mir::BlockId(3));

    let bad_errs = check_module(src, &mut tampered);
    assert!(
        bad_errs.iter().any(|e| e
            .message
            .contains("collection element rule check function body does not match rule")),
        "expected tampered MIR checking only xs[0] to be rejected, got: {bad_errs:?}"
    );
}

#[test]
fn check_fn_tampered_coll_starts_at_one_rejected() {
    let src = "\
type Small = u8 in 0..=13
fn f(mut xs: [..]Small, own raw: [..]u8) {
    xs = own raw
}
";
    let sema = denim_sema::check(src);
    assert!(sema.errors.is_empty(), "sema errors: {:?}", sema.errors);
    let mut tampered = denim_mir::lower("coll_start_one.den", src, &sema.module);
    let coll_fn = tampered
        .functions
        .iter_mut()
        .find(|f| f.rule_check_coll.is_some())
        .expect("expected __check_coll_rule function");
    match &mut coll_fn.blocks[0].stmts[1] {
        MirStmt::Assign { rvalue, .. } => {
            **rvalue =
                denim_mir::Rvalue::Use(denim_mir::Operand::ConstInt(1, denim_mir::IntKind::Int));
        }
        other => panic!("expected idx init assign, got {other:?}"),
    }

    let bad_errs = check_module(src, &mut tampered);
    assert!(
        bad_errs.iter().any(|e| e
            .message
            .contains("collection element rule check function body does not match rule")),
        "expected tampered MIR starting loop at 1 to be rejected, got: {bad_errs:?}"
    );
}

#[test]
fn check_fn_tampered_coll_stops_one_early_rejected() {
    let src = "\
type Small = u8 in 0..=13
fn f(mut xs: [..]Small, own raw: [..]u8) {
    xs = own raw
}
";
    let sema = denim_sema::check(src);
    assert!(sema.errors.is_empty(), "sema errors: {:?}", sema.errors);
    let mut tampered = denim_mir::lower("coll_stop_early.den", src, &sema.module);
    let coll_fn = tampered
        .functions
        .iter_mut()
        .find(|f| f.rule_check_coll.is_some())
        .expect("expected __check_coll_rule function");
    let len_place = match &coll_fn.blocks[0].stmts[0] {
        MirStmt::Assign { place, .. } => place.clone(),
        other => panic!("expected len assign, got {other:?}"),
    };
    let int_ty = denim_mir::MirType::Int(denim_mir::IntKind::Int);
    coll_fn.blocks[0].stmts.insert(
        1,
        MirStmt::Assign {
            place: len_place.clone(),
            rvalue: Box::new(denim_mir::Rvalue::Binary {
                op: denim_mir::BinaryOp::Sub,
                lhs: denim_mir::Operand::Copy(len_place),
                rhs: denim_mir::Operand::ConstInt(1, denim_mir::IntKind::Int),
                operand_ty: int_ty.clone(),
                result_ty: int_ty,
            }),
            span: denim_mir::Span::new(0, 0),
            line: 0,
        },
    );

    let bad_errs = check_module(src, &mut tampered);
    assert!(
        bad_errs.iter().any(|e| e
            .message
            .contains("collection element rule check function body does not match rule")),
        "expected tampered MIR stopping one early to be rejected, got: {bad_errs:?}"
    );
}

#[test]
fn check_fn_tampered_elem_asserts_other_value_rejected() {
    let src = "\
type Small = u8 in 0..=13
fn f(mut xs: [..]Small, v: u8) {
    if xs.len > 0 { xs[0] = v }
}
";
    let sema = denim_sema::check(src);
    assert!(sema.errors.is_empty(), "sema errors: {:?}", sema.errors);
    let mut tampered = denim_mir::lower("elem_other_val.den", src, &sema.module);
    let elem_fn = tampered
        .functions
        .iter_mut()
        .find(|f| f.rule_check_elem.is_some())
        .expect("expected __check_elem_rule function");
    for stmt in &mut elem_fn.blocks[0].stmts {
        if let MirStmt::Assign { rvalue, .. } = stmt
            && let denim_mir::Rvalue::Binary { lhs, .. } = rvalue.as_mut()
            && matches!(lhs, denim_mir::Operand::Copy(p) if p.base == denim_mir::PlaceBase::Local(denim_mir::MirLocalId(0)))
        {
            *lhs = denim_mir::Operand::ConstInt(0, denim_mir::IntKind::U8);
        }
    }

    let bad_errs = check_module(src, &mut tampered);
    assert!(
        bad_errs.iter().any(|e| e
            .message
            .contains("element rule check function body does not match rule")),
        "expected tampered MIR asserting on another value to be rejected, got: {bad_errs:?}"
    );
}

#[test]
fn check_fn_tampered_struct_drops_one_rule_rejected() {
    let src = "\
struct Range {
    lo: int >= 0
    hi: int >= lo
}
fn make(a: int, b: int) -> Range {
    return Range{ lo: a, hi: b }
}
";
    let sema = denim_sema::check(src);
    assert!(sema.errors.is_empty(), "sema errors: {:?}", sema.errors);
    let mut ok_mir = denim_mir::lower("struct_drop_rule.den", src, &sema.module);
    let ok_errs = check_module(src, &mut ok_mir);
    assert!(ok_errs.is_empty(), "valid MIR should pass: {ok_errs:?}");

    let mut tampered = denim_mir::lower("struct_drop_rule.den", src, &sema.module);
    let struct_fn = tampered
        .functions
        .iter_mut()
        .find(|f| f.rule_check_struct.is_some())
        .expect("expected __check_rule_Range function");
    let before_len = struct_fn.blocks[0].stmts.len();
    assert!(before_len >= 4, "expected two rules in __check_rule_Range");
    struct_fn.blocks[0].stmts.truncate(2);

    let bad_errs = check_module(src, &mut tampered);
    assert!(
        bad_errs.iter().any(|e| e
            .message
            .contains("struct rule check function body does not match rule")),
        "expected tampered MIR dropping one struct rule to be rejected, got: {bad_errs:?}"
    );
}

#[test]
fn drop_verification_rules_in_check() {
    use denim_mir::{MirStmt, MirType, Place, PlaceBase};
    let find_local = |mir: &denim_mir::MirModule, name: &str| {
        let loc = mir.functions[0]
            .locals
            .iter()
            .find(|l| l.name == name)
            .unwrap();
        (loc.id, loc.ty.clone())
    };
    let drop_stmt = |id: denim_mir::MirLocalId, ty: MirType| MirStmt::Drop {
        place: Place::local(id, ty.clone()),
        ty,
    };

    // 1. Dropping a borrowed parameter (non-owner) is rejected.
    let src_param = "fn f(xs: [..]int) -> int { return xs.len }\n";
    let mut mir = denim_mir::lower(
        "drop_param.den",
        src_param,
        &denim_sema::check(src_param).module,
    );
    let (id, ty) = (
        denim_mir::MirLocalId(0),
        mir.functions[0].locals[0].ty.clone(),
    );
    mir.functions[0].blocks[0]
        .stmts
        .insert(0, drop_stmt(id, ty));
    let errs = check_module(src_param, &mut mir);
    assert!(
        errs.iter().any(|e| e.message.contains("cannot drop")),
        "{errs:?}"
    );

    // 2. Dropping a view is rejected.
    let src_view = "fn f(v: []int) -> int { return v.len }\n";
    let mut mir = denim_mir::lower(
        "drop_view.den",
        src_view,
        &denim_sema::check(src_view).module,
    );
    let v_ty = mir.functions[0].locals[0].ty.clone();
    assert!(matches!(v_ty, MirType::View { .. }));
    mir.functions[0].blocks[0]
        .stmts
        .insert(0, drop_stmt(denim_mir::MirLocalId(0), v_ty));
    let errs = check_module(src_view, &mut mir);
    assert!(
        errs.iter().any(|e| e.message.contains("cannot drop")),
        "{errs:?}"
    );

    // 3. Dropping while an active loan covers the place is rejected.
    let src_loan = "fn f() -> int {\n    mut xs := [..]int{}\n    xs.push(1)\n    v := xs[..]\n    return v.len\n}\n";
    let mut mir = denim_mir::lower(
        "drop_loan.den",
        src_loan,
        &denim_sema::check(src_loan).module,
    );
    let (xs_id, xs_ty) = find_local(&mir, "xs");
    let (v_id, _) = find_local(&mir, "v");
    let pos = mir.functions[0].blocks[0]
        .stmts
        .iter()
        .position(
            |s| matches!(s, MirStmt::Assign { place, .. } if place.base == PlaceBase::Local(v_id)),
        )
        .unwrap();
    mir.functions[0].blocks[0]
        .stmts
        .insert(pos + 1, drop_stmt(xs_id, xs_ty));
    assert!(
        !check_module(src_loan, &mut mir).is_empty(),
        "expected drop while lent to be rejected"
    );

    // 4. Reading after Drop is rejected as use-after-move; dropping twice is allowed.
    check_drop_move_and_repeat();
}

fn check_drop_move_and_repeat() {
    use denim_mir::{MirStmt, Place, PlaceBase};
    let drop_stmt = |id: denim_mir::MirLocalId, ty: denim_mir::MirType| MirStmt::Drop {
        place: Place::local(id, ty.clone()),
        ty,
    };
    let find_xs = |mir: &denim_mir::MirModule| {
        let loc = mir.functions[0]
            .locals
            .iter()
            .find(|l| l.name == "xs")
            .unwrap();
        (loc.id, loc.ty.clone())
    };
    let src_uam =
        "fn f() -> int {\n    mut xs := [..]int{}\n    xs.push(1)\n    return xs.len\n}\n";
    let mut mir = denim_mir::lower("drop_uam.den", src_uam, &denim_sema::check(src_uam).module);
    let (xs_id, xs_ty) = find_xs(&mir);
    let pos = mir.functions[0].blocks[0]
        .stmts
        .iter()
        .position(
            |s| matches!(s, MirStmt::Assign { place, .. } if place.base == PlaceBase::Local(xs_id)),
        )
        .unwrap();
    mir.functions[0].blocks[0]
        .stmts
        .insert(pos + 1, drop_stmt(xs_id, xs_ty));
    let errs = check_module(src_uam, &mut mir);
    assert!(errs.iter().any(|e| e.message.contains("moved")), "{errs:?}");

    let src_double = "fn f() {\n    mut xs := [..]int{}\n    xs.push(1)\n    _ := xs.len\n}\n";
    let mut mir = denim_mir::lower(
        "drop_twice.den",
        src_double,
        &denim_sema::check(src_double).module,
    );
    let (xs_id, xs_ty) = find_xs(&mir);
    mir.functions[0].blocks[0]
        .stmts
        .push(drop_stmt(xs_id, xs_ty.clone()));
    mir.functions[0].blocks[0]
        .stmts
        .push(drop_stmt(xs_id, xs_ty));
    let errs = check_module(src_double, &mut mir);
    assert!(
        errs.is_empty(),
        "double drop must be allowed, got: {errs:?}"
    );
}

#[test]
fn elem_rule_tampered_if_join_wrong_local_mark_rejected() {
    let src = "\
type Nib = u8 in 0..=15
const U: [4]Nib = [1, 2, 3, 4]
fn sum(x: [4]Nib) -> int { return int(x[0]) }
fn f(c: bool, v: u8) -> int {
    mut a := [4]u8{}
    a[0] = v
    return sum(if c then U else a)
}
";
    let sema = denim_sema::check(src);
    assert!(sema.errors.is_empty(), "sema errors: {:?}", sema.errors);
    let mut ok_mir = denim_mir::lower("if_join.den", src, &sema.module);
    let ok_errs = check_module(src, &mut ok_mir);
    assert!(ok_errs.is_empty(), "valid MIR should pass: {ok_errs:?}");

    let mut tampered = denim_mir::lower("if_join.den", src, &sema.module);
    let coll_rule_fns: std::collections::HashSet<denim_mir::FnId> = tampered
        .functions
        .iter()
        .filter(|f| f.rule_check_coll.is_some())
        .map(|f| f.id)
        .collect();
    assert!(!coll_rule_fns.is_empty(), "expected __check_coll_rule fn");
    let nib_rule = tampered
        .functions
        .iter()
        .find(|f| f.name == "sum")
        .and_then(|f| f.locals[f.params[0].0].elem_rule.clone())
        .expect("expected Nib rule on sum param");
    let f_fn = tampered
        .functions
        .iter_mut()
        .find(|f| f.name == "f")
        .expect("expected f");
    for block in &mut f_fn.blocks {
        block.stmts.retain(
            |s| !matches!(s, denim_mir::MirStmt::Call { callee, .. } if coll_rule_fns.contains(callee)),
        );
    }
    for local in &mut f_fn.locals {
        if !local.is_param {
            local.elem_rule = Some(nib_rule.clone());
        }
    }
    let bad_errs = check_module(src, &mut tampered);
    assert!(
        bad_errs
            .iter()
            .any(|e| e.message.contains("element rule check missing")),
        "expected wrong local elem_rule mark to be rejected, got: {bad_errs:?}"
    );
}

#[test]
fn elem_rule_tampered_const_and_return_marks_rejected() {
    let src = "\
type Nib = u8 in 0..=15
const BAD: [4]u8 = [200, 1, 2, 3]
fn sum(x: [4]Nib) -> int { return int(x[0]) }
fn make(a: [4]u8) -> [4]Nib { return a }
fn f() -> int { return sum(BAD) }
";
    let sema = denim_sema::check(src);
    assert!(sema.errors.is_empty(), "sema errors: {:?}", sema.errors);
    let mut ok_mir = denim_mir::lower("const_ret.den", src, &sema.module);
    let ok_errs = check_module(src, &mut ok_mir);
    assert!(ok_errs.is_empty(), "valid MIR should pass: {ok_errs:?}");

    let mut tampered_const = denim_mir::lower("const_ret.den", src, &sema.module);
    let coll_rule_fns: std::collections::HashSet<denim_mir::FnId> = tampered_const
        .functions
        .iter()
        .filter(|f| f.rule_check_coll.is_some())
        .map(|f| f.id)
        .collect();
    let nib_rule = tampered_const
        .functions
        .iter()
        .find(|f| f.name == "sum")
        .and_then(|f| f.locals[f.params[0].0].elem_rule.clone())
        .expect("expected Nib rule on sum param");
    tampered_const.consts[0].elem_rule = Some(nib_rule);
    let f_fn = tampered_const
        .functions
        .iter_mut()
        .find(|f| f.name == "f")
        .expect("expected f");
    for block in &mut f_fn.blocks {
        block.stmts.retain(
            |s| !matches!(s, denim_mir::MirStmt::Call { callee, .. } if coll_rule_fns.contains(callee)),
        );
    }
    let bad_const = check_module(src, &mut tampered_const);
    assert!(
        bad_const
            .iter()
            .any(|e| e.message.contains("element rule check missing")),
        "expected wrong const elem_rule mark to be rejected, got: {bad_const:?}"
    );

    let mut tampered_ret = denim_mir::lower("const_ret.den", src, &sema.module);
    let make_fn = tampered_ret
        .functions
        .iter_mut()
        .find(|f| f.name == "make")
        .expect("expected make");
    for block in &mut make_fn.blocks {
        block.stmts.retain(
            |s| !matches!(s, denim_mir::MirStmt::Call { callee, .. } if coll_rule_fns.contains(callee)),
        );
    }
    let bad_ret = check_module(src, &mut tampered_ret);
    assert!(
        bad_ret
            .iter()
            .any(|e| e.message.contains("element rule check missing")),
        "expected unchecked return into return_elem_rule to be rejected, got: {bad_ret:?}"
    );
}
