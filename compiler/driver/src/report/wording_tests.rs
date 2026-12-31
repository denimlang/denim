//! The error text users see: the checker's facts with the report layer's words.

fn user_output(src: &str) -> String {
    let sema = denim_sema::check(src);
    assert!(
        sema.errors.is_empty(),
        "unexpected sema errors:\n{}",
        denim_sema::render_errors("test.den", src, &sema.errors)
    );
    let mut mir = denim_mir::lower("test.den", src, &sema.module);
    let errors = denim_check::check_module(src, &mut mir);
    assert!(!errors.is_empty());
    let errors = super::check_errors_to_syntax_errors(src, &mir, &errors);
    denim_syntax::render_errors("test.den", src, &errors)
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
    insta::assert_snapshot!(user_output(src));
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
    insta::assert_snapshot!(user_output(src));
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
    insta::assert_snapshot!(user_output(src));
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
    insta::assert_snapshot!(user_output(src));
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
    insta::assert_snapshot!(user_output(src));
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
    insta::assert_snapshot!(user_output(src));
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
    insta::assert_snapshot!(user_output(src));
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
    insta::assert_snapshot!(user_output(src));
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
    insta::assert_snapshot!(user_output(src));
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
    insta::assert_snapshot!(user_output(src));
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
    insta::assert_snapshot!(user_output(src));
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
    insta::assert_snapshot!(user_output(src));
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
    insta::assert_snapshot!(user_output(src));
}

#[test]
fn snapshot_check_escape_borrowing_closure() {
    let src = "\
fn bad() -> fn() -> int {
    x := 10
    return () => x + 1
}
";
    insta::assert_snapshot!(user_output(src));
}

#[test]
fn snapshot_check_escape_view_into_mut_param() {
    let src = "\
fn bad(mut out: []int) {
    mut local := [1, 2, 3]
    out = local[0..2]
}
";
    insta::assert_snapshot!(user_output(src));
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
    insta::assert_snapshot!(user_output(src));
}
