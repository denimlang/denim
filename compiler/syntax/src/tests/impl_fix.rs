//! `denim fix` moving `impl` blocks into their types.

use crate::impl_fix::move_impl_blocks_into_types;

fn moved(sources: &[&str]) -> (Vec<String>, usize) {
    let owned: Vec<String> = sources.iter().map(|s| (*s).to_string()).collect();
    let (out, log) = move_impl_blocks_into_types(&owned);
    (out, log.len())
}

#[test]
fn moves_several_blocks_with_their_comments() {
    let (out, n) = moved(&["\
struct S {
    n: int
}

// Reading.
impl S {
    // Doc of get.
    fn get(self) -> int { return self.n }
}

fn between() {}

impl S {
    fn zero() -> S { return S{} }
}
"]);
    assert_eq!(n, 2);
    assert_eq!(
        out[0],
        "\
struct S {
    n: int

    // Reading.

    // Doc of get.
    fn get(self) -> int { return self.n }

    fn zero() -> S { return S{} }
}

fn between() {}
"
    );
}

#[test]
fn moves_across_files_and_into_generic_one_line_and_distinct_types() {
    let (out, n) = moved(&[
        "struct P[T] { a: T, b: T }\ntype Id = distinct u64\nenum E {}\n",
        "impl P[T] {\n    fn f(self) {}\n}\n\nimpl Id { fn g(self) {} }\nfn main() {}\n",
    ]);
    assert_eq!(n, 2);
    assert_eq!(
        out[0],
        "struct P[T] {\n    a: T, b: T\n\n    fn f(self) {}\n}\ntype Id = distinct u64 {\n    fn g(self) {}\n}\nenum E {}\n"
    );
    assert_eq!(out[1], "fn main() {}\n");
}

#[test]
fn leaves_what_needs_the_user() {
    for src in [
        "impl Missing {\n    fn f(self) {}\n}\n",
        "impl dep.S {\n    fn f(self) {}\n}\n",
        "type A = int\nimpl A {\n    fn f(self) {}\n}\n",
        "fn main() {\n    impl := 1\n    print(\"impl S {{ }}\")\n}\n",
    ] {
        assert_eq!(moved(&[src]), (vec![src.to_string()], 0));
    }
}

#[test]
fn moves_claims_to_the_first_line() {
    let (out, n) = moved(&[
        "struct S[T: Key] {\n    n: T\n}\n\nimpl S[T]: Show, dep.Load {\n    fn f(self) {}\n}\n\nimpl S[T]: Show {\n    fn g(self) {}\n}\ntype Id = distinct u64\nimpl Id: Key {}\nenum E: Key {\n    A\n}\nimpl E: Show {\n    fn f(self) {}\n}\n",
    ]);
    assert_eq!(n, 4);
    assert_eq!(
        out[0],
        "struct S[T: Key]: Show, dep.Load {\n    n: T\n\n    fn f(self) {}\n\n    fn g(self) {}\n}\n\ntype Id: Key = distinct u64\nenum E: Key, Show {\n    A\n\n    fn f(self) {}\n}\n"
    );
}
