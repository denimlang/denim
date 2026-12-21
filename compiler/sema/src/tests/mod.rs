//! Shared test helpers for `denim-sema`.

mod const_checks;
mod m1_accept;
mod m1_errors;
mod m1_mut_and_ints;
mod m2;
mod m3_and_diagnostics;
mod no_shadowing;
mod switch_and_patterns;

use crate::hir::HirModule;
use crate::{check, render_errors};

fn check_ok(src: &str) -> HirModule {
    let res = check(src);
    assert!(
        res.errors.is_empty(),
        "expected no errors for:\n{src}\ngot:\n{}",
        render_errors("test.den", src, &res.errors)
    );
    res.module
}

fn check_single_error(src: &str) -> String {
    let res = check(src);
    let rendered = render_errors("test.den", src, &res.errors);
    assert_eq!(
        res.errors.len(),
        1,
        "expected exactly 1 error for:\n{src}\ngot {}:\n{rendered}",
        res.errors.len()
    );
    assert!(
        rendered.contains("test.den:"),
        "expected file:line:col in:\n{rendered}"
    );
    rendered.trim_end().to_string() + "\n"
}

fn check_single_hint(src: &str) -> String {
    let res = check(src);
    assert!(
        res.errors.is_empty(),
        "expected 0 errors for:\n{src}\ngot:\n{}",
        render_errors("test.den", src, &res.errors)
    );
    let rendered = render_errors("test.den", src, &res.hints);
    assert_eq!(
        res.hints.len(),
        1,
        "expected exactly 1 hint for:\n{src}\ngot {}:\n{rendered}",
        res.hints.len()
    );
    assert!(
        rendered.contains("test.den:") && rendered.contains("hint:"),
        "expected hint location in:\n{rendered}"
    );
    rendered.trim_end().to_string() + "\n"
}
