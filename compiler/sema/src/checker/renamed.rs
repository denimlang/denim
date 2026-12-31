//! Names std has given up, each with the rewrite that `denim fix` applies.

use denim_syntax::Span;
use denim_syntax::ast::CallArg;

use crate::diagnostic::SemaError;

use super::Checker;
use super::context::FnContext;

/// `name` as it is written today.
pub(super) fn current_sort_name(name: &str) -> &str {
    new_sort_name(name).unwrap_or(name)
}

/// The name a sorting function of `std.core` has now.
fn new_sort_name(old: &str) -> Option<&'static str> {
    Some(match old {
        "sort_by" => "sort_stable_alloc_by",
        "try_sort_by" => "try_sort_stable_alloc_by",
        "sort_unstable" => "sort_in_place",
        "sort_unstable_by" => "sort_in_place_by",
        _ => return None,
    })
}

/// What a plain `sort(xs)` did, written out: a stable sort by `<`, which allocates.
/// The closure's parameters may not be names already visible at the call.
pub(super) fn plain_sort_call(list: &str, ctx: &FnContext) -> String {
    let taken = |name| ctx.lookup(name).is_some() || ctx.outer_locals.contains_key(name);
    let (a, b) = [("left", "right"), ("sort_left", "sort_right")]
        .into_iter()
        .find(|&(a, b)| !taken(a) && !taken(b))
        .unwrap_or(("sorted_left", "sorted_right"));
    format!("sort_stable_alloc_by({list}, ({a}, {b}) => {a} < {b})")
}

impl Checker<'_> {
    /// Reports a name that std no longer has. `call` is the whole call when the name is one.
    pub(super) fn report_renamed_std_name(
        &mut self,
        name: &str,
        name_span: Span,
        call: Option<(Span, &[CallArg])>,
        ctx: &FnContext,
    ) -> bool {
        let error = if let Some(new) = new_sort_name(name) {
            SemaError::new(format!("`{name}` is now `{new}`"), name_span).with_safe_fix(
                name_span,
                new,
                format!("renamed `{name}` to `{new}`"),
            )
        } else if name == "sort" {
            let message = "there is no plain `sort`: `sort_in_place` does not allocate and \
                           `sort_stable_alloc_by` keeps equal elements in order";
            match call {
                Some((span, [list])) => {
                    let list = self.slice(list.span).trim().to_string();
                    SemaError::new(message, name_span).with_safe_fix(
                        span,
                        plain_sort_call(&list, ctx),
                        "replaced `sort` with `sort_stable_alloc_by`, which does the same",
                    )
                }
                _ => SemaError::new(message, name_span).with_fix("write `sort_in_place(mut xs)`"),
            }
        } else {
            return false;
        };
        self.errors.push(error);
        true
    }
}
