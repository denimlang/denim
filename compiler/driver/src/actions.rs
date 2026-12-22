//! Code actions for `denim check --json --actions <line>:<col>`: "claim `C` here" on a type, and
//! "guard with `if ...`" on an unproved check.

use std::fmt::Write as _;
use std::path::Path;

use denim_sema::TypeOwner;
use denim_sema::hir::HirModule;
use denim_syntax::Span;
use denim_syntax::ast::{Claim, Item};
use denim_syntax::render::byte_pos_to_line_col;

use crate::definition::{exact_cursor_offset, find_entry_start};
use crate::guard_action::guard_edit_at;
use crate::hover::concepts_met;
use crate::json_out::push_json_str;
use crate::target::{load_target, load_target_with_stdin};

struct Action {
    title: String,
    line: usize,
    col: usize,
    end_line: usize,
    end_col: usize,
    new_text: String,
}

/// A struct, enum or `distinct` type under the cursor, by its name or the name of one of its methods.
struct TypeUnderCursor {
    name: Span,
    claims: Vec<Claim>,
    type_params_end: Option<usize>,
    method: Option<String>,
}

/// Renders `{"version": 1, "actions": [...]}` for the type at `(line_1, col_1)`.
pub(crate) fn run_actions_json(
    path: &Path,
    stdin_source: Option<String>,
    short_mode: bool,
    line_1: usize,
    col_1: usize,
) -> String {
    let actions =
        resolve_actions(path, stdin_source, short_mode, line_1, col_1).unwrap_or_default();
    render_actions_json(&actions)
}

fn resolve_actions(
    path: &Path,
    stdin_source: Option<String>,
    short_mode: bool,
    line_1: usize,
    col_1: usize,
) -> Option<Vec<Action>> {
    let raw_src = match &stdin_source {
        Some(s) => s.clone(),
        None => std::fs::read_to_string(path).ok()?,
    };
    let local_off = exact_cursor_offset(&raw_src, line_1, col_1)?;
    let target = match stdin_source {
        Some(src) => load_target_with_stdin(path, src, short_mode).ok()?,
        None => load_target(path, short_mode).ok()?,
    };
    let entry_start = find_entry_start(&target);
    let cursor = entry_start + local_off;
    let file_src = target
        .source_map
        .slice_entry(target.source_map.file_for_offset(entry_start));

    let Some(found) = target
        .packages
        .iter()
        .flat_map(|p| &p.files)
        .flat_map(|f| &f.items)
        .find_map(|item| type_under_cursor(item, cursor))
    else {
        let edit = guard_edit_at(path, file_src, &target, cursor)?;
        let (line, col) = byte_pos_to_line_col(file_src, edit.span.start);
        let (end_line, end_col) = byte_pos_to_line_col(file_src, edit.span.end);
        return Some(vec![Action {
            title: format!("guard with `if {}`", edit.cond),
            line,
            col,
            end_line,
            end_col,
            new_text: edit.new_text,
        }]);
    };

    let oom_error = target
        .manifest
        .as_ref()
        .is_some_and(|m| m.checks.oom == denim_pkg::OomMode::Error);
    let checked = denim_sema::check_workspace_with_options(
        target.source_map.combined(),
        &target.packages,
        denim_sema::WorkspaceOptions {
            oom_error,
            is_test_build: false,
            std_offsets: target.std_offsets.clone(),
            std_sources: Vec::new(),
        },
    );
    let owner = owner_of(&checked.module, found.name)?;
    let (at, prefix) = match found.claims.last() {
        Some(last) => (last.span.end, ", "),
        None => {
            let after_name = match found.type_params_end {
                Some(end) => end + file_src[end - entry_start..].find(']')? + 1,
                None => found.name.end,
            };
            (after_name, ": ")
        }
    };
    let (line, col) = byte_pos_to_line_col(file_src, at - entry_start);
    let actions = concepts_met(&checked.module, Some(owner), found.method.as_deref())
        .into_iter()
        .filter(|(_, claimed)| !claimed)
        .map(|(name, _)| Action {
            title: format!("claim `{name}` here"),
            line,
            col,
            end_line: line,
            end_col: col,
            new_text: format!("{prefix}{name}"),
        })
        .collect();
    Some(actions)
}

fn type_under_cursor(item: &Item, cursor: usize) -> Option<TypeUnderCursor> {
    let inside = |s: Span| s.start <= cursor && cursor < s.end;
    let (name, claims, type_params_end, methods) = match item {
        Item::Struct(d) => (d.name.span, &d.claims, d.type_params.last(), &d.methods),
        Item::Enum(d) => (d.name.span, &d.claims, d.type_params.last(), &d.methods),
        Item::Type(d) if d.is_distinct => (d.name.span, &d.claims, None, &d.methods),
        _ => return None,
    };
    let method = methods.iter().find(|m| inside(m.name.span));
    if !inside(name) && method.is_none() {
        return None;
    }
    Some(TypeUnderCursor {
        name,
        claims: claims.clone(),
        type_params_end: type_params_end.map(|p| p.span.end),
        method: method.map(|m| m.name.name.clone()),
    })
}

fn owner_of(hir: &HirModule, name: Span) -> Option<TypeOwner> {
    if let Some(s) = hir.structs.iter().find(|s| s.span == name) {
        return Some(TypeOwner::Struct(s.id));
    }
    if let Some(e) = hir.enums.iter().find(|e| !e.is_error_set && e.span == name) {
        return Some(TypeOwner::Enum(e.id));
    }
    hir.distincts
        .iter()
        .find(|d| d.span == name)
        .map(|d| TypeOwner::Distinct(d.id))
}

fn render_actions_json(actions: &[Action]) -> String {
    let mut out = String::from("{\"version\": 1, \"actions\": [");
    for (idx, a) in actions.iter().enumerate() {
        if idx > 0 {
            out.push_str(", ");
        }
        out.push_str("{\"title\": ");
        push_json_str(&mut out, &a.title);
        let _ = write!(
            out,
            ", \"kind\": \"quickfix\", \"edit\": {{\"line\": {}, \"col\": {}, \"end_line\": {}, \"end_col\": {}, \"new_text\": ",
            a.line, a.col, a.end_line, a.end_col
        );
        push_json_str(&mut out, &a.new_text);
        out.push_str("}}");
    }
    out.push_str("]}\n");
    out
}
