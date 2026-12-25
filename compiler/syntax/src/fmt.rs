//! Narrow comma formatter for Denim.
//!
//! Enforces only the multiline trailing-comma rule while preserving all other layout,
//! comments, and blank lines verbatim:
//! - Declarations (struct fields, enum variants and payload fields, function/method
//!   parameters): drop commas that appear at the end of a line.
//! - Multi-line value lists (struct literals, array literals, call arguments):
//!   ensure a trailing comma after the last item when it is followed by a line break.

use crate::ast::{
    Block, ClosureBody, Expr, ExprKind, FnDecl, Item, OrFallback, SourceFile, Stmt, StmtKind,
    StringPart, SwitchCaseBody, TypeExpr, TypeKind,
};
use crate::parser::parse;
use crate::span::SyntaxError;

#[derive(Debug, Clone, PartialEq, Eq)]
struct Edit {
    start: usize,
    end: usize,
    replacement: &'static str,
}

/// Formats `source` according to the multiline trailing-comma rule.
///
/// Returns `Err(errors)` without modifying anything if `source` has syntax errors.
pub fn format_source(source: &str) -> Result<String, Vec<SyntaxError>> {
    let parsed = parse(source);
    if !parsed.errors.is_empty() {
        return Err(parsed.errors);
    }
    Ok(format_parsed(source, &parsed.file))
}

fn format_parsed(source: &str, file: &SourceFile) -> String {
    let mut edits = Vec::new();
    for item in &file.items {
        collect_item_edits(source, item, &mut edits);
    }
    let after_commas = if edits.is_empty() {
        source.to_string()
    } else {
        edits.sort_by_key(|e| (e.start, e.end));
        edits.dedup();
        let mut out = source.to_string();
        for edit in edits.into_iter().rev() {
            out.replace_range(edit.start..edit.end, edit.replacement);
        }
        out
    };
    let reparsed = parse(&after_commas);
    if !reparsed.errors.is_empty() {
        return after_commas;
    }
    crate::fmt_layout::format_layout(&after_commas, &reparsed.file)
}

fn collect_item_edits(source: &str, item: &Item, edits: &mut Vec<Edit>) {
    for m in item.type_methods().map_or(&[][..], |(_, ms)| ms) {
        collect_fn_edits(source, m, edits);
    }
    match item {
        Item::Use(_) | Item::Builtin(_) => {}
        Item::Fn(f) => collect_fn_edits(source, f, edits),
        Item::Struct(s) => {
            for field in &s.fields {
                collect_type_edits(source, &field.ty, edits);
                if let Some(edit) = drop_line_end_comma(source, field.span.end, s.span.end) {
                    edits.push(edit);
                }
            }
            let fields_end = s.fields.iter().map(|f| f.span.end);
            let members_end = fields_end.chain(s.rules.iter().map(|r| r.span.end)).max();
            edits.extend(blank_line_before_methods(source, members_end, &s.methods));
        }
        Item::Enum(e) => {
            let members_end = e.variants.last().map(|v| v.span.end);
            edits.extend(blank_line_before_methods(source, members_end, &e.methods));
            for variant in &e.variants {
                for field in &variant.fields {
                    collect_type_edits(source, &field.ty, edits);
                    if let Some(edit) =
                        drop_line_end_comma(source, field.span.end, variant.span.end)
                    {
                        edits.push(edit);
                    }
                }
                if let Some(edit) = drop_line_end_comma(source, variant.span.end, e.span.end) {
                    edits.push(edit);
                }
            }
        }
        Item::Const(c) => {
            if let Some(ty) = &c.ty {
                collect_type_edits(source, ty, edits);
            }
            collect_expr_edits(source, &c.value, edits);
        }
        Item::Global(g) => {
            if let Some(ty) = &g.ty {
                collect_type_edits(source, ty, edits);
            }
            collect_expr_edits(source, &g.value, edits);
        }
        Item::Type(t) => collect_type_edits(source, &t.ty, edits),
        Item::Test(t) => collect_block_edits(source, &t.body, edits),
        Item::Concept(c) => {
            for m in &c.methods {
                for p in &m.params {
                    collect_type_edits(source, &p.ty, edits);
                }
                if let Some(ret) = &m.return_type {
                    collect_type_edits(source, ret, edits);
                }
            }
        }
    }
}

/// Separates a type's fields or variants from its first method with one blank line.
fn blank_line_before_methods(
    source: &str,
    members_end: Option<usize>,
    methods: &[FnDecl],
) -> Option<Edit> {
    let start = members_end?;
    let gap = source.get(start..methods.first()?.span.start)?;
    let line_end = start + gap.find('\n')?;
    // The first and last pieces are the rest of the member's line and the method's indentation.
    let lines: Vec<&str> = gap.split('\n').collect();
    let between = &lines[1..lines.len() - 1];
    if between.iter().any(|line| line.trim().is_empty()) {
        return None;
    }
    Some(Edit {
        start: line_end,
        end: line_end,
        replacement: "\n",
    })
}

fn collect_fn_edits(source: &str, f: &FnDecl, edits: &mut Vec<Edit>) {
    let header_limit = f.body.span.start;
    if let Some(recv) = &f.receiver
        && let Some(edit) = drop_line_end_comma(source, recv.span.end, header_limit)
    {
        edits.push(edit);
    }
    for param in &f.params {
        collect_type_edits(source, &param.ty, edits);
        if let Some(edit) = drop_line_end_comma(source, param.span.end, header_limit) {
            edits.push(edit);
        }
    }
    if let Some(ret) = &f.return_type {
        collect_type_edits(source, ret, edits);
    }
    collect_block_edits(source, &f.body, edits);
}

fn collect_type_edits(source: &str, ty: &TypeExpr, edits: &mut Vec<Edit>) {
    match &ty.kind {
        TypeKind::Named(_) => {}
        TypeKind::Qualified(q) => {
            for arg in &q.args {
                collect_type_edits(source, arg, edits);
            }
        }
        TypeKind::Generic(g) => {
            for arg in &g.args {
                collect_type_edits(source, arg, edits);
            }
        }
        TypeKind::Array { len, elem } => {
            collect_expr_edits(source, len, edits);
            collect_type_edits(source, elem, edits);
        }
        TypeKind::View { elem } | TypeKind::List { elem } => {
            collect_type_edits(source, elem, edits)
        }
        TypeKind::Ref { inner } | TypeKind::Weak { inner } => {
            collect_type_edits(source, inner, edits);
        }
        TypeKind::Fn(ft) => {
            for p in &ft.params {
                collect_type_edits(source, &p.ty, edits);
            }
            if let Some(ret) = &ft.return_type {
                collect_type_edits(source, ret, edits);
            }
        }
        TypeKind::Ruled { base, rule } => {
            collect_type_edits(source, base, edits);
            match &rule.kind {
                crate::ast::TypeRuleKind::Range { lo, hi, .. } => {
                    collect_expr_edits(source, lo, edits);
                    collect_expr_edits(source, hi, edits);
                }
                crate::ast::TypeRuleKind::Cmp { rhs, .. } => {
                    collect_expr_edits(source, rhs, edits);
                }
            }
        }
    }
}

fn collect_block_edits(source: &str, block: &Block, edits: &mut Vec<Edit>) {
    for stmt in &block.stmts {
        collect_stmt_edits(source, stmt, edits);
    }
}

fn collect_stmt_edits(source: &str, stmt: &Stmt, edits: &mut Vec<Edit>) {
    match &stmt.kind {
        StmtKind::LocalDecl { value, .. } => collect_expr_edits(source, value, edits),
        StmtKind::Assign { target, value, .. } => {
            collect_expr_edits(source, target, edits);
            collect_expr_edits(source, value, edits);
        }
        StmtKind::If(if_stmt) => {
            for br in &if_stmt.branches {
                collect_expr_edits(source, &br.cond, edits);
                collect_block_edits(source, &br.body, edits);
            }
            if let Some(eb) = &if_stmt.else_block {
                collect_block_edits(source, eb, edits);
            }
        }
        StmtKind::For(for_stmt) => {
            match &for_stmt.kind {
                crate::ast::ForKind::Infinite => {}
                crate::ast::ForKind::While(cond) => collect_expr_edits(source, cond, edits),
                crate::ast::ForKind::ForIn { iter, .. } => collect_expr_edits(source, iter, edits),
                crate::ast::ForKind::ForOpt { expr, .. } => collect_expr_edits(source, expr, edits),
            }
            collect_block_edits(source, &for_stmt.body, edits);
        }
        StmtKind::Switch(sw) => {
            collect_expr_edits(source, &sw.scrutinee, edits);
            for case in &sw.cases {
                match &case.body {
                    SwitchCaseBody::Stmts(blk) => collect_block_edits(source, blk, edits),
                    SwitchCaseBody::Expr(e) => collect_expr_edits(source, e, edits),
                }
            }
        }
        StmtKind::Defer(blk) => collect_block_edits(source, blk, edits),
        StmtKind::With(w) => {
            collect_expr_edits(source, &w.value, edits);
            collect_block_edits(source, &w.body, edits);
        }
        StmtKind::WithContext(w) => {
            if let Some(v) = &w.value {
                collect_expr_edits(source, v, edits);
            }
            collect_block_edits(source, &w.body, edits);
        }
        StmtKind::Assert { cond, .. } => collect_expr_edits(source, cond, edits),
        StmtKind::Return(Some(e)) | StmtKind::Expr(e) => collect_expr_edits(source, e, edits),
        StmtKind::Return(None)
        | StmtKind::DeclareLater { .. }
        | StmtKind::Break
        | StmtKind::Continue => {}
    }
}

fn collect_expr_edits(source: &str, expr: &Expr, edits: &mut Vec<Edit>) {
    match &expr.kind {
        ExprKind::IntLit(_)
        | ExprKind::FloatLit(_)
        | ExprKind::BoolLit(_)
        | ExprKind::StringLit(_)
        | ExprKind::Ident(_)
        | ExprKind::SelfExpr => {}
        ExprKind::StringInterp(parts) => collect_interp_edits(source, parts, edits),
        ExprKind::Unary { expr: inner, .. }
        | ExprKind::Group(inner)
        | ExprKind::Try(inner)
        | ExprKind::Ref(inner)
        | ExprKind::Weak(inner)
        | ExprKind::Own(inner)
        | ExprKind::Field { object: inner, .. } => {
            collect_expr_edits(source, inner, edits);
        }
        ExprKind::Closure(cl) => collect_closure_edits(source, cl, edits),
        ExprKind::Binary { lhs, rhs, .. } => {
            collect_expr_edits(source, lhs, edits);
            collect_expr_edits(source, rhs, edits);
        }
        ExprKind::Range { start, end, .. } => {
            if let Some(s) = start {
                collect_expr_edits(source, s, edits);
            }
            if let Some(e) = end {
                collect_expr_edits(source, e, edits);
            }
        }
        ExprKind::Index { object, index } => {
            collect_expr_edits(source, object, edits);
            collect_expr_edits(source, index, edits);
        }
        ExprKind::Call { callee, args } => {
            collect_expr_edits(source, callee, edits);
            collect_call_arg_edits(source, args, expr.span.end, edits);
        }
        ExprKind::MethodCall { receiver, args, .. } => {
            collect_expr_edits(source, receiver, edits);
            collect_call_arg_edits(source, args, expr.span.end, edits);
        }
        ExprKind::ArrayLit(elems) => {
            for elem in elems {
                collect_expr_edits(source, elem, edits);
            }
            if let Some(last) = elems.last() {
                push_multiline_trailing_comma(source, last.span.end, expr.span.end, edits);
            }
        }
        ExprKind::ListLit(lit) => {
            if let Some(ty) = &lit.ty {
                collect_type_edits(source, ty, edits);
            }
            for elem in &lit.elems {
                collect_expr_edits(source, elem, edits);
            }
            if let Some(last) = lit.elems.last() {
                push_multiline_trailing_comma(source, last.span.end, expr.span.end, edits);
            }
        }
        ExprKind::StructLit { ty, fields } => {
            collect_type_edits(source, ty, edits);
            for field in fields {
                collect_expr_edits(source, &field.value, edits);
            }
            if let Some(last) = fields.last() {
                push_multiline_trailing_comma(source, last.span.end, expr.span.end, edits);
            }
        }
        ExprKind::TypeConv(tc) => {
            collect_type_edits(source, &tc.ty, edits);
            collect_call_arg_edits(source, &tc.args, expr.span.end, edits);
        }
        ExprKind::PrefixBracket(pb) => {
            if let crate::ast::PrefixBracketKind::Array(len) = &pb.kind {
                collect_expr_edits(source, len, edits);
            }
        }
        ExprKind::GenericCall(gc) => {
            for ty in &gc.type_args {
                collect_type_edits(source, ty, edits);
            }
            collect_call_arg_edits(source, &gc.args, expr.span.end, edits);
        }
        ExprKind::GenericTypeRef(ty) => collect_type_edits(source, ty, edits),
        ExprKind::ContextVariant { args, .. } => {
            if let Some(args) = args {
                collect_call_arg_edits(source, args, expr.span.end, edits);
            }
        }
        ExprKind::If(ie) => {
            for br in &ie.branches {
                collect_expr_edits(source, &br.cond, edits);
                collect_expr_edits(source, &br.value, edits);
            }
            collect_expr_edits(source, &ie.else_expr, edits);
        }
        ExprKind::Switch(sw) => collect_switch_edits(source, sw, edits),
        ExprKind::Unsafe(blk) => collect_block_edits(source, blk, edits),
        ExprKind::Or {
            expr: inner,
            fallback,
        }
        | ExprKind::BindElse {
            expr: inner,
            fallback,
        } => {
            collect_expr_edits(source, inner, edits);
            match fallback.as_ref() {
                OrFallback::Default(def) => collect_expr_edits(source, def, edits),
                OrFallback::Block { body, .. } => collect_block_edits(source, body, edits),
            }
        }
    }
}

fn collect_interp_edits(source: &str, parts: &[StringPart], edits: &mut Vec<Edit>) {
    for part in parts {
        if let StringPart::Expr { expr: e, .. } | StringPart::DebugExpr { expr: e, .. } = part {
            collect_expr_edits(source, e, edits);
        }
    }
}

fn collect_switch_edits(source: &str, sw: &crate::ast::SwitchExpr, edits: &mut Vec<Edit>) {
    collect_expr_edits(source, &sw.scrutinee, edits);
    for case in &sw.cases {
        match &case.body {
            SwitchCaseBody::Stmts(blk) => collect_block_edits(source, blk, edits),
            SwitchCaseBody::Expr(e) => collect_expr_edits(source, e, edits),
        }
    }
}

fn collect_closure_edits(source: &str, cl: &crate::ast::ClosureExpr, edits: &mut Vec<Edit>) {
    for p in &cl.params {
        if let Some(ty) = &p.ty {
            collect_type_edits(source, ty, edits);
        }
    }
    if let Some(ret) = &cl.return_type {
        collect_type_edits(source, ret, edits);
    }
    match &cl.body {
        ClosureBody::Expr(e) => collect_expr_edits(source, e, edits),
        ClosureBody::Block(b) => collect_block_edits(source, b, edits),
    }
}

fn collect_call_arg_edits(
    source: &str,
    args: &[crate::ast::CallArg],
    container_end: usize,
    edits: &mut Vec<Edit>,
) {
    for arg in args {
        collect_expr_edits(source, &arg.value, edits);
    }
    if let Some(last) = args.last() {
        push_multiline_trailing_comma(source, last.span.end, container_end, edits);
    }
}

fn push_multiline_trailing_comma(
    source: &str,
    last_end: usize,
    container_end: usize,
    edits: &mut Vec<Edit>,
) {
    if let Some(edit) = ensure_multiline_trailing_comma(source, last_end, container_end) {
        edits.push(edit);
    }
}

/// Skips horizontal spaces/tabs and single-line nested block comments `/* ... */`.
/// Returns `(new_pos, saw_newline_in_comment)`.
fn skip_same_line_ws_and_comments(bytes: &[u8], mut pos: usize, limit: usize) -> (usize, bool) {
    while pos < limit {
        match bytes[pos] {
            b' ' | b'\t' => pos += 1,
            b'/' if pos + 1 < limit && bytes[pos + 1] == b'*' => {
                let start = pos;
                pos += 2;
                let mut depth = 1usize;
                let mut comment_has_nl = false;
                while pos < limit && depth > 0 {
                    if pos + 1 < limit && bytes[pos] == b'/' && bytes[pos + 1] == b'*' {
                        depth += 1;
                        pos += 2;
                    } else if pos + 1 < limit && bytes[pos] == b'*' && bytes[pos + 1] == b'/' {
                        depth -= 1;
                        pos += 2;
                    } else {
                        if bytes[pos] == b'\n' || bytes[pos] == b'\r' {
                            comment_has_nl = true;
                        }
                        pos += 1;
                    }
                }
                if comment_has_nl {
                    return (start, true);
                }
            }
            _ => break,
        }
    }
    (pos, false)
}

/// If a declaration item ending at `item_end` is followed on the same line by `,` and then
/// only horizontal whitespace / comments before a line break, returns an edit deleting that `,`.
fn drop_line_end_comma(source: &str, item_end: usize, limit: usize) -> Option<Edit> {
    let bytes = source.as_bytes();
    let limit = limit.min(bytes.len());
    let (pos, saw_nl) = skip_same_line_ws_and_comments(bytes, item_end, limit);
    if saw_nl || pos >= limit || bytes[pos] != b',' {
        return None;
    }
    let comma_pos = pos;
    let (after, comment_has_nl) = skip_same_line_ws_and_comments(bytes, comma_pos + 1, limit);
    if comment_has_nl {
        return Some(Edit {
            start: comma_pos,
            end: comma_pos + 1,
            replacement: "",
        });
    }
    if after < limit {
        if bytes[after] == b'\n' || bytes[after] == b'\r' {
            return Some(Edit {
                start: comma_pos,
                end: comma_pos + 1,
                replacement: "",
            });
        }
        if after + 1 < limit && bytes[after] == b'/' && bytes[after + 1] == b'/' {
            // Line comment runs to end of line, so the comma precedes the line end.
            return Some(Edit {
                start: comma_pos,
                end: comma_pos + 1,
                replacement: "",
            });
        }
    }
    None
}

/// If a value list's last item (ending at `last_end`) has no comma before the closing
/// delimiter at `container_end - 1` and crosses at least one line break before that closer,
/// returns an edit inserting `,` immediately at `last_end`.
fn ensure_multiline_trailing_comma(
    source: &str,
    last_end: usize,
    container_end: usize,
) -> Option<Edit> {
    let bytes = source.as_bytes();
    let limit = container_end.saturating_sub(1).min(bytes.len());
    if last_end >= limit {
        return None;
    }
    let mut pos = last_end;
    let mut saw_newline = false;
    while pos < limit {
        match bytes[pos] {
            b',' => return None,
            b' ' | b'\t' => pos += 1,
            b'\n' | b'\r' => {
                saw_newline = true;
                pos += 1;
            }
            b'/' if pos + 1 < limit && bytes[pos + 1] == b'/' => {
                pos += 2;
                while pos < limit && bytes[pos] != b'\n' && bytes[pos] != b'\r' {
                    pos += 1;
                }
            }
            b'/' if pos + 1 < limit && bytes[pos + 1] == b'*' => {
                pos += 2;
                let mut depth = 1usize;
                while pos < limit && depth > 0 {
                    if pos + 1 < limit && bytes[pos] == b'/' && bytes[pos + 1] == b'*' {
                        depth += 1;
                        pos += 2;
                    } else if pos + 1 < limit && bytes[pos] == b'*' && bytes[pos + 1] == b'/' {
                        depth -= 1;
                        pos += 2;
                    } else {
                        if bytes[pos] == b'\n' || bytes[pos] == b'\r' {
                            saw_newline = true;
                        }
                        pos += 1;
                    }
                }
            }
            _ => pos += 1,
        }
    }
    if saw_newline {
        Some(Edit {
            start: last_end,
            end: last_end,
            replacement: ",",
        })
    } else {
        None
    }
}
