//! Pretty-printing for C11 statements and runtime check invocations.

use std::fmt::Write as _;

use denim_sema::IntKind;

use crate::c_ast::{CCheck, CExpr, CExprKind, CFmtPart, CStmt, CTree, CWrapOp};

use super::decl::{c_int_type, c_type_suffix, print_decl};
use super::expr::{escape_c_str_body, print_c_string, print_cmp_inner, print_expr, print_init};

#[derive(Default)]
pub(super) struct ColdTrapSink {
    pub(super) defs: String,
    next_id: usize,
}

impl ColdTrapSink {
    fn emit_site(&mut self, params: &str, body: &str) -> String {
        let id = self.next_id;
        self.next_id += 1;
        let name = format!("denim_rt_ts_{id}");
        let _ = writeln!(
            self.defs,
            "static DENIM_COLD void {name}({params}) {{ {body}; }}"
        );
        name
    }
}

fn c_int_from_suffix(suf: &str) -> Option<&'static str> {
    Some(match suf {
        "int" => "intptr_t",
        "i8" => "int8_t",
        "i16" => "int16_t",
        "i32" => "int32_t",
        "i64" => "int64_t",
        "u8" => "uint8_t",
        "u16" => "uint16_t",
        "u32" => "uint32_t",
        "u64" => "uint64_t",
        "w8" => "uint8_t",
        "w16" => "uint16_t",
        "w32" => "uint32_t",
        "w64" => "uint64_t",
        _ => return None,
    })
}

fn byte_kind(k: IntKind) -> IntKind {
    if k == IntKind::CChar { IntKind::U8 } else { k }
}

fn push_indent(out: &mut String, indent: usize) {
    for _ in 0..indent {
        out.push(' ');
    }
}

fn print_cond_expr(out: &mut String, tree: &CTree, cond: &CExpr) {
    match &cond.kind {
        CExprKind::Cmp { op, lhs, rhs } => {
            print_cmp_inner(out, tree, *op, &tree[*lhs], &tree[*rhs])
        }
        CExprKind::LogicalAnd(lhs, rhs) => {
            print_expr(out, tree, &tree[*lhs]);
            out.push_str(" && ");
            print_expr(out, tree, &tree[*rhs]);
        }
        CExprKind::LogicalOr(lhs, rhs) => {
            print_expr(out, tree, &tree[*lhs]);
            out.push_str(" || ");
            print_expr(out, tree, &tree[*rhs]);
        }
        _ => print_expr(out, tree, cond),
    }
}

pub(super) fn print_stmt(
    out: &mut String,
    tree: &CTree,
    stmt: &CStmt,
    indent: usize,
    traps: &mut ColdTrapSink,
) {
    match stmt {
        CStmt::Label(label) => {
            let _ = writeln!(out, "{label}:");
        }
        CStmt::Assign { lhs, rhs } => {
            push_indent(out, indent);
            print_expr(out, tree, lhs);
            out.push_str(" = ");
            if !try_print_fused_checked_call(out, tree, rhs, traps) {
                print_expr(out, tree, rhs);
            }
            out.push_str(";\n");
        }
        CStmt::Check(check, check_id) => {
            push_indent(out, indent);
            print_check(out, tree, check, *check_id, traps);
            out.push_str(";\n");
        }
        CStmt::Expr(expr) => {
            push_indent(out, indent);
            if !try_print_fused_checked_call(out, tree, expr, traps) {
                print_expr(out, tree, expr);
            }
            out.push_str(";\n");
        }
        CStmt::Goto(label) => {
            push_indent(out, indent);
            let _ = writeln!(out, "goto {label};");
        }
        CStmt::IfGoto {
            cond,
            then_label,
            else_label,
        } => {
            push_indent(out, indent);
            out.push_str("if (");
            print_cond_expr(out, tree, cond);
            let _ = writeln!(
                out,
                ") {{ goto {then_label}; }} else {{ goto {else_label}; }}"
            );
        }
        CStmt::If {
            cond,
            then_body,
            else_body,
        } => print_if_stmt(out, tree, cond, then_body, else_body, indent, traps),
        CStmt::While { cond, body } => print_while_stmt(out, tree, cond, body, indent, traps),
        CStmt::Return(None) => {
            push_indent(out, indent);
            out.push_str("return;\n");
        }
        CStmt::Return(Some(expr)) => {
            push_indent(out, indent);
            out.push_str("return ");
            print_expr(out, tree, expr);
            out.push_str(";\n");
        }
        CStmt::FprintfStderr { fmt_parts, args } => {
            print_fmt_call(out, tree, "denim_rt_eprintf(", fmt_parts, args, indent);
        }
        CStmt::Trap {
            file,
            line,
            use_call_loc,
            check_id,
            message,
        } => print_trap_stmt(
            out,
            file,
            *line,
            *use_call_loc,
            *check_id,
            message,
            indent,
            traps,
        ),
        CStmt::TrapFmt {
            file,
            line,
            use_call_loc,
            check_id,
            fmt_parts,
            args,
        } => print_trap_fmt_stmt(
            out,
            tree,
            file,
            *line,
            *use_call_loc,
            *check_id,
            fmt_parts,
            args,
            indent,
        ),
        CStmt::VarDecl { name, ty, init } => {
            push_indent(out, indent);
            print_decl(out, tree, name, ty);
            out.push_str(" = ");
            print_init(out, tree, init);
            out.push_str(";\n");
        }
        CStmt::LineDirective { file, line } => print_line_directive(out, file, *line),
        CStmt::LeakCheckExit => print_leak_check_exit(out),
        CStmt::Assume(cond) => {
            push_indent(out, indent);
            out.push_str("DENIM_ASSUME(");
            print_cond_expr(out, tree, cond);
            out.push_str(");\n");
        }
    }
}

/// Outlines `(file, line, check_id)` of a fused `denim_rt_check_{add,sub,mul,neg}_*` call
/// emitted by `try_emit_fused_checked_arith` into a per-site cold trap wrapper.
fn try_print_fused_checked_call(
    out: &mut String,
    tree: &CTree,
    expr: &CExpr,
    traps: &mut ColdTrapSink,
) -> bool {
    let CExprKind::Call { callee, args } = &expr.kind else {
        return false;
    };
    let Some(rest) = callee.strip_prefix("denim_rt_check_") else {
        return false;
    };
    let (op_prefix, suf, is_neg) = if let Some(s) = rest.strip_prefix("add_") {
        ("add", s, false)
    } else if let Some(s) = rest.strip_prefix("sub_") {
        ("sub", s, false)
    } else if let Some(s) = rest.strip_prefix("mul_") {
        ("mul", s, false)
    } else if let Some(s) = rest.strip_prefix("neg_") {
        ("neg", s, true)
    } else {
        return false;
    };
    let Some(ty) = c_int_from_suffix(suf) else {
        return false;
    };
    let expected_len = if is_neg { 4 } else { 5 };
    if args.len() != expected_len {
        return false;
    }
    let val_count = if is_neg { 1 } else { 2 };
    let (CExprKind::StringLit(file), CExprKind::IntLit(line, _), CExprKind::IntLit(check_id, _)) = (
        &args[val_count].kind,
        &args[val_count + 1].kind,
        &args[val_count + 2].kind,
    ) else {
        return false;
    };
    let mut call_body = String::new();
    let (params, val_names) = if is_neg {
        (format!("{ty} a"), "a")
    } else {
        (format!("{ty} a, {ty} b"), "a, b")
    };
    let _ = write!(call_body, "denim_rt_fail_{op_prefix}_{suf}({val_names}, ");
    print_c_string(&mut call_body, file);
    let _ = write!(call_body, ", {line}, {check_id})");
    let site = traps.emit_site(&params, &call_body);

    let _ = write!(out, "{callee}(");
    print_expr(out, tree, &args[0]);
    if !is_neg {
        out.push_str(", ");
        print_expr(out, tree, &args[1]);
    }
    let _ = write!(out, ", {site})");
    true
}

fn print_leak_check_exit(out: &mut String) {
    out.push_str(
        "#ifdef DENIM_CHECK_LEAKS\n\
         \x20\x20\x20\x20if (denim_rt_live_allocs != 0) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20denim_rt_report_leaks(denim_rt_live_allocs);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20return 99;\n\
         \x20\x20\x20\x20}\n\
         #endif\n",
    );
}

fn print_fmt_call(
    out: &mut String,
    tree: &CTree,
    prefix: &str,
    fmt_parts: &[CFmtPart],
    args: &[CExpr],
    indent: usize,
) {
    push_indent(out, indent);
    out.push_str(prefix);
    print_fmt_parts(out, fmt_parts);
    for arg in args {
        out.push_str(", ");
        print_expr(out, tree, arg);
    }
    out.push_str(");\n");
}

fn is_trap_only_body(body: &[CStmt]) -> bool {
    let mut saw_trap = false;
    for stmt in body {
        match stmt {
            CStmt::LineDirective { .. } => {}
            CStmt::Trap { .. } | CStmt::TrapFmt { .. } => saw_trap = true,
            _ => return false,
        }
    }
    saw_trap
}

fn print_if_stmt(
    out: &mut String,
    tree: &CTree,
    cond: &CExpr,
    then_body: &[CStmt],
    else_body: &[CStmt],
    indent: usize,
    traps: &mut ColdTrapSink,
) {
    push_indent(out, indent);
    let unlikely = else_body.is_empty() && is_trap_only_body(then_body);
    if unlikely {
        out.push_str("if (DENIM_UNLIKELY(");
        print_cond_expr(out, tree, cond);
        out.push_str(")) {\n");
    } else {
        out.push_str("if (");
        print_cond_expr(out, tree, cond);
        out.push_str(") {\n");
    }
    for s in then_body {
        print_stmt(out, tree, s, indent + 4, traps);
    }
    push_indent(out, indent);
    if else_body.is_empty() {
        out.push_str("}\n");
    } else {
        out.push_str("} else {\n");
        for s in else_body {
            print_stmt(out, tree, s, indent + 4, traps);
        }
        push_indent(out, indent);
        out.push_str("}\n");
    }
}

fn print_while_stmt(
    out: &mut String,
    tree: &CTree,
    cond: &CExpr,
    body: &[CStmt],
    indent: usize,
    traps: &mut ColdTrapSink,
) {
    push_indent(out, indent);
    out.push_str("while (");
    print_cond_expr(out, tree, cond);
    out.push_str(") {\n");
    for s in body {
        print_stmt(out, tree, s, indent + 4, traps);
    }
    push_indent(out, indent);
    out.push_str("}\n");
}

#[allow(clippy::too_many_arguments)]
fn print_trap_stmt(
    out: &mut String,
    file: &str,
    line: u32,
    use_call_loc: bool,
    check_id: u32,
    message: &str,
    indent: usize,
    traps: &mut ColdTrapSink,
) {
    push_indent(out, indent);
    if use_call_loc {
        let mut body = String::new();
        let _ = write!(body, "denim_rt_trap(file, line, {check_id}, \"%s\", ");
        print_c_string(&mut body, message);
        body.push(')');
        let site = traps.emit_site("const char *file, int32_t line", &body);
        let _ = writeln!(out, "{site}(denim_call_file, denim_call_line);");
    } else {
        let mut body = String::from("denim_rt_trap(");
        print_c_string(&mut body, file);
        let _ = write!(body, ", {line}, {check_id}, \"%s\", ");
        print_c_string(&mut body, message);
        body.push(')');
        let site = traps.emit_site("void", &body);
        let _ = writeln!(out, "{site}();");
    }
}

#[allow(clippy::too_many_arguments)]
fn print_trap_fmt_stmt(
    out: &mut String,
    tree: &CTree,
    file: &str,
    line: u32,
    use_call_loc: bool,
    check_id: u32,
    fmt_parts: &[CFmtPart],
    args: &[CExpr],
    indent: usize,
) {
    push_indent(out, indent);
    out.push_str("denim_rt_trap(");
    if use_call_loc {
        let _ = write!(out, "denim_call_file, denim_call_line, {check_id}, ");
    } else {
        print_c_string(out, file);
        let _ = write!(out, ", {line}, {check_id}, ");
    }
    print_fmt_parts(out, fmt_parts);
    for arg in args {
        out.push_str(", ");
        print_expr(out, tree, arg);
    }
    out.push_str(");\n");
}

fn print_fmt_parts(out: &mut String, parts: &[CFmtPart]) {
    if parts.is_empty() {
        out.push_str("\"\"");
        return;
    }
    let mut in_str = false;
    let mut first = true;
    for part in parts {
        match part {
            CFmtPart::Literal(s) => {
                if !in_str {
                    if !first {
                        out.push(' ');
                    }
                    out.push('"');
                    in_str = true;
                    first = false;
                }
                escape_c_str_body(out, s);
            }
            CFmtPart::Macro(m) => {
                if !in_str {
                    if !first {
                        out.push(' ');
                    }
                    out.push('"');
                    in_str = true;
                    first = false;
                }
                let spec = match *m {
                    "PRId8" | "PRId16" | "PRId32" => "d",
                    "PRIu8" | "PRIu16" | "PRIu32" => "u",
                    "PRId64" => "lld",
                    "PRIu64" => "llu",
                    "PRIdPTR" => "td",
                    other => other,
                };
                out.push_str(spec);
            }
        }
    }
    if in_str {
        out.push('"');
    }
}

fn print_shift_count_arg(out: &mut String, tree: &CTree, expr: &CExpr, unsigned64: bool) {
    if unsigned64 {
        // Clamp large uint64_t shift counts to 64 so passing as int64_t never wraps negative.
        out.push_str("((");
        print_expr(out, tree, expr);
        out.push_str(") > 64ULL ? (int64_t)64 : (int64_t)(");
        print_expr(out, tree, expr);
        out.push_str("))");
    } else {
        out.push_str("(int64_t)(");
        print_expr(out, tree, expr);
        out.push(')');
    }
}

fn emit_fail_site(
    traps: &mut ColdTrapSink,
    params: &str,
    fail_fn: &str,
    val_args: &str,
    file: &str,
    line: u32,
    check_id: u32,
) -> String {
    let mut body = String::new();
    let _ = write!(body, "{fail_fn}(");
    if !val_args.is_empty() {
        body.push_str(val_args);
        body.push_str(", ");
    }
    print_c_string(&mut body, file);
    let _ = write!(body, ", {line}, {check_id})");
    traps.emit_site(params, &body)
}

fn print_check(
    out: &mut String,
    tree: &CTree,
    check: &CCheck,
    check_id: u32,
    traps: &mut ColdTrapSink,
) {
    match check {
        CCheck::ArithOverflow {
            op,
            kind,
            lhs,
            rhs,
            file,
            line,
        } => {
            let (prefix, fail_prefix) = match op {
                CWrapOp::Add => ("denim_rt_check_add", "denim_rt_fail_add"),
                CWrapOp::Sub => ("denim_rt_check_sub", "denim_rt_fail_sub"),
                CWrapOp::Mul => ("denim_rt_check_mul", "denim_rt_fail_mul"),
            };
            let suf = c_type_suffix(*kind);
            let ty = c_int_type(*kind);
            let site = emit_fail_site(
                traps,
                &format!("{ty} a, {ty} b"),
                &format!("{fail_prefix}_{suf}"),
                "a, b",
                file,
                *line,
                check_id,
            );
            let _ = write!(out, "{prefix}_{suf}(");
            print_expr(out, tree, lhs);
            out.push_str(", ");
            print_expr(out, tree, rhs);
            let _ = write!(out, ", {site})");
        }
        CCheck::NegOverflow {
            kind,
            expr,
            file,
            line,
        } => {
            let suf = c_type_suffix(*kind);
            let ty = c_int_type(*kind);
            let site = emit_fail_site(
                traps,
                &format!("{ty} a"),
                &format!("denim_rt_fail_neg_{suf}"),
                "a",
                file,
                *line,
                check_id,
            );
            let _ = write!(out, "denim_rt_check_neg_{suf}(");
            print_expr(out, tree, expr);
            let _ = write!(out, ", {site})");
        }
        CCheck::DivZero {
            kind,
            divisor,
            is_rem,
            file,
            line,
        } => {
            let (prefix, fail_prefix) = if *is_rem {
                ("denim_rt_check_rem_zero", "denim_rt_fail_rem_zero")
            } else {
                ("denim_rt_check_div_zero", "denim_rt_fail_div_zero")
            };
            let suf = c_type_suffix(*kind);
            let site = emit_fail_site(
                traps,
                "void",
                &format!("{fail_prefix}_{suf}"),
                "",
                file,
                *line,
                check_id,
            );
            let _ = write!(out, "{prefix}_{suf}(");
            print_expr(out, tree, divisor);
            let _ = write!(out, ", {site})");
        }
        CCheck::DivOverflow {
            kind,
            lhs,
            rhs,
            file,
            line,
        } => {
            let suf = c_type_suffix(*kind);
            let ty = c_int_type(*kind);
            let site = emit_fail_site(
                traps,
                &format!("{ty} a, {ty} b"),
                &format!("denim_rt_fail_div_overflow_{suf}"),
                "a, b",
                file,
                *line,
                check_id,
            );
            let _ = write!(out, "denim_rt_check_div_overflow_{suf}(");
            print_expr(out, tree, lhs);
            out.push_str(", ");
            print_expr(out, tree, rhs);
            let _ = write!(out, ", {site})");
        }
        CCheck::ShiftRange { .. } | CCheck::ShlOverflow { .. } | CCheck::ConvRange { .. } => {
            print_shift_or_conv_check(out, tree, check, check_id, traps)
        }
        CCheck::Bounds { .. }
        | CCheck::SliceBounds { .. }
        | CCheck::Assert { .. }
        | CCheck::BorrowDistinct { .. } => {
            print_bounds_or_assert_check(out, tree, check, check_id, traps)
        }
    }
}

fn print_bounds_or_assert_check(
    out: &mut String,
    tree: &CTree,
    check: &CCheck,
    check_id: u32,
    traps: &mut ColdTrapSink,
) {
    match check {
        CCheck::Bounds {
            index,
            len,
            file,
            line,
        } => {
            let site = emit_fail_site(
                traps,
                "intptr_t idx, intptr_t len",
                "denim_rt_fail_bounds",
                "idx, len",
                file,
                *line,
                check_id,
            );
            out.push_str("denim_rt_check_bounds(");
            print_expr(out, tree, index);
            out.push_str(", ");
            print_expr(out, tree, len);
            let _ = write!(out, ", {site})");
        }
        CCheck::SliceBounds {
            start,
            end,
            len,
            inclusive,
            file,
            line,
        } => {
            let inc_flag = if *inclusive { "true" } else { "false" };
            let site = emit_fail_site(
                traps,
                "intptr_t s, intptr_t e, intptr_t l",
                "denim_rt_fail_slice",
                &format!("s, e, l, {inc_flag}"),
                file,
                *line,
                check_id,
            );
            out.push_str("denim_rt_check_slice(");
            print_expr(out, tree, start);
            out.push_str(", ");
            print_expr(out, tree, end);
            out.push_str(", ");
            print_expr(out, tree, len);
            let _ = write!(out, ", {inc_flag}, {site})");
        }
        CCheck::Assert { cond, file, line } => {
            let site = emit_fail_site(
                traps,
                "void",
                "denim_rt_fail_assert",
                "",
                file,
                *line,
                check_id,
            );
            out.push_str("denim_rt_check_assert(");
            print_expr(out, tree, cond);
            let _ = write!(out, ", {site})");
        }
        CCheck::BorrowDistinct {
            a_lo,
            a_hi,
            a_incl,
            b_lo,
            b_hi,
            b_incl,
            file,
            line,
        } => {
            let ai = if *a_incl { "true" } else { "false" };
            let bi = if *b_incl { "true" } else { "false" };
            let site = emit_fail_site(
                traps,
                "intptr_t a_lo, intptr_t a_hi, intptr_t b_lo, intptr_t b_hi",
                "denim_rt_fail_borrow_distinct",
                &format!("a_lo, a_hi, {ai}, b_lo, b_hi, {bi}"),
                file,
                *line,
                check_id,
            );
            out.push_str("denim_rt_check_borrow_distinct(");
            print_expr(out, tree, a_lo);
            out.push_str(", ");
            print_expr(out, tree, a_hi);
            let _ = write!(out, ", {ai}, ");
            print_expr(out, tree, b_lo);
            out.push_str(", ");
            print_expr(out, tree, b_hi);
            let _ = write!(out, ", {bi}, {site})");
        }
        _ => unreachable!("only bounds/assert/borrow checks dispatched here"),
    }
}

fn print_shift_or_conv_check(
    out: &mut String,
    tree: &CTree,
    check: &CCheck,
    check_id: u32,
    traps: &mut ColdTrapSink,
) {
    match check {
        CCheck::ShiftRange {
            kind,
            shift,
            shift_unsigned64,
            file,
            line,
        } => {
            let suf = c_type_suffix(*kind);
            let site = emit_fail_site(
                traps,
                "int64_t b",
                &format!("denim_rt_fail_shift_range_{suf}"),
                "b",
                file,
                *line,
                check_id,
            );
            let _ = write!(out, "denim_rt_check_shift_range_{suf}(");
            print_shift_count_arg(out, tree, shift, *shift_unsigned64);
            let _ = write!(out, ", {site})");
        }
        CCheck::ShlOverflow {
            kind,
            lhs,
            rhs,
            rhs_unsigned64,
            file,
            line,
        } => {
            let suf = c_type_suffix(*kind);
            let ty = c_int_type(*kind);
            let site = emit_fail_site(
                traps,
                &format!("{ty} a, int64_t b"),
                &format!("denim_rt_fail_shl_overflow_{suf}"),
                "a, b",
                file,
                *line,
                check_id,
            );
            let _ = write!(out, "denim_rt_check_shl_overflow_{suf}(");
            print_expr(out, tree, lhs);
            out.push_str(", ");
            print_shift_count_arg(out, tree, rhs, *rhs_unsigned64);
            let _ = write!(out, ", {site})");
        }
        CCheck::ConvRange {
            expr,
            from,
            to,
            file,
            line,
        } => {
            let from_s = c_type_suffix(*from);
            let to_s = c_type_suffix(*to);
            let from_ty = c_int_type(byte_kind(*from));
            let site = emit_fail_site(
                traps,
                &format!("{from_ty} v"),
                &format!("denim_rt_fail_conv_{from_s}_{to_s}"),
                "v",
                file,
                *line,
                check_id,
            );
            let _ = write!(out, "denim_rt_check_conv_{from_s}_{to_s}(");
            print_expr(out, tree, expr);
            let _ = write!(out, ", {site})");
        }
        _ => unreachable!("only shift/conv checks dispatched here"),
    }
}

pub(super) fn print_line_directive(out: &mut String, file: &str, line: u32) {
    let _ = write!(out, "#line {line} ");
    print_c_string(out, file);
    out.push('\n');
}
