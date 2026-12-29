//! Pretty-printing for C11 statements and runtime check invocations.

use std::fmt::Write as _;

use crate::c_ast::{CCheck, CExpr, CFmtPart, CStmt, CWrapOp};

use super::decl::{c_type_suffix, print_decl};
use super::expr::{escape_c_str_body, print_c_string, print_cmp_inner, print_expr, print_init};

fn push_indent(out: &mut String, indent: usize) {
    for _ in 0..indent {
        out.push(' ');
    }
}

fn print_cond_expr(out: &mut String, cond: &CExpr) {
    match cond {
        CExpr::Cmp { op, lhs, rhs } => print_cmp_inner(out, *op, lhs, rhs),
        CExpr::LogicalAnd(lhs, rhs) => {
            print_expr(out, lhs);
            out.push_str(" && ");
            print_expr(out, rhs);
        }
        CExpr::LogicalOr(lhs, rhs) => {
            print_expr(out, lhs);
            out.push_str(" || ");
            print_expr(out, rhs);
        }
        _ => print_expr(out, cond),
    }
}

pub(super) fn print_stmt(out: &mut String, stmt: &CStmt, indent: usize) {
    match stmt {
        CStmt::Label(label) => {
            let _ = writeln!(out, "{label}:");
        }
        CStmt::Assign { lhs, rhs } => {
            push_indent(out, indent);
            print_expr(out, lhs);
            out.push_str(" = ");
            print_expr(out, rhs);
            out.push_str(";\n");
        }
        CStmt::Check(check, check_id) => {
            push_indent(out, indent);
            print_check(out, check, *check_id);
            out.push_str(";\n");
        }
        CStmt::Expr(expr) => {
            push_indent(out, indent);
            print_expr(out, expr);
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
            print_cond_expr(out, cond);
            let _ = writeln!(
                out,
                ") {{ goto {then_label}; }} else {{ goto {else_label}; }}"
            );
        }
        CStmt::If {
            cond,
            then_body,
            else_body,
        } => print_if_stmt(out, cond, then_body, else_body, indent),
        CStmt::While { cond, body } => print_while_stmt(out, cond, body, indent),
        CStmt::Return(None) => {
            push_indent(out, indent);
            out.push_str("return;\n");
        }
        CStmt::Return(Some(expr)) => {
            push_indent(out, indent);
            out.push_str("return ");
            print_expr(out, expr);
            out.push_str(";\n");
        }
        CStmt::FprintfStderr { fmt_parts, args } => {
            print_fmt_call(out, "denim_rt_eprintf(", fmt_parts, args, indent);
        }
        CStmt::Trap {
            file,
            line,
            use_call_loc,
            check_id,
            message,
        } => print_trap_stmt(out, file, *line, *use_call_loc, *check_id, message, indent),
        CStmt::TrapFmt {
            file,
            line,
            use_call_loc,
            check_id,
            fmt_parts,
            args,
        } => print_trap_fmt_stmt(
            out,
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
            print_decl(out, name, ty);
            out.push_str(" = ");
            print_init(out, init);
            out.push_str(";\n");
        }
        CStmt::LineDirective { file, line } => print_line_directive(out, file, *line),
        CStmt::LeakCheckExit => print_leak_check_exit(out),
    }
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
        print_expr(out, arg);
    }
    out.push_str(");\n");
}

fn print_if_stmt(
    out: &mut String,
    cond: &CExpr,
    then_body: &[CStmt],
    else_body: &[CStmt],
    indent: usize,
) {
    push_indent(out, indent);
    out.push_str("if (");
    print_cond_expr(out, cond);
    out.push_str(") {\n");
    for s in then_body {
        print_stmt(out, s, indent + 4);
    }
    push_indent(out, indent);
    if else_body.is_empty() {
        out.push_str("}\n");
    } else {
        out.push_str("} else {\n");
        for s in else_body {
            print_stmt(out, s, indent + 4);
        }
        push_indent(out, indent);
        out.push_str("}\n");
    }
}

fn print_while_stmt(out: &mut String, cond: &CExpr, body: &[CStmt], indent: usize) {
    push_indent(out, indent);
    out.push_str("while (");
    print_cond_expr(out, cond);
    out.push_str(") {\n");
    for s in body {
        print_stmt(out, s, indent + 4);
    }
    push_indent(out, indent);
    out.push_str("}\n");
}

fn print_trap_stmt(
    out: &mut String,
    file: &str,
    line: u32,
    use_call_loc: bool,
    check_id: u32,
    message: &str,
    indent: usize,
) {
    push_indent(out, indent);
    out.push_str("denim_rt_trap(");
    if use_call_loc {
        let _ = write!(
            out,
            "denim_call_file, denim_call_line, {check_id}, \"%s\", "
        );
    } else {
        print_c_string(out, file);
        let _ = write!(out, ", {line}, {check_id}, \"%s\", ");
    }
    print_c_string(out, message);
    out.push_str(");\n");
}

#[allow(clippy::too_many_arguments)]
fn print_trap_fmt_stmt(
    out: &mut String,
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
        print_expr(out, arg);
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

fn print_shift_count_arg(out: &mut String, expr: &CExpr, unsigned64: bool) {
    if unsigned64 {
        // Clamp large uint64_t shift counts to 64 so passing as int64_t never wraps negative.
        out.push_str("((");
        print_expr(out, expr);
        out.push_str(") > 64ULL ? (int64_t)64 : (int64_t)(");
        print_expr(out, expr);
        out.push_str("))");
    } else {
        out.push_str("(int64_t)(");
        print_expr(out, expr);
        out.push(')');
    }
}

fn print_check_loc_suffix(out: &mut String, file: &str, line: u32, check_id: u32) {
    out.push_str(", ");
    print_c_string(out, file);
    let _ = write!(out, ", {line}, {check_id})");
}

fn print_check(out: &mut String, check: &CCheck, check_id: u32) {
    match check {
        CCheck::ArithOverflow {
            op,
            kind,
            lhs,
            rhs,
            file,
            line,
        } => {
            let prefix = match op {
                CWrapOp::Add => "denim_rt_check_add",
                CWrapOp::Sub => "denim_rt_check_sub",
                CWrapOp::Mul => "denim_rt_check_mul",
            };
            let _ = write!(out, "{prefix}_{}(", c_type_suffix(*kind));
            print_expr(out, lhs);
            out.push_str(", ");
            print_expr(out, rhs);
            print_check_loc_suffix(out, file, *line, check_id);
        }
        CCheck::NegOverflow {
            kind,
            expr,
            file,
            line,
        } => {
            let _ = write!(out, "denim_rt_check_neg_{}(", c_type_suffix(*kind));
            print_expr(out, expr);
            print_check_loc_suffix(out, file, *line, check_id);
        }
        CCheck::DivZero {
            kind,
            divisor,
            is_rem,
            file,
            line,
        } => {
            let prefix = if *is_rem {
                "denim_rt_check_rem_zero"
            } else {
                "denim_rt_check_div_zero"
            };
            let _ = write!(out, "{prefix}_{}(", c_type_suffix(*kind));
            print_expr(out, divisor);
            print_check_loc_suffix(out, file, *line, check_id);
        }
        CCheck::DivOverflow {
            kind,
            lhs,
            rhs,
            file,
            line,
        } => {
            let _ = write!(out, "denim_rt_check_div_overflow_{}(", c_type_suffix(*kind));
            print_expr(out, lhs);
            out.push_str(", ");
            print_expr(out, rhs);
            print_check_loc_suffix(out, file, *line, check_id);
        }
        CCheck::ShiftRange { .. } | CCheck::ShlOverflow { .. } | CCheck::ConvRange { .. } => {
            print_shift_or_conv_check(out, check, check_id)
        }
        CCheck::Bounds { .. }
        | CCheck::SliceBounds { .. }
        | CCheck::Assert { .. }
        | CCheck::BorrowDistinct { .. } => print_bounds_or_assert_check(out, check, check_id),
    }
}

fn print_bounds_or_assert_check(out: &mut String, check: &CCheck, check_id: u32) {
    match check {
        CCheck::Bounds {
            index,
            len,
            file,
            line,
        } => {
            out.push_str("denim_rt_check_bounds(");
            print_expr(out, index);
            out.push_str(", ");
            print_expr(out, len);
            print_check_loc_suffix(out, file, *line, check_id);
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
            out.push_str("denim_rt_check_slice(");
            print_expr(out, start);
            out.push_str(", ");
            print_expr(out, end);
            out.push_str(", ");
            print_expr(out, len);
            let _ = write!(out, ", {inc_flag}");
            print_check_loc_suffix(out, file, *line, check_id);
        }
        CCheck::Assert { cond, file, line } => {
            out.push_str("denim_rt_check_assert(");
            print_expr(out, cond);
            print_check_loc_suffix(out, file, *line, check_id);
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
            out.push_str("denim_rt_check_borrow_distinct(");
            print_expr(out, a_lo);
            out.push_str(", ");
            print_expr(out, a_hi);
            out.push_str(if *a_incl { ", true, " } else { ", false, " });
            print_expr(out, b_lo);
            out.push_str(", ");
            print_expr(out, b_hi);
            out.push_str(if *b_incl { ", true" } else { ", false" });
            print_check_loc_suffix(out, file, *line, check_id);
        }
        _ => unreachable!("only bounds/assert/borrow checks dispatched here"),
    }
}

fn print_shift_or_conv_check(out: &mut String, check: &CCheck, check_id: u32) {
    match check {
        CCheck::ShiftRange {
            kind,
            shift,
            shift_unsigned64,
            file,
            line,
        } => {
            let _ = write!(out, "denim_rt_check_shift_range_{}(", c_type_suffix(*kind));
            print_shift_count_arg(out, shift, *shift_unsigned64);
            print_check_loc_suffix(out, file, *line, check_id);
        }
        CCheck::ShlOverflow {
            kind,
            lhs,
            rhs,
            rhs_unsigned64,
            file,
            line,
        } => {
            let _ = write!(out, "denim_rt_check_shl_overflow_{}(", c_type_suffix(*kind));
            print_expr(out, lhs);
            out.push_str(", ");
            print_shift_count_arg(out, rhs, *rhs_unsigned64);
            print_check_loc_suffix(out, file, *line, check_id);
        }
        CCheck::ConvRange {
            expr,
            from,
            to,
            file,
            line,
        } => {
            let _ = write!(
                out,
                "denim_rt_check_conv_{}_{}(",
                c_type_suffix(*from),
                c_type_suffix(*to)
            );
            print_expr(out, expr);
            print_check_loc_suffix(out, file, *line, check_id);
        }
        _ => unreachable!("only shift/conv checks dispatched here"),
    }
}

pub(super) fn print_line_directive(out: &mut String, file: &str, line: u32) {
    let _ = write!(out, "#line {line} ");
    print_c_string(out, file);
    out.push('\n');
}
