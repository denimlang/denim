//! Pretty-printing for C11 expressions, initializers, and literals.

use std::fmt::Write as _;

use denim_sema::{FloatKind, IntKind};

use crate::c_ast::{
    CBitOp, CCmpOp, CDivOp, CExpr, CExprKind, CFloatOp, CInit, CShiftOp, CTree, CType, CWrapOp,
};

use super::decl::{c_int_type, c_unsigned_for, print_type};

pub(super) fn print_init(out: &mut String, tree: &CTree, init: &CInit) {
    match init {
        CInit::Expr(e) => print_expr(out, tree, e),
        CInit::Zero => out.push_str("{0}"),
        CInit::StructFields(fields) => {
            out.push_str("{ ");
            for (i, (fname, finit)) in fields.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                let _ = write!(out, ".{fname} = ");
                print_init(out, tree, finit);
            }
            out.push_str(" }");
        }
        CInit::ArrayElems(elems) => {
            out.push_str("{ ");
            for (i, elem) in elems.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                print_init(out, tree, elem);
            }
            out.push_str(" }");
        }
    }
}

pub(super) fn print_expr(out: &mut String, tree: &CTree, expr: &CExpr) {
    match &expr.kind {
        CExprKind::Ident(name) => out.push_str(name),
        CExprKind::Implicit(inner) => print_expr(out, tree, &tree[*inner]),
        CExprKind::IntLit(val, k) => print_int_lit(out, *val, *k),
        CExprKind::FloatLit { bits, kind } => print_float_lit(out, *bits, *kind),
        CExprKind::BoolLit(b) => out.push_str(if *b { "true" } else { "false" }),
        CExprKind::StringLit(s) => print_c_string(out, s),
        CExprKind::Cmp { op, lhs, rhs } => {
            out.push('(');
            print_cmp_inner(out, tree, *op, &tree[*lhs], &tree[*rhs]);
            out.push(')');
        }
        CExprKind::LogicalAnd(lhs, rhs) => {
            print_paren_infix(out, tree, &tree[*lhs], " && ", &tree[*rhs])
        }
        CExprKind::LogicalOr(lhs, rhs) => {
            print_paren_infix(out, tree, &tree[*lhs], " || ", &tree[*rhs])
        }
        CExprKind::BoolNot(inner) => print_wrapped(out, tree, "(!", &tree[*inner], ")"),
        CExprKind::BitNot { expr: inner, kind } => {
            let ty = c_int_type(*kind);
            let _ = write!(out, "({ty})(~(");
            print_expr(out, tree, &tree[*inner]);
            out.push_str("))");
        }
        CExprKind::FloatNeg(inner) => print_wrapped(out, tree, "(-", &tree[*inner], ")"),
        CExprKind::FloatArith { op, lhs, rhs } => {
            print_float_arith(out, tree, *op, &tree[*lhs], &tree[*rhs])
        }
        CExprKind::Bitwise { .. }
        | CExprKind::WrapNeg { .. }
        | CExprKind::WrapArith { .. }
        | CExprKind::DivRem { .. }
        | CExprKind::Shift { .. } => print_int_op_expr(out, tree, expr),
        CExprKind::IntCast { expr: inner, to } => {
            let _ = write!(out, "({})(", c_int_type(*to));
            print_expr(out, tree, &tree[*inner]);
            out.push(')');
        }
        CExprKind::Cast { ty, expr: inner } => {
            out.push('(');
            print_type(out, tree, ty);
            out.push_str(")(");
            print_expr(out, tree, &tree[*inner]);
            out.push(')');
        }
        CExprKind::SizeOf(ty) => {
            out.push_str("sizeof(");
            print_type(out, tree, ty);
            out.push(')');
        }
        CExprKind::AlignOf(ty) => {
            out.push_str("_Alignof(");
            print_type(out, tree, ty);
            out.push(')');
        }
        CExprKind::PtrArith { ptr, offset, sub } => {
            print_paren_infix(
                out,
                tree,
                &tree[*ptr],
                if *sub { " - " } else { " + " },
                &tree[*offset],
            );
        }
        CExprKind::SizeMul(lhs, rhs) => {
            print_paren_infix(out, tree, &tree[*lhs], " * ", &tree[*rhs])
        }
        CExprKind::SizeDiv(lhs, rhs) => {
            print_paren_infix(out, tree, &tree[*lhs], " / ", &tree[*rhs])
        }
        CExprKind::Index { arr, index } => {
            print_expr(out, tree, &tree[*arr]);
            out.push('[');
            print_expr(out, tree, &tree[*index]);
            out.push(']');
        }
        CExprKind::Field {
            base,
            name,
            via_ptr,
        } => {
            // A cast binds more loosely than `->` and `.`.
            if matches!(tree[*base].kind, CExprKind::Cast { .. }) {
                print_wrapped(out, tree, "(", &tree[*base], ")");
            } else {
                print_expr(out, tree, &tree[*base]);
            }
            out.push_str(if *via_ptr { "->" } else { "." });
            out.push_str(name);
        }
        CExprKind::AddrOf(inner) => print_wrapped(out, tree, "(&", &tree[*inner], ")"),
        CExprKind::Deref(inner) => print_wrapped(out, tree, "(*", &tree[*inner], ")"),
        CExprKind::Call { callee, args } => {
            out.push_str(callee);
            print_call_args(out, tree, args);
        }
        CExprKind::CallIndirect { fn_expr, args } => {
            print_expr(out, tree, &tree[*fn_expr]);
            print_call_args(out, tree, args);
        }
        CExprKind::CompoundLit { ty, init } => {
            out.push('(');
            print_type(out, tree, ty);
            out.push(')');
            print_init(out, tree, &tree[*init]);
        }
        CExprKind::Ternary {
            cond,
            then_expr,
            else_expr,
        } => print_ternary(
            out,
            tree,
            &tree[*cond],
            &tree[*then_expr],
            &tree[*else_expr],
        ),
        CExprKind::CastToCInt(inner) => print_wrapped(out, tree, "(int)(", &tree[*inner], ")"),
        CExprKind::CastToSize(inner) => print_wrapped(out, tree, "(size_t)(", &tree[*inner], ")"),
        CExprKind::SliceConstruct { .. } => print_slice_construct_expr(out, tree, expr),
    }
}

fn print_float_arith(out: &mut String, tree: &CTree, op: CFloatOp, lhs: &CExpr, rhs: &CExpr) {
    let sym = match op {
        CFloatOp::Add => " + ",
        CFloatOp::Sub => " - ",
        CFloatOp::Mul => " * ",
        CFloatOp::Div => " / ",
    };
    print_paren_infix(out, tree, lhs, sym, rhs);
}

fn print_slice_construct_expr(out: &mut String, tree: &CTree, expr: &CExpr) {
    let CExprKind::SliceConstruct {
        view_ty,
        data_ptr,
        empty_sentinel,
        start,
        end,
        inclusive,
        is_string,
    } = &expr.kind
    else {
        unreachable!();
    };
    print_slice_construct(
        out,
        tree,
        view_ty,
        &tree[*data_ptr],
        empty_sentinel,
        &tree[*start],
        &tree[*end],
        *inclusive,
        *is_string,
    );
}

fn print_ternary(
    out: &mut String,
    tree: &CTree,
    cond: &CExpr,
    then_expr: &CExpr,
    else_expr: &CExpr,
) {
    out.push('(');
    print_expr(out, tree, cond);
    out.push_str(" ? ");
    print_expr(out, tree, then_expr);
    out.push_str(" : ");
    print_expr(out, tree, else_expr);
    out.push(')');
}

fn print_paren_infix(out: &mut String, tree: &CTree, lhs: &CExpr, op: &str, rhs: &CExpr) {
    out.push('(');
    print_expr(out, tree, lhs);
    out.push_str(op);
    print_expr(out, tree, rhs);
    out.push(')');
}

fn print_wrapped(out: &mut String, tree: &CTree, prefix: &str, inner: &CExpr, suffix: &str) {
    out.push_str(prefix);
    print_expr(out, tree, inner);
    out.push_str(suffix);
}

fn print_call_args(out: &mut String, tree: &CTree, args: &[CExpr]) {
    out.push('(');
    for (i, a) in args.iter().enumerate() {
        if i > 0 {
            out.push_str(", ");
        }
        print_expr(out, tree, a);
    }
    out.push(')');
}

fn print_int_op_expr(out: &mut String, tree: &CTree, expr: &CExpr) {
    match &expr.kind {
        CExprKind::Bitwise { op, lhs, rhs, kind } => {
            let op_s = match op {
                CBitOp::And => "&",
                CBitOp::Or => "|",
                CBitOp::Xor => "^",
            };
            let ty = c_int_type(*kind);
            let _ = write!(out, "({ty})(");
            print_expr(out, tree, &tree[*lhs]);
            let _ = write!(out, " {op_s} ");
            print_expr(out, tree, &tree[*rhs]);
            out.push(')');
        }
        CExprKind::WrapNeg { kind, expr: inner } => {
            let dst = c_int_type(*kind);
            let uty = c_unsigned_for(*kind);
            let promo = if kind.bit_width() < 32 {
                "uint32_t"
            } else {
                uty
            };
            let _ = write!(out, "({dst})(({promo})0 - ");
            print_unsigned_promo(out, tree, &tree[*inner], *kind);
            out.push(')');
        }
        CExprKind::WrapArith { op, kind, lhs, rhs } => {
            let op_s = match op {
                CWrapOp::Add => "+",
                CWrapOp::Sub => "-",
                CWrapOp::Mul => "*",
            };
            let dst = c_int_type(*kind);
            let _ = write!(out, "({dst})(");
            print_unsigned_promo(out, tree, &tree[*lhs], *kind);
            let _ = write!(out, " {op_s} ");
            print_unsigned_promo(out, tree, &tree[*rhs], *kind);
            out.push(')');
        }
        CExprKind::DivRem { op, kind, lhs, rhs } => {
            if *op == CDivOp::Rem && kind.is_signed() {
                let _ = write!(out, "denim_rt_rem_{}(", kind.name());
                print_expr(out, tree, &tree[*lhs]);
                out.push_str(", ");
                print_expr(out, tree, &tree[*rhs]);
                out.push(')');
                return;
            }
            let op_s = match op {
                CDivOp::Div => "/",
                CDivOp::Rem => "%",
            };
            let dst = c_int_type(*kind);
            let _ = write!(out, "({dst})(");
            print_expr(out, tree, &tree[*lhs]);
            let _ = write!(out, " {op_s} ");
            print_expr(out, tree, &tree[*rhs]);
            out.push(')');
        }
        CExprKind::Shift { op, kind, lhs, rhs } => {
            let dst = c_int_type(*kind);
            match op {
                CShiftOp::Shl => {
                    let _ = write!(out, "({dst})(");
                    print_unsigned_promo(out, tree, &tree[*lhs], *kind);
                    out.push_str(" << (unsigned)");
                    print_expr(out, tree, &tree[*rhs]);
                    out.push(')');
                }
                CShiftOp::Shr => {
                    let _ = write!(out, "({dst})(");
                    print_expr(out, tree, &tree[*lhs]);
                    out.push_str(" >> (unsigned)");
                    print_expr(out, tree, &tree[*rhs]);
                    out.push(')');
                }
            }
        }
        _ => unreachable!("only integer operator variants dispatched here"),
    }
}

#[allow(clippy::too_many_arguments)]
fn print_slice_construct(
    out: &mut String,
    tree: &CTree,
    view_ty: &CType,
    data_ptr: &CExpr,
    empty_sentinel: &str,
    start: &CExpr,
    end: &CExpr,
    inclusive: bool,
    is_string: bool,
) {
    out.push('(');
    print_type(out, tree, view_ty);
    if is_string {
        out.push_str("){ .data = ((");
        print_expr(out, tree, data_ptr);
        out.push_str(") != NULL ? (");
        print_expr(out, tree, data_ptr);
        out.push_str(") + (");
        print_expr(out, tree, start);
        out.push_str(") : \"\"), .len = ");
    } else if matches!(&data_ptr.kind, CExprKind::Ident(name) if name == "NULL") {
        let _ = write!(out, "){{ .data = &{empty_sentinel}, .len = ");
    } else {
        out.push_str("){ .data = ((");
        print_expr(out, tree, data_ptr);
        out.push_str(") != NULL ? (");
        print_expr(out, tree, data_ptr);
        out.push_str(") + (");
        print_expr(out, tree, start);
        let _ = write!(out, ") : &{empty_sentinel}), .len = ");
    }
    if inclusive {
        out.push_str("((");
        print_expr(out, tree, end);
        out.push_str(") - (");
        print_expr(out, tree, start);
        out.push_str(")) + 1");
    } else {
        out.push('(');
        print_expr(out, tree, end);
        out.push_str(") - (");
        print_expr(out, tree, start);
        out.push(')');
    }
    if is_string {
        out.push_str(", .alloc = NULL }");
    } else {
        out.push_str(" }");
    }
}

pub(super) fn print_int_lit(out: &mut String, val: i128, k: IntKind) {
    match k {
        IntKind::I32 | IntKind::Int if val == i128::from(i32::MIN) => {
            out.push_str("(-2147483647 - 1)");
        }
        IntKind::I64 | IntKind::Int if val == i128::from(i64::MIN) => {
            out.push_str("(-9223372036854775807LL - 1)");
        }
        IntKind::Int if val < i128::from(i32::MIN) || val > i128::from(i32::MAX) => {
            let _ = write!(out, "{val}LL");
        }
        IntKind::I64 => {
            let _ = write!(out, "{val}LL");
        }
        // Also where `char` is signed and `val` is above 127.
        IntKind::CChar => {
            let _ = write!(out, "(char){val}");
        }
        IntKind::U32 | IntKind::W32 => {
            let _ = write!(out, "{val}U");
        }
        IntKind::U64 | IntKind::W64 => {
            let _ = write!(out, "{val}ULL");
        }
        _ => {
            let _ = write!(out, "{val}");
        }
    }
}

pub(super) fn print_float_lit(out: &mut String, bits: u64, kind: FloatKind) {
    match kind {
        FloatKind::F64 => {
            let sign = (bits >> 63) != 0;
            let exp_bits = ((bits >> 52) & 0x7FF) as i32;
            let mant = bits & 0x000F_FFFF_FFFF_FFFF;
            if exp_bits == 0x7FF {
                if mant != 0 {
                    out.push_str("__builtin_nan(\"\")");
                } else if sign {
                    out.push_str("(-__builtin_inf())");
                } else {
                    out.push_str("__builtin_inf()");
                }
                return;
            }
            if exp_bits == 0 && mant == 0 {
                out.push_str(if sign { "(-0x0p+0)" } else { "0x0p+0" });
                return;
            }
            let (lead, exp) = if exp_bits == 0 {
                ('0', -1022)
            } else {
                ('1', exp_bits - 1023)
            };
            let hex = format!("{mant:013x}");
            let trimmed = hex.trim_end_matches('0');
            if sign {
                out.push_str("(-");
            }
            if trimmed.is_empty() {
                let _ = write!(out, "0x{lead}p{exp:+}");
            } else {
                let _ = write!(out, "0x{lead}.{trimmed}p{exp:+}");
            }
            if sign {
                out.push(')');
            }
        }
        FloatKind::F32 => {
            let b32 = bits as u32;
            let sign = (b32 >> 31) != 0;
            let exp_bits = ((b32 >> 23) & 0xFF) as i32;
            let mant = b32 & 0x007F_FFFF;
            if exp_bits == 0xFF {
                if mant != 0 {
                    out.push_str("__builtin_nanf(\"\")");
                } else if sign {
                    out.push_str("(-__builtin_inff())");
                } else {
                    out.push_str("__builtin_inff()");
                }
                return;
            }
            if exp_bits == 0 && mant == 0 {
                out.push_str(if sign { "(-0x0p+0f)" } else { "0x0p+0f" });
                return;
            }
            let (lead, exp) = if exp_bits == 0 {
                ('0', -126)
            } else {
                ('1', exp_bits - 127)
            };
            let hex = format!("{:06x}", mant << 1);
            let trimmed = hex.trim_end_matches('0');
            if sign {
                out.push_str("(-");
            }
            if trimmed.is_empty() {
                let _ = write!(out, "0x{lead}p{exp:+}f");
            } else {
                let _ = write!(out, "0x{lead}.{trimmed}p{exp:+}f");
            }
            if sign {
                out.push(')');
            }
        }
    }
}

pub(super) fn print_c_string(out: &mut String, s: &str) {
    out.push('"');
    escape_c_str_body(out, s);
    out.push('"');
}

pub(super) fn escape_c_str_body(out: &mut String, s: &str) {
    let mut prev_q = false;
    for ch in s.chars() {
        match ch {
            '\\' => out.push_str("\\\\"),
            '"' => out.push_str("\\\""),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '?' if prev_q => out.push_str("\\?"),
            c if c == '\0' || c.is_control() => {
                // 3-digit octal escapes stop after 3 octal digits, so following
                // digits or hex characters are never absorbed into the escape.
                let mut buf = [0u8; 4];
                for &b in c.encode_utf8(&mut buf).as_bytes() {
                    let _ = write!(out, "\\{b:03o}");
                }
            }
            c => out.push(c),
        }
        prev_q = ch == '?';
    }
}

pub(super) fn print_cmp_inner(
    out: &mut String,
    tree: &CTree,
    op: CCmpOp,
    lhs: &CExpr,
    rhs: &CExpr,
) {
    let op_s = match op {
        CCmpOp::Eq => "==",
        CCmpOp::NotEq => "!=",
        CCmpOp::Lt => "<",
        CCmpOp::LtEq => "<=",
        CCmpOp::Gt => ">",
        CCmpOp::GtEq => ">=",
    };
    print_expr(out, tree, lhs);
    let _ = write!(out, " {op_s} ");
    print_expr(out, tree, rhs);
}

fn print_unsigned_promo(out: &mut String, tree: &CTree, expr: &CExpr, kind: IntKind) {
    let uty = c_unsigned_for(kind);
    if kind.bit_width() < 32 {
        if kind.is_signed() {
            let _ = write!(out, "(uint32_t)({uty})");
        } else {
            out.push_str("(uint32_t)");
        }
    } else if kind.is_signed() {
        let _ = write!(out, "({uty})");
    }
    print_expr(out, tree, expr);
}
