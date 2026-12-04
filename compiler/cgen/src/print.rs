//! Pretty-printer for the safe C11 AST (`CFile`).

use std::fmt::Write as _;

use proto_sema::IntKind;

use crate::c_ast::{
    CBitOp, CCheck, CCmpOp, CDivOp, CExpr, CFile, CFmtPart, CFn, CFnProto, CGlobal, CInit,
    CShiftOp, CStmt, CType, CTypedef, CTypedefKind, CWrapOp, RuntimeHelper,
};

/// Prints a `CFile` AST as clean, warning-free C11 source code.
#[must_use]
pub fn print_c_file(file: &CFile) -> String {
    let mut out = String::new();

    // Includes (alphabetical, minimal)
    if file.needs_inttypes_h {
        out.push_str("#include <inttypes.h>\n");
    }
    out.push_str("#include <stdbool.h>\n");
    if file.needs_stddef_h {
        out.push_str("#include <stddef.h>\n");
    }
    out.push_str("#include <stdint.h>\n");
    if file.needs_stdio_h {
        out.push_str("#include <stdio.h>\n");
    }
    if file.needs_stdlib_h {
        out.push_str("#include <stdlib.h>\n");
    }
    if file.needs_string_h {
        out.push_str("#include <string.h>\n");
    }

    // Runtime trap & checked helpers (emitted only when used)
    if file.needs_trap {
        out.push_str(
            "\nstatic _Noreturn void proto_rt_trap(const char *file, int32_t line, const char *msg) {\n\
             \x20\x20\x20\x20fprintf(stderr, \"%s:%d: trap: %s\\n\", file, (int)line, msg);\n\
             \x20\x20\x20\x20exit(1);\n\
             }\n",
        );
    }

    for &helper in &file.helpers {
        out.push('\n');
        print_helper(&mut out, helper);
    }

    // Typedefs
    for td in &file.typedefs {
        out.push('\n');
        print_typedef(&mut out, td);
    }

    // On-demand equality helpers for tagged unions
    for eq_fn in &file.eq_helpers {
        out.push('\n');
        print_fn(&mut out, eq_fn);
    }

    // Globals (`const`)
    for g in &file.globals {
        out.push('\n');
        print_global(&mut out, g);
    }

    // Forward declarations
    if !file.prototypes.is_empty() {
        out.push('\n');
        for proto in &file.prototypes {
            print_proto(&mut out, proto);
            out.push_str(";\n");
        }
    }

    // Function definitions
    for func in &file.functions {
        out.push('\n');
        print_fn(&mut out, func);
    }

    out
}

fn c_int_type(k: IntKind) -> &'static str {
    match k {
        IntKind::Int => "intptr_t",
        IntKind::I32 => "int32_t",
        IntKind::I8 => "int8_t",
        IntKind::I16 => "int16_t",
        IntKind::I64 => "int64_t",
        IntKind::U8 | IntKind::W8 => "uint8_t",
        IntKind::U16 | IntKind::W16 => "uint16_t",
        IntKind::U32 | IntKind::W32 => "uint32_t",
        IntKind::U64 | IntKind::W64 => "uint64_t",
    }
}

fn c_unsigned_for(k: IntKind) -> &'static str {
    if k == IntKind::Int {
        return "uintptr_t";
    }
    match k.bit_width() {
        8 => "uint8_t",
        16 => "uint16_t",
        32 => "uint32_t",
        _ => "uint64_t",
    }
}

fn c_type_suffix(k: IntKind) -> &'static str {
    match k {
        IntKind::Int => "int",
        IntKind::I8 => "i8",
        IntKind::I16 => "i16",
        IntKind::I32 => "i32",
        IntKind::I64 => "i64",
        IntKind::U8 => "u8",
        IntKind::U16 => "u16",
        IntKind::U32 => "u32",
        IntKind::U64 => "u64",
        IntKind::W8 => "w8",
        IntKind::W16 => "w16",
        IntKind::W32 => "w32",
        IntKind::W64 => "w64",
    }
}

fn print_type(out: &mut String, ty: &CType) {
    match ty {
        CType::Void => out.push_str("void"),
        CType::CInt => out.push_str("int"),
        CType::Bool => out.push_str("bool"),
        CType::Int(k) => out.push_str(c_int_type(*k)),
        CType::ConstCharPtr => out.push_str("const char *"),
        CType::Named(name) => out.push_str(name),
        CType::Ptr(inner) => {
            print_type(out, inner);
            out.push_str(" *");
        }
    }
}

fn print_decl(out: &mut String, name: &str, ty: &CType) {
    print_type(out, ty);
    if !matches!(ty, CType::ConstCharPtr | CType::Ptr(_)) {
        out.push(' ');
    }
    out.push_str(name);
}

fn print_zero_init(out: &mut String, ty: &CType) {
    match ty {
        CType::Bool => out.push_str("false"),
        CType::Int(_) | CType::CInt | CType::Void => out.push('0'),
        CType::ConstCharPtr | CType::Ptr(_) => out.push_str("NULL"),
        CType::Named(_) => out.push_str("{0}"),
    }
}

fn print_typedef(out: &mut String, td: &CTypedef) {
    match &td.kind {
        CTypedefKind::EmptyMarker => {
            let _ = writeln!(out, "typedef struct {{ uint8_t _unused; }} {};", td.name);
        }
        CTypedefKind::FixedArray { elem, len } => {
            if *len == 0 {
                let _ = writeln!(out, "typedef struct {{ uint8_t _empty; }} {};", td.name);
            } else {
                out.push_str("typedef struct { ");
                print_type(out, elem);
                if !matches!(elem, CType::ConstCharPtr | CType::Ptr(_)) {
                    out.push(' ');
                }
                let _ = writeln!(out, "data[{len}]; }} {};", td.name);
            }
        }
        CTypedefKind::View { elem } => {
            out.push_str("typedef struct { ");
            print_type(out, elem);
            if !matches!(elem, CType::ConstCharPtr | CType::Ptr(_)) {
                out.push(' ');
            }
            let _ = writeln!(out, "*data; intptr_t len; }} {};", td.name);
        }
        CTypedefKind::Struct(fields) => {
            out.push_str("typedef struct {\n");
            for (fname, fty) in fields {
                out.push_str("    ");
                print_decl(out, fname, fty);
                out.push_str(";\n");
            }
            let _ = writeln!(out, "}} {};", td.name);
        }
        CTypedefKind::TaggedUnion(variants) => {
            out.push_str("typedef struct {\n    int32_t tag;\n");
            if !variants.is_empty() {
                out.push_str("    union {\n");
                for (vname, fields) in variants {
                    out.push_str("        struct { ");
                    for (fname, fty) in fields {
                        print_decl(out, fname, fty);
                        out.push_str("; ");
                    }
                    let _ = writeln!(out, "}} {vname};");
                }
                out.push_str("    } data;\n");
            }
            let _ = writeln!(out, "}} {};", td.name);
        }
    }
}

fn print_global(out: &mut String, g: &CGlobal) {
    if matches!(g.ty, CType::ConstCharPtr) {
        out.push_str("static const char *const ");
        out.push_str(&g.name);
    } else {
        out.push_str("static const ");
        print_decl(out, &g.name, &g.ty);
    }
    out.push_str(" = ");
    print_init(out, &g.init);
    out.push_str(";\n");
}

fn print_proto(out: &mut String, p: &CFnProto) {
    if p.is_static {
        out.push_str("static ");
    }
    print_type(out, &p.ret);
    if !matches!(p.ret, CType::ConstCharPtr | CType::Ptr(_)) {
        out.push(' ');
    }
    out.push_str(&p.name);
    out.push('(');
    if p.params.is_empty() {
        out.push_str("void");
    } else {
        for (i, (pname, pty)) in p.params.iter().enumerate() {
            if i > 0 {
                out.push_str(", ");
            }
            print_decl(out, pname, pty);
        }
    }
    out.push(')');
}

fn print_fn(out: &mut String, func: &CFn) {
    print_proto(
        out,
        &CFnProto {
            is_static: func.is_static,
            name: func.name.clone(),
            params: func.params.clone(),
            ret: func.ret.clone(),
        },
    );
    out.push_str(" {\n");

    for unused in &func.unused_params {
        let _ = writeln!(out, "    (void){unused};");
    }
    for (lname, lty) in &func.locals {
        out.push_str("    ");
        print_decl(out, lname, lty);
        out.push_str(" = ");
        print_zero_init(out, lty);
        out.push_str(";\n");
    }
    for stmt in &func.body {
        print_stmt(out, stmt);
    }

    out.push_str("}\n");
}

fn print_stmt(out: &mut String, stmt: &CStmt) {
    match stmt {
        CStmt::Label(label) => {
            let _ = writeln!(out, "{label}:");
        }
        CStmt::Assign { lhs, rhs } => {
            out.push_str("    ");
            print_expr(out, lhs);
            out.push_str(" = ");
            print_expr(out, rhs);
            out.push_str(";\n");
        }
        CStmt::Check(check) => {
            out.push_str("    ");
            print_check(out, check);
            out.push_str(";\n");
        }
        CStmt::Expr(expr) => {
            out.push_str("    ");
            print_expr(out, expr);
            out.push_str(";\n");
        }
        CStmt::Goto(label) => {
            let _ = writeln!(out, "    goto {label};");
        }
        CStmt::IfGoto {
            cond,
            then_label,
            else_label,
        } => {
            out.push_str("    if (");
            if let CExpr::Cmp { op, lhs, rhs } = cond {
                print_cmp_inner(out, *op, lhs, rhs);
            } else {
                print_expr(out, cond);
            }
            let _ = writeln!(out, ") {{ goto {then_label}; }} else {{ goto {else_label}; }}");
        }
        CStmt::Return(None) => {
            out.push_str("    return;\n");
        }
        CStmt::Return(Some(expr)) => {
            out.push_str("    return ");
            print_expr(out, expr);
            out.push_str(";\n");
        }
        CStmt::Printf { fmt_parts, args } => {
            out.push_str("    printf(");
            print_fmt_parts(out, fmt_parts);
            for arg in args {
                out.push_str(", ");
                print_expr(out, arg);
            }
            out.push_str(");\n");
        }
        CStmt::Trap {
            file,
            line,
            message,
        } => {
            out.push_str("    proto_rt_trap(");
            print_c_string(out, file);
            let _ = write!(out, ", {line}, ");
            print_c_string(out, message);
            out.push_str(");\n");
        }
        CStmt::TrapFmt {
            file,
            line,
            fmt_parts,
            args,
        } => {
            out.push_str("    fprintf(stderr, \"%s:%d: trap: \" ");
            print_fmt_parts(out, fmt_parts);
            out.push_str(" \"\\n\", ");
            print_c_string(out, file);
            let _ = write!(out, ", (int){line}");
            for arg in args {
                out.push_str(", ");
                print_expr(out, arg);
            }
            out.push_str(");\n    exit(1);\n");
        }
        CStmt::VarDecl { name, ty, init } => {
            out.push_str("    ");
            print_decl(out, name, ty);
            out.push_str(" = ");
            print_init(out, init);
            out.push_str(";\n");
        }
    }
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
                if in_str {
                    out.push('"');
                    in_str = false;
                }
                if !first {
                    out.push(' ');
                }
                out.push_str(m);
                first = false;
            }
        }
    }
    if in_str {
        out.push('"');
    }
}

fn print_init(out: &mut String, init: &CInit) {
    match init {
        CInit::Expr(e) => print_expr(out, e),
        CInit::Zero => out.push_str("{0}"),
        CInit::StructFields(fields) => {
            out.push_str("{ ");
            for (i, (fname, finit)) in fields.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                let _ = write!(out, ".{fname} = ");
                print_init(out, finit);
            }
            out.push_str(" }");
        }
        CInit::ArrayElems(elems) => {
            out.push_str("{ ");
            for (i, elem) in elems.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                print_init(out, elem);
            }
            out.push_str(" }");
        }
    }
}

fn print_expr(out: &mut String, expr: &CExpr) {
    match expr {
        CExpr::Ident(name) => out.push_str(name),
        CExpr::IntLit(val, k) => print_int_lit(out, *val, *k),
        CExpr::BoolLit(b) => out.push_str(if *b { "true" } else { "false" }),
        CExpr::StringLit(s) => print_c_string(out, s),
        CExpr::Cmp { op, lhs, rhs } => {
            out.push('(');
            print_cmp_inner(out, *op, lhs, rhs);
            out.push(')');
        }
        CExpr::BoolNot(inner) => {
            out.push_str("(!");
            print_expr(out, inner);
            out.push(')');
        }
        CExpr::BitNot { expr: inner, kind } => {
            let ty = c_int_type(*kind);
            let _ = write!(out, "({ty})(~(");
            print_expr(out, inner);
            out.push_str("))");
        }
        CExpr::Bitwise {
            op,
            lhs,
            rhs,
            kind,
        } => {
            let op_s = match op {
                CBitOp::And => "&",
                CBitOp::Or => "|",
                CBitOp::Xor => "^",
            };
            let ty = c_int_type(*kind);
            let _ = write!(out, "({ty})(");
            print_expr(out, lhs);
            let _ = write!(out, " {op_s} ");
            print_expr(out, rhs);
            out.push(')');
        }
        CExpr::WrapNeg { kind, expr: inner } => {
            let dst = c_int_type(*kind);
            let uty = c_unsigned_for(*kind);
            let promo = if kind.bit_width() < 32 { "uint32_t" } else { uty };
            let _ = write!(out, "({dst})(({promo})0 - ");
            print_unsigned_promo(out, inner, *kind);
            out.push(')');
        }
        CExpr::WrapArith { op, kind, lhs, rhs } => {
            let op_s = match op {
                CWrapOp::Add => "+",
                CWrapOp::Sub => "-",
                CWrapOp::Mul => "*",
            };
            let dst = c_int_type(*kind);
            let _ = write!(out, "({dst})(");
            print_unsigned_promo(out, lhs, *kind);
            let _ = write!(out, " {op_s} ");
            print_unsigned_promo(out, rhs, *kind);
            out.push(')');
        }
        CExpr::DivRem { op, kind, lhs, rhs } => {
            let op_s = match op {
                CDivOp::Div => "/",
                CDivOp::Rem => "%",
            };
            let dst = c_int_type(*kind);
            let _ = write!(out, "({dst})(");
            print_expr(out, lhs);
            let _ = write!(out, " {op_s} ");
            print_expr(out, rhs);
            out.push(')');
        }
        CExpr::Shift { op, kind, lhs, rhs } => {
            let dst = c_int_type(*kind);
            match op {
                CShiftOp::Shl => {
                    let _ = write!(out, "({dst})(");
                    print_unsigned_promo(out, lhs, *kind);
                    out.push_str(" << (unsigned)");
                    print_expr(out, rhs);
                    out.push(')');
                }
                CShiftOp::Shr => {
                    let _ = write!(out, "({dst})(");
                    print_expr(out, lhs);
                    out.push_str(" >> (unsigned)");
                    print_expr(out, rhs);
                    out.push(')');
                }
            }
        }
        CExpr::IntCast { expr: inner, to } => {
            let _ = write!(out, "({})(", c_int_type(*to));
            print_expr(out, inner);
            out.push(')');
        }
        CExpr::Index { arr, index } => {
            print_expr(out, arr);
            out.push('[');
            print_expr(out, index);
            out.push(']');
        }
        CExpr::Field {
            base,
            name,
            via_ptr,
        } => {
            print_expr(out, base);
            out.push_str(if *via_ptr { "->" } else { "." });
            out.push_str(name);
        }
        CExpr::AddrOf(inner) => {
            out.push_str("(&");
            print_expr(out, inner);
            out.push(')');
        }
        CExpr::Deref(inner) => {
            out.push_str("(*");
            print_expr(out, inner);
            out.push(')');
        }
        CExpr::Call { callee, args } => {
            out.push_str(callee);
            out.push('(');
            for (i, a) in args.iter().enumerate() {
                if i > 0 {
                    out.push_str(", ");
                }
                print_expr(out, a);
            }
            out.push(')');
        }
        CExpr::CompoundLit { ty, init } => {
            out.push('(');
            print_type(out, ty);
            out.push(')');
            print_init(out, init);
        }
        CExpr::Ternary {
            cond,
            then_expr,
            else_expr,
        } => {
            out.push('(');
            print_expr(out, cond);
            out.push_str(" ? ");
            print_expr(out, then_expr);
            out.push_str(" : ");
            print_expr(out, else_expr);
            out.push(')');
        }
        CExpr::CastToCInt(inner) => {
            out.push_str("(int)(");
            print_expr(out, inner);
            out.push(')');
        }
        CExpr::CastToSize(inner) => {
            out.push_str("(size_t)(");
            print_expr(out, inner);
            out.push(')');
        }
        CExpr::SliceConstruct {
            view_ty,
            data_ptr,
            start,
            end,
            inclusive,
        } => {
            out.push('(');
            print_type(out, view_ty);
            if matches!(data_ptr.as_ref(), CExpr::Ident(name) if name == "NULL") {
                out.push_str("){ .data = NULL, .len = ");
            } else {
                out.push_str("){ .data = ((");
                print_expr(out, data_ptr);
                out.push_str(") != NULL ? (");
                print_expr(out, data_ptr);
                out.push_str(") + (");
                print_expr(out, start);
                out.push_str(") : NULL), .len = ");
            }
            if *inclusive {
                out.push_str("((");
                print_expr(out, end);
                out.push_str(") - (");
                print_expr(out, start);
                out.push_str(")) + 1");
            } else {
                out.push('(');
                print_expr(out, end);
                out.push_str(") - (");
                print_expr(out, start);
                out.push(')');
            }
            out.push_str(" }");
        }
    }
}

fn print_int_lit(out: &mut String, val: i128, k: IntKind) {
    match k {
        IntKind::I32 | IntKind::Int if val == i128::from(i32::MIN) => {
            out.push_str("(-2147483647 - 1)");
        }
        IntKind::I64 if val == i128::from(i64::MIN) => {
            out.push_str("(-9223372036854775807LL - 1)");
        }
        IntKind::I64 => {
            let _ = write!(out, "{val}LL");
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

fn print_c_string(out: &mut String, s: &str) {
    out.push('"');
    escape_c_str_body(out, s);
    out.push('"');
}

fn escape_c_str_body(out: &mut String, s: &str) {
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

fn print_cmp_inner(out: &mut String, op: CCmpOp, lhs: &CExpr, rhs: &CExpr) {
    let op_s = match op {
        CCmpOp::Eq => "==",
        CCmpOp::NotEq => "!=",
        CCmpOp::Lt => "<",
        CCmpOp::LtEq => "<=",
        CCmpOp::Gt => ">",
        CCmpOp::GtEq => ">=",
    };
    print_expr(out, lhs);
    let _ = write!(out, " {op_s} ");
    print_expr(out, rhs);
}

fn print_unsigned_promo(out: &mut String, expr: &CExpr, kind: IntKind) {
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
    print_expr(out, expr);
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

fn print_check(out: &mut String, check: &CCheck) {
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
                CWrapOp::Add => "proto_rt_check_add",
                CWrapOp::Sub => "proto_rt_check_sub",
                CWrapOp::Mul => "proto_rt_check_mul",
            };
            let _ = write!(out, "{prefix}_{}(", c_type_suffix(*kind));
            print_expr(out, lhs);
            out.push_str(", ");
            print_expr(out, rhs);
            out.push_str(", ");
            print_c_string(out, file);
            let _ = write!(out, ", {line})");
        }
        CCheck::NegOverflow {
            kind,
            expr,
            file,
            line,
        } => {
            let _ = write!(out, "proto_rt_check_neg_{}(", c_type_suffix(*kind));
            print_expr(out, expr);
            out.push_str(", ");
            print_c_string(out, file);
            let _ = write!(out, ", {line})");
        }
        CCheck::DivZero {
            kind,
            divisor,
            is_rem,
            file,
            line,
        } => {
            let prefix = if *is_rem {
                "proto_rt_check_rem_zero"
            } else {
                "proto_rt_check_div_zero"
            };
            let _ = write!(out, "{prefix}_{}(", c_type_suffix(*kind));
            print_expr(out, divisor);
            out.push_str(", ");
            print_c_string(out, file);
            let _ = write!(out, ", {line})");
        }
        CCheck::DivOverflow {
            kind,
            lhs,
            rhs,
            file,
            line,
        } => {
            let _ = write!(out, "proto_rt_check_div_overflow_{}(", c_type_suffix(*kind));
            print_expr(out, lhs);
            out.push_str(", ");
            print_expr(out, rhs);
            out.push_str(", ");
            print_c_string(out, file);
            let _ = write!(out, ", {line})");
        }
        CCheck::ShiftRange {
            kind,
            shift,
            shift_unsigned64,
            file,
            line,
        } => {
            let _ = write!(out, "proto_rt_check_shift_range_{}(", c_type_suffix(*kind));
            print_shift_count_arg(out, shift, *shift_unsigned64);
            out.push_str(", ");
            print_c_string(out, file);
            let _ = write!(out, ", {line})");
        }
        CCheck::ShlOverflow {
            kind,
            lhs,
            rhs,
            rhs_unsigned64,
            file,
            line,
        } => {
            let _ = write!(out, "proto_rt_check_shl_overflow_{}(", c_type_suffix(*kind));
            print_expr(out, lhs);
            out.push_str(", ");
            print_shift_count_arg(out, rhs, *rhs_unsigned64);
            out.push_str(", ");
            print_c_string(out, file);
            let _ = write!(out, ", {line})");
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
                "proto_rt_check_conv_{}_{}(",
                c_type_suffix(*from),
                c_type_suffix(*to)
            );
            print_expr(out, expr);
            out.push_str(", ");
            print_c_string(out, file);
            let _ = write!(out, ", {line})");
        }
        CCheck::Bounds {
            index,
            len,
            file,
            line,
        } => {
            out.push_str("proto_rt_check_bounds(");
            print_expr(out, index);
            out.push_str(", ");
            print_expr(out, len);
            out.push_str(", ");
            print_c_string(out, file);
            let _ = write!(out, ", {line})");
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
            out.push_str("proto_rt_check_slice(");
            print_expr(out, start);
            out.push_str(", ");
            print_expr(out, end);
            out.push_str(", ");
            print_expr(out, len);
            let _ = write!(out, ", {inc_flag}, ");
            print_c_string(out, file);
            let _ = write!(out, ", {line})");
        }
    }
}

fn print_helper(out: &mut String, helper: RuntimeHelper) {
    match helper {
        RuntimeHelper::CheckAdd(k) => {
            let ty = c_int_type(k);
            let suf = c_type_suffix(k);
            let _ = write!(
                out,
                "static inline void proto_rt_check_add_{suf}({ty} a, {ty} b, const char *file, int32_t line) {{\n\
                 \x20\x20\x20\x20{ty} out = 0;\n\
                 \x20\x20\x20\x20if (__builtin_add_overflow(a, b, &out)) {{ proto_rt_trap(file, line, \"integer overflow\"); }}\n\
                 }}\n"
            );
        }
        RuntimeHelper::CheckSub(k) => {
            let ty = c_int_type(k);
            let suf = c_type_suffix(k);
            let _ = write!(
                out,
                "static inline void proto_rt_check_sub_{suf}({ty} a, {ty} b, const char *file, int32_t line) {{\n\
                 \x20\x20\x20\x20{ty} out = 0;\n\
                 \x20\x20\x20\x20if (__builtin_sub_overflow(a, b, &out)) {{ proto_rt_trap(file, line, \"integer overflow\"); }}\n\
                 }}\n"
            );
        }
        RuntimeHelper::CheckMul(k) => {
            let ty = c_int_type(k);
            let suf = c_type_suffix(k);
            let _ = write!(
                out,
                "static inline void proto_rt_check_mul_{suf}({ty} a, {ty} b, const char *file, int32_t line) {{\n\
                 \x20\x20\x20\x20{ty} out = 0;\n\
                 \x20\x20\x20\x20if (__builtin_mul_overflow(a, b, &out)) {{ proto_rt_trap(file, line, \"integer overflow\"); }}\n\
                 }}\n"
            );
        }
        RuntimeHelper::CheckNeg(k) => {
            let ty = c_int_type(k);
            let suf = c_type_suffix(k);
            let _ = write!(
                out,
                "static inline void proto_rt_check_neg_{suf}({ty} a, const char *file, int32_t line) {{\n\
                 \x20\x20\x20\x20{ty} out = 0;\n\
                 \x20\x20\x20\x20if (__builtin_sub_overflow(({ty})0, a, &out)) {{ proto_rt_trap(file, line, \"integer overflow\"); }}\n\
                 }}\n"
            );
        }
        RuntimeHelper::CheckDivZero { kind: k, is_rem } => {
            let ty = c_int_type(k);
            let suf = c_type_suffix(k);
            let (prefix, msg) = if is_rem {
                ("proto_rt_check_rem_zero", "remainder by zero")
            } else {
                ("proto_rt_check_div_zero", "division by zero")
            };
            let _ = write!(
                out,
                "static inline void {prefix}_{suf}({ty} b, const char *file, int32_t line) {{\n\
                 \x20\x20\x20\x20if (b == 0) {{ proto_rt_trap(file, line, \"{msg}\"); }}\n\
                 }}\n"
            );
        }
        RuntimeHelper::CheckDivOverflow(k) => {
            let ty = c_int_type(k);
            let suf = c_type_suffix(k);
            let min_s = signed_min_expr(k).unwrap_or("INT32_MIN");
            let _ = write!(
                out,
                "static inline void proto_rt_check_div_overflow_{suf}({ty} a, {ty} b, const char *file, int32_t line) {{\n\
                 \x20\x20\x20\x20if (a == {min_s} && b == ({ty})-1) {{ proto_rt_trap(file, line, \"integer overflow\"); }}\n\
                 }}\n"
            );
        }
        RuntimeHelper::CheckShiftRange(k) => {
            let suf = c_type_suffix(k);
            if k == IntKind::Int {
                let _ = write!(
                    out,
                    "static inline void proto_rt_check_shift_range_{suf}(int64_t b, const char *file, int32_t line) {{\n\
                     \x20\x20\x20\x20if (b < 0 || b >= (int64_t)(sizeof(intptr_t) * 8)) {{ proto_rt_trap(file, line, \"shift count out of range\"); }}\n\
                     }}\n"
                );
            } else {
                let width = k.bit_width();
                let _ = write!(
                    out,
                    "static inline void proto_rt_check_shift_range_{suf}(int64_t b, const char *file, int32_t line) {{\n\
                     \x20\x20\x20\x20if (b < 0 || b >= {width}) {{ proto_rt_trap(file, line, \"shift count out of range\"); }}\n\
                     }}\n"
                );
            }
        }
        RuntimeHelper::CheckShlOverflow(k) => {
            let ty = c_int_type(k);
            let uty = c_unsigned_for(k);
            let suf = c_type_suffix(k);
            if k == IntKind::Int {
                let _ = write!(
                    out,
                    "static inline void proto_rt_check_shl_overflow_{suf}(intptr_t a, int64_t b, const char *file, int32_t line) {{\n\
                     \x20\x20\x20\x20uintptr_t ua = (uintptr_t)a;\n\
                     \x20\x20\x20\x20uintptr_t limit = (uintptr_t)1 << ((unsigned)(sizeof(intptr_t) * 8 - 1) - (unsigned)b);\n\
                     \x20\x20\x20\x20if (a >= 0) {{\n\
                     \x20\x20\x20\x20\x20\x20\x20\x20if (ua >= limit) {{ proto_rt_trap(file, line, \"integer overflow\"); }}\n\
                     \x20\x20\x20\x20}} else {{\n\
                     \x20\x20\x20\x20\x20\x20\x20\x20uintptr_t mag = (uintptr_t)0 - ua;\n\
                     \x20\x20\x20\x20\x20\x20\x20\x20if (mag > limit) {{ proto_rt_trap(file, line, \"integer overflow\"); }}\n\
                     \x20\x20\x20\x20}}\n\
                     }}\n"
                );
            } else {
                let width = k.bit_width();
                let promo = if width < 32 { "uint32_t" } else { uty };
                if k.is_unsigned() {
                    let _ = write!(
                        out,
                        "static inline void proto_rt_check_shl_overflow_{suf}({ty} a, int64_t b, const char *file, int32_t line) {{\n\
                         \x20\x20\x20\x20{ty} res = ({ty})(({promo})a << (unsigned)b);\n\
                         \x20\x20\x20\x20if (({ty})(res >> (unsigned)b) != a) {{ proto_rt_trap(file, line, \"integer overflow\"); }}\n\
                         }}\n"
                    );
                } else {
                    let max_shift = width - 1;
                    let ua_init = if width < 32 {
                        format!("({promo})({uty})a")
                    } else {
                        format!("({uty})a")
                    };
                    let mag_init = if width < 32 {
                        format!("({promo})({uty})(({promo})0 - ua)")
                    } else {
                        format!("({uty})0 - ua")
                    };
                    let _ = write!(
                        out,
                        "static inline void proto_rt_check_shl_overflow_{suf}({ty} a, int64_t b, const char *file, int32_t line) {{\n\
                         \x20\x20\x20\x20{promo} ua = {ua_init};\n\
                         \x20\x20\x20\x20{promo} limit = ({promo})1 << ({max_shift}U - (unsigned)b);\n\
                         \x20\x20\x20\x20if (a >= 0) {{\n\
                         \x20\x20\x20\x20\x20\x20\x20\x20if (ua >= limit) {{ proto_rt_trap(file, line, \"integer overflow\"); }}\n\
                         \x20\x20\x20\x20}} else {{\n\
                         \x20\x20\x20\x20\x20\x20\x20\x20{promo} mag = {mag_init};\n\
                         \x20\x20\x20\x20\x20\x20\x20\x20if (mag > limit) {{ proto_rt_trap(file, line, \"integer overflow\"); }}\n\
                         \x20\x20\x20\x20}}\n\
                         }}\n"
                    );
                }
            }
        }
        RuntimeHelper::CheckConvert { from, to } => {
            let from_ty = c_int_type(from);
            let from_s = c_type_suffix(from);
            let to_s = c_type_suffix(to);
            let mut checks = String::new();
            if from == IntKind::Int {
                if to.is_unsigned() {
                    checks.push_str("    if (v < 0) { proto_rt_trap(file, line, \"integer conversion out of range\"); }\n");
                } else if to.min_value() > i64::MIN as i128 {
                    let mut min_lit = String::new();
                    print_int_lit(&mut min_lit, to.min_value(), IntKind::I64);
                    let _ = writeln!(
                        checks,
                        "    if ((int64_t)v < {min_lit}) {{ proto_rt_trap(file, line, \"integer conversion out of range\"); }}"
                    );
                }
                if to.max_value() < i64::MAX as i128 {
                    let mut max_lit = String::new();
                    print_int_lit(&mut max_lit, to.max_value(), IntKind::I64);
                    let _ = writeln!(
                        checks,
                        "    if ((int64_t)v > {max_lit}) {{ proto_rt_trap(file, line, \"integer conversion out of range\"); }}"
                    );
                }
            } else if to == IntKind::Int {
                if from.is_signed() {
                    if from.possible_min_value() < to.min_value() {
                        checks.push_str("    if ((int64_t)v < (int64_t)INTPTR_MIN) { proto_rt_trap(file, line, \"integer conversion out of range\"); }\n");
                    }
                    if from.possible_max_value() > to.max_value() {
                        checks.push_str("    if ((int64_t)v > (int64_t)INTPTR_MAX) { proto_rt_trap(file, line, \"integer conversion out of range\"); }\n");
                    }
                } else if from.possible_max_value() > to.max_value() {
                    checks.push_str("    if ((uint64_t)v > (uint64_t)INTPTR_MAX) { proto_rt_trap(file, line, \"integer conversion out of range\"); }\n");
                }
            } else {
                if from.min_value() < to.min_value() {
                    let mut min_lit = String::new();
                    print_int_lit(&mut min_lit, to.min_value(), from);
                    let _ = writeln!(
                        checks,
                        "    if (v < {min_lit}) {{ proto_rt_trap(file, line, \"integer conversion out of range\"); }}"
                    );
                }
                if from.max_value() > to.max_value() {
                    let mut max_lit = String::new();
                    print_int_lit(&mut max_lit, to.max_value(), from);
                    let _ = writeln!(
                        checks,
                        "    if (v > {max_lit}) {{ proto_rt_trap(file, line, \"integer conversion out of range\"); }}"
                    );
                }
            }
            let _ = write!(
                out,
                "static inline void proto_rt_check_conv_{from_s}_{to_s}({from_ty} v, const char *file, int32_t line) {{\n\
                 {checks}\
                 }}\n"
            );
        }
        RuntimeHelper::CheckBounds => {
            out.push_str(
                "static inline void proto_rt_check_bounds(intptr_t idx, intptr_t len, const char *file, int32_t line) {\n\
                 \x20\x20\x20\x20if (idx < 0 || idx >= len) { proto_rt_trap(file, line, \"array index out of bounds\"); }\n\
                 }\n",
            );
        }
        RuntimeHelper::CheckSlice => {
            out.push_str(
                "static inline void proto_rt_check_slice(intptr_t start, intptr_t end, intptr_t len, bool inclusive, const char *file, int32_t line) {\n\
                 \x20\x20\x20\x20if (inclusive) {\n\
                 \x20\x20\x20\x20\x20\x20\x20\x20if (start < 0 || end < start || end >= len) { proto_rt_trap(file, line, \"slice bounds out of range\"); }\n\
                 \x20\x20\x20\x20} else {\n\
                 \x20\x20\x20\x20\x20\x20\x20\x20if (start < 0 || end < start || end > len) { proto_rt_trap(file, line, \"slice bounds out of range\"); }\n\
                 \x20\x20\x20\x20}\n\
                 }\n",
            );
        }
    }
}

fn signed_min_expr(k: IntKind) -> Option<&'static str> {
    match k {
        IntKind::I8 => Some("INT8_MIN"),
        IntKind::I16 => Some("INT16_MIN"),
        IntKind::I32 => Some("INT32_MIN"),
        IntKind::Int => Some("INTPTR_MIN"),
        IntKind::I64 => Some("INT64_MIN"),
        _ => None,
    }
}
