//! Pretty-printer for the safe C11 AST (`CFile`).

mod decl;
pub(crate) use decl::{c_int_type, c_type_suffix};
mod expr;
mod runtime;
mod runtime_float;
mod runtime_fmt;
mod runtime_mem;
mod runtime_preamble;
mod runtime_std;
mod stmt;

use std::fmt::Write as _;

use denim_sema::IntKind;

use crate::c_ast::{CExpr, CFile, CTree, RuntimeHelper, StdRuntimeHelper};

use self::decl::{
    c_unsigned_for, print_decl, print_fn, print_global, print_proto, print_typedef, print_zero_init,
};
use self::expr::print_int_lit;
use self::runtime::{BASE_H, push_parts};
use self::stmt::{ColdTrapSink, print_line_directive};

/// The C of one expression. Two expressions with the same text are the same code.
pub(crate) fn expr_text(tree: &CTree, expr: &CExpr) -> String {
    let mut out = String::new();
    expr::print_expr(&mut out, tree, expr);
    out
}

/// A C string literal holding `text`.
pub(crate) fn c_string_literal(text: &str) -> String {
    let mut out = String::new();
    expr::print_c_string(&mut out, text);
    out
}

/// The C of a type that C code can write.
pub(crate) fn c_type_text(ty: &crate::c_ast::CType) -> String {
    let mut out = String::new();
    // Such a type has no child nodes to look up.
    decl::print_type(&mut out, &CTree::default(), ty);
    out
}

/// The C of one statement, and of the cold functions it needs.
pub(crate) fn stmt_text(tree: &CTree, stmt: &crate::c_ast::CStmt) -> (String, String) {
    let mut out = String::new();
    let mut traps = ColdTrapSink::default();
    stmt::print_stmt(&mut out, tree, stmt, 4, &mut traps);
    (out, traps.defs)
}

/// The C of a type, and a readable form of the types that C code never writes.
#[cfg(test)]
pub(crate) fn type_text(tree: &CTree, ty: &crate::c_ast::CType) -> String {
    use crate::c_ast::CType;
    match ty {
        CType::Unnamed(path) => path.clone(),
        CType::Array { elem, .. } => format!("{} *", type_text(tree, &tree[*elem])),
        CType::FnPtr { ret, params } => {
            let params: Vec<String> = params.iter().map(|p| type_text(tree, &tree[*p])).collect();
            format!(
                "{} (*)({})",
                type_text(tree, &tree[*ret]),
                params.join(", ")
            )
        }
        CType::Ptr(inner) | CType::ConstPtr(inner) => {
            let inner = type_text(tree, &tree[*inner]);
            let space = if inner.ends_with('*') { "" } else { " " };
            format!("{inner}{space}*")
        }
        CType::DropFnPtr => "void (*)(void *)".to_string(),
        _ => {
            let mut out = String::new();
            decl::print_type(&mut out, tree, ty);
            out
        }
    }
}

/// Prints a `CFile` AST as clean, warning-free C11 source code.
#[must_use]
pub fn print_c_file(file: &CFile) -> String {
    let mut out = String::new();

    print_includes(&mut out, file);
    push_parts(&mut out, BASE_H, &[("ASSUME", true)]);
    if file.pin_64_bit {
        out.push_str("\n_Static_assert(sizeof(intptr_t) == 8, \"package requires 64-bit int\");\n");
    } else {
        out.push_str(
            "\n_Static_assert(sizeof(intptr_t) == 4 || sizeof(intptr_t) == 8, \"denim requires 32-bit or 64-bit int\");\n",
        );
    }
    runtime_preamble::print_runtime_preamble(&mut out, file);

    let checks_overflow = file.helpers.iter().any(|h| {
        matches!(
            h,
            RuntimeHelper::CheckAdd(_)
                | RuntimeHelper::CheckSub(_)
                | RuntimeHelper::CheckMul(_)
                | RuntimeHelper::CheckNeg(_)
        )
    });
    push_parts(&mut out, BASE_H, &[("OVERFLOW_BUILTINS", checks_overflow)]);

    for &helper in &file.helpers {
        out.push('\n');
        print_helper(&mut out, helper);
    }

    runtime_mem::print_alloc_core_decls(&mut out, file);
    runtime_std::print_cap_typedefs(&mut out, file);
    print_type_decls(&mut out, file);
    runtime_mem::print_mem_helpers(&mut out, file);
    runtime_std::print_std_runtime(&mut out, file);
    runtime_float::print_float_runtime(&mut out, file);
    runtime_fmt::print_fmt_runtime(&mut out, file);
    print_globals_and_protos(&mut out, file);

    let mut cold_traps = ColdTrapSink::default();
    let mut fns_out = String::new();

    // On-demand runtime helpers (equality, drop, move, clone, list/ref/weak/lock/atomic/closure)
    for helper_fn in &file.eq_helpers {
        fns_out.push('\n');
        print_fn(&mut fns_out, &file.tree, helper_fn, &mut cold_traps);
    }

    // Function definitions
    for func in &file.functions {
        fns_out.push('\n');
        if let Some((fn_file, line)) = file.fn_starts.get(&func.name) {
            print_line_directive(&mut fns_out, fn_file, *line);
        }
        print_fn(&mut fns_out, &file.tree, func, &mut cold_traps);
    }

    if !cold_traps.defs.is_empty() {
        out.push('\n');
        out.push_str(&cold_traps.defs);
    }
    out.push_str(&fns_out);

    out
}

fn needs_any_sim(file: &CFile) -> bool {
    file.std_helpers.contains(&StdRuntimeHelper::SimDiskNew)
        || file.std_helpers.contains(&StdRuntimeHelper::SimDiskAdd)
        || file.std_helpers.contains(&StdRuntimeHelper::SimDiskFs)
        || file.std_helpers.contains(&StdRuntimeHelper::SimDiskDrop)
}

fn needs_write_all(file: &CFile) -> bool {
    file.std_helpers.contains(&StdRuntimeHelper::FmtStdout)
        || file.std_helpers.contains(&StdRuntimeHelper::FmtStderr)
}

fn needs_float_runtime(file: &CFile) -> bool {
    file.std_helpers.contains(&StdRuntimeHelper::FloatOps)
        || file.std_helpers.contains(&StdRuntimeHelper::FloatPrintF64)
        || file.std_helpers.contains(&StdRuntimeHelper::FloatPrintF32)
        || file
            .std_helpers
            .contains(&StdRuntimeHelper::FloatPrintFixed)
        || file.std_helpers.contains(&StdRuntimeHelper::FloatParseF64)
}

fn print_includes(out: &mut String, file: &CFile) {
    // Pure Denim output includes only freestanding C11 headers (alphabetical, minimal).
    if file.needs_trap || file.needs_eprintf {
        out.push_str("#include <stdarg.h>\n");
    }
    out.push_str("#include <stdbool.h>\n");
    let needs_alloc = runtime_mem::needs_alloc_runtime(file);
    let needs_float_rt = needs_float_runtime(file);
    let needs_fmt_int = file.std_helpers.contains(&StdRuntimeHelper::FmtI64)
        || file.std_helpers.contains(&StdRuntimeHelper::FmtU64);
    let needs_stddef = file.needs_stddef_h
        || needs_alloc
        || needs_float_rt
        || needs_fmt_int
        || file.needs_trap
        || file.needs_eprintf
        || file.needs_test_idx
        || needs_write_all(file)
        || file.needs_string_h
        || file.needs_argv
        || needs_any_sim(file)
        || file.std_helpers.contains(&StdRuntimeHelper::FsDir)
        || file.std_helpers.contains(&StdRuntimeHelper::FmtCstr)
        || file.std_helpers.contains(&StdRuntimeHelper::FmtBool);
    if needs_stddef {
        out.push_str("#include <stddef.h>\n");
    }
    out.push_str("#include <stdint.h>\n");
}

fn print_type_decls(out: &mut String, file: &CFile) {
    // Forward struct declarations (for recursive structs/enums and ARC control blocks)
    if !file.forward_decls.is_empty() {
        out.push('\n');
        for name in &file.forward_decls {
            let _ = writeln!(out, "typedef struct {name} {name};");
        }
    }

    // Typedefs
    for td in &file.typedefs {
        out.push('\n');
        print_typedef(out, &file.tree, td);
    }

    // ARC control block struct bodies (emitted after user/container typedefs so `T val` is complete)
    for td in &file.rc_typedefs {
        out.push('\n');
        print_typedef(out, &file.tree, td);
    }
}

fn print_globals_and_protos(out: &mut String, file: &CFile) {
    // Globals (`const`)
    for g in &file.globals {
        out.push('\n');
        print_global(out, &file.tree, g);
    }

    // Mutable synchronized globals (`Atomic[T]` / `Lock[T]`, initialized in `main`)
    for (name, ty) in &file.mut_globals {
        out.push_str("\nstatic ");
        print_decl(out, &file.tree, name, ty);
        out.push_str(" = ");
        print_zero_init(out, ty);
        out.push_str(";\n");
    }

    // Non-null sentinel objects for empty `[]T` views (used by `Option[[]T]` niche)
    for (name, ty) in &file.empty_sentinels {
        out.push_str("\nstatic ");
        print_decl(out, &file.tree, name, ty);
        out.push_str(" = ");
        print_zero_init(out, ty);
        out.push_str(";\n");
    }

    // Forward declarations for runtime helpers and user functions
    if !file.rt_prototypes.is_empty() || !file.prototypes.is_empty() {
        out.push('\n');
        for proto in &file.rt_prototypes {
            print_proto(out, &file.tree, proto);
            out.push_str(";\n");
        }
        for proto in &file.prototypes {
            print_proto(out, &file.tree, proto);
            out.push_str(";\n");
        }
    }
}

fn print_helper(out: &mut String, helper: RuntimeHelper) {
    match helper {
        RuntimeHelper::CheckAdd(k) => print_checked_binop_helper(out, "add", k),
        RuntimeHelper::CheckSub(k) => print_checked_binop_helper(out, "sub", k),
        RuntimeHelper::CheckMul(k) => print_checked_binop_helper(out, "mul", k),
        RuntimeHelper::CheckNeg(k) => print_checked_neg_helper(out, k),
        RuntimeHelper::CheckDivZero { kind: k, is_rem } => {
            let ty = c_int_type(k);
            let suf = c_type_suffix(k);
            let (prefix, fail_prefix, msg) = if is_rem {
                (
                    "denim_rt_check_rem_zero",
                    "denim_rt_fail_rem_zero",
                    "remainder by zero",
                )
            } else {
                (
                    "denim_rt_check_div_zero",
                    "denim_rt_fail_div_zero",
                    "division by zero",
                )
            };
            let _ = write!(
                out,
                "static DENIM_COLD void {fail_prefix}_{suf}(const char *file, int32_t line, int32_t check_id) {{\n\
                 \x20\x20\x20\x20denim_rt_trap(file, line, check_id, \"{msg}\");\n\
                 }}\n\
                 static inline void {prefix}_{suf}({ty} b, void (*fail)(void)) {{\n\
                 \x20\x20\x20\x20if (DENIM_UNLIKELY(b == 0)) {{ fail(); DENIM_UNREACHABLE(); }}\n\
                 }}\n"
            );
        }
        RuntimeHelper::CheckDivOverflow(k) => {
            let ty = c_int_type(k);
            let suf = c_type_suffix(k);
            let min_s = signed_min_expr(k).unwrap_or("INT32_MIN");
            let tname = k.name();
            let _ = write!(
                out,
                "static DENIM_COLD void denim_rt_fail_div_overflow_{suf}({ty} a, {ty} b, const char *file, int32_t line, int32_t check_id) {{\n\
                 \x20\x20\x20\x20denim_rt_trap(file, line, check_id, \"%lld / %lld overflows {tname}\", (int64_t)a, (int64_t)b);\n\
                 }}\n\
                 static inline void denim_rt_check_div_overflow_{suf}({ty} a, {ty} b, void (*fail)({ty}, {ty})) {{\n\
                 \x20\x20\x20\x20if (DENIM_UNLIKELY(a == {min_s} && b == ({ty})-1)) {{ fail(a, b); DENIM_UNREACHABLE(); }}\n\
                 }}\n"
            );
        }
        RuntimeHelper::CheckShiftRange(k) => print_shift_range_helper(out, k),
        RuntimeHelper::CheckShlOverflow(k) => print_shl_overflow_helper(out, k),
        RuntimeHelper::CheckConvert { from, to } => print_check_convert_helper(out, from, to),
        RuntimeHelper::ConvertFits { from, to } => print_convert_fits_helper(out, from, to),
        RuntimeHelper::CheckBounds => {
            out.push_str(
                "static DENIM_COLD void denim_rt_fail_bounds(intptr_t idx, intptr_t len, const char *file, int32_t line, int32_t check_id) {\n\
                 \x20\x20\x20\x20denim_rt_trap(file, line, check_id, \"index %lld is out of bounds for length %lld\", (int64_t)idx, (int64_t)len);\n\
                 }\n\
                 static inline void denim_rt_check_bounds(intptr_t idx, intptr_t len, void (*fail)(intptr_t, intptr_t)) {\n\
                 \x20\x20\x20\x20if (DENIM_UNLIKELY((uintptr_t)idx >= (uintptr_t)len)) { fail(idx, len); DENIM_UNREACHABLE(); }\n\
                 }\n",
            );
        }
        RuntimeHelper::CheckSlice => {
            out.push_str(
                "static DENIM_COLD void denim_rt_fail_slice(intptr_t start, intptr_t end, intptr_t len, bool inclusive, const char *file, int32_t line, int32_t check_id) {\n\
                 \x20\x20\x20\x20if (inclusive) { denim_rt_trap(file, line, check_id, \"slice bounds %lld..=%lld out of range for length %lld\", (int64_t)start, (int64_t)end, (int64_t)len); }\n\
                 \x20\x20\x20\x20denim_rt_trap(file, line, check_id, \"slice bounds %lld..%lld out of range for length %lld\", (int64_t)start, (int64_t)end, (int64_t)len);\n\
                 }\n\
                 static inline void denim_rt_check_slice(intptr_t start, intptr_t end, intptr_t len, bool inclusive, void (*fail)(intptr_t, intptr_t, intptr_t)) {\n\
                 \x20\x20\x20\x20if (inclusive) {\n\
                 \x20\x20\x20\x20\x20\x20\x20\x20if (DENIM_UNLIKELY(start < 0 || end < start || end >= len)) { fail(start, end, len); DENIM_UNREACHABLE(); }\n\
                 \x20\x20\x20\x20} else {\n\
                 \x20\x20\x20\x20\x20\x20\x20\x20if (DENIM_UNLIKELY(start < 0 || end < start || end > len)) { fail(start, end, len); DENIM_UNREACHABLE(); }\n\
                 \x20\x20\x20\x20}\n\
                 }\n",
            );
        }
        RuntimeHelper::CheckAssert => {
            out.push_str(
                "static DENIM_COLD void denim_rt_fail_assert(const char *file, int32_t line, int32_t check_id) {\n\
                 \x20\x20\x20\x20denim_rt_trap(file, line, check_id, \"assertion failed\");\n\
                 }\n\
                 static inline void denim_rt_check_assert(bool cond, void (*fail)(void)) {\n\
                 \x20\x20\x20\x20if (DENIM_UNLIKELY(!cond)) { fail(); DENIM_UNREACHABLE(); }\n\
                 }\n",
            );
        }
        RuntimeHelper::CheckBorrowDistinct => {
            out.push_str(
                "static DENIM_COLD void denim_rt_fail_borrow_distinct(intptr_t a_lo, intptr_t a_hi, bool a_incl, intptr_t b_lo, intptr_t b_hi, bool b_incl, const char *file, int32_t line, int32_t check_id) {\n\
                 \x20\x20\x20\x20if (a_incl && b_incl && a_lo == a_hi && b_lo == b_hi) {\n\
                 \x20\x20\x20\x20\x20\x20\x20\x20denim_rt_trap(file, line, check_id, \"aliasing mutable borrow: indices %lld and %lld must be distinct\", (int64_t)a_lo, (int64_t)b_lo);\n\
                 \x20\x20\x20\x20}\n\
                 \x20\x20\x20\x20int64_t ae = (int64_t)a_hi + (a_incl ? 1 : 0);\n\
                 \x20\x20\x20\x20int64_t be = (int64_t)b_hi + (b_incl ? 1 : 0);\n\
                 \x20\x20\x20\x20denim_rt_trap(file, line, check_id, \"aliasing mutable borrow: ranges %lld..%lld and %lld..%lld overlap\", (int64_t)a_lo, ae, (int64_t)b_lo, be);\n\
                 }\n\
                 static inline void denim_rt_check_borrow_distinct(intptr_t a_lo, intptr_t a_hi, bool a_incl, intptr_t b_lo, intptr_t b_hi, bool b_incl, void (*fail)(intptr_t, intptr_t, intptr_t, intptr_t)) {\n\
                 \x20\x20\x20\x20bool a_empty = a_incl ? (a_hi < a_lo) : (a_hi <= a_lo);\n\
                 \x20\x20\x20\x20bool b_empty = b_incl ? (b_hi < b_lo) : (b_hi <= b_lo);\n\
                 \x20\x20\x20\x20bool a_before_b = a_incl ? (a_hi < b_lo) : (a_hi <= b_lo);\n\
                 \x20\x20\x20\x20bool b_before_a = b_incl ? (b_hi < a_lo) : (b_hi <= a_lo);\n\
                 \x20\x20\x20\x20if (DENIM_UNLIKELY(!a_empty && !b_empty && !a_before_b && !b_before_a)) {\n\
                 \x20\x20\x20\x20\x20\x20\x20\x20fail(a_lo, a_hi, b_lo, b_hi); DENIM_UNREACHABLE();\n\
                 \x20\x20\x20\x20}\n\
                 }\n",
            );
        }
        RuntimeHelper::SignedRem(k) => {
            let cty = c_int_type(k);
            let kname = k.name();
            let _ = writeln!(
                out,
                "static inline {cty} denim_rt_rem_{kname}({cty} a, {cty} b) {{\n\
                 \x20\x20\x20\x20return (b == ({cty})(-1)) ? ({cty})0 : ({cty})(a % b);\n\
                 }}"
            );
        }
    }
}

const fn int_fmt_cast(k: IntKind) -> (&'static str, &'static str) {
    if k.is_unsigned() {
        ("llu", "(uint64_t)")
    } else {
        ("lld", "(int64_t)")
    }
}

fn binop_overflow_trap(op: &str, k: IntKind) -> String {
    let sym = match op {
        "add" => "+",
        "sub" => "-",
        _ => "*",
    };
    let (fmt, cast) = int_fmt_cast(k);
    let tname = k.name();
    format!(
        "denim_rt_trap(file, line, check_id, \"%{fmt} {sym} %{fmt} overflows {tname}\", {cast}a, {cast}b)"
    )
}

fn print_checked_neg_helper(out: &mut String, k: IntKind) {
    let ty = c_int_type(k);
    let uty = c_unsigned_for(k);
    let suf = c_type_suffix(k);
    let min_s = signed_min_expr(k).unwrap_or("INT32_MIN");
    let tname = k.name();
    let neg_expr = if k.bit_width() < 32 {
        format!("({ty})((uint32_t)0 - (uint32_t)({uty})a)")
    } else {
        format!("({ty})(({uty})0 - ({uty})a)")
    };
    let _ = write!(
        out,
        "static DENIM_COLD void denim_rt_fail_neg_{suf}({ty} a, const char *file, int32_t line, int32_t check_id) {{\n\
         \x20\x20\x20\x20denim_rt_trap(file, line, check_id, \"-(%lld) overflows {tname}\", (int64_t)a);\n\
         }}\n\
         static inline {ty} denim_rt_check_neg_{suf}({ty} a, void (*fail)({ty})) {{\n\
         #ifdef DENIM_HAS_OVERFLOW_BUILTINS\n\
         \x20\x20\x20\x20{ty} out = 0;\n\
         \x20\x20\x20\x20if (DENIM_UNLIKELY(__builtin_sub_overflow(({ty})0, a, &out))) {{ fail(a); DENIM_UNREACHABLE(); }}\n\
         \x20\x20\x20\x20return out;\n\
         #else\n\
         \x20\x20\x20\x20if (DENIM_UNLIKELY(a == {min_s})) {{ fail(a); DENIM_UNREACHABLE(); }}\n\
         \x20\x20\x20\x20return {neg_expr};\n\
         #endif\n\
         }}\n"
    );
}

fn print_checked_binop_helper(out: &mut String, op: &str, k: IntKind) {
    let ty = c_int_type(k);
    let suf = c_type_suffix(k);
    let trap = binop_overflow_trap(op, k);
    let fail = "fail(a, b); DENIM_UNREACHABLE()";
    let _ = write!(
        out,
        "static DENIM_COLD void denim_rt_fail_{op}_{suf}({ty} a, {ty} b, const char *file, int32_t line, int32_t check_id) {{\n\
         \x20\x20\x20\x20{trap};\n\
         }}\n\
         DENIM_UNUSED static inline {ty} denim_rt_check_{op}_{suf}({ty} a, {ty} b, void (*fail)({ty}, {ty})) {{\n\
         #ifdef DENIM_HAS_OVERFLOW_BUILTINS\n\
         \x20\x20\x20\x20{ty} out = 0;\n\
         \x20\x20\x20\x20if (DENIM_UNLIKELY(__builtin_{op}_overflow(a, b, &out))) {{ {fail}; }}\n\
         \x20\x20\x20\x20return out;\n\
         #else\n"
    );
    print_checked_binop_fallback(out, op, k, fail);
    out.push_str("#endif\n}\n");
    if op == "add" {
        let loc_fail = format!("denim_rt_fail_add_{suf}(a, b, file, line, check_id)");
        let _ = write!(
            out,
            "DENIM_UNUSED static inline {ty} denim_rt_check_add_{suf}_loc({ty} a, {ty} b, const char *file, int32_t line, int32_t check_id) {{\n\
             #ifdef DENIM_HAS_OVERFLOW_BUILTINS\n\
             \x20\x20\x20\x20{ty} out = 0;\n\
             \x20\x20\x20\x20if (DENIM_UNLIKELY(__builtin_add_overflow(a, b, &out))) {{ {loc_fail}; }}\n\
             \x20\x20\x20\x20return out;\n\
             #else\n"
        );
        print_checked_binop_fallback(out, op, k, &loc_fail);
        out.push_str("#endif\n}\n");
    }
}

fn print_checked_binop_fallback(out: &mut String, op: &str, k: IntKind, trap: &str) {
    let ty = c_int_type(k);
    let uty = c_unsigned_for(k);
    let max_s = int_max_expr(k);
    if k.is_unsigned() {
        match op {
            "add" if k.bit_width() < 32 => {
                let _ = writeln!(out, "    uint32_t out = (uint32_t)a + (uint32_t)b;");
                let _ = writeln!(out, "    if (out > {max_s}) {{ {trap}; }}");
                let _ = writeln!(out, "    return ({ty})out;");
            }
            "add" => {
                let _ = writeln!(out, "    if (a > {max_s} - b) {{ {trap}; }}");
                let _ = writeln!(out, "    return ({ty})(a + b);");
            }
            "sub" => {
                let _ = writeln!(out, "    if (a < b) {{ {trap}; }}");
                let _ = writeln!(out, "    return ({ty})(a - b);");
            }
            "mul" if k.bit_width() < 32 => {
                let _ = writeln!(out, "    uint32_t out = (uint32_t)a * (uint32_t)b;");
                let _ = writeln!(out, "    if (out > {max_s}) {{ {trap}; }}");
                let _ = writeln!(out, "    return ({ty})out;");
            }
            _ => {
                let _ = writeln!(out, "    if (a != 0 && b > {max_s} / a) {{ {trap}; }}");
                let _ = writeln!(out, "    return ({ty})(a * b);");
            }
        }
        return;
    }

    let min_s = signed_min_expr(k).unwrap_or("INT32_MIN");
    if k.bit_width() < 32 {
        let sym = match op {
            "add" => "+",
            "sub" => "-",
            _ => "*",
        };
        let _ = writeln!(out, "    int32_t out = (int32_t)a {sym} (int32_t)b;");
        let _ = writeln!(out, "    if (out < {min_s} || out > {max_s}) {{ {trap}; }}");
        let _ = writeln!(out, "    return ({ty})out;");
        return;
    }

    match op {
        "add" => {
            let _ = writeln!(
                out,
                "    if ((b > 0 && a > {max_s} - b) || (b < 0 && a < {min_s} - b)) {{ {trap}; }}"
            );
            let _ = writeln!(out, "    return ({ty})(({uty})a + ({uty})b);");
        }
        "sub" => {
            let _ = writeln!(
                out,
                "    if ((b < 0 && a > {max_s} + b) || (b > 0 && a < {min_s} + b)) {{ {trap}; }}"
            );
            let _ = writeln!(out, "    return ({ty})(({uty})a - ({uty})b);");
        }
        _ => {
            let _ = writeln!(out, "    if (a > 0) {{");
            let _ = writeln!(
                out,
                "        if (b > 0 ? a > {max_s} / b : b < {min_s} / a) {{ {trap}; }}"
            );
            let _ = writeln!(out, "    }} else if (a < 0) {{");
            let _ = writeln!(
                out,
                "        if (b > 0 ? a < {min_s} / b : (b < 0 && a < {max_s} / b)) {{ {trap}; }}"
            );
            let _ = writeln!(out, "    }}");
            let _ = writeln!(out, "    return ({ty})(({uty})a * ({uty})b);");
        }
    }
}

fn print_shift_range_helper(out: &mut String, k: IntKind) {
    let suf = c_type_suffix(k);
    let tname = k.name();
    if k == IntKind::Int {
        let _ = write!(
            out,
            "static DENIM_COLD void denim_rt_fail_shift_range_{suf}(int64_t b, const char *file, int32_t line, int32_t check_id) {{\n\
             \x20\x20\x20\x20denim_rt_trap(file, line, check_id, \"shift count %lld is out of range for {tname} (0..%lld)\", b, (int64_t)(sizeof(intptr_t) * 8));\n\
             }}\n\
             static inline void denim_rt_check_shift_range_{suf}(int64_t b, void (*fail)(int64_t)) {{\n\
             \x20\x20\x20\x20if (DENIM_UNLIKELY((uint64_t)b >= (uint64_t)(sizeof(intptr_t) * 8))) {{ fail(b); DENIM_UNREACHABLE(); }}\n\
             }}\n"
        );
    } else {
        let width = k.bit_width();
        let _ = write!(
            out,
            "static DENIM_COLD void denim_rt_fail_shift_range_{suf}(int64_t b, const char *file, int32_t line, int32_t check_id) {{\n\
             \x20\x20\x20\x20denim_rt_trap(file, line, check_id, \"shift count %lld is out of range for {tname} (0..{width})\", b);\n\
             }}\n\
             static inline void denim_rt_check_shift_range_{suf}(int64_t b, void (*fail)(int64_t)) {{\n\
             \x20\x20\x20\x20if (DENIM_UNLIKELY((uint64_t)b >= (uint64_t){width})) {{ fail(b); DENIM_UNREACHABLE(); }}\n\
             }}\n"
        );
    }
}

fn print_shl_overflow_helper(out: &mut String, k: IntKind) {
    let ty = c_int_type(k);
    let uty = c_unsigned_for(k);
    let suf = c_type_suffix(k);
    let (fmt, cast) = int_fmt_cast(k);
    let tname = k.name();
    let trap = format!(
        "denim_rt_trap(file, line, check_id, \"%{fmt} << %lld overflows {tname}\", {cast}a, b)"
    );
    let fail = "fail(a, b); DENIM_UNREACHABLE()";
    let _ = write!(
        out,
        "static DENIM_COLD void denim_rt_fail_shl_overflow_{suf}({ty} a, int64_t b, const char *file, int32_t line, int32_t check_id) {{\n\
         \x20\x20\x20\x20{trap};\n\
         }}\n"
    );
    if k == IntKind::Int {
        let _ = write!(
            out,
            "static inline void denim_rt_check_shl_overflow_{suf}(intptr_t a, int64_t b, void (*fail)(intptr_t, int64_t)) {{\n\
             \x20\x20\x20\x20uintptr_t ua = (uintptr_t)a;\n\
             \x20\x20\x20\x20uintptr_t limit = (uintptr_t)1 << ((unsigned)(sizeof(intptr_t) * 8 - 1) - (unsigned)b);\n\
             \x20\x20\x20\x20if (a >= 0) {{\n\
             \x20\x20\x20\x20\x20\x20\x20\x20if (DENIM_UNLIKELY(ua >= limit)) {{ {fail}; }}\n\
             \x20\x20\x20\x20}} else {{\n\
             \x20\x20\x20\x20\x20\x20\x20\x20uintptr_t mag = (uintptr_t)0 - ua;\n\
             \x20\x20\x20\x20\x20\x20\x20\x20if (DENIM_UNLIKELY(mag > limit)) {{ {fail}; }}\n\
             \x20\x20\x20\x20}}\n\
             }}\n"
        );
        return;
    }
    let width = k.bit_width();
    let promo = if width < 32 { "uint32_t" } else { uty };
    if k.is_unsigned() {
        let _ = write!(
            out,
            "static inline void denim_rt_check_shl_overflow_{suf}({ty} a, int64_t b, void (*fail)({ty}, int64_t)) {{\n\
             \x20\x20\x20\x20{ty} res = ({ty})(({promo})a << (unsigned)b);\n\
             \x20\x20\x20\x20if (DENIM_UNLIKELY(({ty})(res >> (unsigned)b) != a)) {{ {fail}; }}\n\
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
            "static inline void denim_rt_check_shl_overflow_{suf}({ty} a, int64_t b, void (*fail)({ty}, int64_t)) {{\n\
             \x20\x20\x20\x20{promo} ua = {ua_init};\n\
             \x20\x20\x20\x20{promo} limit = ({promo})1 << ({max_shift}U - (unsigned)b);\n\
             \x20\x20\x20\x20if (a >= 0) {{\n\
             \x20\x20\x20\x20\x20\x20\x20\x20if (DENIM_UNLIKELY(ua >= limit)) {{ {fail}; }}\n\
             \x20\x20\x20\x20}} else {{\n\
             \x20\x20\x20\x20\x20\x20\x20\x20{promo} mag = {mag_init};\n\
             \x20\x20\x20\x20\x20\x20\x20\x20if (DENIM_UNLIKELY(mag > limit)) {{ {fail}; }}\n\
             \x20\x20\x20\x20}}\n\
             }}\n"
        );
    }
}

fn print_check_convert_helper(out: &mut String, from: IntKind, to: IntKind) {
    let from_ty = c_int_type(byte_kind(from));
    let from_s = c_type_suffix(from);
    let to_s = c_type_suffix(to);
    let (fmt, cast) = int_fmt_cast(byte_kind(from));
    let to_name = to.name();
    let conditions = convert_range_conditions(byte_kind(from), to);
    let mut checks = String::new();
    let _ = write!(
        out,
        "static DENIM_COLD void denim_rt_fail_conv_{from_s}_{to_s}({from_ty} v, const char *file, int32_t line, int32_t check_id) {{\n\
         \x20\x20\x20\x20denim_rt_trap(file, line, check_id, \"integer conversion %{fmt} is out of range for {to_name}\", {cast}v);\n\
         }}\n"
    );
    if conditions.is_empty() {
        checks.push_str("    (void)v;\n    (void)fail;\n");
    } else {
        for condition in conditions {
            let _ = writeln!(
                checks,
                "    if (DENIM_UNLIKELY({condition})) {{ fail(v); DENIM_UNREACHABLE(); }}"
            );
        }
    }
    let _ = write!(
        out,
        "static inline void denim_rt_check_conv_{from_s}_{to_s}({from_ty} v, void (*fail)({from_ty})) {{\n\
         {checks}\
         }}\n"
    );
}

fn print_convert_fits_helper(out: &mut String, from: IntKind, to: IntKind) {
    let from_ty = c_int_type(byte_kind(from));
    let from_s = c_type_suffix(from);
    let to_s = c_type_suffix(to);
    let conditions = convert_range_conditions(byte_kind(from), to);
    let mut checks = String::new();
    for condition in &conditions {
        let _ = writeln!(checks, "    if ({condition}) {{ return false; }}");
    }
    if conditions.is_empty() {
        checks.push_str("    (void)v;\n");
    }
    let _ = write!(
        out,
        "static inline bool denim_rt_int_fits_{from_s}_{to_s}({from_ty} v) {{\n\
         {checks}\
         \x20\x20\x20\x20return true;\n\
         }}\n"
    );
}

/// The conversion helpers take the byte of a `c_char` (`CExpr::read_int`), so they
/// treat it as the `u8` it is.
fn byte_kind(from: IntKind) -> IntKind {
    if from == IntKind::CChar {
        IntKind::U8
    } else {
        from
    }
}

/// Conditions that are false exactly when `v` of type `from` lies outside `to`'s range.
fn convert_range_conditions(from: IntKind, to: IntKind) -> Vec<String> {
    let mut conditions = Vec::new();
    if from.is_c_type() {
        // How wide `v` is depends on the target, so ask C whether it fits instead of
        // comparing it with a constant that can never be reached on some of them.
        let fits = |c_type: &str| format!("__builtin_add_overflow(v, 0, &({c_type}){{0}})");
        match to {
            IntKind::CChar => conditions.push(fits("uint8_t")),
            IntKind::CLong | IntKind::CSSize => conditions.push(fits("int32_t")),
            IntKind::CULong | IntKind::CSize => conditions.push(fits("uint32_t")),
            _ => conditions.push(fits(c_int_type(to))),
        }
    } else if from == IntKind::Int {
        if to.is_unsigned() {
            conditions.push("v < 0".to_string());
        } else if to.min_value() > i64::MIN as i128 {
            let mut min_lit = String::new();
            print_int_lit(&mut min_lit, to.min_value(), IntKind::I64);
            conditions.push(format!("(int64_t)v < {min_lit}"));
        }
        if to.max_value() < i64::MAX as i128 {
            let mut max_lit = String::new();
            print_int_lit(&mut max_lit, to.max_value(), IntKind::I64);
            conditions.push(format!("(int64_t)v > {max_lit}"));
        }
    } else if to == IntKind::Int {
        if from.is_signed() {
            if from.possible_min_value() < to.min_value() {
                conditions.push("(int64_t)v < (int64_t)INTPTR_MIN".to_string());
            }
            if from.possible_max_value() > to.max_value() {
                conditions.push("(int64_t)v > (int64_t)INTPTR_MAX".to_string());
            }
        } else if from.possible_max_value() > to.max_value() {
            conditions.push("(uint64_t)v > (uint64_t)INTPTR_MAX".to_string());
        }
    } else {
        if from.min_value() < to.min_value() {
            let mut min_lit = String::new();
            print_int_lit(&mut min_lit, to.min_value(), from);
            conditions.push(format!("v < {min_lit}"));
        }
        if from.max_value() > to.max_value() {
            let mut max_lit = String::new();
            print_int_lit(&mut max_lit, to.max_value(), from);
            conditions.push(format!("v > {max_lit}"));
        }
    }
    conditions
}

pub(crate) fn int_max_expr(k: IntKind) -> &'static str {
    match k {
        IntKind::I8 => "INT8_MAX",
        IntKind::I16 => "INT16_MAX",
        IntKind::I32 => "INT32_MAX",
        IntKind::Int => "INTPTR_MAX",
        IntKind::I64 => "INT64_MAX",
        IntKind::U8 | IntKind::W8 => "UINT8_MAX",
        IntKind::U16 | IntKind::W16 => "UINT16_MAX",
        IntKind::U32 | IntKind::W32 => "UINT32_MAX",
        IntKind::U64 | IntKind::W64 => "UINT64_MAX",
        IntKind::CChar => "UINT8_MAX",
        // The largest value that fits on every target.
        IntKind::CLong | IntKind::CSSize => "INT32_MAX",
        IntKind::CULong | IntKind::CSize => "UINT32_MAX",
    }
}

pub(crate) fn signed_min_expr(k: IntKind) -> Option<&'static str> {
    match k {
        IntKind::I8 => Some("INT8_MIN"),
        IntKind::I16 => Some("INT16_MIN"),
        IntKind::I32 => Some("INT32_MIN"),
        IntKind::Int => Some("INTPTR_MIN"),
        IntKind::I64 => Some("INT64_MIN"),
        IntKind::CLong | IntKind::CSSize => Some("INT32_MIN"),
        _ => None,
    }
}
