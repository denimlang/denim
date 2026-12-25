//! The C shims: one small C function per `extern fn`, in a `.c` file per C package that
//! includes the real headers (plan.md, Backend). C itself then checks the declaration:
//! parameters with `-Wconversion -Werror`, the result type with `_Generic`.

use std::collections::{HashMap, HashSet};
use std::fmt::Write as _;

use denim_mir::{MirExtern, MirFn, MirModule, MirType};
use denim_sema::{FloatKind, FnId};

use crate::print::c_int_type;

/// Marks the `_Static_assert` messages, so the driver can tell which check failed.
pub const SHIM_WRONG_RESULT: &str = "denim:result";
pub const SHIM_RESULT_DROPPED: &str = "denim:no-result";
pub const SHIM_VOID_POINTER: &str = "denim:void-pointer";

/// The sizes the proofs assume for the C integer types.
const SIZE_ASSERTS: &str = "\
_Static_assert(CHAR_BIT == 8, \"denim: c_char is 8 bits\");
_Static_assert(sizeof(int) == 4, \"denim: c_int and c_uint are 32 bits\");
_Static_assert(sizeof(long) == 4 || sizeof(long) == 8, \"denim: c_long is 32 or 64 bits\");
_Static_assert(sizeof(size_t) == 4 || sizeof(size_t) == 8, \"denim: c_size is 32 or 64 bits\");
_Static_assert(sizeof(ptrdiff_t) == sizeof(size_t), \"denim: c_ssize is as wide as c_size\");
";

/// What the shim file of one C package includes.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ShimHeaders {
    /// The package name that `MirExtern::pkg` holds.
    pub pkg: String,
    pub headers: Vec<String>,
    /// The facts file as errors name it.
    pub facts_file: String,
    /// C of the standard library written before the shims; empty for any other package.
    pub prelude: &'static str,
}

/// The generated `.c` file of one C package.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ShimFile {
    pub pkg: String,
    pub source: String,
}

/// `denim_ext_<lib>_<function>` for every `extern fn`. Package names are unique, but
/// `a_b.c` and `a.b_c` would give one name, so a later one gets a number.
pub(super) fn shim_names(mir: &MirModule) -> HashMap<FnId, String> {
    let mut taken = HashSet::new();
    let mut names = HashMap::new();
    for ext in &mir.c_bindings.externs {
        let base = format!("denim_ext_{}_{}", ext.pkg, ext.c_name);
        let mut name = base.clone();
        let mut n = 1;
        while !taken.insert(name.clone()) {
            n += 1;
            name = format!("{base}_{n}");
        }
        names.insert(ext.fn_id, name);
    }
    names
}

/// The shim files for the `extern fn`s in `used`, the functions the C program emits.
pub(super) fn emit_shim_files(
    mir: &MirModule,
    used: &dyn Fn(FnId) -> bool,
    packages: &[ShimHeaders],
) -> Vec<ShimFile> {
    let names = shim_names(mir);
    let mut files = Vec::new();
    for package in packages {
        let externs: Vec<&MirExtern> = mir
            .c_bindings
            .externs
            .iter()
            .filter(|e| e.pkg == package.pkg && used(e.fn_id))
            .collect();
        if externs.is_empty() {
            continue;
        }
        let mut source = format!(
            "/* Shims for the C package `{}`. */\n#define _DEFAULT_SOURCE 1\n\
             #if defined(_WIN32) && !defined(_CRT_SECURE_NO_WARNINGS)\n\
             #define _CRT_SECURE_NO_WARNINGS\n#endif\n\
             #include <limits.h>\n#include <stdbool.h>\n#include <stddef.h>\n#include <stdint.h>\n",
            package.pkg
        );
        source.push_str(SIZE_ASSERTS);
        for header in &package.headers {
            let _ = writeln!(source, "#include <{header}>");
        }
        source.push_str(package.prelude);
        for ext in externs {
            let func = &mir.functions[ext.fn_id.0];
            let line = mir.extern_line(ext);
            write_shim(&mut source, ext, func, &names[&ext.fn_id], package, line);
        }
        files.push(ShimFile {
            pkg: package.pkg.clone(),
            source,
        });
    }
    files
}

fn write_shim(
    out: &mut String,
    ext: &MirExtern,
    func: &MirFn,
    shim_name: &str,
    package: &ShimHeaders,
    line: u32,
) {
    let params: Vec<String> = func
        .params
        .iter()
        .enumerate()
        .map(|(i, p)| format!("{} a{i}", c_type(&func.locals[p.0].ty)))
        .collect();
    let params = if params.is_empty() {
        "void".to_string()
    } else {
        params.join(", ")
    };
    let args: Vec<String> = (0..func.params.len()).map(|i| format!("a{i}")).collect();
    let call = format!("{}({})", ext.c_name, args.join(", "));
    let ret = c_type(&func.return_type);
    // Every line says it came from the `extern fn` line, so C errors point there.
    let file = package.facts_file.replace('\\', "/").replace('"', "\\\"");
    let at = format!("#line {line} \"{file}\"\n");
    let _ = write!(out, "\n{at}{ret} {shim_name}({params}) {{\n");
    for check in result_checks(&func.return_type, &call) {
        let _ = writeln!(out, "{at}    {check}");
    }
    let keyword = if func.return_type == MirType::Void {
        ""
    } else {
        "return "
    };
    let _ = write!(out, "{at}    {keyword}{call};\n{at}}}\n");
}

/// The assertions on the result type. None of them evaluates the call.
fn result_checks(ret: &MirType, call: &str) -> Vec<String> {
    let assert = |cond: String, message: &str| format!("_Static_assert({cond}, \"{message}\");");
    if *ret == MirType::Void {
        let cond = format!("__builtin_types_compatible_p(__typeof__({call}), void)");
        return vec![assert(cond, SHIM_RESULT_DROPPED)];
    }
    let pointer = match ret {
        MirType::Option(inner) => inner.as_ref(),
        other => other,
    };
    let mut checks = Vec::new();
    let accepted = match pointer {
        MirType::RawPtr(to) | MirType::RawMutPtr(to) => {
            if **to != MirType::Void {
                checks.push(assert(
                    format!("!_Generic({call}, void *: 1, const void *: 1, default: 0)"),
                    SHIM_VOID_POINTER,
                ));
            }
            let mutable = format!("{} *", c_type(to));
            if matches!(pointer, MirType::RawMutPtr(_)) {
                vec![mutable]
            } else {
                // Adding `const` only gives up the right to write.
                vec![c_type(pointer), mutable]
            }
        }
        _ => vec![c_type(pointer)],
    };
    let arms: String = accepted.iter().map(|t| format!("{t}: 1, ")).collect();
    checks.push(assert(
        format!("_Generic({call}, {arms}default: 0)"),
        SHIM_WRONG_RESULT,
    ));
    checks
}

/// The C spelling of a type that may cross into C (sema admits no other).
fn c_type(ty: &MirType) -> String {
    match ty {
        MirType::Void => "void".to_string(),
        MirType::Bool => "bool".to_string(),
        MirType::Int(k) => c_int_type(*k).to_string(),
        MirType::Float(FloatKind::F32) => "float".to_string(),
        MirType::Float(FloatKind::F64) => "double".to_string(),
        MirType::Option(inner) => c_type(inner),
        MirType::RawPtr(to) => format!("{} const *", c_type(to)),
        MirType::RawMutPtr(to) => format!("{} *", c_type(to)),
        _ => unreachable!("sema rejects other types in `extern fn`"),
    }
}
