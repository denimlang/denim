//! The LLVM backend: writes the functions of a `CFile` as textual IR, beside a companion C file
//! that holds the runtime, the types, the constants and the few C functions the IR calls.
//!
//! A struct, union or array is memory in the IR: it is addressed by byte offset (`layout`) and
//! copied with `memcpy`, and the companion asserts every size and offset. Between two Denim
//! functions such a value is passed as a pointer to a copy, and returned through a pointer. A
//! runtime function takes and returns it by value in C, so it is called through a C function
//! that takes pointers (`wrap`), and clang alone decides how C passes a struct.

mod atomic;
mod call;
mod check;
mod debug;
mod expr;
mod func;
mod init;
mod layout;
mod ops;
mod ty;
mod wrap;

use std::collections::{BTreeSet, HashMap};
use std::fmt::Write as _;

use crate::c_ast::{CFile, CFn, CType};
use crate::print::print_c_file;

use self::debug::Debug;
use self::layout::Layouts;

/// The two files of one build. Both go to the same `clang`.
pub struct LlvmProgram {
    pub ll: String,
    pub companion_c: String,
}

/// What the functions of one module share.
struct Module<'f> {
    file: &'f CFile,
    layouts: Layouts<'f>,
    /// The functions written as IR, by name.
    functions: HashMap<&'f str, &'f CFn>,
    /// The functions that a shim file defines, by name.
    externs: HashMap<&'f str, &'f crate::c_ast::CFnProto>,
    /// The variables the companion defines, by name.
    globals: HashMap<&'f str, CType>,
    /// The `declare` lines, each once and in a stable order.
    declarations: BTreeSet<String>,
    /// The string literals, as IR globals.
    strings: String,
    string_names: HashMap<String, String>,
    /// The C functions the IR calls.
    wrappers: String,
    /// The name of each wrapper already written, by what it does.
    wrapper_names: HashMap<String, String>,
    debug: Debug,
}

/// Lowers every function of `file` to IR.
///
/// # Errors
/// Names the construct when the program uses one this backend does not handle.
pub(crate) fn lower_c_file(mut file: CFile) -> Result<LlvmProgram, String> {
    let mut functions = std::mem::take(&mut file.eq_helpers);
    functions.append(&mut file.functions);
    // Kept in the companion only so that a constant can take a function's address.
    for proto in file.prototypes.iter_mut().chain(&mut file.rt_prototypes) {
        proto.is_static = false;
        proto.is_inline = false;
    }
    let (ll, wrappers, asserts) = lower_functions(&file, &functions)?;

    let mut companion_c = String::from(
        // The C backend's warnings judge the runtime as part of a whole program; here most of
        // it is only reached from the IR.
        "#pragma clang diagnostic ignored \"-Weverything\"\n",
    );
    companion_c.push_str(&print_c_file(&file));
    companion_c.push_str("\n#include <stddef.h>\n");
    companion_c.push_str(&asserts);
    companion_c.push_str(&wrappers);
    Ok(LlvmProgram { ll, companion_c })
}

/// The IR text, the C wrappers it calls and the layout asserts.
fn lower_functions(file: &CFile, functions: &[CFn]) -> Result<(String, String, String), String> {
    let mut globals: HashMap<&str, CType> = HashMap::new();
    for global in &file.globals {
        globals.insert(&global.name, global.ty.clone());
    }
    for (name, ty) in file.mut_globals.iter().chain(&file.empty_sentinels) {
        globals.insert(name, ty.clone());
    }
    let context = CType::Named("denim_rt_context".to_string());
    globals.insert("denim_rt_ctx", context);

    let by_name: HashMap<&str, &CFn> = functions.iter().map(|f| (f.name.as_str(), f)).collect();
    let externs = file
        .prototypes
        .iter()
        .filter(|p| !by_name.contains_key(p.name.as_str()))
        .map(|p| (p.name.as_str(), p))
        .collect();
    let mut module = Module {
        file,
        layouts: Layouts::new(file),
        functions: by_name,
        externs,
        globals,
        declarations: BTreeSet::new(),
        strings: String::new(),
        string_names: HashMap::new(),
        wrappers: String::new(),
        wrapper_names: HashMap::new(),
        debug: Debug::default(),
    };
    let mut body = String::new();
    for function in functions {
        let text = func::lower_function(&mut module, function)
            .map_err(|what| format!("{what} (in `{}`)", function.name))?;
        body.push_str(&text);
    }

    let mut ll = module.strings;
    for line in &module.declarations {
        let _ = writeln!(ll, "{line}");
    }
    ll.push_str(&body);
    // ASan instruments only functions that ask for it; without it the attribute does nothing.
    ll.push_str("\nattributes #0 = { sanitize_address \"frame-pointer\"=\"all\" }\n");
    ll.push_str(&module.debug.finish());
    Ok((ll, module.wrappers, module.layouts.asserts))
}

impl Module<'_> {
    /// The IR global holding `text` and a final zero byte.
    fn string(&mut self, text: &str) -> String {
        if let Some(name) = self.string_names.get(text) {
            return name.clone();
        }
        let name = format!("@.str.{}", self.string_names.len());
        let _ = write!(
            self.strings,
            "{name} = private unnamed_addr constant [{} x i8] c\"",
            text.len() + 1
        );
        for byte in text.bytes() {
            if byte.is_ascii_graphic() && byte != b'"' && byte != b'\\' || byte == b' ' {
                self.strings.push(char::from(byte));
            } else {
                let _ = write!(self.strings, "\\{byte:02X}");
            }
        }
        self.strings.push_str("\\00\"\n");
        self.string_names.insert(text.to_string(), name.clone());
        name
    }

    fn declare(&mut self, line: String) {
        self.declarations.insert(line);
    }
}
