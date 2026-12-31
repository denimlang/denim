//! The C functions the IR calls, written into the companion file. A struct crosses as a
//! pointer, so clang alone decides how C passes it.

use std::fmt::Write as _;

use crate::c_ast::{CExpr, CExprKind, CFmtPart, CStmt, CType};
use crate::print::{c_string_literal, c_type_text, stmt_text};

use super::func::{Func, Val};
use super::ty::{IrTy, extension, scalar};

/// One wrapper being put together: its C parameters and the IR arguments that fill them.
#[derive(Default)]
struct Signature {
    c_params: Vec<String>,
    ir_types: Vec<String>,
    ir_args: Vec<String>,
}

impl Signature {
    /// Adds a number or pointer and returns the C parameter that receives it.
    fn scalar(&mut self, ty: &CType, value: &Val) -> String {
        let name = format!("p{}", self.c_params.len());
        self.named(&name, ty, value);
        name
    }

    /// Adds a number or pointer as the C parameter `name`.
    fn named(&mut self, name: &str, ty: &CType, value: &Val) {
        self.c_params.push(format!("{} {name}", passed_type(ty)));
        let ext = extension(ty);
        self.ir_types
            .push(format!("{} {ext}", value.ty.text()).trim().to_string());
        self.ir_args
            .push(format!("{} {ext}{}", value.ty.text(), value.name));
    }

    /// Adds a pointer to a struct of the C type `c_type`.
    fn pointer(&mut self, c_type: &str, address: &str) -> String {
        let name = format!("p{}", self.c_params.len());
        self.c_params.push(format!("{c_type} *{name}"));
        self.ir_types.push("ptr".to_string());
        self.ir_args.push(format!("ptr {address}"));
        name
    }

    fn c_params(&self) -> String {
        if self.c_params.is_empty() {
            "void".to_string()
        } else {
            self.c_params.join(", ")
        }
    }
}

/// How a wrapper declares a number or pointer it is handed. C converts `void *` to whatever
/// pointer the runtime expects.
fn passed_type(ty: &CType) -> String {
    match ty {
        CType::Bool | CType::CInt | CType::Int(_) | CType::Float(_) => c_type_text(ty),
        CType::Size => "size_t".to_string(),
        CType::UIntPtr => "uintptr_t".to_string(),
        CType::Named(name) if name == "uintptr_t" => name.clone(),
        CType::ConstCharPtr => "const char *".to_string(),
        CType::CharPtrPtr => "char **".to_string(),
        _ => "void *".to_string(),
    }
}

impl Func<'_, '_> {
    /// Calls the C function of kind `kind` whose body is `body`, writing it on first use, and
    /// gives its value when `ret` is a number or pointer.
    fn call_c(
        &mut self,
        kind: &str,
        signature: &Signature,
        ret: &CType,
        body: &str,
    ) -> Option<Val> {
        let c_ret = match scalar(ret) {
            Some(_) => passed_type(ret),
            None => "void".to_string(),
        };
        let text = format!("{c_ret} @({}) {{ {body} }}", signature.c_params());
        let count = self.module.wrapper_names.len();
        let name = if let Some(name) = self.module.wrapper_names.get(&text) {
            name.clone()
        } else {
            let name = format!("denim_ll_{kind}_{count}");
            let _ = writeln!(self.module.wrappers, "{}", text.replacen('@', &name, 1));
            let ir_ret = match scalar(ret) {
                Some(ir) => format!("{}{}", extension(ret), ir.text()),
                None => "void".to_string(),
            };
            self.module.declare(format!(
                "declare {ir_ret} @{name}({})",
                signature.ir_types.join(", ")
            ));
            self.module.wrapper_names.insert(text, name.clone());
            name
        };
        let args = signature.ir_args.join(", ");
        if let Some(ir) = scalar(ret) {
            let text = format!("call {}{} @{name}({args})", extension(ret), ir.text());
            Some(self.instruction(ir, &text))
        } else {
            self.line(&format!("call void @{name}({args})"));
            None
        }
    }

    /// A runtime function, through a wrapper that takes its structs by pointer.
    pub(super) fn runtime_call(
        &mut self,
        callee: &str,
        args: &[CExpr],
        ret: &CType,
        dest: Option<&str>,
    ) -> Result<Option<Val>, String> {
        let mut signature = Signature::default();
        let mut c_args = Vec::with_capacity(args.len());
        let returns_struct = scalar(ret).is_none() && *ret != CType::Void;
        let mut result = String::new();
        if returns_struct {
            let dest = dest.ok_or_else(|| format!("the result of `{callee}`"))?;
            let out = signature.pointer(&c_type_text(ret), dest);
            result = format!("*{out} = ");
        } else if scalar(ret).is_some() {
            result = "return ".to_string();
        }
        for arg in args {
            if scalar(&arg.ty).is_some() || matches!(arg.ty, CType::Array { .. }) {
                self.reject_struct_callback(arg, callee)?;
                let value = self.value(arg)?;
                c_args.push(signature.scalar(&arg.ty, &value));
            } else if let CType::Named(name) = &arg.ty {
                let copy = self.alloca(&arg.ty)?;
                self.store_into(arg, &copy, &arg.ty)?;
                c_args.push(format!("*{}", signature.pointer(name, &copy)));
            } else {
                return Err(format!("a `{:?}` passed to `{callee}`", arg.ty));
            }
        }
        let body = format!("{result}{callee}({});", c_args.join(", "));
        Ok(self.call_c("w", &signature, ret, &body))
    }

    /// C calls a function by C's convention, which this backend's functions follow only when
    /// they take and return numbers and pointers.
    fn reject_struct_callback(&self, arg: &CExpr, callee: &str) -> Result<(), String> {
        let (CExprKind::Ident(name), CType::FnPtr { .. }) = (&arg.kind, &arg.ty) else {
            return Ok(());
        };
        let Some(function) = self.module.functions.get(name.as_str()) else {
            return Ok(());
        };
        let plain = |ty: &CType| scalar(ty).is_some() || *ty == CType::Void;
        if plain(&function.ret) && function.params.iter().all(|(_, ty)| plain(ty)) {
            Ok(())
        } else {
            Err(format!("a struct in a function that `{callee}` calls back"))
        }
    }

    /// Calls the runtime's report `fail` when `failed`; it does not come back.
    pub(super) fn report(
        &mut self,
        failed: &Val,
        fail: &str,
        reported: Vec<(CType, Val)>,
        file: &str,
        line: u32,
        check_id: u32,
    ) -> Result<(), String> {
        let place = [
            c_string_literal(file),
            line.to_string(),
            check_id.to_string(),
        ];
        self.fail_with(failed, fail, reported, &place)
    }

    /// The same, where the place is given by expressions: literals, or the caller's place
    /// handed down to a rule check.
    pub(super) fn fail_if(
        &mut self,
        failed: &Val,
        fail: &str,
        reported: Vec<(CType, Val)>,
        place: &[CExpr],
    ) -> Result<(), String> {
        let mut text = Vec::with_capacity(place.len());
        let mut values = reported;
        for expr in place {
            match &expr.kind {
                CExprKind::StringLit(s) => text.push(c_string_literal(s)),
                CExprKind::IntLit(n, _) => text.push(n.to_string()),
                _ => {
                    let value = self.value(expr)?;
                    text.push(format!("p{}", values.len()));
                    values.push((expr.ty.clone(), value));
                }
            }
        }
        self.fail_with(failed, fail, values, &text)
    }

    fn fail_with(
        &mut self,
        failed: &Val,
        fail: &str,
        values: Vec<(CType, Val)>,
        place: &[String],
    ) -> Result<(), String> {
        let bad = self.fresh("fail");
        let good = self.fresh("ok");
        self.branch(failed, &bad, &good);
        self.label(&bad);
        let mut signature = Signature::default();
        let mut c_args = Vec::with_capacity(values.len() + place.len());
        for (ty, value) in &values {
            let name = signature.scalar(ty, value);
            // A place handed down is named in `place`.
            if !place.contains(&name) {
                c_args.push(name);
            }
        }
        c_args.extend_from_slice(place);
        let body = format!("{fail}({});", c_args.join(", "));
        self.call_c("fail", &signature, &CType::Void, &body);
        self.terminator("unreachable");
        self.label(&good);
        Ok(())
    }

    /// A `panic` or other fixed report, printed by the C printer with its arguments handed in.
    pub(super) fn trap(&mut self, stmt: &CStmt) -> Result<(), String> {
        let mut signature = Signature::default();
        let mut stmt = stmt.clone();
        let call_place = matches!(
            stmt,
            CStmt::Trap {
                use_call_loc: true,
                ..
            } | CStmt::TrapFmt {
                use_call_loc: true,
                ..
            }
        );
        if call_place {
            // The caller's place, which a rule check is given, under the names C uses.
            for (name, ty) in [
                ("denim_call_file", CType::ConstCharPtr),
                ("denim_call_line", CType::Int(denim_sema::IntKind::I32)),
            ] {
                let value = self.value(&CExpr::ident(name, ty.clone()))?;
                signature.named(name, &ty, &value);
            }
        }
        if let CStmt::TrapFmt { args, .. } = &mut stmt {
            self.hand_in(args, &mut signature)?;
        }
        let (body, defs) = stmt_text(&self.module.file.tree, &stmt);
        // A fixed report is its own cold function, under a name of the printer's.
        let body = if defs.is_empty() {
            body
        } else {
            let start = defs.find('{').ok_or("a trap")?;
            let end = defs.rfind('}').ok_or("a trap")?;
            defs[start + 1..end].to_string()
        };
        let body = body.replacen("(file, line", "(denim_call_file, denim_call_line", 1);
        self.call_c("trap", &signature, &CType::Void, body.trim());
        self.terminator("unreachable");
        Ok(())
    }

    /// Replaces each argument of a printed statement by the parameter that receives it.
    fn hand_in(&mut self, args: &mut [CExpr], signature: &mut Signature) -> Result<(), String> {
        for arg in args {
            if scalar(&arg.ty).is_some() || matches!(arg.ty, CType::Array { .. }) {
                let value = self.value(arg)?;
                let name = signature.scalar(&arg.ty, &value);
                *arg = CExpr::ident(name, arg.ty.clone());
            } else {
                return Err(format!("a `{:?}` printed by a report", arg.ty));
            }
        }
        Ok(())
    }

    pub(super) fn print_stderr(
        &mut self,
        fmt_parts: &[CFmtPart],
        args: &[CExpr],
    ) -> Result<(), String> {
        let mut signature = Signature::default();
        let mut args = args.to_vec();
        self.hand_in(&mut args, &mut signature)?;
        let stmt = CStmt::FprintfStderr {
            fmt_parts: fmt_parts.to_vec(),
            args,
        };
        let (body, _) = stmt_text(&self.module.file.tree, &stmt);
        self.call_c("eprint", &signature, &CType::Void, body.trim());
        Ok(())
    }

    /// At the normal end of `main`: a program built to count allocations ends with 99 when
    /// some are still live.
    pub(super) fn leak_check(&mut self) {
        let (text, _) = stmt_text(&self.module.file.tree, &CStmt::LeakCheckExit);
        let body = format!("\n{text}    return 0;\n");
        let leaked = self.call_c("leaks", &Signature::default(), &CType::CInt, &body);
        let Some(status) = leaked else {
            return;
        };
        let any = self.instruction(IrTy::I1, &format!("icmp ne i32 {}, 0", status.name));
        let bad = self.fresh("leak");
        let good = self.fresh("ok");
        self.branch(&any, &bad, &good);
        self.label(&bad);
        self.terminator(&format!("ret i32 {}", status.name));
        self.label(&good);
    }

    /// The address of something the companion defines, which is `static` there.
    pub(super) fn address_from_c(&mut self, name: &str) -> String {
        let body = format!("return (void *)&{name};");
        let address = self.call_c("addr", &Signature::default(), &CType::VoidPtr, &body);
        address.map_or_else(|| "null".to_string(), |v| v.name)
    }

    /// The address of the function `name` used as a value.
    pub(super) fn function_address(&mut self, name: &str, ty: &CType) -> Result<String, String> {
        if self.module.functions.contains_key(name) {
            return Ok(format!("@{name}"));
        }
        if self.module.externs.contains_key(name) {
            return Err(format!("the C function `{name}` used as a value"));
        }
        let plain = match ty {
            CType::DropFnPtr => true,
            CType::FnPtr { ret, params } => {
                let tree = &self.module.file.tree;
                params
                    .iter()
                    .chain([ret])
                    .all(|&t| scalar(&tree[t]).is_some() || tree[t] == CType::Void)
            }
            _ => return Err(format!("the name `{name}` used as a function")),
        };
        if !plain {
            return Err(format!("the runtime function `{name}` used as a value"));
        }
        Ok(self.address_from_c(name))
    }

    pub(super) fn stack_limit(&mut self) -> Val {
        let body = "return denim_rt_stack_limit;";
        let limit = self.call_c("limit", &Signature::default(), &CType::UIntPtr, body);
        limit.unwrap_or_else(|| Val::new(IrTy::I64, "0"))
    }
}
