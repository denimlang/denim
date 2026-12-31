//! How `hover` and `complete` write types, signatures and package names.

use denim_sema::hir::{HirFn, HirModule};
use denim_sema::{ParamMode, StdPkg, Type};
use denim_syntax::Span;
use denim_syntax::ast::{FnDecl, TypeExpr, TypeKind};

use crate::target::LoadedTarget;

/// The name each struct, enum and `distinct` type of a module is shown under.
pub(crate) struct TypeNames {
    structs: Vec<String>,
    enums: Vec<String>,
    distincts: Vec<String>,
}

impl TypeNames {
    /// `qualify` is given the package and the declared name of each type.
    pub(crate) fn new(hir: &HirModule, qualify: impl Fn(Option<&str>, &str) -> String) -> Self {
        Self {
            structs: hir
                .structs
                .iter()
                .map(|s| qualify(s.pkg.as_deref(), &s.name))
                .collect(),
            enums: hir
                .enums
                .iter()
                .map(|e| qualify(e.pkg.as_deref(), &e.name))
                .collect(),
            distincts: hir
                .distincts
                .iter()
                .map(|d| qualify(d.pkg.as_deref(), &d.name))
                .collect(),
        }
    }

    pub(crate) fn show(&self, ty: &Type) -> String {
        ty.display(&self.structs, &self.enums, &self.distincts)
    }
}

/// A type as it stands in a declaration.
///
/// `source` is the text the declaration was parsed from, for array lengths and rules.
/// `name` writes a type name, given the package written before it, if any.
pub(crate) fn type_expr_text(
    ty: &TypeExpr,
    source: &str,
    name: &dyn Fn(Option<&str>, &str) -> String,
) -> String {
    let inner = |t: &TypeExpr| type_expr_text(t, source, name);
    match &ty.kind {
        TypeKind::Named(ident) => name(None, &ident.name),
        TypeKind::Qualified(q) => name(Some(&q.pkg.name), &q.name.name),
        TypeKind::Generic(g) => {
            let args: Vec<String> = g.args.iter().map(inner).collect();
            format!("{}[{}]", g.name.name, args.join(", "))
        }
        TypeKind::Array { len, elem } => format!(
            "[{}]{}",
            collapse_ws(slice_span(source, len.span)),
            inner(elem)
        ),
        TypeKind::View { elem } => format!("[]{}", inner(elem)),
        TypeKind::List { elem } => format!("[..]{}", inner(elem)),
        TypeKind::Ref { inner: target } => format!("ref {}", inner(target)),
        TypeKind::Weak { inner: target } => format!("weak {}", inner(target)),
        TypeKind::Fn(f) => {
            let kw = if f.is_mut { "mut fn" } else { "fn" };
            let params: Vec<String> = f
                .params
                .iter()
                .map(|p| format!("{}{}", param_mode_prefix(p.mode, false), inner(&p.ty)))
                .collect();
            match &f.return_type {
                Some(ret) => format!("{kw}({}) -> {}", params.join(", "), inner(ret)),
                None => format!("{kw}({})", params.join(", ")),
            }
        }
        TypeKind::Ruled { base, rule } => format!(
            "{} {}",
            inner(base),
            collapse_ws(slice_span(source, rule.span))
        ),
    }
}

/// The signature of a declaration, called `name`.
pub(crate) fn fn_decl_sig(
    decl: &FnDecl,
    name: &str,
    type_text: &dyn Fn(&TypeExpr) -> String,
) -> String {
    let receiver = decl.receiver.map(|r| r.mode);
    let params = decl
        .params
        .iter()
        .map(|p| {
            let mode = param_mode_prefix(p.mode, p.mutable);
            format!("{mode}{}: {}", p.name.name, type_text(&p.ty))
        })
        .collect();
    let ret = decl.return_type.as_ref().map(type_text);
    sig_text(decl.is_unsafe, name, receiver, params, ret)
}

/// The signature of a checked function, called `name`; `type_text` writes its types.
pub(crate) fn hir_fn_sig(f: &HirFn, name: &str, type_text: &dyn Fn(&Type) -> String) -> String {
    let receiver = f.receiver.map(|r| r.mode);
    let params = f
        .params
        .iter()
        .map(|p| {
            let mode = param_mode_prefix(p.mode, false);
            format!("{mode}{}: {}", p.name, type_text(&p.ty))
        })
        .collect();
    let ret =
        (!matches!(f.return_type.peel_alias(), Type::Void)).then(|| type_text(&f.return_type));
    sig_text(f.is_unsafe, name, receiver, params, ret)
}

fn sig_text(
    is_unsafe: bool,
    name: &str,
    receiver: Option<ParamMode>,
    params: Vec<String>,
    ret: Option<String>,
) -> String {
    let unsafety = if is_unsafe { "unsafe " } else { "" };
    let mut parts = Vec::new();
    if let Some(mode) = receiver {
        parts.push(format!("{}self", param_mode_prefix(mode, false)));
    }
    parts.extend(params);
    let params = parts.join(", ");
    match ret {
        Some(ret) => format!("{unsafety}fn {name}({params}) -> {ret}"),
        None => format!("{unsafety}fn {name}({params})"),
    }
}

pub(crate) fn param_mode_prefix(mode: ParamMode, mutable: bool) -> &'static str {
    match mode {
        ParamMode::Own => "own ",
        ParamMode::Mut => "mut ",
        ParamMode::Read if mutable => "mut ",
        ParamMode::Read => "",
    }
}

/// The name users write for the package a declaration came from: `std.io` or `helper`.
pub(crate) fn package_display_name(target: &LoadedTarget, pkg: Option<&str>) -> Option<String> {
    let raw = pkg?;
    if let Some(std_sub) = raw.strip_prefix("std_")
        && StdPkg::from_name(std_sub).is_some()
    {
        return Some(format!("std.{std_sub}"));
    }
    target
        .packages
        .iter()
        .filter_map(|p| p.name.as_deref())
        .find(|name| denim_sema::sanitize_pkg_c_prefix(name) == raw)
        .map(str::to_string)
}

/// The package of the root package, as the checker writes it on declarations.
pub(crate) fn root_pkg_prefix(target: &LoadedTarget) -> Option<String> {
    target
        .packages
        .iter()
        .find(|p| p.is_root)
        .and_then(|p| p.name.as_deref())
        .map(denim_sema::sanitize_pkg_c_prefix)
}

fn slice_span(source: &str, span: Span) -> &str {
    let start = span.start.min(source.len());
    let end = span.end.min(source.len()).max(start);
    &source[start..end]
}

pub(crate) fn collapse_ws(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut prev_space = false;
    for ch in s.trim().chars() {
        if ch.is_whitespace() {
            if !prev_space {
                out.push(' ');
                prev_space = true;
            }
        } else {
            out.push(ch);
            prev_space = false;
        }
    }
    out
}
