//! Generics, concepts, type parameter substitution, instantiation, and type argument inference.

use std::collections::{HashMap, HashSet};

use denim_syntax::Span;
use denim_syntax::ast::{CallArg, ConceptDecl, Expr, ExprKind, ParamMode, TypeParam};

use crate::diagnostic::SemaError;
use crate::hir::{
    HirConcept, HirConceptMethod, HirEnum, HirEnumField, HirEnumVariant, HirExpr, HirFieldDef,
    HirReturnRule, HirRule, HirRuleKind, HirStruct, HirStructInvariant, HirTypeParam, is_view_type,
};
use crate::types::{
    ConceptBound, ConceptId, EnumId, FnId, FnParamType, StructId, Type, TypeOwner, TypeParamId,
};

use super::Checker;
use super::context::{FnContext, ParamSig};
use super::types::{contains_unstorable_capability, is_builtin_type_name};

pub(super) const MAX_INSTANTIATION_DEPTH: usize = 32;

pub(super) fn is_builtin_concept_name(name: &str) -> bool {
    matches!(name, "Key" | "Ordered" | "Int")
}

impl<'a> Checker<'a> {
    pub(super) fn register_concept_decl<'src>(
        &mut self,
        file_idx: usize,
        c: &'src ConceptDecl,
        out: &mut Vec<(usize, ConceptId, &'src ConceptDecl)>,
    ) {
        if self.reject_reserved_builtin_name(&c.name, "a concept", true) {
            return;
        }
        let name = c.name.name.as_str();
        if is_builtin_concept_name(name) || is_builtin_type_name(name) {
            self.errors.push(
                SemaError::new(
                    format!("`{name}` is a built-in name and cannot be redefined"),
                    c.name.span,
                )
                .with_fix("choose a different concept name"),
            );
            return;
        }
        if let Some(&prev) = self.concept_map.get(name) {
            self.errors.push(
                SemaError::new(
                    format!("`{name}` is already defined as a concept"),
                    c.name.span,
                )
                .with_secondary(self.concept_defs[prev.0].span, "first defined here")
                .with_fix("rename or remove one of the definitions"),
            );
            return;
        }
        if self.struct_map.contains_key(name)
            || self.enum_map.contains_key(name)
            || self.type_map.contains_key(name)
        {
            self.errors.push(
                SemaError::new(
                    format!("`{name}` is already defined as a type"),
                    c.name.span,
                )
                .with_fix("choose a different concept name"),
            );
            return;
        }
        let id = ConceptId(self.concept_defs.len());
        self.concept_map.insert(c.name.name.clone(), id);
        self.concept_defs.push(HirConcept {
            id,
            vis: c.vis,
            pkg: self.active_pkg_prefix(),
            name: c.name.name.clone(),
            methods: Vec::new(),
            span: c.name.span,
        });
        out.push((file_idx, id, c));
    }

    pub(super) fn resolve_concept_methods(&mut self, cid: ConceptId, decl: &ConceptDecl) {
        let mut seen: HashSet<String> = HashSet::new();
        let mut methods = Vec::with_capacity(decl.methods.len());
        for m in &decl.methods {
            if !seen.insert(m.name.name.clone()) {
                self.errors.push(
                    SemaError::new(
                        format!(
                            "duplicate method `{}` in concept `{}`",
                            m.name.name, decl.name.name
                        ),
                        m.name.span,
                    )
                    .with_fix("remove or rename the duplicate method"),
                );
                continue;
            }
            let Some(recv) = m.receiver else {
                self.errors.push(
                    SemaError::new(
                        format!(
                            "concept method `{}` must take `self`, `mut self`, or `own self`",
                            m.name.name
                        ),
                        m.name.span,
                    )
                    .with_fix(format!(
                        "add `self` as the first parameter of `{}`",
                        m.name.name
                    )),
                );
                continue;
            };
            let mut params = Vec::with_capacity(m.params.len());
            for p in &m.params {
                let ty = self.resolve_type(&p.ty);
                params.push((p.name.name.clone(), p.mode, ty));
            }
            let ret = m
                .return_type
                .as_ref()
                .map_or(Type::Void, |r| self.resolve_return_type(r));
            methods.push(HirConceptMethod {
                name: m.name.name.clone(),
                is_unsafe: m.is_unsafe,
                receiver_mode: recv.mode,
                params,
                return_type: ret,
                span: m.span,
            });
        }
        self.concept_defs[cid.0].methods = methods;
    }

    pub(super) fn register_type_params(&mut self, params: &[TypeParam]) -> Vec<TypeParamId> {
        let mut ids = Vec::with_capacity(params.len());
        let mut seen: HashSet<String> = HashSet::new();
        for p in params {
            if !seen.insert(p.name.name.clone()) {
                self.errors.push(
                    SemaError::new(
                        format!("duplicate type parameter `{}`", p.name.name),
                        p.name.span,
                    )
                    .with_fix("give each type parameter a distinct name"),
                );
                continue;
            }
            self.reject_reserved_builtin_name(&p.name, "a type parameter", true);
            if is_builtin_type_name(&p.name.name) || is_builtin_concept_name(&p.name.name) {
                self.errors.push(
                    SemaError::new(
                        format!(
                            "`{}` is a built-in name and cannot be a type parameter",
                            p.name.name
                        ),
                        p.name.span,
                    )
                    .with_fix("use a short parameter name such as `T` or `U`"),
                );
            }
            let bound = p
                .bound
                .as_ref()
                .and_then(|b| self.resolve_concept_bound(p.bound_pkg.as_ref(), b));
            let id = TypeParamId(self.type_params.len());
            self.type_params.push(HirTypeParam {
                id,
                name: p.name.name.clone(),
                bound,
                span: p.span,
            });
            ids.push(id);
        }
        ids
    }

    pub(super) fn resolve_concept_bound(
        &mut self,
        pkg: Option<&denim_syntax::ast::Ident>,
        name: &denim_syntax::ast::Ident,
    ) -> Option<ConceptBound> {
        if let Some(pkg_id) = pkg {
            let pkg_name = pkg_id.name.as_str();
            if let Some(exports) = self.pkg_exports.get(pkg_name).cloned() {
                if exports.is_error {
                    return None;
                }
                self.mark_pkg_used_at(pkg_name, pkg_id.span);
                if let Some(&cid) = exports.concepts.get(&name.name) {
                    self.record_def(name.span, self.concept_defs[cid.0].span);
                    self.used_concepts.insert(cid);
                    return Some(ConceptBound::User(cid));
                }
                self.errors.push(
                    SemaError::new(
                        format!("package `{pkg_name}` has no concept `{}`", name.name),
                        name.span,
                    )
                    .with_fix("check the concept name exported by the package"),
                );
                return None;
            }
            if !self.report_unimported_pkg(pkg_name, pkg_id.span) {
                self.errors.push(
                    SemaError::new(format!("unknown package `{pkg_name}`"), pkg_id.span)
                        .with_fix(format!("add `use {pkg_name}`")),
                );
            }
            return None;
        }
        match name.name.as_str() {
            "Key" => Some(ConceptBound::Key),
            "Ordered" => Some(ConceptBound::Ordered),
            "Int" => Some(ConceptBound::Int),
            other => {
                if let Some(&cid) = self.concept_map.get(other) {
                    self.record_def(name.span, self.concept_defs[cid.0].span);
                    self.used_concepts.insert(cid);
                    Some(ConceptBound::User(cid))
                } else if let Some(cid) = self
                    .core_exports()
                    .and_then(|c| c.concepts.get(other).copied())
                {
                    self.record_def(name.span, self.concept_defs[cid.0].span);
                    self.used_concepts.insert(cid);
                    Some(ConceptBound::User(cid))
                } else {
                    self.errors.push(
                        SemaError::new(format!("unknown concept `{other}`"), name.span)
                            .with_fix("use `Key`, `Ordered`, `Int`, or a declared `concept`"),
                    );
                    None
                }
            }
        }
    }

    pub(super) fn push_type_params(&mut self, ids: &[TypeParamId]) {
        let mut map = HashMap::new();
        for &id in ids {
            map.insert(self.type_params[id.0].name.clone(), id);
        }
        self.active_type_params.push(map);
    }

    pub(super) fn pop_type_params(&mut self) {
        self.active_type_params.pop();
    }

    pub(super) fn lookup_type_param(&self, name: &str) -> Option<Type> {
        for scope in self.active_type_params.iter().rev() {
            if let Some(&id) = scope.get(name) {
                let tp = &self.type_params[id.0];
                return Some(Type::TypeParam {
                    id,
                    name: tp.name.clone(),
                    is_copy: matches!(tp.bound, Some(ConceptBound::Int)),
                });
            }
        }
        None
    }

    pub(super) fn type_param_bound(&self, id: TypeParamId) -> Option<ConceptBound> {
        self.type_params.get(id.0).and_then(|tp| tp.bound)
    }

    pub(super) fn type_mangle_key(&self, ty: &Type) -> String {
        match ty.peel_alias() {
            Type::Int(k) => k.name().to_string(),
            Type::Float(k) => k.name().to_string(),
            Type::Bool => "bool".to_string(),
            Type::String => "string".to_string(),
            Type::Void => "void".to_string(),
            Type::Never => "never".to_string(),
            Type::Array { len, elem } => format!("arr{len}_{}", self.type_mangle_key(elem)),
            Type::View(elem) => format!("view_{}", self.type_mangle_key(elem)),
            Type::List(elem) => format!("list_{}", self.type_mangle_key(elem)),
            Type::Ref(inner) => format!("ref_{}", self.type_mangle_key(inner)),
            Type::Weak(inner) => format!("weak_{}", self.type_mangle_key(inner)),
            Type::Ptr(inner) => format!("Ptr_{}", self.type_mangle_key(inner)),
            Type::MutPtr(inner) => format!("MutPtr_{}", self.type_mangle_key(inner)),
            Type::RawPtr(inner) => format!("RawPtr_{}", self.type_mangle_key(inner)),
            Type::RawMutPtr(inner) => format!("RawMutPtr_{}", self.type_mangle_key(inner)),
            Type::Atomic(inner) => format!("Atomic_{}", self.type_mangle_key(inner)),
            Type::Lock(inner) => format!("Lock_{}", self.type_mangle_key(inner)),
            Type::Option(inner) => format!("Option_{}", self.type_mangle_key(inner)),
            Type::Result { ok, err } => {
                format!(
                    "Result_{}_{}",
                    self.type_mangle_key(ok),
                    self.type_mangle_key(err)
                )
            }
            Type::Struct(sid) => self.struct_defs[sid.0]
                .c_name
                .clone()
                .unwrap_or_else(|| sanitize_c_piece(&self.struct_defs[sid.0].name)),
            Type::Enum(eid) => self.enum_defs[eid.0]
                .c_name
                .clone()
                .unwrap_or_else(|| sanitize_c_piece(&self.enum_defs[eid.0].name)),
            Type::Distinct(did) => sanitize_c_piece(&self.distinct_defs[did.0].name),
            Type::Fn {
                is_mut,
                params,
                ret,
            } => {
                let mut s = if *is_mut { "mfn" } else { "fn" }.to_string();
                for p in params {
                    s.push('_');
                    s.push_str(&self.type_mangle_key(&p.ty));
                }
                s.push_str("_r_");
                s.push_str(&self.type_mangle_key(ret));
                s
            }
            Type::Cap(k) => k.name().to_string(),
            Type::TypeParam { id, name, .. } => format!("tp{}_{name}", id.0),
            Type::Alias { .. } => unreachable!("peeled above"),
            Type::Error => "err".to_string(),
        }
    }

    pub(super) fn format_generic_display(&self, base_name: &str, args: &[Type]) -> String {
        let parts: Vec<String> = args.iter().map(|a| self.type_name(a)).collect();
        format!("{base_name}[{}]", parts.join(", "))
    }

    pub(super) fn validate_generic_type_arg(
        &mut self,
        param_id: TypeParamId,
        arg: &Type,
        span: Span,
    ) -> bool {
        if arg.is_error() || arg.contains_type_param() {
            return true;
        }
        let arg_name = self.type_name(arg);
        if is_view_type(arg, &self.struct_defs, &self.enum_defs, &self.distinct_defs) {
            self.errors.push(
                SemaError::new(
                    format!("type parameter cannot take view type `{arg_name}`"),
                    span,
                )
                .with_fix("use an owned type such as `[..]T` or `string` instead of a view"),
            );
            return false;
        }
        if contains_unstorable_capability(
            arg,
            &self.struct_defs,
            &self.enum_defs,
            &self.distinct_defs,
        ) {
            self.errors.push(
                SemaError::new(
                    format!("type parameter cannot take capability type `{arg_name}`"),
                    span,
                )
                .with_fix("pass capabilities explicitly as parameters"),
            );
            return false;
        }
        if matches!(arg.peel_alias(), Type::Void | Type::Never) {
            self.errors.push(
                SemaError::new(format!("type parameter cannot take `{arg_name}`"), span)
                    .with_fix("use a value type as the type argument"),
            );
            return false;
        }
        if let Some(bound) = self.type_param_bound(param_id) {
            if self.defer_concept_bounds {
                self.deferred_concept_checks
                    .push((bound, arg.clone(), span));
                return true;
            }
            return self.check_concept_bound(bound, arg, span);
        }
        true
    }

    pub(super) fn check_concept_bound(
        &mut self,
        bound: ConceptBound,
        arg: &Type,
        span: Span,
    ) -> bool {
        if arg.is_error() {
            return true;
        }
        if let Type::TypeParam { id, .. } = arg.peel_alias() {
            let arg_bound = self.type_param_bound(*id);
            let ok = match bound {
                ConceptBound::Key => {
                    matches!(
                        arg_bound,
                        Some(ConceptBound::Key | ConceptBound::Ordered | ConceptBound::Int)
                    )
                }
                ConceptBound::Ordered => {
                    matches!(arg_bound, Some(ConceptBound::Ordered | ConceptBound::Int))
                }
                ConceptBound::Int => matches!(arg_bound, Some(ConceptBound::Int)),
                ConceptBound::User(cid) => arg_bound == Some(ConceptBound::User(cid)),
            };
            if !ok {
                let tp_name = self.type_params[id.0].name.clone();
                let bname = self.concept_bound_name(bound);
                self.errors.push(
                    SemaError::new(
                        format!("type parameter `{tp_name}` does not satisfy `{bname}`"),
                        span,
                    )
                    .with_fix(format!("add bound `[{tp_name}: {bname}]`")),
                );
            }
            return ok;
        }
        match bound {
            ConceptBound::Key => self.check_key_bound(arg, span),
            ConceptBound::Ordered => self.check_ordered_bound(arg, span),
            ConceptBound::Int => self.check_int_bound(arg, span),
            ConceptBound::User(cid) => self.check_user_concept_bound(cid, arg, span),
        }
    }

    pub(super) fn concept_bound_name(&self, bound: ConceptBound) -> String {
        match bound {
            ConceptBound::Key => "Key".to_string(),
            ConceptBound::Ordered => "Ordered".to_string(),
            ConceptBound::Int => "Int".to_string(),
            ConceptBound::User(cid) => self.concept_defs[cid.0].name.clone(),
        }
    }

    pub(super) fn check_key_bound(&mut self, arg: &Type, span: Span) -> bool {
        if let Some(reason) = self
            .non_key_member(arg)
            .or_else(|| self.find_non_key_reason(arg, &mut HashSet::new(), &mut HashSet::new()))
        {
            let name = self.type_name(arg);
            self.errors.push(
                SemaError::new(
                    format!("`{name}` does not satisfy `Key`: {reason}"),
                    span,
                )
                .with_fix("`Key` requires `==` and `hash` (built-in with no float, `weak`, `Lock`, `Atomic`, or OS handle, or custom `fn eq(self, other: Self) -> bool` with `fn hash(self, mut h: Hasher)`)"),
            );
            return false;
        }
        true
    }

    /// The field or variant that keeps a struct or enum from being a `Key`, with the reason.
    fn non_key_member(&self, ty: &Type) -> Option<String> {
        if self.find_user_eq_fn(ty).is_some() {
            return None;
        }
        let (kind, members): (_, Vec<(&str, &Type)>) = match ty.peel_alias() {
            Type::Struct(sid) if !self.struct_defs[sid.0].is_resource => {
                let fields = &self.struct_defs[sid.0].fields;
                let members = fields.iter().map(|f| (f.name.as_str(), &f.ty));
                ("field", members.collect())
            }
            Type::Enum(eid) => {
                let variants = self.enum_defs[eid.0].variants.iter();
                let members =
                    variants.flat_map(|v| v.fields.iter().map(|f| (v.name.as_str(), &f.ty)));
                ("variant", members.collect())
            }
            _ => return None,
        };
        members.into_iter().find_map(|(name, member)| {
            let reason =
                self.find_non_key_reason(member, &mut HashSet::new(), &mut HashSet::new())?;
            let sep = if reason.starts_with("holds") || reason.starts_with("defines") {
                " "
            } else {
                ": "
            };
            Some(format!("{kind} `{name}`{sep}{reason}"))
        })
    }

    fn find_non_key_reason(
        &self,
        ty: &Type,
        vs: &mut HashSet<StructId>,
        ve: &mut HashSet<EnumId>,
    ) -> Option<String> {
        match ty.peel_alias() {
            Type::Int(_) | Type::Bool | Type::String | Type::RawPtr(_) | Type::RawMutPtr(_) => None,
            Type::Float(_) => Some("holds a float".to_string()),
            Type::Weak(_) => Some("holds `weak`".to_string()),
            Type::Lock(_) => Some("holds `Lock`".to_string()),
            Type::Atomic(_) => Some("holds `Atomic`".to_string()),
            Type::Fn { .. } => Some("function values have no `==`".to_string()),
            Type::Cap(_) => Some("capabilities cannot be keys".to_string()),
            Type::Void | Type::Never | Type::Error => Some("has no `==`".to_string()),
            Type::View(el) | Type::List(el) | Type::Array { elem: el, .. } | Type::Option(el) => {
                self.find_non_key_reason(el, vs, ve)
            }
            Type::Ref(inner) | Type::Ptr(inner) | Type::MutPtr(inner) => {
                self.find_non_key_reason(inner, vs, ve)
            }
            Type::Result { ok, err } => self
                .find_non_key_reason(ok, vs, ve)
                .or_else(|| self.find_non_key_reason(err, vs, ve)),
            Type::Struct(sid) => {
                if !vs.insert(*sid) {
                    return None;
                }
                let s = &self.struct_defs[sid.0];
                if s.is_resource {
                    return Some("holds an OS handle".to_string());
                }
                if self.find_user_eq_fn(ty).is_some() {
                    if self.find_user_hash_fn(ty).is_none() {
                        return Some(
                            "defines `eq` without `fn hash(self, mut h: Hasher)`".to_string(),
                        );
                    }
                    return None;
                }
                for f in &s.fields {
                    if let Some(r) = self.find_non_key_reason(&f.ty, vs, ve) {
                        return Some(r);
                    }
                }
                None
            }
            Type::Enum(eid) => {
                if !ve.insert(*eid) {
                    return None;
                }
                if self.find_user_eq_fn(ty).is_some() {
                    if self.find_user_hash_fn(ty).is_none() {
                        return Some(
                            "defines `eq` without `fn hash(self, mut h: Hasher)`".to_string(),
                        );
                    }
                    return None;
                }
                let e = &self.enum_defs[eid.0];
                for v in &e.variants {
                    for f in &v.fields {
                        if let Some(r) = self.find_non_key_reason(&f.ty, vs, ve) {
                            return Some(r);
                        }
                    }
                }
                None
            }
            Type::Distinct(did) => {
                let d = &self.distinct_defs[did.0];
                if d.eq_fn.is_some() {
                    if d.hash_fn.is_none() {
                        return Some(
                            "defines `eq` without `fn hash(self, mut h: Hasher)`".to_string(),
                        );
                    }
                    return None;
                }
                let base = d.base_ty.clone();
                self.find_non_key_reason(&base, vs, ve)
            }
            Type::TypeParam { id, .. } => {
                if matches!(
                    self.type_param_bound(*id),
                    Some(ConceptBound::Key | ConceptBound::Ordered | ConceptBound::Int)
                ) {
                    None
                } else {
                    Some("type parameter is not bounded by `Key`".to_string())
                }
            }
            Type::Alias { .. } => unreachable!("peeled above"),
        }
    }

    fn check_ordered_bound(&mut self, arg: &Type, span: Span) -> bool {
        if self.find_user_eq_fn(arg).is_some() {
            let name = self.type_name(arg);
            self.errors.push(
                SemaError::new(
                    format!(
                        "`{name}` does not satisfy `Ordered`: a type with its own `eq` cannot be `Ordered`"
                    ),
                    span,
                )
                .with_fix("remove `eq` or pass a comparator function such as `sort_by`"),
            );
            return false;
        }
        let repr = self.peel_distinct(arg);
        if matches!(repr, Type::Int(_) | Type::String) {
            return true;
        }
        let name = self.type_name(arg);
        let fix = if repr.is_float() {
            "floats are not `Ordered`; sort with `(a, b) => a.total_lt(b)`"
        } else {
            "`Ordered` accepts integers, `string`, and ruled or `distinct` types over them"
        };
        self.errors.push(
            SemaError::new(
                format!("`{name}` does not satisfy `Ordered` (no `<` operator)"),
                span,
            )
            .with_fix(fix),
        );
        false
    }

    fn check_int_bound(&mut self, arg: &Type, span: Span) -> bool {
        if matches!(arg.peel_alias(), Type::Int(k) if !k.is_wrapping() && !k.is_c_type()) {
            return true;
        }
        let name = self.type_name(arg);
        self.errors.push(
            SemaError::new(format!("`{name}` does not satisfy `Int`"), span).with_fix(
                "`Int` accepts the trapping integer types (`int`, `i8`..`i64`, `u8`..`u64`)",
            ),
        );
        false
    }

    pub(super) fn check_user_concept_bound(
        &mut self,
        cid: ConceptId,
        arg: &Type,
        span: Span,
    ) -> bool {
        let concept = self.concept_defs[cid.0].clone();
        let arg_name = self.type_name(arg);
        for req in &concept.methods {
            if let Some(found_fn) = self.find_concept_method_impl(arg, &req.name) {
                let sig = self.fn_sigs[found_fn.0].clone();
                // Generic code asks for `unsafe` as the concept says, so the two must agree.
                if sig.is_unsafe != req.is_unsafe {
                    let (found, fix) = if sig.is_unsafe {
                        (
                            "is `unsafe`",
                            "make it a safe `fn` with an `unsafe` block inside".to_string(),
                        )
                    } else {
                        (
                            "is not `unsafe`",
                            format!("declare it `unsafe fn {}`", req.name),
                        )
                    };
                    self.errors.push(
                        SemaError::new(
                            format!(
                                "`{arg_name}` does not satisfy `{}`: method `{}` {found}",
                                concept.name, req.name
                            ),
                            span,
                        )
                        .with_secondary(sig.span, "method defined here")
                        .with_fix(fix),
                    );
                    return false;
                }
                if let Some(reason) = self.concept_method_sig_mismatch(req, &sig) {
                    self.errors.push(
                        SemaError::new(
                            format!(
                                "`{arg_name}` does not satisfy `{}`: method `{}` {reason}",
                                concept.name, req.name
                            ),
                            span,
                        )
                        .with_secondary(sig.span, "method defined here"),
                    );
                    return false;
                }
                self.concept_used_fns.insert(found_fn);
            } else if self.builtin_satisfies_concept_method(arg, req) {
                continue;
            } else {
                let mut error = SemaError::new(
                    format!(
                        "`{arg_name}` does not satisfy `{}`: missing method `{}`",
                        concept.name, req.name
                    ),
                    span,
                );
                if matches!(
                    arg.peel_alias(),
                    Type::Struct(_) | Type::Enum(_) | Type::Distinct(_)
                ) {
                    let sig = self.concept_method_text(req);
                    error = error.with_fix(format!("add `{sig}` inside `{arg_name}`"));
                }
                self.errors.push(error);
                return false;
            }
        }
        true
    }

    /// `fn step(mut self, n: int) -> bool`, with `unsafe` in front when the concept says so.
    fn concept_method_text(&self, req: &HirConceptMethod) -> String {
        let unsafety = if req.is_unsafe { "unsafe " } else { "" };
        let receiver = mode_self_str(req.receiver_mode);
        let mut text = format!("{unsafety}fn {}({receiver}", req.name);
        for (name, mode, ty) in &req.params {
            let mode = match mode {
                ParamMode::Read => "",
                ParamMode::Mut => "mut ",
                ParamMode::Own => "own ",
            };
            text.push_str(&format!(", {mode}{name}: {}", self.type_name(ty)));
        }
        text.push(')');
        if !matches!(req.return_type.peel_alias(), Type::Void) {
            text.push_str(&format!(" -> {}", self.type_name(&req.return_type)));
        }
        text
    }

    pub(super) fn find_concept_method_impl(&self, ty: &Type, method_name: &str) -> Option<FnId> {
        let owner = match ty.peel_alias() {
            Type::Struct(sid) => {
                if let Some(&fid) = self
                    .method_map
                    .get(&(TypeOwner::Struct(*sid), method_name.to_string()))
                {
                    return Some(fid);
                }
                if let Some((tmpl_sid, _)) = &self.struct_defs[sid.0].template {
                    return self
                        .method_map
                        .get(&(TypeOwner::Struct(*tmpl_sid), method_name.to_string()))
                        .copied();
                }
                return None;
            }
            Type::Enum(eid) => {
                if let Some(&fid) = self
                    .method_map
                    .get(&(TypeOwner::Enum(*eid), method_name.to_string()))
                {
                    return Some(fid);
                }
                if let Some((tmpl_eid, _)) = &self.enum_defs[eid.0].template {
                    return self
                        .method_map
                        .get(&(TypeOwner::Enum(*tmpl_eid), method_name.to_string()))
                        .copied();
                }
                return None;
            }
            Type::Distinct(did) => TypeOwner::Distinct(*did),
            Type::String => TypeOwner::BuiltinString,
            Type::Int(k) => TypeOwner::BuiltinInt(*k),
            _ => return None,
        };
        self.method_map
            .get(&(owner, method_name.to_string()))
            .copied()
    }

    /// Built-in printable types satisfy a concept method matching `fn format(self, mut w: fmt.Writer)`.
    pub(super) fn builtin_satisfies_concept_method(
        &self,
        ty: &Type,
        req: &HirConceptMethod,
    ) -> bool {
        if !self.is_format_method_sig(req) {
            return false;
        }
        let repr = self.peel_distinct(ty);
        repr.is_printable() || matches!(repr, Type::Enum(_))
    }

    pub(super) fn is_format_method_sig(&self, req: &HirConceptMethod) -> bool {
        req.name == "format"
            && !req.is_unsafe
            && req.receiver_mode == ParamMode::Read
            && req.params.len() == 1
            && req.params[0].1 == ParamMode::Mut
            && self.is_fmt_writer_type(&req.params[0].2)
            && matches!(req.return_type.peel_alias(), Type::Void)
    }

    pub(super) fn is_fmt_writer_type(&self, ty: &Type) -> bool {
        matches!(
            ty.peel_alias(),
            Type::Struct(sid)
                if self.struct_defs.get(sid.0).is_some_and(|s| {
                    s.pkg.as_deref() == Some("std_fmt") && s.name == "Writer"
                })
        )
    }

    fn concept_method_sig_mismatch(
        &self,
        req: &HirConceptMethod,
        found: &super::context::FnSigInfo,
    ) -> Option<String> {
        let Some(recv) = found.receiver else {
            return Some("has no `self` receiver".to_string());
        };
        if recv.mode != req.receiver_mode {
            return Some(format!(
                "has receiver `{}` but concept requires `{}`",
                mode_self_str(recv.mode),
                mode_self_str(req.receiver_mode)
            ));
        }
        if found.params.len() != req.params.len() {
            return Some(format!(
                "takes {} parameter(s) but concept requires {}",
                found.params.len(),
                req.params.len()
            ));
        }
        for (idx, ((_, req_mode, req_ty), f_p)) in
            req.params.iter().zip(found.params.iter()).enumerate()
        {
            if f_p.mode != *req_mode {
                return Some(format!("parameter {} has wrong mode", idx + 1));
            }
            if f_p.ty != *req_ty {
                return Some(format!(
                    "parameter {} has type `{}`, expected `{}`",
                    idx + 1,
                    self.type_name(&f_p.ty),
                    self.type_name(req_ty)
                ));
            }
        }
        if found.return_type != req.return_type {
            return Some(format!(
                "returns `{}`, expected `{}`",
                self.type_name(&found.return_type),
                self.type_name(&req.return_type)
            ));
        }
        None
    }

    pub(super) fn instantiate_struct(
        &mut self,
        template_id: StructId,
        type_args: &[Type],
        span: Span,
    ) -> StructId {
        let tmpl = self.struct_defs[template_id.0].clone();
        if tmpl.type_params.len() != type_args.len() {
            self.errors.push(
                SemaError::new(
                    format!(
                        "`{}` expects {} type argument(s), got {}",
                        tmpl.name,
                        tmpl.type_params.len(),
                        type_args.len()
                    ),
                    span,
                )
                .with_fix("pass one type argument for each type parameter"),
            );
            return template_id;
        }
        if tmpl
            .type_params
            .iter()
            .zip(type_args.iter())
            .all(|(tp, arg)| matches!(arg.peel_alias(), Type::TypeParam { id, .. } if id == tp))
        {
            return template_id;
        }
        let mut subst = Vec::with_capacity(type_args.len());
        for (&tp_id, arg) in tmpl.type_params.iter().zip(type_args.iter()) {
            self.validate_generic_type_arg(tp_id, arg, span);
            subst.push((tp_id, arg.clone()));
        }
        let keys: Vec<String> = type_args.iter().map(|a| self.type_mangle_key(a)).collect();
        let cache_key = (template_id, keys.clone());
        if let Some(&existing) = self.struct_inst_cache.get(&cache_key) {
            return existing;
        }
        let new_id = StructId(self.struct_defs.len());
        self.struct_inst_cache.insert(cache_key, new_id);
        let is_param = type_args.iter().any(Type::contains_type_param);
        let display = self.format_generic_display(&tmpl.name, type_args);
        let c_name = format!("{}_{}", sanitize_c_piece(&tmpl.name), keys.join("_"));
        self.struct_names.push(display.clone());
        self.struct_defs.push(HirStruct {
            id: new_id,
            vis: tmpl.vis,
            pkg: tmpl.pkg.clone(),
            name: display,
            type_params: Vec::new(),
            is_generic_template: is_param,
            c_name: Some(c_name),
            template: Some((template_id, type_args.to_vec())),
            fields: Vec::new(),
            invariants: Vec::new(),
            is_resource: tmpl.is_resource,
            is_cursor: tmpl.is_cursor,
            has_rules: tmpl.has_rules,
            eq_fn: tmpl.eq_fn,
            hash_fn: tmpl.hash_fn,
            drop_fn: tmpl.drop_fn,
            clone_fn: tmpl.clone_fn,
            try_clone_fn: tmpl.try_clone_fn,
            is_copy: true,
            needs_drop: false,
            span: tmpl.span,
        });
        let fields: Vec<HirFieldDef> = tmpl
            .fields
            .iter()
            .map(|f| {
                let ty = self.substitute_type(&f.ty, &subst, span);
                HirFieldDef {
                    vis: f.vis,
                    name: f.name.clone(),
                    ty,
                    rule: None,
                    elem_rule: None,
                    rule_deps: Vec::new(),
                    read_only_outside: f.read_only_outside,
                    enters_type_param: !Self::type_is_generic_view(&f.ty)
                        && f.ty.contains_type_param(),
                    span: f.span,
                }
            })
            .collect();
        self.struct_defs[new_id.0].fields = fields;
        self.populate_instantiated_struct_contracts(new_id, span);
        self.recompute_single_struct_copy_drop(new_id);
        new_id
    }

    pub(super) fn instantiate_enum(
        &mut self,
        template_id: EnumId,
        type_args: &[Type],
        span: Span,
    ) -> EnumId {
        let tmpl = self.enum_defs[template_id.0].clone();
        if tmpl.type_params.len() != type_args.len() {
            self.errors.push(
                SemaError::new(
                    format!(
                        "`{}` expects {} type argument(s), got {}",
                        tmpl.name,
                        tmpl.type_params.len(),
                        type_args.len()
                    ),
                    span,
                )
                .with_fix("pass one type argument for each type parameter"),
            );
            return template_id;
        }
        if tmpl
            .type_params
            .iter()
            .zip(type_args.iter())
            .all(|(tp, arg)| matches!(arg.peel_alias(), Type::TypeParam { id, .. } if id == tp))
        {
            return template_id;
        }
        let mut subst = Vec::with_capacity(type_args.len());
        for (&tp_id, arg) in tmpl.type_params.iter().zip(type_args.iter()) {
            self.validate_generic_type_arg(tp_id, arg, span);
            subst.push((tp_id, arg.clone()));
        }
        let keys: Vec<String> = type_args.iter().map(|a| self.type_mangle_key(a)).collect();
        let cache_key = (template_id, keys.clone());
        if let Some(&existing) = self.enum_inst_cache.get(&cache_key) {
            return existing;
        }
        let new_id = EnumId(self.enum_defs.len());
        self.enum_inst_cache.insert(cache_key, new_id);
        let is_param = type_args.iter().any(Type::contains_type_param);
        let display = self.format_generic_display(&tmpl.name, type_args);
        let c_name = format!("{}_{}", sanitize_c_piece(&tmpl.name), keys.join("_"));
        self.enum_names.push(display.clone());
        self.enum_defs.push(HirEnum {
            id: new_id,
            vis: tmpl.vis,
            pkg: tmpl.pkg.clone(),
            name: display,
            type_params: Vec::new(),
            is_generic_template: is_param,
            c_name: Some(c_name),
            template: Some((template_id, type_args.to_vec())),
            variants: Vec::new(),
            is_error_set: false,
            eq_fn: tmpl.eq_fn,
            hash_fn: tmpl.hash_fn,
            drop_fn: tmpl.drop_fn,
            clone_fn: tmpl.clone_fn,
            try_clone_fn: tmpl.try_clone_fn,
            is_copy: true,
            needs_drop: false,
            span: tmpl.span,
        });
        let variants: Vec<HirEnumVariant> = tmpl
            .variants
            .iter()
            .map(|v| HirEnumVariant {
                name: v.name.clone(),
                fields: v
                    .fields
                    .iter()
                    .map(|f| HirEnumField {
                        name: f.name.clone(),
                        ty: self.substitute_type(&f.ty, &subst, span),
                        rule: None,
                        enters_type_param: !Self::type_is_generic_view(&f.ty)
                            && f.ty.contains_type_param(),
                        span: f.span,
                    })
                    .collect(),
                span: v.span,
            })
            .collect();
        self.enum_defs[new_id.0].variants = variants;
        self.populate_instantiated_enum_contracts(new_id, span);
        self.recompute_single_enum_copy_drop(new_id);
        new_id
    }

    /// Backfills field rules, element rules, `read_only_outside`, and struct invariants
    /// onto generic struct and enum instantiations created before contract resolution ran.
    pub(super) fn propagate_instantiated_contracts(&mut self) {
        let struct_len = self.struct_defs.len();
        for idx in 0..struct_len {
            if self.struct_defs[idx].template.is_some() {
                let span = self.struct_defs[idx].span;
                self.populate_instantiated_struct_contracts(StructId(idx), span);
            }
        }
        let enum_len = self.enum_defs.len();
        for idx in 0..enum_len {
            if self.enum_defs[idx].template.is_some() {
                let span = self.enum_defs[idx].span;
                self.populate_instantiated_enum_contracts(EnumId(idx), span);
            }
        }
    }

    fn populate_instantiated_struct_contracts(&mut self, inst_id: StructId, span: Span) {
        let Some((template_id, type_args)) = self.struct_defs[inst_id.0].template.clone() else {
            return;
        };
        let tmpl = self.struct_defs[template_id.0].clone();
        let subst: Vec<(TypeParamId, Type)> =
            tmpl.type_params.iter().copied().zip(type_args).collect();
        let self_map = Some((template_id, inst_id));
        let mut any_rule = tmpl.has_rules;
        let field_count = tmpl
            .fields
            .len()
            .min(self.struct_defs[inst_id.0].fields.len());
        for idx in 0..field_count {
            let tf = &tmpl.fields[idx];
            let inst_ty = self.struct_defs[inst_id.0].fields[idx].ty.clone();
            let rule = tf
                .rule
                .as_ref()
                .map(|r| self.substitute_rule_with_self(r, &subst, self_map, span))
                .or_else(|| self.scalar_type_rule(&inst_ty));
            let elem_rule = tf
                .elem_rule
                .as_ref()
                .map(|r| self.substitute_rule_with_self(r, &subst, self_map, span))
                .or_else(|| self.collection_type_elem_rule(&inst_ty));
            if rule.is_some() || elem_rule.is_some() {
                any_rule = true;
            }
            let fdef = &mut self.struct_defs[inst_id.0].fields[idx];
            fdef.rule = rule;
            fdef.elem_rule = elem_rule;
            fdef.rule_deps.clone_from(&tf.rule_deps);
            fdef.read_only_outside |=
                tf.read_only_outside || fdef.rule.is_some() || fdef.elem_rule.is_some();
        }
        let invariants: Vec<HirStructInvariant> = tmpl
            .invariants
            .iter()
            .map(|inv| HirStructInvariant {
                is_test: inv.is_test,
                cond: self.substitute_rule_expr(&inv.cond, &subst, self_map, span),
                referenced_fields: inv.referenced_fields.clone(),
                walks_list: inv.walks_list,
                text: inv.text.clone(),
                span: inv.span,
            })
            .collect();
        if !invariants.is_empty() {
            any_rule = true;
        }
        let sdef = &mut self.struct_defs[inst_id.0];
        sdef.invariants = invariants;
        sdef.has_rules = any_rule;
    }

    fn populate_instantiated_enum_contracts(&mut self, inst_id: EnumId, span: Span) {
        let Some((template_id, type_args)) = self.enum_defs[inst_id.0].template.clone() else {
            return;
        };
        let tmpl = self.enum_defs[template_id.0].clone();
        let subst: Vec<(TypeParamId, Type)> =
            tmpl.type_params.iter().copied().zip(type_args).collect();
        let v_count = tmpl
            .variants
            .len()
            .min(self.enum_defs[inst_id.0].variants.len());
        for v_idx in 0..v_count {
            let f_count = tmpl.variants[v_idx]
                .fields
                .len()
                .min(self.enum_defs[inst_id.0].variants[v_idx].fields.len());
            for f_idx in 0..f_count {
                let tf = &tmpl.variants[v_idx].fields[f_idx];
                let inst_ty = self.enum_defs[inst_id.0].variants[v_idx].fields[f_idx]
                    .ty
                    .clone();
                let rule = tf
                    .rule
                    .as_ref()
                    .map(|r| self.substitute_rule(r, &subst, span))
                    .or_else(|| self.scalar_type_rule(&inst_ty));
                self.enum_defs[inst_id.0].variants[v_idx].fields[f_idx].rule = rule;
            }
        }
    }

    pub(super) fn recompute_single_struct_copy_drop(&mut self, sid: StructId) {
        crate::hir::compute_copy_and_drop_flags(
            &mut self.struct_defs,
            &mut self.enum_defs,
            &mut self.distinct_defs,
        );
        let _ = sid;
    }

    pub(super) fn recompute_single_enum_copy_drop(&mut self, eid: EnumId) {
        crate::hir::compute_copy_and_drop_flags(
            &mut self.struct_defs,
            &mut self.enum_defs,
            &mut self.distinct_defs,
        );
        let _ = eid;
    }

    pub(super) fn substitute_type(
        &mut self,
        ty: &Type,
        subst: &[(TypeParamId, Type)],
        span: Span,
    ) -> Type {
        if subst.is_empty() {
            return ty.clone();
        }
        match ty {
            Type::TypeParam { id, .. } => subst
                .iter()
                .find(|(k, _)| k == id)
                .map_or_else(|| ty.clone(), |(_, v)| v.clone()),
            Type::Array { len, elem } => Type::Array {
                len: *len,
                elem: Box::new(self.substitute_type(elem, subst, span)),
            },
            Type::View(el) => Type::View(Box::new(self.substitute_type(el, subst, span))),
            Type::List(el) => Type::List(Box::new(self.substitute_type(el, subst, span))),
            Type::Ref(inner) => Type::Ref(Box::new(self.substitute_type(inner, subst, span))),
            Type::Weak(inner) => Type::Weak(Box::new(self.substitute_type(inner, subst, span))),
            Type::Ptr(inner) => Type::Ptr(Box::new(self.substitute_type(inner, subst, span))),
            Type::MutPtr(inner) => Type::MutPtr(Box::new(self.substitute_type(inner, subst, span))),
            Type::RawPtr(inner) => Type::RawPtr(Box::new(self.substitute_type(inner, subst, span))),
            Type::RawMutPtr(inner) => {
                Type::RawMutPtr(Box::new(self.substitute_type(inner, subst, span)))
            }
            Type::Atomic(inner) => Type::Atomic(Box::new(self.substitute_type(inner, subst, span))),
            Type::Lock(inner) => Type::Lock(Box::new(self.substitute_type(inner, subst, span))),
            Type::Option(inner) => Type::Option(Box::new(self.substitute_type(inner, subst, span))),
            Type::Result { ok, err } => Type::Result {
                ok: Box::new(self.substitute_type(ok, subst, span)),
                err: Box::new(self.substitute_type(err, subst, span)),
            },
            Type::Fn {
                is_mut,
                params,
                ret,
            } => Type::Fn {
                is_mut: *is_mut,
                params: params
                    .iter()
                    .map(|p| FnParamType {
                        mode: p.mode,
                        ty: self.substitute_type(&p.ty, subst, span),
                    })
                    .collect(),
                ret: Box::new(self.substitute_type(ret, subst, span)),
            },
            Type::Alias { name, target } => Type::Alias {
                name: name.clone(),
                target: Box::new(self.substitute_type(target, subst, span)),
            },
            Type::Struct(sid) => self.substitute_struct_type(*sid, subst, span),
            Type::Enum(eid) => self.substitute_enum_type(*eid, subst, span),
            _ => ty.clone(),
        }
    }

    fn substitute_struct_type(
        &mut self,
        sid: StructId,
        subst: &[(TypeParamId, Type)],
        span: Span,
    ) -> Type {
        if let Some((tmpl_sid, args)) = self.struct_defs[sid.0].template.clone() {
            let new_args: Vec<Type> = args
                .iter()
                .map(|a| self.substitute_type(a, subst, span))
                .collect();
            if new_args != args {
                return Type::Struct(self.instantiate_struct(tmpl_sid, &new_args, span));
            }
        } else if !self.struct_defs[sid.0].type_params.is_empty() {
            let tps = self.struct_defs[sid.0].type_params.clone();
            let mapped = self.map_type_params(&tps, subst);
            return Type::Struct(self.instantiate_struct(sid, &mapped, span));
        }
        Type::Struct(sid)
    }

    fn substitute_enum_type(
        &mut self,
        eid: EnumId,
        subst: &[(TypeParamId, Type)],
        span: Span,
    ) -> Type {
        if let Some((tmpl_eid, args)) = self.enum_defs[eid.0].template.clone() {
            let new_args: Vec<Type> = args
                .iter()
                .map(|a| self.substitute_type(a, subst, span))
                .collect();
            if new_args != args {
                return Type::Enum(self.instantiate_enum(tmpl_eid, &new_args, span));
            }
        } else if !self.enum_defs[eid.0].type_params.is_empty() {
            let tps = self.enum_defs[eid.0].type_params.clone();
            let mapped = self.map_type_params(&tps, subst);
            return Type::Enum(self.instantiate_enum(eid, &mapped, span));
        }
        Type::Enum(eid)
    }

    fn map_type_params(&self, tps: &[TypeParamId], subst: &[(TypeParamId, Type)]) -> Vec<Type> {
        tps.iter()
            .map(|tp| {
                subst.iter().find(|(k, _)| k == tp).map_or_else(
                    || Type::TypeParam {
                        id: *tp,
                        name: self.type_params[tp.0].name.clone(),
                        is_copy: matches!(self.type_params[tp.0].bound, Some(ConceptBound::Int)),
                    },
                    |(_, v)| v.clone(),
                )
            })
            .collect()
    }

    pub(super) fn substitute_rule(
        &mut self,
        rule: &HirRule,
        subst: &[(TypeParamId, Type)],
        span: Span,
    ) -> HirRule {
        self.substitute_rule_with_self(rule, subst, None, span)
    }

    fn substitute_rule_with_self(
        &mut self,
        rule: &HirRule,
        subst: &[(TypeParamId, Type)],
        self_map: Option<(StructId, StructId)>,
        span: Span,
    ) -> HirRule {
        let kind = match &rule.kind {
            HirRuleKind::Range { lo, hi, inclusive } => HirRuleKind::Range {
                lo: Box::new(self.substitute_rule_expr(lo, subst, self_map, span)),
                hi: Box::new(self.substitute_rule_expr(hi, subst, self_map, span)),
                inclusive: *inclusive,
            },
            HirRuleKind::Cmp { op, rhs } => HirRuleKind::Cmp {
                op: *op,
                rhs: Box::new(self.substitute_rule_expr(rhs, subst, self_map, span)),
            },
        };
        HirRule {
            kind,
            text: rule.text.clone(),
            span: rule.span,
        }
    }

    pub(super) fn substitute_return_rule(
        &mut self,
        rr: &HirReturnRule,
        subst: &[(TypeParamId, Type)],
        span: Span,
    ) -> HirReturnRule {
        match rr {
            HirReturnRule::Value(r) => HirReturnRule::Value(self.substitute_rule(r, subst, span)),
            HirReturnRule::ResultOk(r) => {
                HirReturnRule::ResultOk(self.substitute_rule(r, subst, span))
            }
            HirReturnRule::OptionSome(r) => {
                HirReturnRule::OptionSome(self.substitute_rule(r, subst, span))
            }
            HirReturnRule::Elem(r) => HirReturnRule::Elem(self.substitute_rule(r, subst, span)),
        }
    }

    fn substitute_rule_expr(
        &mut self,
        expr: &HirExpr,
        subst: &[(TypeParamId, Type)],
        self_map: Option<(StructId, StructId)>,
        span: Span,
    ) -> HirExpr {
        use crate::hir::HirExprKind;
        let mut out = expr.clone();
        if let (HirExprKind::SelfRef, Some((tmpl_sid, inst_sid))) = (&out.kind, self_map)
            && out.ty == Type::Struct(tmpl_sid)
        {
            out.ty = Type::Struct(inst_sid);
            return out;
        }
        out.ty = self.substitute_type(&expr.ty, subst, span);
        match &mut out.kind {
            HirExprKind::Unary { expr: inner, .. }
            | HirExprKind::Widen { expr: inner, .. }
            | HirExprKind::DistinctCast(inner)
            | HirExprKind::ArrayToView(inner)
            | HirExprKind::ListToView(inner)
            | HirExprKind::Ref(inner)
            | HirExprKind::RefTryNew(inner)
            | HirExprKind::Weak(inner)
            | HirExprKind::Own(inner)
            | HirExprKind::RefDeref(inner)
            | HirExprKind::AddrOf { place: inner, .. }
            | HirExprKind::Deref(inner)
            | HirExprKind::AtomicNew(inner)
            | HirExprKind::LockNew(inner)
            | HirExprKind::OptionSome(inner)
            | HirExprKind::ResultErr(inner)
            | HirExprKind::Try { expr: inner, .. } => {
                **inner = self.substitute_rule_expr(inner, subst, self_map, span);
            }
            HirExprKind::Convert {
                expr: inner, rule, ..
            } => {
                **inner = self.substitute_rule_expr(inner, subst, self_map, span);
                if let Some(boxed) = rule {
                    boxed.1 = self.substitute_rule_with_self(&boxed.1, subst, self_map, span);
                }
            }
            HirExprKind::FloatConv {
                expr: inner,
                from,
                to,
            } => {
                **inner = self.substitute_rule_expr(inner, subst, self_map, span);
                *from = self.substitute_type(from, subst, span);
                *to = self.substitute_type(to, subst, span);
            }
            HirExprKind::ResultOk(Some(inner)) => {
                **inner = self.substitute_rule_expr(inner, subst, self_map, span);
            }
            HirExprKind::Binary { lhs, rhs, .. }
            | HirExprKind::RefSame { lhs, rhs }
            | HirExprKind::PtrSame { lhs, rhs } => {
                **lhs = self.substitute_rule_expr(lhs, subst, self_map, span);
                **rhs = self.substitute_rule_expr(rhs, subst, self_map, span);
            }
            HirExprKind::Field { object, .. } => {
                **object = self.substitute_rule_expr(object, subst, self_map, span);
            }
            HirExprKind::Index { object, index, .. } => {
                **object = self.substitute_rule_expr(object, subst, self_map, span);
                **index = self.substitute_rule_expr(index, subst, self_map, span);
            }
            HirExprKind::Slice {
                object, start, end, ..
            } => {
                **object = self.substitute_rule_expr(object, subst, self_map, span);
                if let Some(s) = start {
                    **s = self.substitute_rule_expr(s, subst, self_map, span);
                }
                if let Some(e) = end {
                    **e = self.substitute_rule_expr(e, subst, self_map, span);
                }
            }
            HirExprKind::ArrayLit(elems) | HirExprKind::ListLit { elems, .. } => {
                for e in elems {
                    *e = self.substitute_rule_expr(e, subst, self_map, span);
                }
            }
            HirExprKind::ArrayZero {
                elem, elem_rule, ..
            }
            | HirExprKind::ListZero { elem, elem_rule } => {
                *elem = self.substitute_type(elem, subst, span);
                if let Some(r) = elem_rule {
                    **r = self.substitute_rule_with_self(r, subst, self_map, span);
                }
            }
            HirExprKind::StructLit { struct_id, fields } => {
                if let Some((tmpl_sid, inst_sid)) = self_map
                    && *struct_id == tmpl_sid
                {
                    *struct_id = inst_sid;
                }
                for (_, val) in fields {
                    *val = self.substitute_rule_expr(val, subst, self_map, span);
                }
            }
            HirExprKind::EnumVariant { args, .. } => {
                for a in args {
                    *a = self.substitute_rule_expr(a, subst, self_map, span);
                }
            }
            HirExprKind::Call { args, .. } => {
                for a in args {
                    a.value = self.substitute_rule_expr(&a.value, subst, self_map, span);
                }
            }
            HirExprKind::CallIndirect { callee, args } => {
                **callee = self.substitute_rule_expr(callee, subst, self_map, span);
                for a in args {
                    a.value = self.substitute_rule_expr(&a.value, subst, self_map, span);
                }
            }
            HirExprKind::GenericCall {
                type_args, args, ..
            } => {
                for ta in type_args {
                    *ta = self.substitute_type(ta, subst, span);
                }
                for a in args {
                    a.value = self.substitute_rule_expr(&a.value, subst, self_map, span);
                }
            }
            HirExprKind::MethodCall { receiver, args, .. }
            | HirExprKind::ConceptMethodCall { receiver, args, .. } => {
                **receiver = self.substitute_rule_expr(receiver, subst, self_map, span);
                for a in args {
                    a.value = self.substitute_rule_expr(&a.value, subst, self_map, span);
                }
            }
            HirExprKind::If(if_expr) => {
                for br in &mut if_expr.branches {
                    br.cond = self.substitute_rule_expr(&br.cond, subst, self_map, span);
                    br.value = self.substitute_rule_expr(&br.value, subst, self_map, span);
                }
                if_expr.else_expr =
                    self.substitute_rule_expr(&if_expr.else_expr, subst, self_map, span);
            }
            _ => {}
        }
        out
    }

    /// The type parameters that the arguments of a call decide. `None` when two of them disagree,
    /// which is reported.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn type_args_from_call_args(
        &mut self,
        callee_name: &str,
        type_params: &[TypeParamId],
        initial_bindings: &[(TypeParamId, Type)],
        param_sigs: &[ParamSig],
        args: &[CallArg],
        call_span: Span,
        ctx: &mut FnContext,
    ) -> Option<HashMap<TypeParamId, (Type, Span)>> {
        let mut bindings: HashMap<TypeParamId, (Type, Span)> = HashMap::new();
        for (tp, ty) in initial_bindings {
            bindings.insert(*tp, (ty.clone(), call_span));
        }

        for (param, arg) in param_sigs.iter().zip(args.iter()) {
            if !self.type_mentions_any_param(&param.ty, type_params) {
                continue;
            }
            if matches!(arg.value.kind, ExprKind::Ident(ref id) if id.name == "None") {
                continue;
            }
            let partial_hint = self.partial_subst_hint(type_params, &param.ty, &bindings, arg.span);
            let saved_errs = self.errors.len();
            let saved_hints = self.hints.len();
            let inferred_ty = self.probe_arg_type(&arg.value, partial_hint.as_ref(), ctx);
            self.errors.truncate(saved_errs);
            self.hints.truncate(saved_hints);
            if inferred_ty.is_error() || inferred_ty.is_never() {
                continue;
            }
            if !self.unify_type_pattern(
                callee_name,
                type_params,
                &param.ty,
                &inferred_ty,
                arg.span,
                call_span,
                &mut bindings,
            ) {
                return None;
            }
        }
        Some(bindings)
    }

    /// Infers generic type arguments:
    /// 1. From explicit type arguments or receiver bindings (`initial_bindings`).
    /// 2. From call arguments WITHOUT lifting (unifying parameter patterns against arg types).
    /// 3. On conflict where one lifts into the other, reports one error with fix `f[Option[int]](...)`.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn infer_generic_type_args(
        &mut self,
        callee_name: &str,
        type_params: &[TypeParamId],
        initial_bindings: &[(TypeParamId, Type)],
        param_sigs: &[ParamSig],
        args: &[CallArg],
        call_span: Span,
        ctx: &mut FnContext,
    ) -> Option<Vec<(TypeParamId, Type)>> {
        let bindings = self.type_args_from_call_args(
            callee_name,
            type_params,
            initial_bindings,
            param_sigs,
            args,
            call_span,
            ctx,
        )?;
        let mut result = Vec::with_capacity(type_params.len());
        for &tp in type_params {
            if let Some((ty, _)) = bindings.get(&tp) {
                result.push((tp, ty.clone()));
            } else {
                self.report_undecided_type_arg(callee_name, type_params, tp, &bindings, call_span);
                return None;
            }
        }
        Some(result)
    }

    /// Nothing decided `tp`: the fix writes the type arguments, with an example type for each
    /// one that `known` leaves out.
    pub(super) fn report_undecided_type_arg(
        &mut self,
        callee_name: &str,
        type_params: &[TypeParamId],
        tp: TypeParamId,
        known: &HashMap<TypeParamId, (Type, Span)>,
        call_span: Span,
    ) {
        let tp_name = self.type_params[tp.0].name.clone();
        let err = SemaError::new(
            format!("cannot infer type argument `{tp_name}` in call to `{callee_name}`"),
            call_span,
        );
        let call_src = self.slice(call_span).to_string();
        let err = if !callee_name.contains('.') {
            err.with_fix(format!("specify it explicitly: `{callee_name}[...](...)`"))
        } else if let Some(example) = self.example_type_args(type_params, known)
            && let Some(open) = call_src.find('(')
            && !call_src.contains('\n')
        {
            let callee = with_type_args(callee_name, &example);
            err.with_code_fix(call_span, format!("{callee}{}", &call_src[open..]))
        } else {
            let names: Vec<String> = type_params
                .iter()
                .map(|tp| match known.get(tp) {
                    Some((ty, _)) => self.type_name(ty),
                    None => self.type_params[tp.0].name.clone(),
                })
                .collect();
            err.with_fix(format!(
                "write `{}(...)`, with real types inside `[...]`",
                with_type_args(callee_name, &names.join(", "))
            ))
        };
        self.errors.push(err);
    }

    pub(super) fn type_mentions_any_param(&self, ty: &Type, params: &[TypeParamId]) -> bool {
        match ty {
            Type::TypeParam { id, .. } => params.contains(id),
            Type::Alias { target, .. } => self.type_mentions_any_param(target, params),
            Type::Array { elem, .. }
            | Type::View(elem)
            | Type::List(elem)
            | Type::Option(elem)
            | Type::Ref(elem)
            | Type::Weak(elem)
            | Type::Ptr(elem)
            | Type::MutPtr(elem)
            | Type::RawPtr(elem)
            | Type::RawMutPtr(elem)
            | Type::Atomic(elem)
            | Type::Lock(elem) => self.type_mentions_any_param(elem, params),
            Type::Result { ok, err } => {
                self.type_mentions_any_param(ok, params)
                    || self.type_mentions_any_param(err, params)
            }
            Type::Fn {
                params: fn_params,
                ret,
                ..
            } => {
                fn_params
                    .iter()
                    .any(|p| self.type_mentions_any_param(&p.ty, params))
                    || self.type_mentions_any_param(ret, params)
            }
            Type::Struct(sid) => self
                .owner_type_bindings(TypeOwner::Struct(*sid))
                .is_some_and(|(_, bindings)| {
                    bindings
                        .iter()
                        .any(|(_, a)| self.type_mentions_any_param(a, params))
                }),
            Type::Enum(eid) => {
                self.owner_type_bindings(TypeOwner::Enum(*eid))
                    .is_some_and(|(_, bindings)| {
                        bindings
                            .iter()
                            .any(|(_, a)| self.type_mentions_any_param(a, params))
                    })
            }
            _ => false,
        }
    }

    pub(super) fn all_type_params_in_scope(&self, ty: &Type) -> bool {
        match ty {
            Type::TypeParam { id, .. } => self
                .active_type_params
                .iter()
                .any(|scope| scope.values().any(|tp| tp == id)),
            Type::Alias { target, .. } => self.all_type_params_in_scope(target),
            Type::Array { elem, .. }
            | Type::View(elem)
            | Type::List(elem)
            | Type::Option(elem)
            | Type::Ref(elem)
            | Type::Weak(elem)
            | Type::Ptr(elem)
            | Type::MutPtr(elem)
            | Type::RawPtr(elem)
            | Type::RawMutPtr(elem)
            | Type::Atomic(elem)
            | Type::Lock(elem) => self.all_type_params_in_scope(elem),
            Type::Result { ok, err } => {
                self.all_type_params_in_scope(ok) && self.all_type_params_in_scope(err)
            }
            Type::Fn { params, ret, .. } => {
                params.iter().all(|p| self.all_type_params_in_scope(&p.ty))
                    && self.all_type_params_in_scope(ret)
            }
            Type::Struct(sid) => self
                .owner_type_bindings(TypeOwner::Struct(*sid))
                .is_none_or(|(_, bindings)| {
                    bindings
                        .iter()
                        .all(|(_, a)| self.all_type_params_in_scope(a))
                }),
            Type::Enum(eid) => {
                self.owner_type_bindings(TypeOwner::Enum(*eid))
                    .is_none_or(|(_, bindings)| {
                        bindings
                            .iter()
                            .all(|(_, a)| self.all_type_params_in_scope(a))
                    })
            }
            _ => true,
        }
    }

    fn partial_subst_hint(
        &mut self,
        type_params: &[TypeParamId],
        param_ty: &Type,
        bindings: &HashMap<TypeParamId, (Type, Span)>,
        span: Span,
    ) -> Option<Type> {
        let pairs: Vec<(TypeParamId, Type)> =
            bindings.iter().map(|(k, (v, _))| (*k, v.clone())).collect();
        let sub = self.substitute_type(param_ty, &pairs, span);
        if let Type::Fn {
            is_mut,
            params,
            ret,
        } = sub.peel_alias()
        {
            let unbound: Vec<TypeParamId> = type_params
                .iter()
                .copied()
                .filter(|tp| !bindings.contains_key(tp))
                .collect();
            if !unbound.is_empty()
                && params
                    .iter()
                    .any(|p| self.type_mentions_any_param(&p.ty, &unbound))
            {
                return None;
            }
            let hint_ret = if self.type_mentions_any_param(ret, type_params) {
                Type::Error
            } else {
                (**ret).clone()
            };
            Some(Type::Fn {
                is_mut: *is_mut,
                params: params.clone(),
                ret: Box::new(hint_ret),
            })
        } else {
            None
        }
    }

    fn probe_arg_type(&mut self, expr: &Expr, fn_hint: Option<&Type>, ctx: &mut FnContext) -> Type {
        // Check closure args with their parameter types if already known (e.g. from receiver `T`),
        // without lifting the closure return into an Option/Result.
        let hir = self.check_expr(expr, fn_hint, ctx);
        hir.ty
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn unify_type_pattern(
        &mut self,
        callee_name: &str,
        type_params: &[TypeParamId],
        pattern: &Type,
        actual: &Type,
        arg_span: Span,
        call_span: Span,
        bindings: &mut HashMap<TypeParamId, (Type, Span)>,
    ) -> bool {
        if actual.is_error() || actual.is_never() {
            return true;
        }
        let u = (callee_name, type_params, arg_span, call_span);
        match (pattern.peel_alias(), actual.peel_alias()) {
            (Type::TypeParam { id, .. }, _) => {
                if !self.all_type_params_in_scope(actual) {
                    return true;
                }
                if let Some((prev_ty, prev_span)) = bindings.get(id).cloned() {
                    if prev_ty == *actual {
                        return true;
                    }
                    self.report_type_arg_conflict(
                        callee_name,
                        type_params,
                        *id,
                        &prev_ty,
                        prev_span,
                        actual,
                        arg_span,
                        call_span,
                        bindings,
                    );
                    return false;
                }
                bindings.insert(*id, (actual.clone(), arg_span));
                true
            }
            (Type::List(p), Type::List(a))
            | (Type::View(p), Type::View(a))
            | (Type::View(p), Type::List(a))
            | (Type::View(p), Type::Array { elem: a, .. })
            | (Type::Ref(p), Type::Ref(a))
            | (Type::Weak(p), Type::Weak(a))
            | (Type::Ptr(p), Type::Ptr(a))
            | (Type::Ptr(p), Type::MutPtr(a))
            | (Type::MutPtr(p), Type::MutPtr(a))
            | (Type::RawPtr(p), Type::RawPtr(a))
            | (Type::RawMutPtr(p), Type::RawMutPtr(a))
            | (Type::Atomic(p), Type::Atomic(a))
            | (Type::Lock(p), Type::Lock(a))
            | (Type::Option(p), Type::Option(a))
            | (Type::Array { elem: p, .. }, Type::Array { elem: a, .. }) => {
                self.unify_type_pattern(u.0, u.1, p, a, u.2, u.3, bindings)
            }
            (Type::Ptr(p), a) | (Type::MutPtr(p), a) => {
                self.unify_type_pattern(u.0, u.1, p, a, u.2, u.3, bindings)
            }
            (Type::Result { ok: po, err: pe }, Type::Result { ok: ao, err: ae }) => {
                self.unify_type_pattern(u.0, u.1, po, ao, u.2, u.3, bindings)
                    && self.unify_type_pattern(u.0, u.1, pe, ae, u.2, u.3, bindings)
            }
            (
                Type::Fn {
                    params: pp,
                    ret: pr,
                    ..
                },
                Type::Fn {
                    params: ap,
                    ret: ar,
                    ..
                },
            ) if pp.len() == ap.len() => {
                for (p, a) in pp.iter().zip(ap.iter()) {
                    if !self.unify_type_pattern(u.0, u.1, &p.ty, &a.ty, u.2, u.3, bindings) {
                        return false;
                    }
                }
                self.unify_type_pattern(u.0, u.1, pr, ar, u.2, u.3, bindings)
            }
            (Type::Struct(ps), Type::Struct(asid)) => {
                let p_tmpl = self.owner_type_bindings(TypeOwner::Struct(*ps));
                let a_tmpl = self.owner_type_bindings(TypeOwner::Struct(*asid));
                if let (Some((pt, pb)), Some((at, ab))) = (p_tmpl, a_tmpl)
                    && pt == at
                {
                    let pargs: Vec<Type> = pb.into_iter().map(|(_, t)| t).collect();
                    let aargs: Vec<Type> = ab.into_iter().map(|(_, t)| t).collect();
                    return self.unify_type_list(u.0, u.1, &pargs, &aargs, u.2, u.3, bindings);
                }
                true
            }
            (Type::Enum(pe), Type::Enum(aeid)) => {
                let p_tmpl = self.owner_type_bindings(TypeOwner::Enum(*pe));
                let a_tmpl = self.owner_type_bindings(TypeOwner::Enum(*aeid));
                if let (Some((pt, pb)), Some((at, ab))) = (p_tmpl, a_tmpl)
                    && pt == at
                {
                    let pargs: Vec<Type> = pb.into_iter().map(|(_, t)| t).collect();
                    let aargs: Vec<Type> = ab.into_iter().map(|(_, t)| t).collect();
                    return self.unify_type_list(u.0, u.1, &pargs, &aargs, u.2, u.3, bindings);
                }
                true
            }
            _ => true,
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn unify_type_list(
        &mut self,
        callee_name: &str,
        type_params: &[TypeParamId],
        pargs: &[Type],
        aargs: &[Type],
        arg_span: Span,
        call_span: Span,
        bindings: &mut HashMap<TypeParamId, (Type, Span)>,
    ) -> bool {
        if pargs.len() != aargs.len() {
            return true;
        }
        for (pa, aa) in pargs.iter().zip(aargs.iter()) {
            if !self.unify_type_pattern(
                callee_name,
                type_params,
                pa,
                aa,
                arg_span,
                call_span,
                bindings,
            ) {
                return false;
            }
        }
        true
    }

    #[allow(clippy::too_many_arguments)]
    fn report_type_arg_conflict(
        &mut self,
        callee_name: &str,
        type_params: &[TypeParamId],
        conflict_tp: TypeParamId,
        prev_ty: &Type,
        prev_span: Span,
        actual: &Type,
        arg_span: Span,
        call_span: Span,
        bindings: &HashMap<TypeParamId, (Type, Span)>,
    ) {
        let tp_name = self.type_params[conflict_tp.0].name.clone();
        let prev_name = self.type_name(prev_ty);
        let actual_name = self.type_name(actual);
        let suggested = self.joined_lift_type(prev_ty, actual);
        let mut err = SemaError::new(
            format!(
                "conflicting types for `{tp_name}` in `{callee_name}`: `{prev_name}` and `{actual_name}`"
            ),
            arg_span,
        )
        .with_secondary(prev_span, format!("`{tp_name}` inferred as `{prev_name}` here"));
        if let Some(joined) = suggested {
            let arg_list: Vec<String> = type_params
                .iter()
                .map(|&tp| {
                    if tp == conflict_tp {
                        self.type_name(&joined)
                    } else if let Some((t, _)) = bindings.get(&tp) {
                        self.type_name(t)
                    } else {
                        self.type_params[tp.0].name.clone()
                    }
                })
                .collect();
            let call_src = self.slice(call_span);
            let args_suffix = call_src
                .find('(')
                .map_or_else(|| "(...)".to_string(), |idx| call_src[idx..].to_string());
            let callee = with_type_args(callee_name, &arg_list.join(", "));
            let fixed = format!("{callee}{args_suffix}");
            if !call_src.contains('\n') {
                err = err.with_code_fix(call_span, fixed);
            } else {
                err = err.with_fix(format!("write `{callee}(...)`"));
            }
        } else {
            err = err.with_fix(format!(
                "pass matching `{tp_name}` arguments or write `{}(...)`",
                with_type_args(callee_name, &prev_name)
            ));
        }
        self.errors.push(err);
    }

    fn joined_lift_type(&self, a: &Type, b: &Type) -> Option<Type> {
        if self.can_lift_into(a, b) {
            return Some(b.clone());
        }
        if self.can_lift_into(b, a) {
            return Some(a.clone());
        }
        None
    }

    fn can_lift_into(&self, value_ty: &Type, target_ty: &Type) -> bool {
        if value_ty == target_ty {
            return true;
        }
        match target_ty.peel_alias() {
            Type::Option(inner) => self.can_lift_into(value_ty, inner),
            Type::Result { ok, .. } => self.can_lift_into(value_ty, ok),
            _ => false,
        }
    }

    /// Returns `true` if `ty` is a view of a type parameter (`Ptr`, `MutPtr`, `[]T`,
    /// or `Option`/`Result` wrapping one), so a borrowed value may enter it.
    pub(super) fn type_is_generic_view(ty: &Type) -> bool {
        match ty.peel_alias() {
            Type::Ptr(_)
            | Type::MutPtr(_)
            | Type::View(_)
            | Type::RawPtr(_)
            | Type::RawMutPtr(_) => true,
            Type::Option(inner) => Self::type_is_generic_view(inner),
            Type::Result { ok, .. } => Self::type_is_generic_view(ok),
            _ => false,
        }
    }

    /// Returns the struct/enum template and its type parameter bindings for an
    /// instantiation or for the generic template itself (identity bindings).
    pub(super) fn owner_type_bindings(
        &self,
        owner: TypeOwner,
    ) -> Option<(TypeOwner, Vec<(TypeParamId, Type)>)> {
        match owner {
            TypeOwner::Struct(sid) => {
                if let Some((tmpl_sid, args)) = self.struct_defs[sid.0].template.clone() {
                    let tps = &self.struct_defs[tmpl_sid.0].type_params;
                    let pairs = tps.iter().copied().zip(args).collect();
                    return Some((TypeOwner::Struct(tmpl_sid), pairs));
                }
                let tps = &self.struct_defs[sid.0].type_params;
                if !tps.is_empty() {
                    let pairs = tps
                        .iter()
                        .copied()
                        .map(|id| {
                            (
                                id,
                                Type::TypeParam {
                                    id,
                                    name: self.type_params[id.0].name.clone(),
                                    is_copy: matches!(
                                        self.type_params[id.0].bound,
                                        Some(ConceptBound::Int)
                                    ),
                                },
                            )
                        })
                        .collect();
                    return Some((TypeOwner::Struct(sid), pairs));
                }
                None
            }
            TypeOwner::Enum(eid) => {
                if let Some((tmpl_eid, args)) = self.enum_defs[eid.0].template.clone() {
                    let tps = &self.enum_defs[tmpl_eid.0].type_params;
                    let pairs = tps.iter().copied().zip(args).collect();
                    return Some((TypeOwner::Enum(tmpl_eid), pairs));
                }
                let tps = &self.enum_defs[eid.0].type_params;
                if !tps.is_empty() {
                    let pairs = tps
                        .iter()
                        .copied()
                        .map(|id| {
                            (
                                id,
                                Type::TypeParam {
                                    id,
                                    name: self.type_params[id.0].name.clone(),
                                    is_copy: matches!(
                                        self.type_params[id.0].bound,
                                        Some(ConceptBound::Int)
                                    ),
                                },
                            )
                        })
                        .collect();
                    return Some((TypeOwner::Enum(eid), pairs));
                }
                None
            }
            _ => None,
        }
    }
}

/// `f[int]`, or `Pair[int].new` for a function called on its type.
fn with_type_args(callee_name: &str, type_args: &str) -> String {
    match callee_name.rsplit_once('.') {
        Some((ty, method)) => format!("{ty}[{type_args}].{method}"),
        None => format!("{callee_name}[{type_args}]"),
    }
}

fn mode_self_str(mode: ParamMode) -> &'static str {
    match mode {
        ParamMode::Read => "self",
        ParamMode::Mut => "mut self",
        ParamMode::Own => "own self",
    }
}

pub(super) fn sanitize_c_piece(name: &str) -> String {
    let mut out = String::with_capacity(name.len());
    for ch in name.chars() {
        if ch.is_ascii_alphanumeric() || ch == '_' {
            out.push(ch);
        } else {
            out.push('_');
        }
    }
    out
}
