//! Pattern type checking and compile-time integer/string pattern constant resolution.

use denim_syntax::Span;
use denim_syntax::ast::{Ident, Pattern, PatternKind};

use crate::diagnostic::SemaError;
use crate::hir::{ConstValue, HirPattern};
use crate::types::{EnumId, IntKind, Type};

use super::Checker;
use super::context::FnContext;

impl<'a> Checker<'a> {
    pub(super) fn check_pattern(
        &mut self,
        pat: &Pattern,
        ty: &Type,
        allow_bare_binding: bool,
        unwrap_scrutinee: Option<&str>,
        ctx: &mut FnContext,
    ) -> HirPattern {
        if ty.is_error() {
            return HirPattern::Wildcard;
        }
        let is_value_pattern = matches!(
            pat.kind,
            PatternKind::BoolLit(_)
                | PatternKind::IntLit { .. }
                | PatternKind::NegConst(_)
                | PatternKind::StringLit(_)
                | PatternKind::Range { .. }
        );
        if is_value_pattern && self.reject_value_pattern_with_own_eq(pat, ty) {
            return HirPattern::Wildcard;
        }
        match &pat.kind {
            PatternKind::Wildcard => HirPattern::Wildcard,
            PatternKind::BoolLit(b) => self.check_bool_lit_pattern(pat, *b, ty, ctx),
            PatternKind::IntLit { .. } | PatternKind::NegConst(_) => {
                self.check_int_lit_pattern(pat, ty, ctx)
            }
            PatternKind::StringLit(s) => self.check_string_lit_pattern(pat, s, ty, ctx),
            PatternKind::Range {
                start,
                end,
                inclusive,
            } => {
                if let Type::Option(inner) = self.peel_distinct(ty).clone()
                    && self.option_inner_matches_int(&inner)
                {
                    let sub = self.check_pattern(pat, &inner, false, None, ctx);
                    return HirPattern::OptionSome(Box::new(sub));
                }
                self.check_range_pattern(start, end, *inclusive, pat.span, ty)
            }
            PatternKind::Variant {
                pkg,
                qualifier,
                name,
                args,
                leading_dot,
            } => self.check_variant_pattern(
                pat,
                pkg.as_deref(),
                qualifier.as_ref(),
                name,
                args.as_deref(),
                *leading_dot,
                ty,
                allow_bare_binding,
                unwrap_scrutinee,
                ctx,
            ),
        }
    }

    /// `switch` compares the underlying value and never calls `eq`, so a value pattern on a
    /// type with its own `eq` would disagree with `==`.
    fn reject_value_pattern_with_own_eq(&mut self, pat: &Pattern, ty: &Type) -> bool {
        if self.find_user_eq_fn(ty).is_none() {
            return false;
        }
        let ty_name = self.type_name(ty);
        let base_ty = self.peel_distinct(ty).clone();
        let base_name = self.type_name(&base_ty);
        self.errors.push(
            SemaError::new(
                format!("cannot match `{ty_name}` with a value pattern because `{ty_name}` defines its own `eq`"),
                pat.span,
            )
            .with_fix(format!(
                "`switch` does not call `eq`; compare with `if m == ...`, or match the underlying value with `switch {base_name}(m)`"
            )),
        );
        true
    }

    fn check_bool_lit_pattern(
        &mut self,
        pat: &Pattern,
        b: bool,
        ty: &Type,
        ctx: &mut FnContext,
    ) -> HirPattern {
        if let Type::Option(inner) = self.peel_distinct(ty).clone()
            && self.option_inner_matches_bool(&inner)
        {
            let sub = self.check_pattern(pat, &inner, false, None, ctx);
            return HirPattern::OptionSome(Box::new(sub));
        }
        if *self.peel_distinct(ty) == Type::Bool {
            HirPattern::BoolLit(b)
        } else {
            self.errors.push(
                SemaError::new(
                    format!(
                        "`{b}` is a boolean pattern and does not match `{}`",
                        self.type_name(ty)
                    ),
                    pat.span,
                )
                .with_fix(format!(
                    "use a pattern matching `{}` or `_`",
                    self.type_name(ty)
                )),
            );
            HirPattern::Wildcard
        }
    }

    fn check_int_lit_pattern(
        &mut self,
        pat: &Pattern,
        ty: &Type,
        ctx: &mut FnContext,
    ) -> HirPattern {
        if let Type::Option(inner) = self.peel_distinct(ty).clone()
            && self.option_inner_matches_int(&inner)
        {
            let sub = self.check_pattern(pat, &inner, false, None, ctx);
            return HirPattern::OptionSome(Box::new(sub));
        }
        if let Some(k) = self.underlying_int_kind(ty) {
            if let Some(val) = self.resolve_pattern_int_const(pat, k) {
                HirPattern::IntRange { lo: val, hi: val }
            } else {
                HirPattern::Wildcard
            }
        } else {
            let ty_name = self.type_name(ty);
            self.errors.push(
                SemaError::new(
                    format!("integer pattern does not match `{ty_name}`"),
                    pat.span,
                )
                .with_fix(format!("use a pattern matching `{ty_name}`")),
            );
            HirPattern::Wildcard
        }
    }

    fn check_string_lit_pattern(
        &mut self,
        pat: &Pattern,
        s: &str,
        ty: &Type,
        ctx: &mut FnContext,
    ) -> HirPattern {
        if let Type::Option(inner) = self.peel_distinct(ty).clone()
            && self.option_inner_matches_string(&inner)
        {
            let sub = self.check_pattern(pat, &inner, false, None, ctx);
            return HirPattern::OptionSome(Box::new(sub));
        }
        if *self.peel_distinct(ty) == Type::String {
            HirPattern::StringLit(s.to_string())
        } else {
            let ty_name = self.type_name(ty);
            self.errors.push(
                SemaError::new(
                    format!("string pattern does not match `{ty_name}`"),
                    pat.span,
                )
                .with_fix(format!("use a pattern matching `{ty_name}`")),
            );
            HirPattern::Wildcard
        }
    }

    fn check_range_pattern(
        &mut self,
        start: &Pattern,
        end: &Pattern,
        inclusive: bool,
        span: Span,
        ty: &Type,
    ) -> HirPattern {
        let Some(k) = self.underlying_int_kind(ty) else {
            let ty_name = self.type_name(ty);
            self.errors.push(
                SemaError::new(format!("range pattern does not match `{ty_name}`"), span)
                    .with_fix("range patterns can only be used on integer types"),
            );
            return HirPattern::Wildcard;
        };
        let lo_opt = self.resolve_pattern_int_const(start, k);
        let hi_opt = self.resolve_pattern_int_const(end, k);
        let (Some(lo), Some(raw_hi)) = (lo_opt, hi_opt) else {
            return HirPattern::Wildcard;
        };
        let hi = if inclusive {
            if raw_hi < lo {
                self.errors.push(
                    SemaError::new(
                        format!("range start `{lo}` is greater than end `{raw_hi}`"),
                        span,
                    )
                    .with_fix(format!("write `{raw_hi}..={lo}`")),
                );
                return HirPattern::Wildcard;
            }
            raw_hi
        } else {
            if raw_hi <= lo {
                self.errors.push(
                    SemaError::new(format!("empty range pattern `{lo}..{raw_hi}`"), span)
                        .with_fix(format!("write `{lo}..={raw_hi}` or make the end larger")),
                );
                return HirPattern::Wildcard;
            }
            raw_hi - 1
        };
        HirPattern::IntRange { lo, hi }
    }

    #[allow(clippy::too_many_arguments)]
    fn check_variant_pattern(
        &mut self,
        pat: &Pattern,
        pkg: Option<&Ident>,
        qualifier: Option<&Ident>,
        name: &Ident,
        args: Option<&[Pattern]>,
        leading_dot: bool,
        ty: &Type,
        allow_bare_binding: bool,
        unwrap_scrutinee: Option<&str>,
        ctx: &mut FnContext,
    ) -> HirPattern {
        // Bare identifier in sub-pattern position (`Some(h)`, `Err(e)`, `Rect(w, h)`):
        // bind unless it names `None`, void `Ok`, or an enum variant (which errors with a `.` fix).
        if allow_bare_binding
            && !leading_dot
            && pkg.is_none()
            && qualifier.is_none()
            && args.is_none()
        {
            return self.check_bare_sub_pattern(name, pat.span, ty, unwrap_scrutinee, ctx);
        }
        let top_unwrap = if allow_bare_binding {
            None
        } else {
            unwrap_scrutinee
        };

        match self.peel_distinct(ty).clone() {
            Type::Option(inner) => self.check_option_pattern(
                pat,
                pkg,
                qualifier,
                name,
                args,
                leading_dot,
                &inner,
                top_unwrap,
                ctx,
            ),
            Type::Result { ok, err } => self
                .check_result_pattern(qualifier, name, args, pat.span, &ok, &err, top_unwrap, ctx),
            Type::Enum(eid) => {
                if self.is_error_set_enum(eid) {
                    self.check_error_set_pattern(
                        eid,
                        pat,
                        pkg,
                        qualifier,
                        name,
                        args,
                        leading_dot,
                        ctx,
                    )
                } else {
                    self.check_enum_variant_pattern(
                        eid,
                        (pkg, qualifier),
                        name,
                        args,
                        pat.span,
                        leading_dot,
                        !leading_dot,
                        ctx,
                    )
                }
            }
            Type::Int(k) => {
                if qualifier.is_some() || args.is_some() {
                    let ty_name = self.type_name(ty);
                    self.errors.push(
                        SemaError::new(
                            format!("`{}` cannot match a value of type `{ty_name}`", name.name),
                            pat.span,
                        )
                        .with_fix(
                            "use an integer literal, character literal, constant name, or range",
                        ),
                    );
                    return HirPattern::Wildcard;
                }
                if self.reject_value_pattern_with_own_eq(pat, ty) {
                    HirPattern::Wildcard
                } else if let Some(v) = self.resolve_pattern_int_const(pat, k) {
                    HirPattern::IntRange { lo: v, hi: v }
                } else {
                    HirPattern::Wildcard
                }
            }
            Type::String => {
                if self.reject_value_pattern_with_own_eq(pat, ty) {
                    return HirPattern::Wildcard;
                }
                self.check_string_const_pattern(qualifier, name, args, pat.span)
            }
            _ => {
                let ty_name = self.type_name(ty);
                self.errors.push(
                    SemaError::new(
                        format!("`{}` cannot match a value of type `{ty_name}`", name.name),
                        pat.span,
                    )
                    .with_fix("use a variable name or `_`"),
                );
                HirPattern::Wildcard
            }
        }
    }

    fn check_bare_sub_pattern(
        &mut self,
        name: &Ident,
        span: Span,
        ty: &Type,
        unwrap_scrutinee: Option<&str>,
        ctx: &mut FnContext,
    ) -> HirPattern {
        match ty {
            Type::Option(_) if name.name == "None" => HirPattern::OptionNone,
            Type::Result { ok, .. } if name.name == "Ok" && **ok == Type::Void => {
                HirPattern::ResultOk(None)
            }
            Type::Enum(eid)
                if !self.is_error_set_enum(*eid)
                    && self.enum_defs[eid.0]
                        .variants
                        .iter()
                        .any(|v| v.name == name.name) =>
            {
                self.check_enum_variant_pattern(
                    *eid,
                    (None, None),
                    name,
                    None,
                    span,
                    false,
                    false,
                    ctx,
                )
            }
            _ => {
                let allow_unwrap = unwrap_scrutinee == Some(name.name.as_str());
                self.declare_pattern_binding(name, ty.clone(), allow_unwrap, ctx)
            }
        }
    }

    fn option_inner_matches_bool(&self, ty: &Type) -> bool {
        match self.peel_distinct(ty) {
            Type::Bool => true,
            Type::Option(inner) => self.option_inner_matches_bool(inner),
            _ => false,
        }
    }

    fn option_inner_matches_int(&self, ty: &Type) -> bool {
        if self.underlying_int_kind(ty).is_some() {
            return true;
        }
        matches!(self.peel_distinct(ty), Type::Option(inner) if self.option_inner_matches_int(inner))
    }

    fn option_inner_matches_string(&self, ty: &Type) -> bool {
        match self.peel_distinct(ty) {
            Type::String => true,
            Type::Option(inner) => self.option_inner_matches_string(inner),
            _ => false,
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn check_option_pattern(
        &mut self,
        pat: &Pattern,
        pkg: Option<&Ident>,
        qualifier: Option<&Ident>,
        name: &Ident,
        args: Option<&[Pattern]>,
        leading_dot: bool,
        inner: &Type,
        unwrap_scrutinee: Option<&str>,
        ctx: &mut FnContext,
    ) -> HirPattern {
        let span = pat.span;
        if !leading_dot
            && pkg.is_none()
            && qualifier.is_none()
            && args.is_none()
            && name.name != "Some"
            && name.name != "None"
            && self.const_map.contains_key(&name.name)
            && (self.option_inner_matches_int(inner) || self.option_inner_matches_string(inner))
        {
            let sub = self.check_pattern(pat, inner, false, None, ctx);
            return HirPattern::OptionSome(Box::new(sub));
        }
        if (leading_dot
            || (name.name != "Some"
                && name.name != "None"
                && qualifier.is_some_and(|q| q.name != "Option")))
            && matches!(self.peel_distinct(inner), Type::Enum(eid) if !self.is_error_set_enum(*eid))
        {
            let sub = self.check_pattern(pat, inner, false, None, ctx);
            return HirPattern::OptionSome(Box::new(sub));
        }
        if let Some(q) = qualifier
            && q.name != "Option"
        {
            self.errors.push(
                SemaError::new(format!("`{}` does not match `Option`", q.name), q.span)
                    .with_fix(format!("write `{}`", name.name)),
            );
        }
        match name.name.as_str() {
            "Some" => {
                let sub = match args {
                    Some(ps) if ps.len() == 1 => {
                        self.check_pattern(&ps[0], inner, true, unwrap_scrutinee, ctx)
                    }
                    Some(ps) => {
                        self.errors.push(
                            SemaError::new(
                                format!("`Some` takes 1 pattern, but got {}", ps.len()),
                                span,
                            )
                            .with_fix("write `Some(x)` or `Some(_)`"),
                        );
                        HirPattern::Wildcard
                    }
                    None => {
                        self.errors.push(
                            SemaError::new("`Some` needs a pattern inside `(...)`", span)
                                .with_fix("write `Some(x)` or `Some(_)`"),
                        );
                        HirPattern::Wildcard
                    }
                };
                HirPattern::OptionSome(Box::new(sub))
            }
            "None" => {
                if let Some(ps) = args
                    && !ps.is_empty()
                {
                    self.errors.push(
                        SemaError::new("`None` takes no inner patterns", span)
                            .with_fix("write `None`"),
                    );
                }
                HirPattern::OptionNone
            }
            other => {
                self.errors.push(
                    SemaError::new(
                        format!("`{other}` is not a valid `Option` pattern"),
                        name.span,
                    )
                    .with_fix("use `Some(x)`, `None`, or `_`"),
                );
                HirPattern::Wildcard
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn check_result_pattern(
        &mut self,
        qualifier: Option<&Ident>,
        name: &Ident,
        args: Option<&[Pattern]>,
        span: Span,
        ok: &Type,
        err: &Type,
        unwrap_scrutinee: Option<&str>,
        ctx: &mut FnContext,
    ) -> HirPattern {
        if let Some(q) = qualifier
            && q.name != "Result"
        {
            self.errors.push(
                SemaError::new(format!("`{}` does not match `Result`", q.name), q.span)
                    .with_fix(format!("write `{}`", name.name)),
            );
        }
        match name.name.as_str() {
            "Ok" => {
                if *ok == Type::Void {
                    if let Some(ps) = args
                        && !ps.is_empty()
                    {
                        self.errors.push(
                            SemaError::new("`Ok` in `Result[void, E]` carries no value", span)
                                .with_fix("write `Ok()` or `Ok`"),
                        );
                    }
                    HirPattern::ResultOk(None)
                } else {
                    let sub = self.check_single_wrapper_subpat(
                        "Ok",
                        "Ok(v)",
                        args,
                        span,
                        ok,
                        unwrap_scrutinee,
                        ctx,
                    );
                    HirPattern::ResultOk(Some(Box::new(sub)))
                }
            }
            "Err" => {
                let sub =
                    self.check_single_wrapper_subpat("Err", "Err(e)", args, span, err, None, ctx);
                HirPattern::ResultErr(Box::new(sub))
            }
            other => {
                self.errors.push(
                    SemaError::new(
                        format!("`{other}` is not a valid `Result` pattern"),
                        name.span,
                    )
                    .with_fix("use `Ok(v)`, `Err(e)`, or `_`"),
                );
                HirPattern::Wildcard
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn check_single_wrapper_subpat(
        &mut self,
        ctor_name: &str,
        example: &str,
        args: Option<&[Pattern]>,
        span: Span,
        inner_ty: &Type,
        unwrap_scrutinee: Option<&str>,
        ctx: &mut FnContext,
    ) -> HirPattern {
        match args {
            Some(ps) if ps.len() == 1 => {
                self.check_pattern(&ps[0], inner_ty, true, unwrap_scrutinee, ctx)
            }
            Some(ps) => {
                self.errors.push(
                    SemaError::new(
                        format!("`{ctor_name}` takes 1 pattern, but got {}", ps.len()),
                        span,
                    )
                    .with_fix(format!("write `{example}` or `{ctor_name}(_)`")),
                );
                HirPattern::Wildcard
            }
            None => {
                self.errors.push(
                    SemaError::new(
                        format!("`{ctor_name}` needs a pattern inside `(...)`"),
                        span,
                    )
                    .with_fix(format!("write `{example}` or `{ctor_name}(_)`")),
                );
                HirPattern::Wildcard
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn check_enum_variant_pattern(
        &mut self,
        eid: EnumId,
        qual: (Option<&Ident>, Option<&Ident>),
        name: &Ident,
        args: Option<&[Pattern]>,
        span: Span,
        leading_dot: bool,
        emit_redundant_hint: bool,
        ctx: &mut FnContext,
    ) -> HirPattern {
        let (pkg, qualifier) = qual;
        if let Some(p) = pkg {
            self.mark_pkg_used_at(&p.name, p.span);
        }
        let ename = self.enum_names[eid.0].clone();
        if let Some(q) = qualifier {
            let full_q = match pkg {
                Some(p) => format!("{}.{}", p.name, q.name),
                None => q.name.clone(),
            };
            let tmpl_match = self.enum_defs[eid.0]
                .template
                .as_ref()
                .is_some_and(|(tid, _)| {
                    let tname = &self.enum_defs[tid.0].name;
                    let tdisp = &self.enum_names[tid.0];
                    full_q == *tdisp
                        || (pkg.is_none()
                            && q.name == *tname
                            && self.enum_defs[tid.0].pkg == self.active_pkg_prefix())
                });
            let matches_name = full_q == ename
                || tmpl_match
                || (pkg.is_none()
                    && q.name == self.enum_defs[eid.0].name
                    && self.enum_defs[eid.0].pkg == self.active_pkg_prefix());
            if !matches_name {
                self.errors.push(
                    SemaError::new(format!("`{full_q}` does not match enum `{ename}`"), q.span)
                        .with_fix(format!("write `{ename}.{}`", name.name)),
                );
            } else {
                let def_span = self.enum_defs[eid.0].span;
                self.record_def(q.span, def_span);
                if emit_redundant_hint && self.checking_std_pkg.is_none() {
                    let qual_span = match pkg {
                        Some(p) => p.span.merge(q.span),
                        None => q.span,
                    };
                    self.hints.push(
                        SemaError::hint(
                            format!("`{full_q}` is not needed here; write `.{}`", name.name),
                            qual_span,
                        )
                        .with_safe_fix(
                            qual_span,
                            "",
                            format!("removed redundant `{full_q}`"),
                        ),
                    );
                }
            }
        }
        let Some(v_idx) = self.enum_defs[eid.0]
            .variants
            .iter()
            .position(|v| v.name == name.name)
        else {
            self.errors.push(
                SemaError::new(
                    format!("enum `{ename}` has no variant `{}`", name.name),
                    name.span,
                )
                .with_fix(format!("use a variant of `{ename}` or `_`")),
            );
            return HirPattern::Wildcard;
        };
        if qualifier.is_none() && !leading_dot {
            self.errors.push(
                SemaError::new(
                    format!(
                        "enum variant `{}` in a pattern needs a leading `.`",
                        name.name
                    ),
                    name.span,
                )
                .with_safe_fix(
                    name.span,
                    format!(".{}", name.name),
                    format!("added `.` before `{}`", name.name),
                ),
            );
        }
        let vspan = self.enum_defs[eid.0].variants[v_idx].span;
        self.record_def(name.span, vspan);

        let fields = self.enum_defs[eid.0].variants[v_idx].fields.clone();
        let mut sub_pats = Vec::with_capacity(fields.len());
        if fields.is_empty() {
            if let Some(ps) = args
                && !ps.is_empty()
            {
                self.errors.push(
                    SemaError::new(format!("`{ename}.{}` has no fields", name.name), span)
                        .with_fix(format!("write `{ename}.{}`", name.name)),
                );
            }
        } else {
            let ps = args.unwrap_or(&[]);
            if ps.len() != fields.len() {
                let wilds = vec!["_"; fields.len()].join(", ");
                let err = SemaError::new(
                    format!(
                        "`{ename}.{}` has {} field(s), but got {}",
                        name.name,
                        fields.len(),
                        ps.len()
                    ),
                    span,
                );
                // Fields that a variant gained later are ignored, as before it had them.
                self.errors.push(match ps.last() {
                    // `.Io` where the variant had no fields before it gained some.
                    None if args.is_none() => err.with_safe_fix(
                        Span::new(span.end, span.end),
                        format!("({wilds})"),
                        format!("added `({wilds})` for the fields the pattern leaves out"),
                    ),
                    Some(last) if ps.len() < fields.len() => err.with_safe_fix(
                        Span::new(last.span.end, last.span.end),
                        ", _".repeat(fields.len() - ps.len()),
                        "added `_` for each field the pattern leaves out",
                    ),
                    _ => err.with_fix(format!("write `{ename}.{}({wilds})`", name.name)),
                });
                for _ in 0..fields.len() {
                    sub_pats.push(HirPattern::Wildcard);
                }
            } else {
                for (sub_p, fdef) in ps.iter().zip(fields.iter()) {
                    sub_pats.push(self.check_pattern(sub_p, &fdef.ty, true, None, ctx));
                }
            }
        }
        HirPattern::EnumVariant {
            enum_id: eid,
            variant_idx: v_idx,
            args: sub_pats,
        }
    }

    fn check_string_const_pattern(
        &mut self,
        qualifier: Option<&Ident>,
        name: &Ident,
        args: Option<&[Pattern]>,
        span: Span,
    ) -> HirPattern {
        if qualifier.is_some() || args.is_some() {
            self.errors.push(
                SemaError::new(
                    format!("`{}` cannot match a value of type `string`", name.name),
                    span,
                )
                .with_fix("use a string literal or a `string` constant name"),
            );
            return HirPattern::Wildcard;
        }
        if let Some(&cid) = self.const_map.get(&name.name) {
            let def_span = self.const_infos[cid.0].span;
            self.record_def(name.span, def_span);
            let cinfo = &self.const_infos[cid.0];
            if let Some(ConstValue::String(s)) = &cinfo.const_val {
                HirPattern::StringLit(s.clone())
            } else {
                let cty = self.type_name(&cinfo.ty);
                self.errors.push(
                    SemaError::new(
                        format!(
                            "constant `{}` has type `{cty}`, expected `string`",
                            name.name
                        ),
                        span,
                    )
                    .with_fix("use a `string` literal or `string` constant"),
                );
                HirPattern::Wildcard
            }
        } else {
            self.errors.push(
                SemaError::new(format!("unknown constant `{}` in `case`", name.name), span)
                    .with_fix(format!(
                        "use a string literal `\"{}\"` or define `const {} = \"...\"`",
                        name.name, name.name
                    )),
            );
            HirPattern::Wildcard
        }
    }

    fn resolve_pattern_int_const(&mut self, pat: &Pattern, kind: IntKind) -> Option<i128> {
        let val = match &pat.kind {
            PatternKind::IntLit { negative, value } => {
                self.resolve_pattern_int_lit(*negative, *value, pat.span, kind)?
            }
            PatternKind::NegConst(ident) => {
                self.resolve_pattern_named_int_const(ident, true, pat.span, kind)?
            }
            PatternKind::Variant {
                pkg: None,
                qualifier: None,
                name,
                args: None,
                leading_dot: false,
            } => self.resolve_pattern_named_int_const(name, false, pat.span, kind)?,
            _ => {
                self.errors.push(
                    SemaError::new(
                        format!("expected a constant `{}` value in `case`", kind.name()),
                        pat.span,
                    )
                    .with_fix("use an integer literal, character literal, or constant name"),
                );
                return None;
            }
        };

        if !kind.fits_i128_for(val, self.active_int_width) {
            let mut err = SemaError::new(
                format!(
                    "`{val}` is out of range for `{}` ({})",
                    kind.name(),
                    kind.range_desc_for(self.active_int_width)
                ),
                pat.span,
            );
            if kind == IntKind::Int
                && self.active_int_width == crate::types::IntWidth::Portable32Or64
            {
                err = err.with_fix(
                    "`int` is only guaranteed to be 32 bits; use `i64` or a 32-bit value",
                );
            } else {
                err = err.with_fix(format!(
                    "use a value in `{}`",
                    kind.range_desc_for(self.active_int_width)
                ));
            }
            self.errors.push(err);
            return None;
        }
        Some(val)
    }

    fn resolve_pattern_int_lit(
        &mut self,
        negative: bool,
        value: u128,
        span: Span,
        kind: IntKind,
    ) -> Option<i128> {
        if negative {
            if !kind.is_signed() {
                self.errors.push(
                    SemaError::new(
                        format!(
                            "negative value `-{value}` cannot match unsigned `{}`",
                            kind.name()
                        ),
                        span,
                    )
                    .with_fix(format!("use a non-negative `{}` value", kind.name())),
                );
                return None;
            }
            if value == (i128::MAX as u128) + 1 {
                Some(i128::MIN)
            } else if let Ok(pos) = i128::try_from(value) {
                Some(-pos)
            } else {
                self.errors.push(
                    SemaError::new(
                        format!(
                            "`-{value}` is out of range for `{}` ({})",
                            kind.name(),
                            kind.range_desc_for(self.active_int_width)
                        ),
                        span,
                    )
                    .with_fix(format!(
                        "use a value in `{}`",
                        kind.range_desc_for(self.active_int_width)
                    )),
                );
                None
            }
        } else if let Ok(pos) = i128::try_from(value) {
            Some(pos)
        } else {
            self.errors.push(
                SemaError::new(
                    format!(
                        "`{value}` is out of range for `{}` ({})",
                        kind.name(),
                        kind.range_desc_for(self.active_int_width)
                    ),
                    span,
                )
                .with_fix(format!(
                    "use a value in `{}`",
                    kind.range_desc_for(self.active_int_width)
                )),
            );
            None
        }
    }

    fn resolve_pattern_named_int_const(
        &mut self,
        ident: &Ident,
        negated: bool,
        pat_span: Span,
        kind: IntKind,
    ) -> Option<i128> {
        let Some(&cid) = self.const_map.get(&ident.name) else {
            self.errors.push(
                SemaError::new(
                    format!("unknown constant `{}` in `case`", ident.name),
                    ident.span,
                )
                .with_fix(format!(
                    "define `const {} = ...` or use a literal",
                    ident.name
                )),
            );
            return None;
        };
        let def_span = self.const_infos[cid.0].span;
        self.record_def(ident.span, def_span);
        if negated && !kind.is_signed() {
            self.errors.push(
                SemaError::new(
                    format!(
                        "cannot negate constant `{}` for unsigned `{}`",
                        ident.name,
                        kind.name()
                    ),
                    pat_span,
                )
                .with_fix(format!("use a non-negative `{}` value", kind.name())),
            );
            return None;
        }
        let cinfo = self.const_infos[cid.0].clone();
        let Some(ConstValue::Int(raw)) = cinfo.const_val else {
            let cty = self.type_name(&cinfo.ty);
            self.errors.push(
                SemaError::new(
                    format!(
                        "constant `{}` has type `{cty}`, expected `{}`",
                        ident.name,
                        kind.name()
                    ),
                    pat_span,
                )
                .with_fix(format!("use an integer constant of type `{}`", kind.name())),
            );
            return None;
        };
        if let Type::Int(ck) = cinfo.ty
            && ck != kind
            && !ck.can_widen_to(kind)
        {
            self.errors.push(
                SemaError::new(
                    format!(
                        "constant `{}` has type `{}`, expected `{}`",
                        ident.name,
                        ck.name(),
                        kind.name()
                    ),
                    pat_span,
                )
                .with_fix(format!("give `{}` type `{}`", ident.name, kind.name())),
            );
            return None;
        }
        if !negated {
            return Some(raw);
        }
        let Some(neg) = raw.checked_neg() else {
            self.errors.push(
                SemaError::new(
                    format!("negating `{}` overflows `{}`", ident.name, kind.name()),
                    pat_span,
                )
                .with_fix(format!(
                    "use a value in `{}`",
                    kind.range_desc_for(self.active_int_width)
                )),
            );
            return None;
        };
        Some(neg)
    }
}
