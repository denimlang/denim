//! Type arguments from first use: `mut m := Map.new()` then `m.set("a", 1)` is a `Map[string, int]`.
//!
//! A call on a generic type whose arguments do not decide every type parameter gives a value of
//! `Map[K, V]`, where `K` and `V` are new type parameters made for that one call. The first value
//! that has to fit one of them decides it, and the body is checked again with what was decided
//! (`check_body_passes`), until nothing changes. No type is special here.

use std::collections::HashMap;

use denim_syntax::Span;

use crate::hir::{HirExpr, HirExprKind, HirTypeParam};
use crate::types::{ConceptBound, Type, TypeParamId};

use super::Checker;
use super::context::{FnContext, ParamSig};
use super::first_use::unruled_base;
use super::lift::peel_lift_target;

/// One call such as `Map.new()` in the body being checked.
#[derive(Debug)]
struct UndecidedCall {
    /// One for each type parameter of the type: what an earlier pass decided, and from where.
    decided: Vec<Option<(Type, Span)>>,
    /// The parameters standing for what is not decided yet.
    stand_ins: Vec<TypeParamId>,
    /// Nothing decides a parameter, so the call itself is the error.
    failed: bool,
}

/// What is known about such calls while one body is checked, pass by pass.
#[derive(Debug, Default)]
pub(super) struct UndecidedCalls {
    /// False outside a body, where there is no later use to wait for.
    pub(super) in_body: bool,
    calls: HashMap<Span, UndecidedCall>,
    /// The stand-ins met in this pass, each with the first type that had to fit it, and where.
    waiting: HashMap<TypeParamId, Option<(Type, Span)>>,
}

impl UndecidedCalls {
    pub(super) fn start_pass(&mut self) {
        self.waiting.clear();
        self.in_body = true;
    }

    /// The parameters of `call` that were decided from a use: which, its type, and where.
    pub(super) fn decided_from_use(&self, call: Span) -> Vec<(usize, Type, Span)> {
        let Some(call) = self.calls.get(&call) else {
            return Vec::new();
        };
        let decided = call.decided.iter().enumerate();
        decided
            .filter_map(|(i, d)| d.clone().map(|(ty, span)| (i, ty, span)))
            .collect()
    }

    /// Carries what this pass decided into the next one; true when the body must be checked again.
    pub(super) fn record_pass(&mut self, decider_spans: &mut Vec<Span>) -> bool {
        let mut changed = false;
        for call in self.calls.values_mut() {
            for (slot, stand_in) in call.decided.iter_mut().zip(&call.stand_ins) {
                if slot.is_none()
                    && let Some(Some((ty, use_span))) = self.waiting.get(stand_in)
                {
                    *slot = Some((ty.clone(), *use_span));
                    decider_spans.push(*use_span);
                    changed = true;
                }
            }
        }
        changed
    }

    /// Gives up on the calls still waiting, so that the next pass reports them and stays silent
    /// about their uses. True when there was one.
    pub(super) fn fail_waiting(&mut self) -> bool {
        let mut any = false;
        for call in self.calls.values_mut() {
            let waits = |id: &TypeParamId| self.waiting.contains_key(id);
            if !call.failed && call.stand_ins.iter().any(waits) {
                call.failed = true;
                any = true;
            }
        }
        any
    }
}

impl<'a> Checker<'a> {
    /// The type arguments of a call on a generic type: what its own arguments decided, what an
    /// earlier pass decided from a use, and a stand-in for each one still open. `None` when a
    /// parameter can never be decided, which is reported.
    pub(super) fn type_args_from_first_use(
        &mut self,
        callee_name: &str,
        call_span: Span,
        owner_params: &[TypeParamId],
        mut known: HashMap<TypeParamId, (Type, Span)>,
    ) -> Option<Vec<(TypeParamId, Type)>> {
        for (index, ty, use_span) in self.undecided_calls.decided_from_use(call_span) {
            known.entry(owner_params[index]).or_insert((ty, use_span));
        }
        let failed = self
            .undecided_calls
            .calls
            .get(&call_span)
            .is_some_and(|call| call.failed);
        if (failed || !self.undecided_calls.in_body)
            && let Some(&open) = owner_params.iter().find(|id| !known.contains_key(id))
        {
            self.report_undecided_type_arg(callee_name, owner_params, open, &known, call_span);
            return None;
        }
        if !self.undecided_calls.calls.contains_key(&call_span) {
            let stand_ins = owner_params
                .iter()
                .map(|param| {
                    let id = TypeParamId(self.type_params.len());
                    let declared = self.type_params[param.0].clone();
                    self.type_params.push(HirTypeParam { id, ..declared });
                    id
                })
                .collect();
            let call = UndecidedCall {
                decided: vec![None; owner_params.len()],
                stand_ins,
                failed: false,
            };
            self.undecided_calls.calls.insert(call_span, call);
        }
        let call = &self.undecided_calls.calls[&call_span];
        let mut type_args = Vec::with_capacity(owner_params.len());
        for (i, param) in owner_params.iter().enumerate() {
            let ty = if let Some((ty, _)) = known.get(param) {
                ty.clone()
            } else {
                let id = call.stand_ins[i];
                self.undecided_calls.waiting.entry(id).or_insert(None);
                Type::TypeParam {
                    id,
                    name: self.type_params[id.0].name.clone(),
                    is_copy: matches!(self.type_params[id.0].bound, Some(ConceptBound::Int)),
                }
            };
            type_args.push((*param, ty));
        }
        Some(type_args)
    }

    /// `value` has to fit `expected`. When either type holds an undecided type parameter, the
    /// other one decides it. The first use wins; a later one that disagrees is a plain mismatch.
    pub(super) fn decide_type_args_from(&mut self, value: &HirExpr, expected: &Type) {
        if self.undecided_calls.waiting.values().all(Option::is_some) {
            return;
        }
        let value_ty = &value.ty;
        let target = lifted_target(expected, value_ty);
        self.decide_type_args(target, value_ty, value.span);
        self.decide_type_args(value_ty, target, value.span);
    }

    fn decide_type_args(&mut self, pattern: &Type, actual: &Type, use_span: Span) {
        for (id, ty) in self.match_type_params(pattern, actual, use_span) {
            // A type parameter never binds to a pointer or keeps a rule.
            let ty = unruled_base(ty.ptr_inner().map_or(&ty, |(inner, _)| inner));
            if let Some(slot @ None) = self.undecided_calls.waiting.get_mut(&id) {
                *slot = Some((ty, use_span));
            }
        }
    }

    /// After a method call on `m` that failed: says where the parameter behind the wrong argument
    /// got its type, when that was an earlier use of `m`.
    pub(super) fn note_first_use_of_type_args(
        &mut self,
        err_before: usize,
        receiver: &HirExpr,
        owner_params: &[TypeParamId],
        params: &[ParamSig],
        args: &[denim_syntax::ast::CallArg],
        ctx: &FnContext,
    ) {
        let HirExprKind::Local(lid) = receiver.kind else {
            return;
        };
        let Some(&call) = ctx.locals_from_undecided_calls.get(&lid) else {
            return;
        };
        let decided = self.undecided_calls.decided_from_use(call);
        for i in err_before..self.errors.len() {
            let err_span = self.errors[i].span;
            let Some((_, param)) = args
                .iter()
                .zip(params)
                .find(|(arg, _)| arg.span.start <= err_span.start && err_span.end <= arg.span.end)
            else {
                continue;
            };
            for (index, ty, use_span) in &decided {
                let id = owner_params[*index];
                if *use_span == err_span || !self.type_mentions_any_param(&param.ty, &[id]) {
                    continue;
                }
                let label = format!(
                    "`{}` decided as `{}` from first use here",
                    self.type_params[id.0].name,
                    self.type_name(ty)
                );
                self.errors[i].secondary.push((*use_span, label));
            }
        }
    }

    /// The type decided from a use may be one the parameter cannot take: `f64` for a `Key`.
    pub(super) fn note_first_use_in_refused_call(&mut self, err_before: usize, call_span: Span) {
        for (_, ty, use_span) in self.undecided_calls.decided_from_use(call_span) {
            let name = format!("`{}`", self.type_name(&ty));
            for err in &mut self.errors[err_before..] {
                if err.message.contains(&name) {
                    err.secondary
                        .push((use_span, format!("{name} decided from first use here")));
                }
            }
        }
    }

    /// `Map[string, int].new()` for a call where nothing decided the type arguments, or `None`
    /// when a parameter needs a type only the author can name.
    pub(super) fn example_type_args(
        &self,
        type_params: &[TypeParamId],
        known: &HashMap<TypeParamId, (Type, Span)>,
    ) -> Option<String> {
        let names: Option<Vec<String>> = type_params
            .iter()
            .map(
                |param| match (known.get(param), self.type_param_bound(*param)) {
                    (Some((ty, _)), _) => Some(self.type_name(ty)),
                    (None, Some(ConceptBound::Key)) => Some("string".to_string()),
                    (None, None | Some(ConceptBound::Int | ConceptBound::Ordered)) => {
                        Some("int".to_string())
                    }
                    (None, Some(ConceptBound::User(_))) => None,
                },
            )
            .collect();
        names.map(|names| names.join(", "))
    }

    /// Whether `ty` is only a stand-in, which gives a value written for it no type to follow.
    pub(super) fn is_undecided_type_arg(&self, ty: &Type) -> bool {
        matches!(peel_lift_target(ty).peel_alias(), Type::TypeParam { id, .. }
            if self.undecided_calls.waiting.contains_key(id))
    }

    /// The type parameters in `pattern` with the types standing in their places in `actual`.
    fn match_type_params(
        &mut self,
        mut pattern: &Type,
        mut actual: &Type,
        span: Span,
    ) -> Vec<(TypeParamId, Type)> {
        if !matches!(pattern.peel_alias(), Type::Ptr(_) | Type::MutPtr(_))
            && let Some((target, _)) = actual.ptr_inner()
        {
            actual = target;
        }
        if let Type::List(elem) | Type::Array { elem, .. } = pattern.peel_alias()
            && let Type::View(viewed) = actual.peel_alias()
        {
            (pattern, actual) = (elem, viewed);
        }
        if holds_error(actual) {
            return Vec::new();
        }
        let err_len = self.errors.len();
        let mut found = HashMap::new();
        self.unify_type_pattern("", &[], pattern, actual, span, span, &mut found);
        self.errors.truncate(err_len);
        found.into_iter().map(|(id, (ty, _))| (id, ty)).collect()
    }
}

/// What `value` has to be before it is lifted: `int` for an `int` where `Option[int]` is expected.
fn lifted_target<'t>(expected: &'t Type, value: &Type) -> &'t Type {
    match (expected.peel_alias(), value.peel_alias()) {
        (Type::Option(_), Type::Option(_)) | (Type::Result { .. }, Type::Result { .. }) => expected,
        (Type::Option(inner) | Type::Result { ok: inner, .. }, _) => lifted_target(inner, value),
        _ => expected,
    }
}

/// `Option[_]` of a `None` whose own type is still open, and the like.
fn holds_error(ty: &Type) -> bool {
    match ty.peel_alias() {
        Type::Error | Type::Never | Type::Void => true,
        Type::Option(inner)
        | Type::List(inner)
        | Type::View(inner)
        | Type::Array { elem: inner, .. }
        | Type::Ref(inner)
        | Type::Weak(inner) => holds_error(inner),
        _ => false,
    }
}
