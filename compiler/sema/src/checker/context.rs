//! Per-function lexical scope, local tracking, and checker metadata records.

use std::collections::{HashMap, HashSet};

use denim_syntax::Span;
use denim_syntax::ast::{ConstDecl, ParamMode, Receiver, Visibility};

use crate::hir::{ConstValue, HirCapture, HirLocal, HirReturnRule, HirRule};
use crate::types::{ConstId, DistinctId, LocalId, StructId, Type, TypeOwner, TypeParamId};

#[derive(Debug, Clone)]
pub(super) struct TypeDefInfo {
    pub(super) display_name: String,
    pub(super) distinct_id: Option<DistinctId>,
    pub(super) base_ty: Type,
    pub(super) rule: Option<HirRule>,
    pub(super) elem_rule: Option<HirRule>,
    pub(super) span: Span,
}

#[derive(Debug, Clone)]
pub(super) struct FnSigInfo {
    pub(super) vis: Visibility,
    pub(super) pkg: Option<String>,
    pub(super) owner: Option<TypeOwner>,
    pub(super) name: String,
    pub(super) is_unsafe: bool,
    pub(super) type_params: Vec<TypeParamId>,
    pub(super) is_generic_template: bool,
    pub(super) receiver: Option<Receiver>,
    pub(super) params: Vec<ParamSig>,
    pub(super) return_type: Type,
    pub(super) return_rule: Option<HirReturnRule>,
    pub(super) span: Span,
}

#[derive(Debug, Clone)]
pub(super) struct ParamSig {
    pub(super) mutable: bool,
    pub(super) mode: ParamMode,
    pub(super) name: String,
    pub(super) ty: Type,
    pub(super) rule: Option<HirRule>,
    pub(super) elem_rule: Option<HirRule>,
    pub(super) span: Span,
    pub(super) name_span: Span,
}

impl ParamSig {
    pub(super) fn plain(mode: ParamMode, name: impl Into<String>, ty: Type, span: Span) -> Self {
        Self {
            mutable: mode.is_mut(),
            mode,
            name: name.into(),
            ty,
            rule: None,
            elem_rule: None,
            span,
            name_span: span,
        }
    }
}

#[derive(Debug, Clone)]
pub(super) struct ConstInfo {
    pub(super) name: String,
    pub(super) ty: Type,
    pub(super) elem_rule: Option<HirRule>,
    pub(super) elem_rule_inferred: bool,
    pub(super) const_val: Option<ConstValue>,
    pub(super) span: Span,
}

#[derive(Debug, Clone)]
pub(super) struct GlobalInfo {
    pub(super) name: String,
    pub(super) ty: Type,
    pub(super) span: Span,
}

#[derive(Debug, Clone)]
pub(super) struct OuterLocalInfo {
    pub(super) outer_local: LocalId,
    pub(super) ty: Type,
    pub(super) mutable: bool,
    pub(super) readonly_view: bool,
    pub(super) span: Span,
    pub(super) name_span: Span,
    pub(super) origin: LocalOrigin,
    pub(super) rule: Option<HirRule>,
    pub(super) elem_rule: Option<HirRule>,
    pub(super) elem_rule_inferred: bool,
}

pub(super) type PendingConsts<'a, 'b> =
    (&'b [(usize, ConstId, &'a ConstDecl)], &'b mut [EvalState]);

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum EvalState {
    Unvisited,
    Visiting,
    Done,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum LocalOrigin {
    Param,
    LocalDecl,
    /// `name: T`, declared without a value and assigned once.
    SetLater,
    ForMut,
    Other,
}

pub(super) struct FnContext {
    pub(super) owner: Option<TypeOwner>,
    pub(super) receiver: Option<Receiver>,
    pub(super) return_type: Type,
    pub(super) locals: Vec<HirLocal>,
    pub(super) local_origins: Vec<LocalOrigin>,
    pub(super) local_used: Vec<bool>,
    pub(super) local_written: Vec<bool>,
    pub(super) local_decl_spans: Vec<Span>,
    pub(super) local_name_spans: Vec<Span>,
    pub(super) local_rules: Vec<Option<HirRule>>,
    pub(super) local_elem_rule_inferred: Vec<bool>,
    pub(super) scopes: Vec<HashMap<String, LocalId>>,
    pub(super) loop_depth: usize,
    pub(super) defer_depth: usize,
    /// True inside an `unsafe fn` body or an `unsafe { ... }` block.
    pub(super) in_unsafe: bool,
    /// When checking a closure body: outer locals visible for capture.
    pub(super) outer_locals: HashMap<String, OuterLocalInfo>,
    pub(super) is_own_closure: bool,
    pub(super) captures: Vec<HirCapture>,
    pub(super) capture_by_outer: HashMap<LocalId, usize>,
    pub(super) mutated_captures: HashSet<LocalId>,
    pub(super) reported_implicit_return: bool,
    /// Active struct when type-checking struct field rules or struct `assert(...)` invariants.
    pub(super) struct_field_scope: Option<StructId>,
    /// Span of the outermost `clone_mut()` / `try_clone_mut()` call allowed as a `with mut` target.
    pub(super) allowing_make_mut_span: Option<Span>,
    /// True while directly inside a non-`mem.heap` `with Alloc = a` block.
    pub(super) in_scoped_alloc: bool,
    /// Mutable locals holding a view stored in a container (`for mut`, `switch` on `Result`/`enum`):
    /// the slot may be rebound, but elements behind the view stay read-only.
    pub(super) readonly_view_locals: HashSet<LocalId>,
    /// Locals initialized from a place read (`r := place` without `own`).
    pub(super) read_locals: HashSet<LocalId>,
    /// `case` bindings that take their value out of the scrutinee, so it drops when the case ends.
    pub(super) moved_case_bindings: HashSet<LocalId>,
    /// True when checking the direct value of an `own` argument that did not already write `own`.
    pub(super) needs_own_on_unwrap: bool,
    /// True when checking the top-level expression of a `return` statement.
    pub(super) in_return_expr: bool,
    /// Span of the current direct call argument or struct field initializer where `mut <expr>` syntax is valid.
    pub(super) mut_prefix_allowed_span: Option<Span>,
    /// Undecided locals initialized from a bare literal, `None`, or the removed `list()` (for `denim fix`).
    pub(super) pending_locals: HashMap<LocalId, super::first_use::PendingLocal>,
    /// Pre-decided local types carried across first-use inference passes (keyed by decl name span).
    pub(super) predecided_locals: HashMap<Span, (Type, Span)>,
    /// `None`: a number local takes its type from its own line. `Some` applies the rule of
    /// earlier releases, where a later use decided it, to every number local but the ones set
    /// at these spans. It only finds the type to write in the fix of an error.
    pub(super) numbers_from_use: Option<HashSet<Span>>,
    /// Source spans of expressions that decided a pending local's type on an earlier pass
    /// (suppresses redundant same-type conversion hints on those deciding conversions).
    pub(super) decider_spans: Vec<Span>,
    /// Locals whose type was decided from their first use (for mismatch secondary spans).
    pub(super) decided_from_use: HashMap<LocalId, (Type, Span)>,
    /// Locals set from a call such as `Map.new()`, with the call that waits for its type arguments.
    pub(super) locals_from_undecided_calls: HashMap<LocalId, Span>,
    /// Uses of `decided_from_use` locals: `(use_span, decided_ty, decide_span)`.
    pub(super) decided_local_uses: Vec<(Span, Type, Span)>,
}

impl FnContext {
    /// Whether a later use decides the type of `pending`: `None` always, a number only
    /// under `numbers_from_use`.
    pub(super) fn takes_type_from_use(&self, pending: &super::first_use::PendingLocal) -> bool {
        !pending.kind.is_number()
            || self
                .numbers_from_use
                .as_ref()
                .is_some_and(|own_line| !own_line.contains(&pending.decl_span))
    }

    pub(super) fn new(
        owner: Option<TypeOwner>,
        receiver: Option<Receiver>,
        return_type: Type,
    ) -> Self {
        Self {
            owner,
            receiver,
            return_type,
            locals: Vec::new(),
            local_origins: Vec::new(),
            local_used: Vec::new(),
            local_written: Vec::new(),
            local_decl_spans: Vec::new(),
            local_name_spans: Vec::new(),
            local_rules: Vec::new(),
            local_elem_rule_inferred: Vec::new(),
            scopes: vec![HashMap::new()],
            loop_depth: 0,
            defer_depth: 0,
            in_unsafe: false,
            outer_locals: HashMap::new(),
            is_own_closure: false,
            captures: Vec::new(),
            capture_by_outer: HashMap::new(),
            mutated_captures: HashSet::new(),
            reported_implicit_return: false,
            struct_field_scope: None,
            allowing_make_mut_span: None,
            in_scoped_alloc: false,
            readonly_view_locals: HashSet::new(),
            moved_case_bindings: HashSet::new(),
            read_locals: HashSet::new(),
            needs_own_on_unwrap: false,
            in_return_expr: false,
            mut_prefix_allowed_span: None,
            pending_locals: HashMap::new(),
            predecided_locals: HashMap::new(),
            numbers_from_use: None,
            decider_spans: Vec::new(),
            decided_from_use: HashMap::new(),
            locals_from_undecided_calls: HashMap::new(),
            decided_local_uses: Vec::new(),
        }
    }

    pub(super) fn snapshot_outer_locals(&self) -> HashMap<String, OuterLocalInfo> {
        let mut out = self.outer_locals.clone();
        for scope in &self.scopes {
            for (name, &lid) in scope {
                let loc = &self.locals[lid.0];
                out.insert(
                    name.clone(),
                    OuterLocalInfo {
                        outer_local: lid,
                        ty: loc.ty.clone(),
                        mutable: loc.mutable,
                        readonly_view: self.readonly_view_locals.contains(&lid),
                        span: loc.span,
                        name_span: self.local_name_spans[lid.0],
                        origin: self.local_origins[lid.0],
                        rule: if loc.mutable {
                            None
                        } else {
                            self.local_rules.get(lid.0).cloned().flatten()
                        },
                        elem_rule: loc.elem_rule.clone(),
                        elem_rule_inferred: self
                            .local_elem_rule_inferred
                            .get(lid.0)
                            .copied()
                            .unwrap_or(false),
                    },
                );
            }
        }
        out
    }

    pub(super) fn push_scope(&mut self) {
        self.scopes.push(HashMap::new());
    }

    pub(super) fn pop_scope(&mut self) {
        self.scopes.pop();
    }

    pub(super) fn lookup(&self, name: &str) -> Option<LocalId> {
        for scope in self.scopes.iter().rev() {
            if let Some(&id) = scope.get(name) {
                return Some(id);
            }
        }
        None
    }

    pub(super) fn lookup_current_scope(&self, name: &str) -> Option<LocalId> {
        self.scopes.last().and_then(|s| s.get(name).copied())
    }

    pub(super) fn declare(&mut self, name: String, mutable: bool, ty: Type, span: Span) -> LocalId {
        self.declare_with_mode(
            name,
            mutable,
            if mutable {
                ParamMode::Mut
            } else {
                ParamMode::Read
            },
            ty,
            span,
            LocalOrigin::Other,
        )
    }

    pub(super) fn declare_with_origin(
        &mut self,
        name: String,
        mutable: bool,
        ty: Type,
        span: Span,
        origin: LocalOrigin,
    ) -> LocalId {
        self.declare_with_mode(
            name,
            mutable,
            if mutable {
                ParamMode::Mut
            } else {
                ParamMode::Read
            },
            ty,
            span,
            origin,
        )
    }

    pub(super) fn declare_with_mode(
        &mut self,
        name: String,
        mutable: bool,
        mode: ParamMode,
        ty: Type,
        span: Span,
        origin: LocalOrigin,
    ) -> LocalId {
        let id = LocalId(self.locals.len());
        let is_discard = name == "_";
        self.locals.push(HirLocal {
            id,
            name: name.clone(),
            mutable,
            mode,
            ty,
            elem_rule: None,
            span,
        });
        self.local_origins.push(origin);
        self.local_used.push(is_discard);
        self.local_written.push(false);
        self.local_decl_spans.push(span);
        self.local_name_spans.push(span);
        self.local_rules.push(None);
        self.local_elem_rule_inferred.push(false);
        if !is_discard && let Some(scope) = self.scopes.last_mut() {
            scope.insert(name, id);
        }
        id
    }

    pub(super) fn set_name_span(&mut self, id: LocalId, span: Span) {
        if let Some(slot) = self.local_name_spans.get_mut(id.0) {
            *slot = span;
        }
    }

    pub(super) fn name_span(&self, id: LocalId) -> Span {
        self.local_name_spans
            .get(id.0)
            .copied()
            .unwrap_or_else(|| self.locals[id.0].span)
    }

    pub(super) fn capture_outer(&mut self, name: &str, use_span: Span) -> Option<LocalId> {
        let info = self.outer_locals.get(name)?.clone();
        if let Some(&cap_idx) = self.capture_by_outer.get(&info.outer_local) {
            return Some(self.captures[cap_idx].inner_local);
        }
        let inner_id = LocalId(self.locals.len());
        let drop_const_rule = info.mutable && info.elem_rule_inferred;
        self.locals.push(HirLocal {
            id: inner_id,
            name: name.to_string(),
            mutable: info.mutable,
            mode: if info.mutable {
                ParamMode::Mut
            } else {
                ParamMode::Read
            },
            ty: info.ty.clone(),
            elem_rule: if drop_const_rule {
                None
            } else {
                info.elem_rule
            },
            span: info.span,
        });
        self.local_origins.push(info.origin);
        if info.readonly_view {
            self.readonly_view_locals.insert(inner_id);
        }
        self.local_used.push(true);
        self.local_written.push(false);
        self.local_decl_spans.push(info.span);
        self.local_name_spans.push(info.name_span);
        self.local_rules.push(info.rule);
        self.local_elem_rule_inferred
            .push(!drop_const_rule && info.elem_rule_inferred);
        let cap_idx = self.captures.len();
        self.captures.push(HirCapture {
            outer_local: info.outer_local,
            inner_local: inner_id,
            name: name.to_string(),
            ty: info.ty,
            mutable: info.mutable,
            mutated: false,
            by_move: self.is_own_closure,
            span: use_span,
        });
        self.capture_by_outer.insert(info.outer_local, cap_idx);
        Some(inner_id)
    }

    pub(super) fn is_captured_local(&self, lid: LocalId) -> bool {
        self.captures.iter().any(|c| c.inner_local == lid)
    }

    pub(super) fn set_decl_span(&mut self, id: LocalId, span: Span) {
        if let Some(slot) = self.local_decl_spans.get_mut(id.0) {
            *slot = span;
        }
    }

    pub(super) fn mark_written(&mut self, id: LocalId) {
        if let Some(slot) = self.local_written.get_mut(id.0) {
            *slot = true;
        }
    }

    pub(super) fn mark_used(&mut self, id: LocalId) {
        if let Some(slot) = self.local_used.get_mut(id.0) {
            *slot = true;
        }
    }
}
