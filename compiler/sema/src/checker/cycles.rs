//! Recursive value-type cycle detection and `ref`+`Lock` leak-cycle checks.

use std::collections::{HashMap, HashSet};

use denim_syntax::Span;

use crate::diagnostic::SemaError;
use crate::types::{EnumId, StructId, Type, TypeOwner};

use super::Checker;
use super::context::EvalState;

impl<'a> Checker<'a> {
    pub(super) fn check_recursive_types(&mut self) {
        let s_count = self.struct_defs.len();
        let e_count = self.enum_defs.len();
        let mut s_state = vec![EvalState::Unvisited; s_count];
        let mut e_state = vec![EvalState::Unvisited; e_count];
        let mut reported = HashSet::new();

        for i in 0..s_count {
            if s_state[i] == EvalState::Unvisited {
                self.visit_type_owner_for_cycles(
                    TypeOwner::Struct(StructId(i)),
                    &mut s_state,
                    &mut e_state,
                    &mut reported,
                );
            }
        }
        for i in 0..e_count {
            if e_state[i] == EvalState::Unvisited {
                self.visit_type_owner_for_cycles(
                    TypeOwner::Enum(EnumId(i)),
                    &mut s_state,
                    &mut e_state,
                    &mut reported,
                );
            }
        }
    }

    fn collect_value_deps(&self, ty: &Type, out: &mut Vec<TypeOwner>) {
        match ty.peel_alias() {
            Type::Struct(sid) => out.push(TypeOwner::Struct(*sid)),
            Type::Enum(eid) => out.push(TypeOwner::Enum(*eid)),
            Type::Distinct(did) => {
                if let Some(d) = self.distinct_defs.get(did.0) {
                    self.collect_value_deps(&d.repr_ty, out);
                }
            }
            Type::Array { elem, .. } | Type::Option(elem) | Type::Lock(elem) => {
                self.collect_value_deps(elem, out);
            }
            Type::Result { ok, err } => {
                self.collect_value_deps(ok, out);
                self.collect_value_deps(err, out);
            }
            _ => {}
        }
    }

    fn visit_type_owner_for_cycles(
        &mut self,
        owner: TypeOwner,
        s_state: &mut [EvalState],
        e_state: &mut [EvalState],
        reported: &mut HashSet<TypeOwner>,
    ) {
        match owner {
            TypeOwner::Struct(sid) => s_state[sid.0] = EvalState::Visiting,
            TypeOwner::Enum(eid) => e_state[eid.0] = EvalState::Visiting,
            TypeOwner::Distinct(_)
            | TypeOwner::BuiltinString
            | TypeOwner::BuiltinAlloc
            | TypeOwner::BuiltinBytes
            | TypeOwner::BuiltinInt(_) => return,
        }

        let member_types: Vec<(Span, Type)> = match owner {
            TypeOwner::Struct(sid) => self.struct_defs[sid.0]
                .fields
                .iter()
                .map(|f| (f.span, f.ty.clone()))
                .collect(),
            TypeOwner::Enum(eid) => self.enum_defs[eid.0]
                .variants
                .iter()
                .flat_map(|v| v.fields.iter().map(|f| (f.span, f.ty.clone())))
                .collect(),
            TypeOwner::Distinct(_)
            | TypeOwner::BuiltinString
            | TypeOwner::BuiltinAlloc
            | TypeOwner::BuiltinBytes
            | TypeOwner::BuiltinInt(_) => Vec::new(),
        };

        for (span, ty) in member_types {
            let mut deps = Vec::new();
            self.collect_value_deps(&ty, &mut deps);
            for dep in deps {
                let dep_state = match dep {
                    TypeOwner::Struct(sid) => s_state[sid.0],
                    TypeOwner::Enum(eid) => e_state[eid.0],
                    TypeOwner::Distinct(_)
                    | TypeOwner::BuiltinString
                    | TypeOwner::BuiltinAlloc
                    | TypeOwner::BuiltinBytes
                    | TypeOwner::BuiltinInt(_) => EvalState::Done,
                };
                match dep_state {
                    EvalState::Visiting => {
                        if reported.insert(owner) {
                            let (kind_str, name) = match owner {
                                TypeOwner::Struct(sid) => {
                                    ("struct", self.struct_names[sid.0].clone())
                                }
                                TypeOwner::Enum(eid) => ("enum", self.enum_names[eid.0].clone()),
                                TypeOwner::Distinct(did) => {
                                    ("type", self.distinct_names[did.0].clone())
                                }
                                TypeOwner::BuiltinString => ("type", "string".to_string()),
                                TypeOwner::BuiltinAlloc => ("type", "Alloc".to_string()),
                                TypeOwner::BuiltinBytes => ("type", "[]u8".to_string()),
                                TypeOwner::BuiltinInt(k) => ("type", k.name().to_string()),
                            };
                            self.errors.push(
                                SemaError::new(
                                    format!(
                                        "{kind_str} `{name}` contains itself directly and would have infinite size"
                                    ),
                                    span,
                                )
                                .with_fix(format!(
                                    "use a view `[]{name}` instead of embedding `{name}` directly"
                                )),
                            );
                        }
                    }
                    EvalState::Unvisited => {
                        self.visit_type_owner_for_cycles(dep, s_state, e_state, reported);
                    }
                    EvalState::Done => {}
                }
            }
        }

        match owner {
            TypeOwner::Struct(sid) => s_state[sid.0] = EvalState::Done,
            TypeOwner::Enum(eid) => e_state[eid.0] = EvalState::Done,
            TypeOwner::Distinct(_)
            | TypeOwner::BuiltinString
            | TypeOwner::BuiltinAlloc
            | TypeOwner::BuiltinBytes
            | TypeOwner::BuiltinInt(_) => {}
        }
    }

    /// Conservative type-level leak check.
    ///
    /// Read-only `ref` values cannot form a reference cycle on their own.
    /// A compile error is emitted when any cycle in the type graph passes
    /// through both a `ref` and a changeable interior (`Lock` / `Atomic`)
    /// with no `weak` breaking the cycle.
    pub(super) fn check_ref_leak_cycles(&mut self) {
        let mut edges: HashMap<TypeOwner, Vec<(TypeOwner, bool, bool, Span)>> = HashMap::new();
        for (sid, sdef) in self.struct_defs.iter().enumerate() {
            let owner = TypeOwner::Struct(StructId(sid));
            let mut out = Vec::new();
            for field in &sdef.fields {
                self.collect_ref_cycle_edges(&field.ty, false, false, field.span, &mut out);
            }
            edges.insert(owner, out);
        }
        for (eid, edef) in self.enum_defs.iter().enumerate() {
            let owner = TypeOwner::Enum(EnumId(eid));
            let mut out = Vec::new();
            for v in &edef.variants {
                for field in &v.fields {
                    self.collect_ref_cycle_edges(&field.ty, false, false, field.span, &mut out);
                }
            }
            edges.insert(owner, out);
        }

        let mut all_owners = Vec::new();
        for sid in 0..self.struct_defs.len() {
            all_owners.push(TypeOwner::Struct(StructId(sid)));
        }
        for eid in 0..self.enum_defs.len() {
            all_owners.push(TypeOwner::Enum(EnumId(eid)));
        }

        let mut reported: HashSet<TypeOwner> = HashSet::new();
        for start in all_owners {
            if reported.contains(&start) {
                continue;
            }
            // BFS over (node, seen_ref, seen_mut_cell) keeping the first offending span on `start`.
            let mut visited: HashSet<(TypeOwner, bool, bool)> = HashSet::new();
            let mut queue: Vec<(TypeOwner, bool, bool, Span)> = Vec::new();
            if let Some(out_edges) = edges.get(&start) {
                for &(dst, r, m, span) in out_edges {
                    if visited.insert((dst, r, m)) {
                        queue.push((dst, r, m, span));
                    }
                }
            }
            let mut head = 0usize;
            while head < queue.len() {
                let (cur, seen_ref, seen_mut, first_span) = queue[head];
                head += 1;
                if cur == start && seen_ref && seen_mut {
                    reported.insert(start);
                    let name = match start {
                        TypeOwner::Struct(sid) => self.struct_names[sid.0].clone(),
                        TypeOwner::Enum(eid) => self.enum_names[eid.0].clone(),
                        TypeOwner::Distinct(did) => self.distinct_names[did.0].clone(),
                        TypeOwner::BuiltinString => "string".to_string(),
                        TypeOwner::BuiltinAlloc => "Alloc".to_string(),
                        TypeOwner::BuiltinBytes => "[]u8".to_string(),
                        TypeOwner::BuiltinInt(k) => k.name().to_string(),
                    };
                    self.errors.push(
                        SemaError::new(
                            format!(
                                "`{name}` can form a reference cycle through `ref` and `Lock` that would leak memory"
                            ),
                            first_span,
                        )
                        .with_fix(format!(
                            "use `weak {name}` on the back-pointer to break the cycle, or store nodes in a `Pool`"
                        )),
                    );
                    break;
                }
                if let Some(next_edges) = edges.get(&cur) {
                    for &(dst, r, m, _) in next_edges {
                        let nr = seen_ref || r;
                        let nm = seen_mut || m;
                        if visited.insert((dst, nr, nm)) {
                            queue.push((dst, nr, nm, first_span));
                        }
                    }
                }
            }
        }
    }

    fn collect_ref_cycle_edges(
        &self,
        ty: &Type,
        seen_ref: bool,
        seen_mut: bool,
        span: Span,
        out: &mut Vec<(TypeOwner, bool, bool, Span)>,
    ) {
        match ty.peel_alias() {
            // `weak` breaks strong reference cycles.
            Type::Weak(_) => {}
            Type::Ref(inner) => {
                self.collect_ref_cycle_edges(inner, true, seen_mut, span, out);
            }
            Type::Lock(inner) | Type::Atomic(inner) => {
                self.collect_ref_cycle_edges(inner, seen_ref, true, span, out);
            }
            Type::List(inner)
            | Type::Array { elem: inner, .. }
            | Type::Option(inner)
            | Type::View(inner) => {
                self.collect_ref_cycle_edges(inner, seen_ref, seen_mut, span, out);
            }
            Type::Result { ok, err } => {
                self.collect_ref_cycle_edges(ok, seen_ref, seen_mut, span, out);
                self.collect_ref_cycle_edges(err, seen_ref, seen_mut, span, out);
            }
            Type::Struct(sid) => {
                out.push((TypeOwner::Struct(*sid), seen_ref, seen_mut, span));
            }
            Type::Enum(eid) => {
                out.push((TypeOwner::Enum(*eid), seen_ref, seen_mut, span));
            }
            Type::Distinct(did) => {
                if let Some(d) = self.distinct_defs.get(did.0) {
                    self.collect_ref_cycle_edges(&d.repr_ty, seen_ref, seen_mut, span, out);
                }
            }
            _ => {}
        }
    }
}
