//! Every way one function can come to run another, including the calls nobody wrote.

use std::collections::HashSet;

use crate::FnId;
use crate::ir::{
    CheckFact, MirFn, MirLocalId, MirModule, MirPrintPart, MirStmt, MirType, Operand, PlaceBase,
    Rvalue, Terminator,
};

impl Call {
    /// A call that no statement shows, placed on the function as a whole.
    pub(crate) fn unseen(caller: usize, callee: FnId, func: &MirFn) -> Self {
        Self {
            caller,
            callee: callee.0,
            block: 0,
            stmt: 0,
            kind: CallKind::Hidden,
            span: func.span,
            line: func.decl_line,
        }
    }
}

pub(crate) enum CallKind {
    /// A written call, with an argument for every parameter.
    Direct(Vec<Operand>),
    /// `==`, `clone` or `format` run on a value: the value becomes `self`.
    OnValue(Operand),
    /// A function value, a `drop` or a writer: there is no argument to measure.
    Hidden,
}

pub(crate) struct Call {
    pub(crate) caller: usize,
    pub(crate) callee: usize,
    pub(super) block: usize,
    /// Index of the statement that makes the call; the number of statements for the terminator.
    pub(super) stmt: usize,
    pub(super) kind: CallKind,
    pub(super) span: crate::Span,
    pub(super) line: u32,
}

pub(super) fn all_calls(module: &MirModule) -> Vec<Call> {
    let taken = functions_used_as_values(module);
    let mut out = Vec::new();
    for (caller, func) in module.functions.iter().enumerate() {
        if !func.is_generic_template {
            calls_of(module, caller, &taken, &mut out);
        }
    }
    out
}

/// The calls the function at `caller` makes. `taken` is `functions_used_as_values`.
pub(crate) fn calls_of(module: &MirModule, caller: usize, taken: &[FnId], out: &mut Vec<Call>) {
    let func = &module.functions[caller];
    let values = KnownValues::of(func);
    let finder = Finder {
        module,
        func,
        values: &values,
        taken,
    };
    for (block, bb) in func.blocks.iter().enumerate() {
        for (stmt, s) in bb.stmts.iter().enumerate() {
            let (span, line) = s.loc();
            for (callee, kind) in finder.in_stmt(s) {
                out.push(Call {
                    caller,
                    callee: callee.0,
                    block,
                    stmt,
                    kind,
                    span,
                    line,
                });
            }
        }
        if let Terminator::Return(Some(Operand::FnRef(id))) = &bb.terminator {
            out.push(Call {
                caller,
                callee: id.0,
                block,
                stmt: bb.stmts.len(),
                kind: CallKind::Hidden,
                span: bb.term_span,
                line: bb.term_line,
            });
        }
    }
    for callee in finder.dropped() {
        out.push(Call {
            caller,
            callee: callee.0,
            block: 0,
            stmt: 0,
            kind: CallKind::Hidden,
            span: func.span,
            line: func.decl_line,
        });
    }
    out.retain(|c| c.callee < module.functions.len());
}

/// The functions that some part of the program holds as a value, so that a call through a
/// value of unknown origin may reach them.
pub(crate) fn functions_used_as_values(module: &MirModule) -> Vec<FnId> {
    let mut taken = HashSet::new();
    for func in &module.functions {
        for bb in &func.blocks {
            for stmt in &bb.stmts {
                if let MirStmt::Assign { rvalue, .. } = stmt
                    && let Rvalue::MakeClosure { fn_id, .. } = rvalue.as_ref()
                {
                    taken.insert(*fn_id);
                }
                for_each_operand(stmt, |op| {
                    if let Operand::FnRef(id) = op {
                        taken.insert(*id);
                    }
                });
            }
            if let Terminator::Return(Some(Operand::FnRef(id))) = &bb.terminator {
                taken.insert(*id);
            }
        }
    }
    let mut taken: Vec<FnId> = taken.into_iter().collect();
    taken.sort_unstable_by_key(|id| id.0);
    taken
}

fn for_each_operand(stmt: &MirStmt, mut f: impl FnMut(&Operand)) {
    match stmt {
        MirStmt::Assign { rvalue, .. } => rvalue.visit_operands(f),
        MirStmt::Call { args, .. } => args.iter().for_each(f),
        MirStmt::CallIndirect { callee, args, .. } => {
            f(callee);
            args.iter().for_each(f);
        }
        MirStmt::ListPush { value, .. }
        | MirStmt::ListInsert { value, .. }
        | MirStmt::AtomicStore { value, .. }
        | MirStmt::LockSet { value, .. }
        | MirStmt::RawWrite { value, .. } => f(value),
        _ => {}
    }
}

/// The locals of a function whose value, when a function, was made here or handed in by the
/// caller. Such a value leads back to whoever made it, and that function has the call edge.
/// Anything read from a struct, list or global may be any function held as a value.
pub(crate) struct KnownValues {
    known: HashSet<MirLocalId>,
}

impl KnownValues {
    fn of(func: &MirFn) -> Self {
        let mut known: HashSet<MirLocalId> = func.locals.iter().map(|l| l.id).collect();
        // A closure can run after the function that made it has returned, so what it captured
        // leads back to nobody still running.
        for capture in &func.closure_captures {
            known.remove(&capture.local);
        }
        Self::narrowed(func, known)
    }

    /// Only the locals whose function value was made in `func` itself, so that a call through
    /// one reaches a function `func` names: a parameter is left out.
    pub(crate) fn made_here(func: &MirFn) -> Self {
        let mut known: HashSet<MirLocalId> = Self::of(func).known;
        for param in &func.params {
            known.remove(param);
        }
        // Nor is a local a pointer is made to: anything may be written through it.
        for stmt in func.blocks.iter().flat_map(|b| &b.stmts) {
            if let MirStmt::Assign { rvalue, .. } = stmt
                && let Rvalue::ViewAddrOf { place, .. } = rvalue.as_ref()
                && let PlaceBase::Local(id) = place.base
            {
                known.remove(&id);
            }
        }
        Self::narrowed(func, known)
    }

    fn narrowed(func: &MirFn, mut known: HashSet<MirLocalId>) -> Self {
        loop {
            let before = known.len();
            for bb in &func.blocks {
                for stmt in &bb.stmts {
                    forget_unknown(stmt, &mut known);
                }
            }
            if known.len() == before {
                return Self { known };
            }
        }
    }

    pub(crate) fn holds(&self, op: &Operand) -> bool {
        match op {
            Operand::FnRef(_) => true,
            Operand::Copy(p) | Operand::Move(p) => {
                p.projections.is_empty()
                    && matches!(p.base, PlaceBase::Local(id) if self.known.contains(&id))
            }
            _ => false,
        }
    }
}

fn forget_unknown(stmt: &MirStmt, known: &mut HashSet<MirLocalId>) {
    match stmt {
        MirStmt::Assign { place, rvalue, .. } => {
            // A local whose address is handed out can be given any value.
            for_each_address(rvalue, |id| {
                known.remove(&id);
            });
            let from_known = match rvalue.as_ref() {
                Rvalue::MakeClosure { .. } | Rvalue::Use(Operand::FnRef(_)) => true,
                Rvalue::Use(Operand::Copy(p) | Operand::Move(p)) => {
                    p.projections.is_empty()
                        && matches!(p.base, PlaceBase::Local(id) if known.contains(&id))
                }
                _ => false,
            };
            if let PlaceBase::Local(id) = place.base
                && !from_known
            {
                known.remove(&id);
            }
        }
        MirStmt::Call { dest, args, .. } | MirStmt::CallIndirect { dest, args, .. } => {
            if let Some(place) = dest
                && let PlaceBase::Local(id) = place.base
            {
                known.remove(&id);
            }
            for arg in args {
                if let Operand::AddrOf(p) = arg
                    && let PlaceBase::Local(id) = p.base
                {
                    known.remove(&id);
                }
            }
        }
        _ => {}
    }
}

fn for_each_address(rvalue: &Rvalue, mut f: impl FnMut(MirLocalId)) {
    rvalue.visit_operands(|op| {
        if let Operand::AddrOf(p) = op
            && let PlaceBase::Local(id) = p.base
        {
            f(id);
        }
    });
}

struct Finder<'a> {
    module: &'a MirModule,
    func: &'a MirFn,
    values: &'a KnownValues,
    taken: &'a [FnId],
}

impl Finder<'_> {
    fn in_stmt(&self, stmt: &MirStmt) -> Vec<(FnId, CallKind)> {
        let mut out = Vec::new();
        for_each_operand(stmt, |op| {
            if let Operand::FnRef(id) = op {
                out.push((*id, CallKind::Hidden));
            }
            self.unknown_value(op, &mut out);
        });
        match stmt {
            MirStmt::Call { callee, args, .. } => {
                out.push((*callee, CallKind::Direct(args.clone())));
            }
            MirStmt::Assign { place, rvalue, .. } => {
                self.in_rvalue(rvalue, &mut out);
                // Writing over a field, or what a `mut` parameter points at, drops it.
                if !place.projections.is_empty() || matches!(place.base, PlaceBase::Deref(_)) {
                    self.drops_of(&place.ty, &mut out);
                }
            }
            MirStmt::Print { parts, .. } => format_calls(parts, &mut out),
            MirStmt::Check { fact, .. } => {
                if let CheckFact::Panic { parts } | CheckFact::Assert { message: parts, .. } =
                    fact.as_ref()
                {
                    format_calls(parts, &mut out);
                }
            }
            MirStmt::ListClear { elem_ty, .. } | MirStmt::ListTruncate { elem_ty, .. } => {
                self.drops_of(elem_ty, &mut out);
            }
            MirStmt::LockSet { inner_ty, .. } => self.drops_of(inner_ty, &mut out),
            _ => {}
        }
        out
    }

    /// A function value of unknown origin that is called, or passed on to be called.
    fn unknown_value(&self, op: &Operand, out: &mut Vec<(FnId, CallKind)>) {
        let (Operand::Copy(place) | Operand::Move(place)) = op else {
            return;
        };
        let MirType::Fn { params, ret, .. } = &place.ty else {
            return;
        };
        if self.values.holds(op) {
            return;
        }
        for &id in self.taken {
            let target = &self.module.functions[id.0];
            let same_type = target.params.len() == params.len()
                && target.return_type == **ret
                && target.params.iter().zip(params).all(|(local, p)| {
                    let ty = &target.locals[local.0].ty;
                    *ty == p.ty || matches!(ty, MirType::Ptr(inner) if **inner == p.ty)
                });
            if same_type {
                out.push((id, CallKind::Hidden));
            }
        }
    }

    fn in_rvalue(&self, rvalue: &Rvalue, out: &mut Vec<(FnId, CallKind)>) {
        if let Rvalue::Format { parts, .. } = rvalue {
            format_calls(parts, out);
        }
        let mut found = Vec::new();
        self.module
            .push_implicit_fns_in_rvalue(rvalue, &mut found, &HashSet::new());
        let value = match rvalue {
            Rvalue::Binary { lhs, .. } => Some(lhs.clone()),
            Rvalue::ValueClone { place, .. }
            | Rvalue::ValueTryClone { place, .. }
            | Rvalue::CloneIn { place, .. }
            | Rvalue::TryCloneIn { place, .. }
            | Rvalue::ListClone { place, .. }
            | Rvalue::ListTryClone { place, .. }
            | Rvalue::RefMakeMut { place, .. }
            | Rvalue::RefTryMakeMut { place, .. } => Some(Operand::Copy(place.clone())),
            _ => None,
        };
        for id in found {
            if let Rvalue::Format { .. } = rvalue
                && out.iter().any(|(f, _)| *f == id)
            {
                continue;
            }
            let kind = match &value {
                Some(v) => CallKind::OnValue(v.clone()),
                None => CallKind::Hidden,
            };
            out.push((id, kind));
        }
    }

    fn drops_of(&self, ty: &MirType, out: &mut Vec<(FnId, CallKind)>) {
        let mut found = Vec::new();
        self.module
            .push_drop_fns_in_type(ty, &mut found, &HashSet::new());
        out.extend(found.into_iter().map(|id| (id, CallKind::Hidden)));
    }

    /// The `drop` functions run when the function's own values go away.
    fn dropped(&self) -> Vec<FnId> {
        let mut found = Vec::new();
        for local in &self.func.locals {
            if local.is_borrowed || (local.is_param && local.mode != crate::ParamMode::Own) {
                continue;
            }
            self.module
                .push_drop_fns_in_type(&local.ty, &mut found, &HashSet::new());
        }
        found.sort_unstable_by_key(|id| id.0);
        found.dedup();
        found
    }
}

fn format_calls(parts: &[MirPrintPart], out: &mut Vec<(FnId, CallKind)>) {
    for part in parts {
        if let MirPrintPart::Value {
            operand,
            format_fn: Some(id),
            ..
        } = part
        {
            out.push((*id, CallKind::OnValue(operand.clone())));
        }
    }
}
