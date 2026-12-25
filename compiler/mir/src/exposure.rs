//! Which locals may be written behind the program's back, because their address was given
//! out as a raw pointer: C or Denim code can keep it and write through it during any
//! later call. The prover and the certifier forget what they knew about those locals
//! after every statement that can run other code. Other code is not only a call: `drop`
//! and custom `clone` run from statements that name no function.
//!
//! The answer depends on the statements in the module, so whoever adds statements that
//! run code must call [`analyze`] again, as `insert_drops` does.

use std::collections::{BTreeMap, BTreeSet, HashSet};

use crate::{
    FormatKind, MirFn, MirModule, MirStmt, MirType, Operand, Place, PlaceBase, Projection, Rvalue,
};

/// The result of [`analyze`].
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct MirExposure {
    /// The program makes a raw pointer to something it can name.
    any: bool,
    /// The exposed locals of each function, for the functions that have some.
    locals: BTreeMap<usize, BTreeSet<usize>>,
    /// Generic templates. Their proofs are used by their copies, but only the copies get
    /// `Drop` statements, so a drop is hidden in the template.
    templates: BTreeSet<usize>,
}

impl MirExposure {
    /// The locals of `func` to forget after `stmt`, or `None` when `stmt` cannot change
    /// memory through a raw pointer. Values behind `func`'s reference parameters must be
    /// forgotten too whenever this is `Some`, even if the set is empty.
    #[must_use]
    pub fn forget_after(&self, func: &MirFn, stmt: &MirStmt) -> Option<&BTreeSet<usize>> {
        static NONE: BTreeSet<usize> = BTreeSet::new();
        if !self.any {
            return None;
        }
        let exposed = self.locals.get(&func.id.0).unwrap_or(&NONE);
        self.may_write_elsewhere(func, stmt, exposed)
            .then_some(exposed)
    }

    /// Everything [`Self::forget_after`] reads about `func`, for the proof cache key:
    /// whether it is a template, and its exposed locals. `None` when the program makes
    /// no raw pointer.
    #[must_use]
    pub fn key_parts(&self, func: &MirFn) -> Option<(bool, impl Iterator<Item = usize>)> {
        self.any.then(|| {
            let locals = self.locals.get(&func.id.0).into_iter().flatten().copied();
            (self.templates.contains(&func.id.0), locals)
        })
    }

    /// Whether a raw pointer may reach `local` of `func`, so facts about it do not last.
    #[must_use]
    pub fn reaches(&self, func: &MirFn, local: usize) -> bool {
        self.locals
            .get(&func.id.0)
            .is_some_and(|exposed| exposed.contains(&local))
    }

    fn may_write_elsewhere(&self, func: &MirFn, stmt: &MirStmt, exposed: &BTreeSet<usize>) -> bool {
        if self.templates.contains(&func.id.0) && may_hide_drop(func, stmt) {
            return true;
        }
        // A raw pointer can make two references overlap whatever their types are, so
        // a write through a reference or an element may land anywhere. A direct write
        // to an exposed local changes what a reference into it reads.
        let writes_shared = |place: &Place| {
            matches!(place.base, PlaceBase::Deref(_))
                || place.projections.iter().any(|p| {
                    matches!(
                        p,
                        Projection::Index { .. }
                            | Projection::RefDeref { .. }
                            | Projection::PtrDeref { .. }
                    )
                })
                || local_of(place).is_some_and(|local| exposed.contains(&local))
        };
        match stmt {
            MirStmt::Call { .. }
            | MirStmt::CallIndirect { .. }
            | MirStmt::ConceptCall { .. }
            | MirStmt::RawWrite { .. }
            // These run `drop` functions, or `format`.
            | MirStmt::Drop { .. }
            | MirStmt::ListClear { .. }
            | MirStmt::ListTruncate { .. }
            | MirStmt::AtomicStore { .. }
            | MirStmt::LockSet { .. }
            | MirStmt::ContextPop { .. }
            | MirStmt::Print { .. } => true,
            MirStmt::Assign { place, rvalue, .. } => writes_shared(place) || !is_plain(rvalue),
            MirStmt::Swap { a, b, .. } => writes_shared(a) || writes_shared(b),
            // These write the list's length and may move its elements.
            MirStmt::ListPush { place, .. }
            | MirStmt::ListInsert { place, .. }
            | MirStmt::ListReserve { place, .. } => writes_shared(place),
            MirStmt::Check { .. }
            | MirStmt::LoanStart { .. }
            | MirStmt::LoanEnd(_)
            | MirStmt::RefMakeMutEnd { .. }
            | MirStmt::LiveEnd { .. }
            | MirStmt::ContextPush { .. } => false,
        }
    }
}

/// Whether a `drop` that a generic template does not show may run at `stmt`: an old
/// value is overwritten, or a local's life ends.
fn may_hide_drop(func: &MirFn, stmt: &MirStmt) -> bool {
    match stmt {
        MirStmt::Assign { place, .. } => !is_scalar(&place.ty),
        MirStmt::LiveEnd { local } => func.locals.get(local.0).is_some_and(|l| !is_scalar(&l.ty)),
        _ => false,
    }
}

/// The local a place is rooted at; a global has no facts to forget.
fn local_of(place: &Place) -> Option<usize> {
    match place.base {
        PlaceBase::Local(id) | PlaceBase::Deref(id) => Some(id.0),
        PlaceBase::Global(_) => None,
    }
}

/// An rvalue that only computes: it cannot run another function.
fn is_plain(rvalue: &Rvalue) -> bool {
    matches!(
        rvalue,
        Rvalue::Use(_)
            | Rvalue::Binary { .. }
            | Rvalue::Unary { .. }
            | Rvalue::ConstFloat { .. }
            | Rvalue::Widen { .. }
            | Rvalue::Convert { .. }
            | Rvalue::IntFits { .. }
            | Rvalue::Len { .. }
            | Rvalue::ReadTag(_)
            | Rvalue::ViewAddrOf { .. }
            | Rvalue::PtrCast { .. }
    )
}

fn is_scalar(ty: &MirType) -> bool {
    matches!(
        ty,
        MirType::Int(_) | MirType::Float(_) | MirType::Bool | MirType::Void
    )
}

/// A raw pointer made from something with a name, not from another pointer or a number.
fn makes_pointer(rvalue: &Rvalue) -> bool {
    matches!(
        rvalue,
        Rvalue::PtrCast { from, .. }
            if !matches!(from, MirType::RawPtr(_) | MirType::RawMutPtr(_) | MirType::Int(_))
    )
}

/// The functions that make raw pointers, themselves or through what they call. The
/// standard library is trusted not to keep any of its own, but it can run the user's
/// `drop`, `clone` and callbacks, so it can be a maker through them.
fn pointer_makers(mir: &MirModule) -> HashSet<usize> {
    let direct = |f: &MirFn| {
        f.blocks
            .iter()
            .flat_map(|b| &b.stmts)
            .any(|s| matches!(s, MirStmt::Assign { rvalue, .. } if makes_pointer(rvalue)))
    };
    let mut makers: HashSet<usize> = mir
        .functions
        .iter()
        .enumerate()
        .filter(|(_, f)| !f.is_std && direct(f))
        .map(|(i, _)| i)
        .collect();
    if makers.is_empty() {
        return makers;
    }
    loop {
        let before = makers.len();
        for (i, f) in mir.functions.iter().enumerate() {
            if !makers.contains(&i)
                && f.blocks
                    .iter()
                    .flat_map(|b| &b.stmts)
                    .any(|s| runs_maker(mir, s, &makers))
            {
                makers.insert(i);
            }
        }
        if makers.len() == before {
            return makers;
        }
    }
}

/// Whether `stmt` may run a function that makes raw pointers. What an indirect call, a
/// concept call or a `clone` runs is not looked up, so it may.
///
/// `eq` and `format` must be pure, which rules out `unsafe`, so they make none.
fn runs_maker(mir: &MirModule, stmt: &MirStmt, makers: &HashSet<usize>) -> bool {
    match stmt {
        MirStmt::Call { callee, args, .. } => {
            makers.contains(&callee.0)
                || args
                    .iter()
                    .any(|a| matches!(a, Operand::FnRef(f) if makers.contains(&f.0)))
        }
        MirStmt::CallIndirect { .. } | MirStmt::ConceptCall { .. } => true,
        // These drop the value, the removed elements or the old inner value.
        MirStmt::Drop { ty, .. }
        | MirStmt::ListClear { elem_ty: ty, .. }
        | MirStmt::ListTruncate { elem_ty: ty, .. }
        | MirStmt::LockSet { inner_ty: ty, .. } => drop_runs_maker(mir, ty, makers),
        MirStmt::Assign { rvalue, .. } => rvalue_runs_maker(rvalue, makers),
        // These only move bits or read values.
        MirStmt::Check { .. }
        | MirStmt::ListPush { .. }
        | MirStmt::ListInsert { .. }
        | MirStmt::ListReserve { .. }
        | MirStmt::Swap { .. }
        | MirStmt::AtomicStore { .. }
        | MirStmt::LoanStart { .. }
        | MirStmt::LoanEnd(_)
        | MirStmt::RefMakeMutEnd { .. }
        | MirStmt::LiveEnd { .. }
        | MirStmt::ContextPush { .. }
        | MirStmt::ContextPop { .. }
        | MirStmt::Print { .. }
        | MirStmt::RawWrite { .. } => false,
    }
}

/// Whether dropping a `ty` may run a function that makes raw pointers.
fn drop_runs_maker(mir: &MirModule, ty: &MirType, makers: &HashSet<usize>) -> bool {
    if holds_hidden_code(mir, ty, &mut HashSet::new()) {
        return true;
    }
    let mut drops = Vec::new();
    mir.push_drop_fns_in_type(ty, &mut drops, &HashSet::new());
    // A template does not show its drops, so what it runs is not known.
    drops
        .iter()
        .any(|f| makers.contains(&f.0) || mir.functions[f.0].is_generic_template)
}

/// Whether a `ty` holds a value whose code its type does not name, like a closure and
/// what it captured. `seen` stops at structs and enums that hold themselves.
fn holds_hidden_code(mir: &MirModule, ty: &MirType, seen: &mut HashSet<(bool, usize)>) -> bool {
    match ty {
        MirType::Fn { .. } | MirType::Cap(_) | MirType::TypeParam { .. } => true,
        MirType::Array { elem: inner, .. }
        | MirType::View { elem: inner }
        | MirType::List { elem: inner }
        | MirType::Ref { inner }
        | MirType::Weak { inner }
        | MirType::Atomic { inner }
        | MirType::Lock { inner }
        | MirType::Option(inner)
        | MirType::Ptr(inner)
        | MirType::ViewPtr { inner, .. } => holds_hidden_code(mir, inner, seen),
        MirType::Result { ok, err } => {
            holds_hidden_code(mir, ok, seen) || holds_hidden_code(mir, err, seen)
        }
        MirType::Struct(id) => {
            seen.insert((false, id.0))
                && mir
                    .structs
                    .get(id.0)
                    .is_some_and(|s| s.fields.iter().any(|f| holds_hidden_code(mir, &f.ty, seen)))
        }
        MirType::Enum(id) => {
            seen.insert((true, id.0))
                && mir.enums.get(id.0).is_some_and(|e| {
                    e.variants
                        .iter()
                        .flat_map(|v| &v.fields)
                        .any(|f| holds_hidden_code(mir, &f.ty, seen))
                })
        }
        MirType::Int(_)
        | MirType::Float(_)
        | MirType::Bool
        | MirType::String
        | MirType::Void
        | MirType::RawPtr(_)
        | MirType::RawMutPtr(_) => false,
    }
}

/// [`runs_maker`] for the right side of an assignment.
fn rvalue_runs_maker(rvalue: &Rvalue, makers: &HashSet<usize>) -> bool {
    match rvalue {
        Rvalue::MakeClosure { fn_id, .. } => makers.contains(&fn_id.0),
        // A streamed format calls the writer's own method.
        Rvalue::Format { kind, .. } => {
            matches!(kind, FormatKind::Writer { write_fn, .. } if makers.contains(&write_fn.0))
        }
        // Clones run custom `clone`. A failed allocation drops the value it was given.
        Rvalue::ValueClone { .. }
        | Rvalue::ValueTryClone { .. }
        | Rvalue::CloneIn { .. }
        | Rvalue::TryCloneIn { .. }
        | Rvalue::ListClone { .. }
        | Rvalue::ListTryClone { .. }
        | Rvalue::RefMakeMut { .. }
        | Rvalue::RefTryMakeMut { .. }
        | Rvalue::ListTryPush { .. }
        | Rvalue::ListTryInsert { .. }
        | Rvalue::RefTryNew { .. } => true,
        Rvalue::Use(_)
        | Rvalue::ConstFloat { .. }
        | Rvalue::Unary { .. }
        | Rvalue::Binary { .. }
        | Rvalue::Widen { .. }
        | Rvalue::Convert { .. }
        | Rvalue::IntFits { .. }
        | Rvalue::ArrayToView { .. }
        | Rvalue::Slice { .. }
        | Rvalue::Len { .. }
        | Rvalue::ArrayLit { .. }
        | Rvalue::ArrayZero { .. }
        | Rvalue::StructLit { .. }
        | Rvalue::EnumLit { .. }
        | Rvalue::OptionSome(_)
        | Rvalue::OptionNone
        | Rvalue::ResultOk(_)
        | Rvalue::ResultErr(_)
        | Rvalue::ReadTag(_)
        | Rvalue::ReadPayload { .. }
        | Rvalue::AddrOfPayload { .. }
        | Rvalue::ListToView { .. }
        | Rvalue::ReadString(_)
        | Rvalue::ListZero { .. }
        | Rvalue::ListLit { .. }
        | Rvalue::ListPop { .. }
        | Rvalue::Replace { .. }
        | Rvalue::ListTryReserve { .. }
        | Rvalue::RefNew { .. }
        | Rvalue::RefClone { .. }
        | Rvalue::RefGet { .. }
        | Rvalue::RefSame { .. }
        | Rvalue::ViewAddrOf { .. }
        | Rvalue::PtrSame { .. }
        | Rvalue::WeakNew { .. }
        | Rvalue::WeakUpgrade { .. }
        | Rvalue::WeakClone { .. }
        | Rvalue::AtomicNew { .. }
        | Rvalue::AtomicLoad { .. }
        | Rvalue::AtomicAdd { .. }
        | Rvalue::AtomicCompareExchange { .. }
        | Rvalue::LockNew { .. }
        | Rvalue::LockGet { .. }
        | Rvalue::LockReplace { .. }
        | Rvalue::StdIntrinsic { .. }
        | Rvalue::SizeOf(_)
        | Rvalue::AlignOf(_)
        | Rvalue::RawRead { .. }
        | Rvalue::RawSlice { .. }
        | Rvalue::PtrCast { .. } => false,
    }
}

/// Groups of locals that may share storage.
struct Groups(Vec<usize>);

impl Groups {
    fn root(&mut self, mut i: usize) -> usize {
        while self.0[i] != i {
            self.0[i] = self.0[self.0[i]];
            i = self.0[i];
        }
        i
    }

    fn join(&mut self, a: usize, b: usize) {
        let (a, b) = (self.root(a), self.root(b));
        self.0[a] = b;
    }
}

/// What the statements of one function say about its locals.
struct Sharing<'a> {
    mir: &'a MirModule,
    func: &'a MirFn,
    makers: &'a HashSet<usize>,
    groups: Groups,
    /// Locals whose storage, or what they point to, may now be behind a raw pointer.
    given_out: Vec<usize>,
}

impl Sharing<'_> {
    /// Whether a local can hold a pointer or a view.
    fn holds(&self, id: usize) -> bool {
        self.func.locals.get(id).is_some_and(|l| !is_scalar(&l.ty))
    }

    /// `value` is moved or copied into `place`.
    fn store(&mut self, place: &Place, value: &Operand) {
        let Some(dest) = local_of(place) else {
            return;
        };
        value.visit_locals(&mut |id| {
            if self.holds(id.0) {
                self.groups.join(dest, id.0);
            }
        });
    }

    fn assign(&mut self, stmt: &MirStmt, place: &Place, rvalue: &Rvalue) {
        let Some(dest) = local_of(place) else {
            return;
        };
        let mut sources = Vec::new();
        rvalue.visit_locals(&mut |id| sources.push(id.0));
        let addressed = match rvalue {
            Rvalue::ViewAddrOf { place, .. } | Rvalue::AddrOfPayload { place, .. } => {
                local_of(place)
            }
            _ => None,
        };
        for &source in &sources {
            if Some(source) == addressed || (!is_scalar(&place.ty) && self.holds(source)) {
                self.groups.join(dest, source);
            }
        }
        rvalue.visit_operands(|op| {
            if let Operand::AddrOf(p) = op
                && let Some(id) = local_of(p)
            {
                self.groups.join(dest, id);
            }
        });
        if makes_pointer(rvalue) {
            self.given_out.extend(sources);
        } else if runs_maker(self.mir, stmt, self.makers) {
            self.given_out.extend(sources);
            self.given_out.push(dest);
        }
    }

    /// A call may move what one argument holds into another, so they all share.
    fn call(&mut self, stmt: &MirStmt, dest: Option<&Place>, args: &[Operand]) {
        let mut shared = Vec::new();
        for arg in args {
            if let Operand::AddrOf(p) | Operand::Copy(p) | Operand::Move(p) = arg
                && (matches!(arg, Operand::AddrOf(_)) || !is_scalar(&p.ty))
            {
                shared.extend(local_of(p));
            }
        }
        // A closure can keep what it is given in what it captured.
        if let MirStmt::CallIndirect { callee, .. } = stmt {
            callee.visit_locals(&mut |id| shared.push(id.0));
        }
        for pair in shared.windows(2) {
            self.groups.join(pair[0], pair[1]);
        }
        let dest = dest.and_then(|d| Some((local_of(d)?, is_scalar(&d.ty))));
        // A result may be a view of an argument.
        if let Some((id, false)) = dest
            && let Some(&first) = shared.first()
        {
            self.groups.join(id, first);
        }
        if runs_maker(self.mir, stmt, self.makers) {
            self.given_out.extend(dest.map(|(id, _)| id));
            self.given_out.extend(shared);
        }
    }

    fn add(&mut self, stmt: &MirStmt) {
        match stmt {
            MirStmt::Assign { place, rvalue, .. } => self.assign(stmt, place, rvalue),
            MirStmt::Call { dest, args, .. }
            | MirStmt::CallIndirect { dest, args, .. }
            | MirStmt::ConceptCall { dest, args, .. } => self.call(stmt, dest.as_ref(), args),
            MirStmt::ListPush { place, value, .. }
            | MirStmt::ListInsert { place, value, .. }
            | MirStmt::AtomicStore { place, value, .. } => self.store(place, value),
            // The old value is dropped.
            MirStmt::LockSet { place, value, .. } => {
                self.store(place, value);
                if runs_maker(self.mir, stmt, self.makers) {
                    self.given_out.extend(local_of(place));
                }
            }
            MirStmt::Drop { place, .. }
            | MirStmt::ListClear { place, .. }
            | MirStmt::ListTruncate { place, .. } => {
                if runs_maker(self.mir, stmt, self.makers) {
                    self.given_out.extend(local_of(place));
                }
            }
            // Nothing is known about who reads raw memory.
            MirStmt::RawWrite { value, .. } => value.visit_locals(&mut |id| {
                if self.holds(id.0) {
                    self.given_out.push(id.0);
                }
            }),
            MirStmt::Swap { a, b, .. } => {
                if let (Some(a), Some(b)) = (local_of(a), local_of(b)) {
                    self.groups.join(a, b);
                }
            }
            MirStmt::Check { .. }
            | MirStmt::ListReserve { .. }
            | MirStmt::LoanStart { .. }
            | MirStmt::LoanEnd(_)
            | MirStmt::RefMakeMutEnd { .. }
            | MirStmt::LiveEnd { .. }
            | MirStmt::ContextPush { .. }
            | MirStmt::ContextPop { .. }
            | MirStmt::Print { .. } => {}
        }
    }

    /// The part of a template's drops that [`may_hide_drop`] stands for.
    fn add_hidden_drop(&mut self, stmt: &MirStmt) {
        if !may_hide_drop(self.func, stmt) {
            return;
        }
        match stmt {
            MirStmt::Assign { place, .. } => self.given_out.extend(local_of(place)),
            MirStmt::LiveEnd { local } => self.given_out.push(local.0),
            _ => {}
        }
    }
}

fn exposed_locals(mir: &MirModule, func: &MirFn, makers: &HashSet<usize>) -> BTreeSet<usize> {
    let mut sharing = Sharing {
        mir,
        func,
        makers,
        groups: Groups((0..func.locals.len()).collect()),
        given_out: Vec::new(),
    };
    for stmt in func.blocks.iter().flat_map(|b| &b.stmts) {
        sharing.add(stmt);
        if func.is_generic_template {
            sharing.add_hidden_drop(stmt);
        }
    }
    let Sharing {
        mut groups,
        given_out,
        ..
    } = sharing;
    let roots: HashSet<usize> = given_out.into_iter().map(|i| groups.root(i)).collect();
    let addressed = addressed_locals(func);
    (0..func.locals.len())
        .filter(|&i| roots.contains(&groups.root(i)))
        .filter(|&i| addressed.contains(&i) || !keeps_elements_elsewhere(&func.locals[i].ty))
        .collect()
}

/// A value that is only a pointer to its elements and their number. A pointer made from it
/// reaches the elements, never the number, unless the address of the local itself is taken.
fn keeps_elements_elsewhere(ty: &MirType) -> bool {
    matches!(
        ty,
        MirType::View { .. } | MirType::List { .. } | MirType::String
    )
}

/// The locals whose own storage something points to.
fn addressed_locals(func: &MirFn) -> HashSet<usize> {
    let mut addressed = HashSet::new();
    let mut add = |op: &Operand| {
        if let Operand::AddrOf(place) = op {
            addressed.extend(local_of(place));
        }
    };
    let mut pointed_at = Vec::new();
    for stmt in func.blocks.iter().flat_map(|b| &b.stmts) {
        match stmt {
            MirStmt::Assign { rvalue, .. } => {
                rvalue.visit_operands(&mut add);
                if let Rvalue::ViewAddrOf { place, .. } | Rvalue::AddrOfPayload { place, .. } =
                    rvalue.as_ref()
                {
                    pointed_at.extend(local_of(place));
                }
            }
            MirStmt::Call { args, .. }
            | MirStmt::CallIndirect { args, .. }
            | MirStmt::ConceptCall { args, .. } => args.iter().for_each(&mut add),
            MirStmt::ListPush { value, .. }
            | MirStmt::ListInsert { value, .. }
            | MirStmt::AtomicStore { value, .. }
            | MirStmt::LockSet { value, .. }
            | MirStmt::RawWrite { value, .. } => add(value),
            MirStmt::Check { .. }
            | MirStmt::ListReserve { .. }
            | MirStmt::ListClear { .. }
            | MirStmt::ListTruncate { .. }
            | MirStmt::Swap { .. }
            | MirStmt::LoanStart { .. }
            | MirStmt::LoanEnd(_)
            | MirStmt::RefMakeMutEnd { .. }
            | MirStmt::LiveEnd { .. }
            | MirStmt::Drop { .. }
            | MirStmt::ContextPush { .. }
            | MirStmt::ContextPop { .. }
            | MirStmt::Print { .. } => {}
        }
    }
    addressed.extend(pointed_at);
    addressed
}

/// Finds the exposed locals of every function.
#[must_use]
pub fn analyze(mir: &MirModule) -> MirExposure {
    let makers = pointer_makers(mir);
    if makers.is_empty() {
        return MirExposure::default();
    }
    let mut out = MirExposure {
        any: true,
        ..MirExposure::default()
    };
    for (i, func) in mir.functions.iter().enumerate() {
        if func.is_generic_template {
            out.templates.insert(i);
        }
        let locals = exposed_locals(mir, func, &makers);
        if !locals.is_empty() {
            out.locals.insert(i, locals);
        }
    }
    out
}
