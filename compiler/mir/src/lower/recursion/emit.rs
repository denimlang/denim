//! Writes the termination checks into the functions: ghost locals and asserts, as a `for`
//! loop gets them, which the prover proves and `certify` verifies before they are erased.

use std::collections::{BTreeMap, HashMap};

use denim_sema::{BinaryOp, IntKind, ParamMode};

use crate::Span;
use crate::ir::{
    AssertOrigin, CheckFact, CheckKind, MirFn, MirLocal, MirLocalId, MirModule, MirPrintPart,
    MirStmt, MirType, Operand, Place, Rvalue,
};

use super::calls::{Call, CallKind};
use super::measure::{Bound, Measure, MeasuredCall, Measures};
use super::quantity::Quantity;

pub(super) const NO_MEASURE: &str =
    "recursive call may not end: no measure found that gets smaller on every call";
pub(super) const THROUGH_A_VALUE: &str = "recursive call may not end: a cycle through a function value or a `drop` cannot be proved to end";

struct Refusal {
    caller: usize,
    block: usize,
    stmt: usize,
    span: Span,
    line: u32,
    message: &'static str,
}

/// What to add; nothing changes until `apply`, so that planning reads an unchanged module.
#[derive(Default)]
pub(super) struct Plan {
    refusals: Vec<Refusal>,
    measured: Vec<Vec<Planned>>,
    entries: BTreeMap<usize, (Measure, IntKind)>,
}

/// The measure of a function as it was on entry. A gap keeps both ends, since their
/// difference is only known to fit at the calls, after the function's own tests.
#[derive(Clone)]
struct Saved {
    value: Operand,
    bound: Option<Operand>,
    minus: Option<Operand>,
}

struct Planned {
    caller: usize,
    block: usize,
    stmt: usize,
    span: Span,
    line: u32,
    args: Vec<Operand>,
    callee_measure: Measure,
    must_move: bool,
}

impl Plan {
    pub(super) fn refuse(&mut self, call: &Call, message: &'static str) {
        self.refusals.push(Refusal {
            caller: call.caller,
            block: call.block,
            stmt: call.stmt,
            span: call.span,
            line: call.line,
            message,
        });
    }

    pub(super) fn measure(&mut self, measures: Measures<'_>) {
        let kind = measures.kind;
        let mut planned = Vec::new();
        for MeasuredCall { call, must_move } in measures.calls {
            let CallKind::Direct(args) = &call.kind else {
                continue;
            };
            planned.push(Planned {
                caller: call.caller,
                block: call.block,
                stmt: call.stmt,
                span: call.span,
                line: call.line,
                args: args.clone(),
                callee_measure: measures.of[&call.callee].clone(),
                must_move,
            });
        }
        for (func, measure) in measures.of {
            self.entries.insert(func, (measure, kind));
        }
        self.measured.push(planned);
    }

    pub(super) fn apply(self, module: &mut MirModule) {
        let names: HashMap<usize, String> = self
            .entries
            .iter()
            .map(|(&f, (m, _))| (f, measure_name(module, f, m)))
            .collect();
        let mut added = Added::new();
        for r in &self.refusals {
            let func = &mut module.functions[r.caller];
            let mut ghosts = Ghosts {
                func,
                span: r.span,
                line: r.line,
                out: added.entry((r.caller, r.block, r.stmt)).or_default(),
            };
            ghosts.refuse(r.message);
        }
        // The values on entry, which every call of the function is compared with.
        let mut saved = HashMap::new();
        for (&func, (measure, kind)) in &self.entries {
            let f = &mut module.functions[func];
            let entry = save_entry(f, measure, *kind, &names[&func], &mut added, func);
            saved.insert(func, entry);
        }
        for planned in self.measured.iter().flatten() {
            let (_, kind) = &self.entries[&planned.caller];
            let func = &mut module.functions[planned.caller];
            let mut ghosts = Ghosts {
                func,
                span: planned.span,
                line: planned.line,
                out: added
                    .entry((planned.caller, planned.block, planned.stmt))
                    .or_default(),
            };
            let entry = saved[&planned.caller].clone();
            check_call(&mut ghosts, planned, entry, *kind, &names[&planned.caller]);
        }
        // From the last statement to the first, so that earlier indices stay right.
        for ((func, block, stmt), stmts) in added.into_iter().rev() {
            let target = &mut module.functions[func].blocks[block].stmts;
            let at = stmt.min(target.len());
            target.splice(at..at, stmts);
        }
    }
}

/// The statements to insert, keyed by function, block and the statement they go before.
type Added = BTreeMap<(usize, usize, usize), Vec<MirStmt>>;

fn measure_name(module: &MirModule, func: usize, measure: &Measure) -> String {
    let f = &module.functions[func];
    let name = measure.quantity.name(module, f);
    match &measure.minus {
        Some(lo) => format!("{name} - {}", lo.name(module, f)),
        None => name,
    }
}

fn save_entry(
    f: &mut MirFn,
    measure: &Measure,
    kind: IntKind,
    name: &str,
    added: &mut Added,
    func: usize,
) -> Saved {
    let (span, line) = (f.span, f.decl_line);
    let own = |q: &Quantity, f: &MirFn| Read::Place(q.clone(), q.own_object(f));
    let value = own(&measure.quantity, f);
    let bound = measure.bound.as_ref().map(|b| match b {
        Bound::Const(v, k) => Read::Const(*v, *k),
        Bound::Quantity(q) => own(q, f),
    });
    let minus = measure.minus.as_ref().map(|q| own(q, f));
    let mut ghosts = Ghosts {
        func: f,
        span,
        line,
        out: added.entry((func, 0, 0)).or_default(),
    };
    Saved {
        value: ghosts.read(value, kind, name),
        bound: bound.map(|b| ghosts.read(b, kind, "bound")),
        minus: minus.map(|m| ghosts.read(m, kind, name)),
    }
}

/// The checks that go before one recursive call.
fn check_call(ghosts: &mut Ghosts<'_>, planned: &Planned, entry: Saved, kind: IntKind, name: &str) {
    let measure = &planned.callee_measure;
    let next = passed(&measure.quantity, &planned.args);
    let next_bound = measure.bound.as_ref().map(|b| match b {
        Bound::Const(v, k) => Some(Read::Const(*v, *k)),
        Bound::Quantity(q) => passed(q, &planned.args),
    });
    let next_minus = measure.minus.as_ref().map(|q| passed(q, &planned.args));
    let Some(next) = next else {
        ghosts.refuse(NO_MEASURE);
        return;
    };
    let next = ghosts.read(next, kind, name);
    let saved = entry.value;
    let step = Step {
        name,
        kind,
        saved,
        next,
        must_move: planned.must_move,
    };
    match (entry.minus, next_minus) {
        (Some(saved_lo), Some(Some(next_lo))) => {
            let next_lo = ghosts.read(next_lo, kind, name);
            ghosts.narrows(step, saved_lo, next_lo);
            return;
        }
        (None, None) => {}
        _ => {
            ghosts.refuse(NO_MEASURE);
            return;
        }
    }
    match (entry.bound, next_bound) {
        (Some(saved_bound), Some(Some(next_bound))) => {
            let next_bound = ghosts.read(next_bound, kind, "bound");
            ghosts.grows(step, saved_bound, next_bound);
        }
        (None, None) => ghosts.shrinks(step),
        _ => ghosts.refuse(NO_MEASURE),
    }
}

/// A number to copy into a ghost local.
enum Read {
    Const(i128, IntKind),
    Place(Quantity, Place),
}

fn passed(q: &Quantity, args: &[Operand]) -> Option<Read> {
    if let Some(Operand::ConstInt(v, k)) = args.get(q.param)
        && q.field.is_none()
        && q.len.is_none()
    {
        return Some(Read::Const(*v, *k));
    }
    Some(Read::Place(q.clone(), q.passed_object(args)?))
}

struct Step<'a> {
    name: &'a str,
    kind: IntKind,
    saved: Operand,
    next: Operand,
    must_move: bool,
}

struct Ghosts<'a> {
    func: &'a mut MirFn,
    span: Span,
    line: u32,
    out: &'a mut Vec<MirStmt>,
}

impl Ghosts<'_> {
    fn assign(&mut self, ty: MirType, name: &str, rvalue: Rvalue) -> Operand {
        let id = MirLocalId(self.func.locals.len());
        self.func.locals.push(MirLocal {
            id,
            name: format!("_rm{}", id.0),
            ty: ty.clone(),
            is_param: false,
            is_temp: true,
            is_mut: false,
            mode: ParamMode::Read,
            is_ghost: true,
            is_with_loan: false,
            is_borrowed: false,
            decl_depth: 1,
            source_expr: Some(name.to_string()),
            elem_rule: None,
            decl_span: Span::new(0, 0),
            decl_line: 0,
        });
        let place = Place::local(id, ty);
        self.out.push(MirStmt::Assign {
            place: place.clone(),
            rvalue: Box::new(rvalue),
            span: self.span,
            line: self.line,
        });
        Operand::Copy(place)
    }

    fn read(&mut self, read: Read, kind: IntKind, name: &str) -> Operand {
        let rvalue = match read {
            Read::Const(v, k) => Rvalue::Use(Operand::ConstInt(v, k)),
            Read::Place(q, object) => {
                let place = q.place(object);
                match q.len {
                    Some(container) => Rvalue::Len { place, container },
                    None => Rvalue::Use(Operand::Copy(place)),
                }
            }
        };
        self.assign(MirType::Int(kind), name, rvalue)
    }

    fn compare(
        &mut self,
        op: BinaryOp,
        lhs: Operand,
        rhs: Operand,
        kind: IntKind,
        name: String,
    ) -> Operand {
        let rvalue = Rvalue::Binary {
            op,
            lhs,
            rhs,
            operand_ty: MirType::Int(kind),
            result_ty: MirType::Bool,
        };
        self.assign(MirType::Bool, &name, rvalue)
    }

    /// A check that can never be proved.
    fn refuse(&mut self, message: &str) {
        let never = self.assign(
            MirType::Bool,
            "recursion",
            Rvalue::Use(Operand::ConstBool(false)),
        );
        self.check(never, message.to_string());
    }

    fn check(&mut self, cond: Operand, message: String) {
        let fact = CheckFact::Assert {
            cond,
            message: vec![MirPrintPart::Literal(message)],
            is_test: false,
            origin: AssertOrigin::LoopTermination {
                arm_span: None,
                recursive_call: true,
            },
            walks_list: false,
        };
        self.out.push(MirStmt::Check {
            kind: CheckKind::Assert,
            span: self.span,
            line: self.line,
            fact: Box::new(fact),
            proved: false,
            certified: false,
            check_id: 0,
            template_check_idx: None,
        });
    }

    fn shrinks(&mut self, step: Step<'_>) {
        let Step {
            name,
            kind,
            saved,
            next,
            must_move,
        } = step;
        // Only a call that must move is counted, so only there must the count stay above 0.
        if must_move {
            let zero = Operand::ConstInt(0, kind);
            let above = self.compare(
                BinaryOp::GtEq,
                saved.clone(),
                zero,
                kind,
                format!("{name} >= 0"),
            );
            self.check(
                above,
                format!("recursive call may not end: `{name}` could go below 0"),
            );
        }
        let (op, sym) = if must_move {
            (BinaryOp::Lt, "<")
        } else {
            (BinaryOp::LtEq, "<=")
        };
        let smaller = self.compare(op, next, saved, kind, format!("{name}_next {sym} {name}"));
        self.check(
            smaller,
            format!("recursive call may not end: `{name}` does not get smaller on every call"),
        );
    }

    fn grows(&mut self, step: Step<'_>, saved_bound: Operand, next_bound: Operand) {
        let Step {
            name,
            kind,
            saved,
            next,
            must_move,
        } = step;
        if must_move {
            let below = self.compare(
                BinaryOp::LtEq,
                saved.clone(),
                saved_bound.clone(),
                kind,
                format!("{name} <= bound"),
            );
            self.check(
                below,
                format!("recursive call may not end: `{name}` has no upper bound"),
            );
        }
        let fixed = self.compare(
            BinaryOp::LtEq,
            next_bound,
            saved_bound,
            kind,
            format!("bound of {name} must not grow"),
        );
        self.check(
            fixed,
            format!("recursive call may not end: the bound of `{name}` grows"),
        );
        let (op, sym) = if must_move {
            (BinaryOp::Gt, ">")
        } else {
            (BinaryOp::GtEq, ">=")
        };
        let larger = self.compare(op, next, saved, kind, format!("{name}_next {sym} {name}"));
        self.check(
            larger,
            format!("recursive call may not end: `{name}` does not get larger on every call"),
        );
    }

    /// The gap `hi - lo`, shown to shrink without computing it, so nothing can overflow: the
    /// callee's `lo..hi` lies inside the caller's and is not all of it. `step` is about `hi`.
    fn narrows(&mut self, step: Step<'_>, saved_lo: Operand, next_lo: Operand) {
        let Step {
            name,
            kind,
            saved: saved_hi,
            next: next_hi,
            must_move,
        } = step;
        let fail =
            format!("recursive call may not end: `{name}` does not get smaller on every call");
        if must_move {
            let above = self.compare(
                BinaryOp::LtEq,
                saved_lo.clone(),
                saved_hi.clone(),
                kind,
                format!("{name} >= 0"),
            );
            self.check(
                above,
                format!("recursive call may not end: `{name}` could go below 0"),
            );
        }
        let lo_kept = self.compare(
            BinaryOp::GtEq,
            next_lo.clone(),
            saved_lo.clone(),
            kind,
            "lower end must not go down".to_string(),
        );
        self.check(lo_kept, fail.clone());
        let hi_kept = self.compare(
            BinaryOp::LtEq,
            next_hi.clone(),
            saved_hi.clone(),
            kind,
            "upper end must not go up".to_string(),
        );
        self.check(hi_kept, fail.clone());
        if !must_move {
            return;
        }
        let lo_moved = self.compare(
            BinaryOp::Gt,
            next_lo,
            saved_lo,
            kind,
            "lower end moved".to_string(),
        );
        let hi_moved = self.compare(
            BinaryOp::Lt,
            next_hi,
            saved_hi,
            kind,
            "upper end moved".to_string(),
        );
        let either = self.assign(
            MirType::Bool,
            &format!("{name} shrinks"),
            Rvalue::Binary {
                op: BinaryOp::Or,
                lhs: lo_moved,
                rhs: hi_moved,
                operand_ty: MirType::Bool,
                result_ty: MirType::Bool,
            },
        );
        self.check(either, fail);
    }
}
