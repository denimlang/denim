//! What one function does itself, before anything it calls is looked at.

use denim_sema::{StdCLib, StdIntrinsic, c_function_caps, intrinsic_caps};

use super::{Allocation, Effect, FnEffects, Trap, Unknown};
use crate::ir::{
    AssertOrigin, CheckFact, CheckKind, FormatKind, MirExtern, MirFn, MirModule, MirStmt, Operand,
    Rvalue,
};
use crate::lower::recursion::calls::KnownValues;

/// The C functions std calls that hand out memory of their own.
const STD_C_ALLOCATORS: [&str; 7] = [
    "malloc",
    "realloc",
    "realpath",
    "CommandLineToArgvW",
    "GetEnvironmentStringsW",
    "dfs_opendir",
    "dfs_find_first",
];

pub(super) fn of_function(module: &MirModule, func: &MirFn, in_std: bool) -> FnEffects {
    let mut out = FnEffects::default();
    let external = module
        .c_bindings
        .externs
        .iter()
        .find(|e| e.fn_id == func.id);
    if let Some(external) = external {
        add_c_function(external, &mut out);
        return out;
    }
    add_std_by_name(func, &mut out);
    if func.blocks.is_empty() {
        out.add(Effect::Unknown(Unknown::NoBody));
        return out;
    }
    let made_here = KnownValues::made_here(func);
    for stmt in func.blocks.iter().flat_map(|b| &b.stmts) {
        if let MirStmt::CallIndirect { callee, .. } = stmt
            && !made_here.holds(callee)
        {
            out.add(Effect::Unknown(Unknown::FunctionValue));
        }
        add_statement(stmt, &mut out);
    }
    if !in_std && uses_raw_memory(module, func) {
        out.add(Effect::Traps(Trap::RawMemory));
    }
    out
}

/// std's C functions were reviewed with the compiler; a program's own are taken at their
/// `caps` line and may do anything else C can.
fn add_c_function(external: &MirExtern, out: &mut FnEffects) {
    out.add_caps(c_function_caps(external.caps.as_deref()));
    if StdCLib::from_name(&external.pkg).is_none() {
        let name = format!("{}.{}", external.shown, external.c_name);
        out.add(Effect::Allocates(Allocation::C(name.clone())));
        out.add(Effect::Traps(Trap::C(name)));
    } else if external.c_name == "abort" {
        out.add(Effect::Traps(Trap::Abort));
    } else if STD_C_ALLOCATORS.contains(&external.c_name.as_str()) {
        out.add(Effect::Allocates(Allocation::Std("memory from C")));
    }
}

fn add_std_by_name(func: &MirFn, out: &mut FnEffects) {
    if !func.is_std {
        return;
    }
    let (pkg, is_method) = (func.pkg.as_deref(), func.owner.is_some());
    out.add_caps(denim_sema::std_caps_by_name(pkg, is_method, &func.name));
    if let Some(label) = denim_sema::std_by_name_allocation(pkg, is_method, &func.name) {
        out.add(Effect::Allocates(Allocation::Std(label)));
    }
}

fn uses_raw_memory(module: &MirModule, func: &MirFn) -> bool {
    let in_unsafe = module.own_unsafe_sites().any(|site| {
        let (a, b) = (site.span, func.span);
        (a.start <= b.start && b.end <= a.end) || (b.start <= a.start && a.end <= b.end)
    });
    in_unsafe
        || func.blocks.iter().flat_map(|b| &b.stmts).any(|stmt| {
            matches!(stmt, MirStmt::RawWrite { .. })
                || matches!(stmt, MirStmt::Assign { rvalue, .. }
                    if matches!(**rvalue, Rvalue::RawRead { .. } | Rvalue::RawSlice { .. }))
        })
}

/// An allocation that ends the program when there is no memory.
fn allocates_or_stops(out: &mut FnEffects, allocation: Allocation) {
    out.add(Effect::Allocates(allocation));
    out.add(Effect::Traps(Trap::OutOfMemory));
}

fn may_be_negative(length: &Operand) -> bool {
    !matches!(length, Operand::ConstInt(n, _) if *n >= 0)
}

fn add_statement(stmt: &MirStmt, out: &mut FnEffects) {
    match stmt {
        MirStmt::Check {
            kind,
            fact,
            certified: false,
            ..
        } => add_check(*kind, fact, out),
        MirStmt::Assign { rvalue, .. } => add_rvalue(rvalue, out),
        MirStmt::ListPush { .. } | MirStmt::ListInsert { .. } => {
            allocates_or_stops(out, Allocation::ListGrowth);
        }
        MirStmt::ListReserve { cap, .. } => {
            allocates_or_stops(out, Allocation::ListGrowth);
            if may_be_negative(cap) {
                out.add(Effect::Traps(Trap::NegativeLength));
            }
        }
        MirStmt::ListTruncate { new_len, .. } if may_be_negative(new_len) => {
            out.add(Effect::Traps(Trap::NegativeLength));
        }
        MirStmt::ConceptCall { .. } => out.add(Effect::Unknown(Unknown::Generic)),
        _ => {}
    }
}

/// A check the certifier did not prove stays in the program. `test assert` does not.
fn add_check(kind: CheckKind, fact: &CheckFact, out: &mut FnEffects) {
    let entry_assume = matches!(
        fact,
        CheckFact::Assert {
            origin: AssertOrigin::EntryAssume,
            ..
        }
    );
    if entry_assume {
        return;
    }
    let trap = match kind {
        CheckKind::Overflow => Trap::Overflow,
        CheckKind::Bounds => Trap::Bounds,
        CheckKind::DivZero => Trap::DivisionByZero,
        CheckKind::ShiftRange => Trap::ShiftCount,
        CheckKind::ConvRange => Trap::Conversion,
        CheckKind::Panic => Trap::Panic,
        CheckKind::Assert => Trap::Assert,
        CheckKind::BorrowDistinct => Trap::Overlap,
        CheckKind::StackDepth => Trap::Stack,
        CheckKind::TestAssert => return,
    };
    out.add(Effect::Traps(trap));
}

fn add_rvalue(rvalue: &Rvalue, out: &mut FnEffects) {
    match rvalue {
        Rvalue::ListLit { elems, .. } if !elems.is_empty() => {
            allocates_or_stops(out, Allocation::ListLiteral);
        }
        Rvalue::RefNew { .. } => allocates_or_stops(out, Allocation::Ref),
        Rvalue::RefTryNew { .. } => out.add(Effect::Allocates(Allocation::Ref)),
        Rvalue::ListClone { .. }
        | Rvalue::ValueClone { .. }
        | Rvalue::CloneIn { .. }
        | Rvalue::RefMakeMut { .. } => allocates_or_stops(out, Allocation::Clone),
        Rvalue::ListTryClone { .. }
        | Rvalue::ValueTryClone { .. }
        | Rvalue::TryCloneIn { .. }
        | Rvalue::RefTryMakeMut { .. } => out.add(Effect::Allocates(Allocation::Clone)),
        Rvalue::ListTryPush { .. } | Rvalue::ListTryInsert { .. } => {
            out.add(Effect::Allocates(Allocation::ListGrowth));
        }
        Rvalue::ListTryReserve { cap, .. } => {
            out.add(Effect::Allocates(Allocation::ListGrowth));
            if may_be_negative(cap) {
                out.add(Effect::Traps(Trap::NegativeLength));
            }
        }
        Rvalue::MakeClosure {
            is_own: true,
            captures,
            ..
        } if !captures.is_empty() => allocates_or_stops(out, Allocation::OwnClosure),
        Rvalue::Format {
            kind: FormatKind::String,
            ..
        } => allocates_or_stops(out, Allocation::StringFormat),
        Rvalue::StdIntrinsic { kind, args, .. } => add_intrinsic(*kind, args, out),
        _ => {}
    }
}

fn add_intrinsic(kind: StdIntrinsic, args: &[Operand], out: &mut FnEffects) {
    out.add_caps(intrinsic_caps(kind));
    match kind {
        // Operations 2 and 3 give memory back and 4 is `mem.oom`; any other asks for it,
        // and gives `None` when there is none.
        StdIntrinsic::AllocThrough => match args.get(1) {
            Some(Operand::ConstInt(2 | 3, _)) => {}
            Some(Operand::ConstInt(4, _)) => out.add(Effect::Traps(Trap::OutOfMemory)),
            _ => out.add(Effect::Allocates(Allocation::Raw)),
        },
        StdIntrinsic::FmtWriterWriteStr
        | StdIntrinsic::FmtWriterWriteBytes
        | StdIntrinsic::FmtWriterWriteByte => allocates_or_stops(out, Allocation::Writer),
        StdIntrinsic::SimDiskNew | StdIntrinsic::SimDiskAdd => {
            allocates_or_stops(out, Allocation::Std("`sim` disk"));
        }
        _ => {}
    }
}
