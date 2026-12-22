//! Finds which functions used as values may keep what they are given, so a call through a `fn` value can be checked.

use std::collections::BTreeSet;

use denim_mir::{
    MirFn, MirFnParamType, MirModule, MirStmt, MirType, Operand, ParamMode, Rvalue, Terminator,
};

use super::origin::{Origin, strip_ptr};
use super::summary::FnEscapeSummary;

#[derive(Debug, Clone, PartialEq)]
struct Signature {
    params: Vec<MirFnParamType>,
    ret: MirType,
    is_generic: bool,
}

impl Signature {
    fn of_fn(func: &MirFn) -> Self {
        let params = func
            .params
            .iter()
            .zip(&func.param_modes)
            .map(|(id, &mode)| MirFnParamType {
                mode,
                ty: strip_ptr(&func.locals[id.0].ty).clone(),
            })
            .collect();
        Self::new(params, func.return_type.clone(), func.is_generic_template)
    }

    fn new(params: Vec<MirFnParamType>, ret: MirType, in_template: bool) -> Self {
        let is_generic = in_template
            || ret.contains_type_param()
            || params.iter().any(|p| p.ty.contains_type_param());
        Self {
            params,
            ret,
            is_generic,
        }
    }

    fn could_be(&self, other: &Self) -> bool {
        if self.is_generic || other.is_generic {
            return self.params.len() == other.params.len();
        }
        self.params == other.params && self.ret == other.ret
    }
}

#[derive(Debug, Default)]
pub(crate) struct KeepingFns {
    signatures: Vec<Signature>,
}

impl KeepingFns {
    pub(super) fn may_call(&self, caller: &MirFn, callee: &Operand) -> bool {
        let (Operand::Copy(p) | Operand::Move(p) | Operand::AddrOf(p)) = callee else {
            return true;
        };
        let MirType::Fn { params, ret, .. } = strip_ptr(&p.ty) else {
            return true;
        };
        let called = Signature::new(params.clone(), (**ret).clone(), caller.is_generic_template);
        self.signatures.iter().any(|s| s.could_be(&called))
    }

    pub(super) fn add_from(
        &mut self,
        mir: &MirModule,
        stored: &BTreeSet<usize>,
        summaries: &[FnEscapeSummary],
    ) -> bool {
        let before = self.signatures.len();
        for &fid in stored {
            let func = &mir.functions[fid];
            let sig = Signature::of_fn(func);
            if may_keep(func, &summaries[fid]) && !self.signatures.contains(&sig) {
                self.signatures.push(sig);
            }
        }
        self.signatures.len() > before
    }
}

fn may_keep(func: &MirFn, summary: &FnEscapeSummary) -> bool {
    let writes = |o: &Origin| *o != Origin::empty();
    let writes_through_read_param = summary
        .mut_write_origins
        .iter()
        .zip(&func.param_modes)
        .any(|(o, &mode)| mode != ParamMode::Mut && writes(o));
    writes(&summary.shared_write_origin)
        || writes_through_read_param
        || summary.capture_write_origins.iter().any(writes)
        || summary.fn_invoke_origins.iter().any(Option::is_some)
        || summary
            .capture_fn_invoke_origins
            .iter()
            .any(Option::is_some)
}

pub(super) fn fns_used_as_values(mir: &MirModule) -> BTreeSet<usize> {
    let mut found = BTreeSet::new();
    for func in &mir.functions {
        for block in &func.blocks {
            for stmt in &block.stmts {
                visit_stmt(stmt, &mut found);
            }
            if let Terminator::Return(Some(op)) = &block.terminator {
                add_fn_ref(op, &mut found);
            }
        }
    }
    found
}

fn add_fn_ref(op: &Operand, found: &mut BTreeSet<usize>) {
    if let Operand::FnRef(fid) = op {
        found.insert(fid.0);
    }
}

fn visit_stmt(stmt: &MirStmt, found: &mut BTreeSet<usize>) {
    match stmt {
        MirStmt::Call { args, .. }
        | MirStmt::CallIndirect { args, .. }
        | MirStmt::ConceptCall { args, .. } => args.iter().for_each(|a| add_fn_ref(a, found)),
        MirStmt::ListPush { value, .. }
        | MirStmt::ListInsert { value, .. }
        | MirStmt::RawWrite { value, .. }
        | MirStmt::LockSet { value, .. } => add_fn_ref(value, found),
        MirStmt::Assign { rvalue, .. } => {
            if let Rvalue::MakeClosure { fn_id, .. } = rvalue.as_ref() {
                found.insert(fn_id.0);
            }
            rvalue.visit_operands(|op| add_fn_ref(op, found));
        }
        _ => {}
    }
}
