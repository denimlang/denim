//! Mid-level IR (MIR) data structures.

mod call_graph;
mod fmt;
mod specialize;
mod stmt;
mod types;
mod unused_std;
mod walk;

pub use call_graph::{CallGraphEdges, CallScc, build_call_graph, compute_call_sccs, compute_sccs};
pub use specialize::{
    TemplateCheckKey, collect_template_check_keys, int_bound_type_params, int_kind_specializations,
    specialize_fn_for_int_kinds,
};
pub use stmt::{
    AssertOrigin, CheckFact, CheckKind, FormatKind, IndexContainer, LenContainer, LoanKind,
    MirCaptureInit, MirPrintPart, MirStmt, Operand, PayloadKind, Place, PlaceBase, Projection,
    Rvalue, Terminator,
};
pub use types::{
    BasicBlock, BlockId, MirCBindings, MirCCall, MirClosureCapture, MirConst, MirConstInit,
    MirDistinct, MirElemBoundSpec, MirElemRule, MirElemRuleSpec, MirEntryFact, MirEnum,
    MirEnumVariant, MirExtern, MirFactAtom, MirField, MirFn, MirFnParamType, MirGlobal,
    MirInstantiation, MirLocal, MirLocalId, MirModule, MirRuleBound, MirRuleCmpOp, MirSourceFile,
    MirStruct, MirStructBound, MirStructRule, MirTest, MirType, MirUnsafeSite, MirUnsafeSiteKind,
    holds_cell,
};
