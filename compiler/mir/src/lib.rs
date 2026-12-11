//! Lowering to the mid-level IR (MIR).

pub mod ir;
pub mod lower;

pub use ir::{
    AssertOrigin, BasicBlock, BlockId, CallGraphEdges, CallScc, CheckFact, CheckKind, FormatKind,
    IndexContainer, LenContainer, LoanKind, MirCaptureInit, MirClosureCapture, MirConst,
    MirConstInit, MirDistinct, MirEnum, MirEnumVariant, MirField, MirFn, MirFnParamType, MirGlobal,
    MirLocal, MirLocalId, MirModule, MirPrintPart, MirSourceFile, MirStmt, MirStruct, MirTest,
    MirType, Operand, PayloadKind, Place, PlaceBase, Projection, Rvalue, Terminator,
    alloc_guard_flag, assign_guard_flag_stmt, build_call_graph, compute_call_sccs, compute_sccs,
    splice_guarded_self_check, splice_self_check,
};
pub use lower::{
    HoverProbeResult, LowerOptions, SingleFnLower, lower, lower_single_fn_with_probe,
    lower_with_options,
};
pub use proto_sema::{
    BinaryOp, CapKind, DistinctId, EnumId, FnId, FormatAlign, FormatRadix, FormatSpec, GlobalId,
    IntKind, ParamMode, Span, StdIntrinsic, TypeOwner, UnaryOp,
};

#[cfg(test)]
mod tests;
