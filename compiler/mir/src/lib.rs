//! Lowering to the mid-level IR (MIR).

pub mod effects;
pub mod exposure;
pub mod ir;
pub mod lower;

pub use denim_sema::{
    BinaryOp, CapKind, DistinctId, EnumId, FloatKind, FnId, FormatAlign, FormatRadix, FormatSpec,
    GlobalId, IntKind, ParamMode, Span, StdIntrinsic, StructId, TypeOwner, UnaryOp,
};
pub use effects::{Allocation, Effect, FnEffects, Trap, Unknown, function_effects};
pub use exposure::MirExposure;
pub use ir::{
    AssertOrigin, BasicBlock, BlockId, CallGraphEdges, CallScc, CheckFact, CheckKind, FormatKind,
    IndexContainer, LenContainer, LoanKind, MirCBindings, MirCCall, MirCaptureInit,
    MirClosureCapture, MirConst, MirConstInit, MirDistinct, MirElemBoundSpec, MirElemRule,
    MirElemRuleSpec, MirEntryFact, MirEnum, MirEnumVariant, MirExtern, MirFactAtom, MirField,
    MirFn, MirFnParamType, MirGlobal, MirInstantiation, MirLocal, MirLocalId, MirModule,
    MirPrintPart, MirRuleBound, MirRuleCmpOp, MirSourceFile, MirStmt, MirStruct, MirStructBound,
    MirStructRule, MirTest, MirType, MirUnsafeSite, MirUnsafeSiteKind, Operand, PayloadKind, Place,
    PlaceBase, Projection, Rvalue, TemplateCheckKey, Terminator, build_call_graph,
    collect_template_check_keys, compute_call_sccs, compute_sccs, int_bound_type_params,
    int_kind_specializations, specialize_fn_for_int_kinds,
};
pub use lower::{
    HoverProbeResult, LowerOptions, SingleFnLower, lower, lower_single_fn_with_probe,
    lower_with_options, stack_needs, unproved_std_recursion,
};

#[cfg(test)]
mod tests;
