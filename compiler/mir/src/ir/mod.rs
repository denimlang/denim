//! Mid-level IR (MIR) data structures.

mod call_graph;
mod fmt;
mod splice;
mod stmt;
mod types;
mod walk;

pub use call_graph::{CallGraphEdges, CallScc, build_call_graph, compute_call_sccs, compute_sccs};
pub use splice::{
    alloc_guard_flag, assign_guard_flag_stmt, splice_guarded_self_check, splice_self_check,
};
pub use stmt::{
    AssertOrigin, CheckFact, CheckKind, FormatKind, IndexContainer, LenContainer, LoanKind,
    MirCaptureInit, MirPrintPart, MirStmt, Operand, PayloadKind, Place, PlaceBase, Projection,
    Rvalue, Terminator,
};
pub use types::{
    BasicBlock, BlockId, MirClosureCapture, MirConst, MirConstInit, MirDistinct, MirEnum,
    MirEnumVariant, MirField, MirFn, MirFnParamType, MirGlobal, MirLocal, MirLocalId, MirModule,
    MirSourceFile, MirStruct, MirTest, MirType,
};
