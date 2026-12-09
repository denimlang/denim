//! Lowering to the mid-level IR (MIR).

pub mod ir;
pub mod lower;

pub use ir::{
    AssertOrigin, BasicBlock, BlockId, CheckFact, CheckKind, FormatKind, IndexContainer,
    LenContainer, LoanKind, MirCaptureInit, MirClosureCapture, MirConst, MirConstInit, MirDistinct,
    MirEnum, MirEnumVariant, MirField, MirFn, MirFnParamType, MirGlobal, MirLocal, MirLocalId,
    MirModule, MirPrintPart, MirSourceFile, MirStmt, MirStruct, MirTest, MirType, Operand,
    PayloadKind, Place, PlaceBase, Projection, Rvalue, Terminator,
};
pub use lower::{LowerOptions, lower, lower_with_options};
pub use proto_sema::{
    BinaryOp, CapKind, DistinctId, EnumId, FnId, GlobalId, ParamMode, Span, StdIntrinsic,
    TypeOwner, UnaryOp,
};

#[cfg(test)]
mod tests;
