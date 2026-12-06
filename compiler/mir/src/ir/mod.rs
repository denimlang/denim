//! Mid-level IR (MIR) data structures.

mod fmt;
mod stmt;
mod types;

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
