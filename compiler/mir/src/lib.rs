//! Lowering to the mid-level IR (MIR).

pub mod ir;
pub mod lower;

pub use ir::{
    BasicBlock, BlockId, CheckFact, CheckKind, IndexContainer, LenContainer, MirConst,
    MirConstInit, MirField, MirFn, MirLocal, MirLocalId, MirModule, MirPrintPart, MirStmt,
    MirStruct, MirType, Operand, Place, PlaceBase, Projection, Rvalue, Terminator,
};
pub use lower::lower;
pub use proto_sema::{BinaryOp, Span, UnaryOp};

#[cfg(test)]
mod tests;
