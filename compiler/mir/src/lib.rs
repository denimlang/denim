//! Lowering to the mid-level IR (MIR).

pub mod ir;
pub mod lower;

pub use ir::{
    BasicBlock, BlockId, CheckFact, CheckKind, IndexContainer, LenContainer, MirConst,
    MirConstInit, MirEnum, MirEnumVariant, MirField, MirFn, MirLocal, MirLocalId, MirModule,
    MirPrintPart, MirStmt, MirStruct, MirType, Operand, PayloadKind, Place, PlaceBase, Projection,
    Rvalue, Terminator,
};
pub use lower::lower;
pub use proto_sema::{BinaryOp, EnumId, Span, TypeOwner, UnaryOp};

#[cfg(test)]
mod tests;
