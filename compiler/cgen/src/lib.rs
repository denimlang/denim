//! C11 emission: builds a safe C syntax tree and prints it.

pub mod c_ast;
pub mod emit;
pub mod print;

use proto_mir::MirModule;

pub use c_ast::CFile;
pub use emit::build_c_file;
pub use print::print_c_file;

/// Exit status used by `proto_rt_trap` for every trap, `panic`, and plain out-of-memory stop.
pub const TRAP_EXIT_CODE: u8 = 70;

/// Emits C11 source code from a lowered `MirModule`.
#[must_use]
pub fn emit_c(mir: &MirModule) -> String {
    let c_file = build_c_file(mir);
    print_c_file(&c_file)
}

#[cfg(test)]
mod tests;
