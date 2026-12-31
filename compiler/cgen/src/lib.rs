//! C11 emission: builds a safe C syntax tree and prints it.

pub mod c_ast;
mod c_expr;
pub mod emit;
mod llvm;
pub mod print;

use denim_mir::MirModule;

pub use c_ast::CFile;
pub use emit::{
    SHIM_RESULT_DROPPED, SHIM_VOID_POINTER, SHIM_WRONG_RESULT, ShimFile, ShimHeaders, build_c_file,
    build_shim_files, fn_c_names, is_fn_symbol, without_fn_prefix,
};
pub use llvm::LlvmProgram;
pub use print::print_c_file;

/// Exit status used by `denim_rt_trap` for every trap, `panic`, and plain out-of-memory stop.
pub const TRAP_EXIT_CODE: u8 = 70;

/// Emits C11 source code from a lowered `MirModule`.
#[must_use]
pub fn emit_c(mir: &MirModule) -> String {
    let c_file = build_c_file(mir);
    let mut c = print_c_file(&c_file);
    append_c_hash(&mut c);
    c
}

/// Emits textual LLVM IR and its companion C file from a lowered `MirModule`, for the machine
/// the compiler runs on.
///
/// # Errors
/// Names the construct when the program uses one the LLVM backend does not handle.
pub fn emit_llvm(mir: &MirModule) -> Result<LlvmProgram, String> {
    llvm::lower_c_file(build_c_file(mir))
}

/// Appends a deterministic hash of the emitted C with external linkage so the linker keeps it and
/// assigns a distinct binary UUID whenever the generated C changes (even if only static symbol
/// names such as closure numbers differ).
fn append_c_hash(c: &mut String) {
    use std::fmt::Write;
    const OFFSET_BASIS: u128 = 0x6c62_272e_07bb_0142_62b8_2175_6295_c58d;
    const PRIME: u128 = 0x0000_0000_0100_0000_0000_0000_0000_013b;
    let mut h = OFFSET_BASIS;
    for &b in c.as_bytes() {
        h ^= u128::from(b);
        h = h.wrapping_mul(PRIME);
    }
    let _ = writeln!(c, "\nconst char denim_rt_c_hash[] = \"{h:032x}\";");
}

#[cfg(test)]
mod tests;
