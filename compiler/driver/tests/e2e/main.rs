//! End-to-end tests that drive the `denim` binary, one module per topic.
//!
//! Put a new test in the topic module it belongs to; add a module here only for a new topic.

#[path = "../common/mod.rs"]
mod common;

mod alloc;
mod c_ffi;
mod cli;
mod contracts;
mod diagnostics;
mod error_sets;
mod fix;
mod floats;
mod generics;
mod language;
mod llvm;
mod lockfile_checks;
mod packages;
mod proofs;
mod ptr;
mod ptr_views;
mod raw_ptr;
mod recursion;
mod reports;
mod requirements;
mod review;
mod run_and_traps;
mod targets;
mod test_blocks;
