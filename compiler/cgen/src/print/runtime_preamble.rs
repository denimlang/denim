//! Which parts of `runtime/preamble.h` and `trap.h` a program needs: what stands in for
//! hosted headers, and crash reports.

use crate::c_ast::{CFile, StdRuntimeHelper};

use super::runtime::{ALLOC_H, PREAMBLE_H, STACK_H, TRAP_H, push_parts};
use super::runtime_mem::needs_alloc_runtime;
use super::{needs_any_sim, needs_float_runtime, needs_write_all};

/// Writes through `WriteFile`, or as UTF-16 to a console; `std.io`'s shim has the same file.
const WIN_CONSOLE: &str = include_str!("../../runtime/win_console.h");

pub(super) fn print_runtime_preamble(out: &mut String, file: &CFile) {
    let needs_alloc = needs_alloc_runtime(file);
    print_freestanding_externs(out, file);
    if file.needs_trap || file.needs_eprintf || needs_write_all(file) || needs_alloc {
        out.push_str("\n#if defined(_WIN32)\n");
        out.push_str(WIN_CONSOLE);
        out.push_str("#endif\n");
    }
    print_small_helpers(out, file);
    push_parts(out, TRAP_H, &[("TRAP", file.needs_trap)]);
    let stack = file.std_helpers.contains(&StdRuntimeHelper::StackCheck);
    push_parts(out, STACK_H, &[("STACK", stack)]);
    push_parts(out, ALLOC_H, &[("LEAK_COUNTERS", needs_alloc)]);
}

fn print_freestanding_externs(out: &mut String, file: &CFile) {
    let has = |h| file.std_helpers.contains(&h);
    let needs_alloc = needs_alloc_runtime(file);
    let has_sim = needs_any_sim(file);
    let needs_mem = file.needs_string_h || needs_alloc || needs_float_runtime(file) || has_sim;
    let needs_heap = needs_alloc || file.needs_argv || has_sim || has(StdRuntimeHelper::FsDir);
    if needs_mem || needs_heap {
        out.push('\n');
    }
    let needs_linux_sys = file.needs_trap
        || file.needs_eprintf
        || needs_write_all(file)
        || has(StdRuntimeHelper::StreamWrite)
        || has(StdRuntimeHelper::StreamClose)
        || has(StdRuntimeHelper::StreamDrop)
        || has(StdRuntimeHelper::OsExit)
        || needs_alloc;
    push_parts(
        out,
        PREAMBLE_H,
        &[
            ("MEM_EXTERNS", needs_mem),
            ("HEAP_EXTERNS", needs_heap),
            ("LINUX_SYSCALLS", needs_linux_sys),
        ],
    );
}

/// Strings, the environment, integers as text and writing to standard error.
fn print_small_helpers(out: &mut String, file: &CFile) {
    let has = |h| file.std_helpers.contains(&h);
    let needs_alloc = needs_alloc_runtime(file);
    let reports = file.needs_trap || file.needs_eprintf;
    let needs_i64 = reports || has(StdRuntimeHelper::FmtI64) || needs_alloc;
    push_parts(
        out,
        PREAMBLE_H,
        &[
            (
                "STRLEN",
                reports
                    || file.needs_argv
                    || has(StdRuntimeHelper::FmtCstr)
                    || has(StdRuntimeHelper::FmtBool),
            ),
            ("GETENV", file.needs_trap || file.needs_argv),
            ("FMT_U64", needs_i64 || has(StdRuntimeHelper::FmtU64)),
            ("FMT_I64", needs_i64),
            ("FMT_HEX", file.needs_trap),
            ("STDERR", reports || needs_alloc),
            ("VFMT", reports),
            ("EPRINTF", file.needs_eprintf),
            ("TEST_IDX", file.needs_test_idx),
        ],
    );
}
