//! `Atomic` operations: the functions a program is compiled to, run on two C threads under
//! `ThreadSanitizer`, through both backends.
//!
//! The threads are C's own and reach functions that use nothing but globals. Calling Denim
//! from a thread it did not start is not supported yet, so this shows that each operation is
//! one indivisible, synchronized access, not that a Denim program with threads is safe.

use std::fs;
use std::process::Command;

use super::{CgenTestDir, clang_available, lower_m3};
use crate::{emit_c, emit_llvm};

const COUNTERS: &str = "\
mut ADDED: Atomic[int] = Atomic.new(0)
mut WRAPPED: Atomic[w32] = Atomic.new(w32(0))
mut SWAPPED: Atomic[i32] = Atomic.new(i32(0))
mut LAST: Atomic[bool] = Atomic.new(false)

fn bump() {
    _ := ADDED.add(1)
    _ := WRAPPED.add(w32(1))
    for {
        old := SWAPPED.load()
        assert(old < 2000000000)
        if SWAPPED.compare_exchange(old, old + 1) {
            break
        }
    }
    LAST.store(true)
}

fn total() -> int {
    if !LAST.load() {
        return 0
    }
    return ADDED.load() + int(WRAPPED.load()) + int(SWAPPED.load())
}

fn main() {
    bump()
    print(total())
}
";

/// Two threads of 1,000,000 calls each; the three counters then stand at 2,000,000.
const HARNESS: &str = "\
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>

static void *work(void *unused) {
    (void)unused;
    for (int i = 0; i < 1000000; i++) {
        denim_fn_bump();
    }
    return 0;
}

int main(void) {
    pthread_t a, b;
    if (pthread_create(&a, 0, work, 0) || pthread_create(&b, 0, work, 0)) {
        return 1;
    }
    pthread_join(a, 0);
    pthread_join(b, 0);
    printf(\"%lld\\n\", (long long)denim_fn_total());
    return 0;
}
";

fn run_under_tsan(tag: &str, files: &[(&str, String)]) {
    let dir = CgenTestDir::new(tag);
    let binary = dir.join("prog");
    let mut clang = Command::new("clang");
    clang.args([
        "-O1",
        "-fsanitize=thread",
        "-pthread",
        "-Wno-override-module",
        "-Wno-unused-command-line-argument",
    ]);
    for (name, text) in files {
        let path = dir.join(name);
        fs::write(&path, text).expect("write source");
        // Only the files that are compiled; the rest are included by one of them.
        if !name.ends_with(".h") {
            clang.arg(path);
        }
    }
    let built = clang.arg("-o").arg(&binary).output().expect("run clang");
    assert!(
        built.status.success(),
        "clang failed:\n{}",
        String::from_utf8_lossy(&built.stderr)
    );
    let ran = Command::new(binary).output().expect("run the program");
    let stderr = String::from_utf8_lossy(&ran.stderr);
    assert!(ran.status.success(), "{stderr}");
    assert!(!stderr.contains("ThreadSanitizer"), "{stderr}");
    assert_eq!(String::from_utf8_lossy(&ran.stdout), "6000000\n");
}

#[test]
#[cfg(unix)]
fn atomic_operations_from_two_c_threads_lose_nothing_and_do_not_race() {
    if !clang_available() {
        return;
    }
    let mir = lower_m3("atomic_threads.den", COUNTERS, false);

    // The program's functions are `static`, so the harness is one translation unit with them.
    let through_c =
        format!("#define main denim_program_main\n#include \"program.h\"\n#undef main\n{HARNESS}");
    run_under_tsan(
        "atomics-c",
        &[("program.h", emit_c(&mir)), ("harness.c", through_c)],
    );

    // In the IR the harness links against them, so they lose `internal`. ThreadSanitizer
    // watches only functions marked for it.
    let program = emit_llvm(&mir).expect("supported by the LLVM backend");
    let ll = program
        .ll
        .replace("define internal ", "define ")
        .replace("@main(", "@denim_program_main(")
        .replace("sanitize_address", "sanitize_thread");
    assert!(ll.contains("atomicrmw add") && ll.contains("cmpxchg"));
    assert!(ll.contains("load atomic") && ll.contains("store atomic"));
    let through_ir = format!(
        "#include <stdint.h>\nvoid denim_fn_bump(void);\nintptr_t denim_fn_total(void);\n{HARNESS}"
    );
    run_under_tsan(
        "atomics-llvm",
        &[
            ("program.ll", ll),
            ("companion.c", program.companion_c),
            ("harness.c", through_ir),
        ],
    );
}
