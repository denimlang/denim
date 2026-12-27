//! Pretty-printer for the safe C11 AST (`CFile`).

mod decl;
pub(crate) use decl::c_int_type;
mod expr;
mod runtime_float;
mod runtime_fmt;
mod runtime_mem;
mod runtime_ryu;
mod runtime_std;
mod runtime_wuffs;
mod stmt;

use std::fmt::Write as _;

use denim_sema::IntKind;

use crate::c_ast::{CFile, RuntimeHelper, StdRuntimeHelper};

use self::decl::{
    c_type_suffix, c_unsigned_for, print_decl, print_fn, print_global, print_proto, print_typedef,
    print_zero_init,
};
use self::expr::print_int_lit;
use self::stmt::print_line_directive;

/// Prints a `CFile` AST as clean, warning-free C11 source code.
#[must_use]
pub fn print_c_file(file: &CFile) -> String {
    let mut out = String::new();

    print_includes(&mut out, file);
    if file.pin_64_bit {
        out.push_str("\n_Static_assert(sizeof(intptr_t) == 8, \"package requires 64-bit int\");\n");
    } else {
        out.push_str(
            "\n_Static_assert(sizeof(intptr_t) == 4 || sizeof(intptr_t) == 8, \"denim requires 32-bit or 64-bit int\");\n",
        );
    }
    print_runtime_preamble(&mut out, file);

    if file.helpers.iter().any(|h| {
        matches!(
            h,
            RuntimeHelper::CheckAdd(_)
                | RuntimeHelper::CheckSub(_)
                | RuntimeHelper::CheckMul(_)
                | RuntimeHelper::CheckNeg(_)
        )
    }) {
        out.push_str(
            "\n#if !defined(DENIM_NO_OVERFLOW_BUILTINS) && defined(__has_builtin)\n\
             #if __has_builtin(__builtin_add_overflow) && __has_builtin(__builtin_sub_overflow) && __has_builtin(__builtin_mul_overflow)\n\
             #define DENIM_HAS_OVERFLOW_BUILTINS 1\n\
             #endif\n\
             #endif\n",
        );
    }

    for &helper in &file.helpers {
        out.push('\n');
        print_helper(&mut out, helper);
    }

    runtime_mem::print_alloc_core_decls(&mut out, file);
    runtime_std::print_cap_typedefs(&mut out, file);
    print_type_decls(&mut out, file);
    runtime_mem::print_mem_helpers(&mut out, file);
    runtime_std::print_std_runtime(&mut out, file);
    runtime_float::print_float_runtime(&mut out, file);
    runtime_fmt::print_fmt_runtime(&mut out, file);
    print_globals_and_protos(&mut out, file);

    // On-demand runtime helpers (equality, drop, move, clone, list/ref/weak/lock/atomic/closure)
    for helper_fn in &file.eq_helpers {
        out.push('\n');
        print_fn(&mut out, helper_fn);
    }

    // Function definitions
    for func in &file.functions {
        out.push('\n');
        if let Some((fn_file, line)) = file.fn_starts.get(&func.name) {
            print_line_directive(&mut out, fn_file, *line);
        }
        print_fn(&mut out, func);
    }

    out
}

fn needs_unistd_hdr(file: &CFile) -> bool {
    // A dropped stream of a file is closed by the runtime.
    file.needs_unistd_h || file.std_helpers.contains(&StdRuntimeHelper::FsOpen)
}

/// Writes through `WriteFile`, or as UTF-16 to a console; `std.io`'s shim has the same file.
const WIN_CONSOLE: &str = include_str!("../../runtime/win_console.h");

fn needs_write_all(file: &CFile) -> bool {
    file.std_helpers.contains(&StdRuntimeHelper::FmtStdout)
        || file.std_helpers.contains(&StdRuntimeHelper::FmtStderr)
}

fn print_includes(out: &mut String, file: &CFile) {
    // Microsoft's headers warn about `getenv` and `fopen`, and warnings are errors.
    out.push_str(
        "#if defined(_WIN32) && !defined(_CRT_SECURE_NO_WARNINGS)\n\
         #define _CRT_SECURE_NO_WARNINGS\n\
         #endif\n",
    );
    let needs_fmt_int = file.std_helpers.contains(&StdRuntimeHelper::FmtI64)
        || file.std_helpers.contains(&StdRuntimeHelper::FmtU64);
    if file.needs_trap {
        out.push_str(
            "#if defined(__linux__) && !defined(_GNU_SOURCE)\n\
             #define _GNU_SOURCE\n\
             #endif\n",
        );
    }
    if needs_unistd_hdr(file) {
        out.push_str(
            "#if !defined(_POSIX_C_SOURCE) && !defined(__APPLE__)\n\
             #define _POSIX_C_SOURCE 200809L\n\
             #endif\n",
        );
    }
    // Includes (alphabetical, minimal)
    if file.needs_errno_h {
        out.push_str("#include <errno.h>\n");
    }
    if file.needs_inttypes_h || needs_fmt_int || file.needs_trap || !file.helpers.is_empty() {
        out.push_str("#include <inttypes.h>\n");
    }
    if file.needs_trap {
        out.push_str("#include <stdarg.h>\n");
    } else if file.needs_eprintf {
        out.push_str("#if defined(_WIN32)\n#include <stdarg.h>\n#endif\n");
    }
    out.push_str("#include <stdbool.h>\n");
    let needs_alloc = runtime_mem::needs_alloc_runtime(file);
    let needs_float_rt = file.std_helpers.contains(&StdRuntimeHelper::FloatOps)
        || file.std_helpers.contains(&StdRuntimeHelper::FloatPrintF64)
        || file.std_helpers.contains(&StdRuntimeHelper::FloatPrintF32)
        || file
            .std_helpers
            .contains(&StdRuntimeHelper::FloatPrintFixed)
        || file.std_helpers.contains(&StdRuntimeHelper::FloatParseF64);
    if file.needs_stddef_h || needs_alloc || needs_float_rt {
        out.push_str("#include <stddef.h>\n");
    }
    out.push_str("#include <stdint.h>\n");
    if file.needs_stdio_h || needs_fmt_int || file.needs_trap {
        out.push_str("#include <stdio.h>\n");
    } else if needs_alloc {
        out.push_str("#ifdef DENIM_CHECK_LEAKS\n#include <stdio.h>\n#endif\n");
    }
    if file.needs_stdlib_h || file.needs_trap || needs_alloc {
        out.push_str("#include <stdlib.h>\n");
    }
    if file.needs_string_h || needs_alloc || needs_float_rt {
        out.push_str("#include <string.h>\n");
    }
    print_posix_and_trap_includes(out, file);
}

fn print_posix_and_trap_includes(out: &mut String, file: &CFile) {
    if needs_write_all(file) || file.std_helpers.contains(&StdRuntimeHelper::StreamWrite) {
        out.push_str("#include <signal.h>\n");
    }
    let closes = file.std_helpers.contains(&StdRuntimeHelper::StreamClose)
        || file.std_helpers.contains(&StdRuntimeHelper::StreamDrop);
    if closes {
        // A stream of a file is closed by the runtime, and Windows names `close` differently.
        out.push_str(
            "#if defined(_WIN32)\n\
             #include <io.h>\n\
             #define denim_rt_close _close\n\
             #else\n\
             #include <unistd.h>\n\
             #define denim_rt_close close\n\
             #endif\n",
        );
    } else if needs_unistd_hdr(file) {
        out.push_str("#if !defined(_WIN32)\n#include <unistd.h>\n#endif\n");
    }
    if file.needs_trap {
        // Windows takes its call stack from `windows.h`, which the console code includes.
        out.push_str(
            "#if !defined(_WIN32) && defined(__has_include)\n\
             #if __has_include(<execinfo.h>)\n\
             #include <execinfo.h>\n\
             #if defined(__APPLE__)\n\
             #include <mach-o/dyld.h>\n\
             #elif __has_include(<dlfcn.h>)\n\
             #include <dlfcn.h>\n\
             #endif\n\
             #endif\n\
             #endif\n",
        );
    }
}

/// How a crash report is written: on Windows `stderr` goes the way `eprint` does, so that
/// text beyond ASCII shows in a console too.
fn print_trap_output(out: &mut String) {
    out.push_str(
        "\nstatic void denim_rt_trap_out(FILE *f, const char *s, size_t n) {\n\
         #if defined(_WIN32)\n\
         \x20\x20\x20\x20if (f == stderr) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20DWORD wrote = 0;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20(void)dwin_write(GetStdHandle(STD_ERROR_HANDLE), s, (DWORD)n, &wrote);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20return;\n\
         \x20\x20\x20\x20}\n\
         #endif\n\
         \x20\x20\x20\x20(void)fwrite(s, 1, n, f);\n\
         }\n\
         static void denim_rt_trap_at(FILE *f, const char *file, int32_t line) {\n\
         \x20\x20\x20\x20char at[32];\n\
         \x20\x20\x20\x20size_t len = 0;\n\
         \x20\x20\x20\x20while (file[len] != '\\0') { len++; }\n\
         \x20\x20\x20\x20int n = snprintf(at, sizeof(at), \":%d: trap: \", (int)line);\n\
         \x20\x20\x20\x20denim_rt_trap_out(f, file, len);\n\
         \x20\x20\x20\x20denim_rt_trap_out(f, at, (size_t)n);\n\
         }\n",
    );
}

fn print_trap_runtime(out: &mut String) {
    print_trap_output(out);
    out.push_str(
        "static void denim_rt_fputs_escaped(FILE *f, const char *s, size_t n) {\n\
         \x20\x20\x20\x20static const char hex[] = \"0123456789abcdef\";\n\
         \x20\x20\x20\x20for (size_t i = 0; i < n; i++) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20unsigned char c = (unsigned char)s[i];\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (c == '\\n') { denim_rt_trap_out(f, \"\\\\n\", 2); }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20else if (c == '\\r') { denim_rt_trap_out(f, \"\\\\r\", 2); }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20else if (c == '\\t') { denim_rt_trap_out(f, \"\\\\t\", 2); }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20else if (c == '\\0') { denim_rt_trap_out(f, \"\\\\0\", 2); }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20else if (c < 0x20 || c == 0x7f) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20char esc[4];\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20esc[0] = '\\\\'; esc[1] = 'x'; esc[2] = hex[c >> 4]; esc[3] = hex[c & 0xf];\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20denim_rt_trap_out(f, esc, 4);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20} else {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20denim_rt_trap_out(f, s + i, 1);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20}\n\
         }\n\
         static _Noreturn void denim_rt_trap(const char *file, int32_t line, int32_t check_id, const char *fmt, ...) {\n\
         \x20\x20\x20\x20va_list ap, ap2;\n\
         \x20\x20\x20\x20(void)fflush(stdout);\n\
         #if defined(_WIN32)\n\
         \x20\x20\x20\x20/* The wide forms, for a temporary folder whose name is not in the code page. */\n\
         \x20\x20\x20\x20const wchar_t *tf_path = _wgetenv(L\"DENIM_TRAP_FILE\");\n\
         \x20\x20\x20\x20FILE *tf = (tf_path != NULL && tf_path[0] != L'\\0') ? _wfopen(tf_path, L\"w\") : NULL;\n\
         #else\n\
         \x20\x20\x20\x20const char *tf_path = getenv(\"DENIM_TRAP_FILE\");\n\
         \x20\x20\x20\x20FILE *tf = (tf_path != NULL && tf_path[0] != '\\0') ? fopen(tf_path, \"w\") : NULL;\n\
         #endif\n\
         \x20\x20\x20\x20denim_rt_trap_at(stderr, file, line);\n\
         \x20\x20\x20\x20if (tf != NULL) { denim_rt_trap_at(tf, file, line); }\n\
         \x20\x20\x20\x20char sbuf[512];\n\
         \x20\x20\x20\x20va_start(ap, fmt);\n\
         \x20\x20\x20\x20va_copy(ap2, ap);\n\
         \x20\x20\x20\x20int need = vsnprintf(sbuf, sizeof(sbuf), fmt, ap);\n\
         \x20\x20\x20\x20va_end(ap);\n\
         \x20\x20\x20\x20if (need >= 0 && (size_t)need < sizeof(sbuf)) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20denim_rt_fputs_escaped(stderr, sbuf, (size_t)need);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (tf != NULL) { denim_rt_fputs_escaped(tf, sbuf, (size_t)need); }\n\
         \x20\x20\x20\x20} else if (need > 0) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20char *hbuf = (char *)malloc((size_t)need + 1);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (hbuf != NULL) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20(void)vsnprintf(hbuf, (size_t)need + 1, fmt, ap2);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20denim_rt_fputs_escaped(stderr, hbuf, (size_t)need);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (tf != NULL) { denim_rt_fputs_escaped(tf, hbuf, (size_t)need); }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20free(hbuf);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20} else {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20denim_rt_fputs_escaped(stderr, sbuf, sizeof(sbuf) - 1);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (tf != NULL) { denim_rt_fputs_escaped(tf, sbuf, sizeof(sbuf) - 1); }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20va_end(ap2);\n\
         \x20\x20\x20\x20denim_rt_trap_out(stderr, \"\\n\", 1);\n\
         \x20\x20\x20\x20if (tf != NULL) { denim_rt_trap_out(tf, \"\\n\", 1); }\n\
         \x20\x20\x20\x20FILE *meta = (tf != NULL) ? tf : (getenv(\"DENIM_TRAP_FRAMES\") != NULL ? stderr : NULL);\n\
         \x20\x20\x20\x20if (meta != NULL) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (check_id > 0) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20fprintf(meta, \"denim-trap-check: %d\\n\", (int)check_id);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20}\n\
         #if defined(_WIN32)\n\
         \x20\x20\x20\x20\x20\x20\x20\x20void *frames[62];\n\
         \x20\x20\x20\x20\x20\x20\x20\x20int n = (int)RtlCaptureStackBackTrace(0, 62, frames, NULL);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20uintptr_t base = (uintptr_t)GetModuleHandleW(NULL);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20fprintf(meta, \"denim-trap-frames: 0x%\" PRIxPTR, base);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20for (int i = 0; i < n; i++) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20fprintf(meta, \" 0x%\" PRIxPTR, (uintptr_t)frames[i]);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20\x20\x20\x20\x20fputc('\\n', meta);\n\
         #elif defined(__has_include)\n\
         #if __has_include(<execinfo.h>)\n\
         \x20\x20\x20\x20\x20\x20\x20\x20void *frames[64];\n\
         \x20\x20\x20\x20\x20\x20\x20\x20int n = backtrace(frames, 64);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20uintptr_t base = 0;\n\
         #if defined(__APPLE__)\n\
         \x20\x20\x20\x20\x20\x20\x20\x20base = (uintptr_t)_dyld_get_image_header(0);\n\
         #elif __has_include(<dlfcn.h>)\n\
         \x20\x20\x20\x20\x20\x20\x20\x20static const int denim_rt_anchor = 0;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20Dl_info info;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (dladdr(&denim_rt_anchor, &info) != 0) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20base = (uintptr_t)info.dli_fbase;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20}\n\
         #endif\n\
         \x20\x20\x20\x20\x20\x20\x20\x20fprintf(meta, \"denim-trap-frames: 0x%\" PRIxPTR, base);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20for (int i = 0; i < n; i++) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20fprintf(meta, \" 0x%\" PRIxPTR, (uintptr_t)frames[i]);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20\x20\x20\x20\x20fputc('\\n', meta);\n\
         #endif\n\
         #endif\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20if (tf != NULL) { (void)fclose(tf); }\n\
         \x20\x20\x20\x20(void)fflush(stderr);\n",
    );
    let _ = writeln!(out, "    exit({});\n}}", crate::TRAP_EXIT_CODE);
}

/// How `main` reports the `Err` it returns. On Windows it goes the way `eprint` does, since
/// `fprintf` would write `\r\n` and show text beyond ASCII wrongly in a console.
fn print_eprintf(out: &mut String) {
    out.push_str(
        "\n#if defined(_WIN32)\n\
         __attribute__((unused)) static void denim_rt_eprintf(const char *fmt, ...) {\n\
         \x20\x20\x20\x20va_list ap, ap2;\n\
         \x20\x20\x20\x20char small[512];\n\
         \x20\x20\x20\x20va_start(ap, fmt);\n\
         \x20\x20\x20\x20va_copy(ap2, ap);\n\
         \x20\x20\x20\x20int need = vsnprintf(small, sizeof(small), fmt, ap);\n\
         \x20\x20\x20\x20va_end(ap);\n\
         \x20\x20\x20\x20char *text = small;\n\
         \x20\x20\x20\x20if (need >= (int)sizeof(small)) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20text = (char *)malloc((size_t)need + 1);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (text != NULL) { (void)vsnprintf(text, (size_t)need + 1, fmt, ap2); }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20else { text = small; need = (int)sizeof(small) - 1; }\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20va_end(ap2);\n\
         \x20\x20\x20\x20DWORD wrote = 0;\n\
         \x20\x20\x20\x20if (need > 0) { (void)dwin_write(GetStdHandle(STD_ERROR_HANDLE), text, (DWORD)need, &wrote); }\n\
         \x20\x20\x20\x20if (text != small) { free(text); }\n\
         }\n\
         #else\n\
         #define denim_rt_eprintf(...) fprintf(stderr, __VA_ARGS__)\n\
         #endif\n",
    );
}

fn print_runtime_preamble(out: &mut String, file: &CFile) {
    if file.needs_trap || file.needs_eprintf || needs_write_all(file) {
        let _ = write!(out, "\n#if defined(_WIN32)\n{WIN_CONSOLE}#endif\n");
    }
    if file.needs_eprintf {
        print_eprintf(out);
    }

    // Runtime trap & checked helpers (emitted only when used)
    if file.needs_trap {
        print_trap_runtime(out);
    }

    let needs_alloc = runtime_mem::needs_alloc_runtime(file);
    if needs_alloc {
        out.push_str(
            "\n#ifdef DENIM_CHECK_LEAKS\n\
             static int64_t denim_rt_live_allocs = 0;\n\
             #endif\n\
             \nstatic inline void *denim_rt_alloc(size_t n) {\n\
             \x20\x20\x20\x20void *p = malloc(n == 0 ? 1 : n);\n\
             #ifdef DENIM_CHECK_LEAKS\n\
             \x20\x20\x20\x20if (p != NULL) { denim_rt_live_allocs += 1; }\n\
             #endif\n\
             \x20\x20\x20\x20return p;\n\
             }\n\
             \nstatic inline void *denim_rt_realloc(void *p, size_t n) {\n\
             \x20\x20\x20\x20void *q = realloc(p, n == 0 ? 1 : n);\n\
             #ifdef DENIM_CHECK_LEAKS\n\
             \x20\x20\x20\x20if (p == NULL && q != NULL) { denim_rt_live_allocs += 1; }\n\
             #endif\n\
             \x20\x20\x20\x20return q;\n\
             }\n\
             \nstatic inline void denim_rt_free(void *p) {\n\
             \x20\x20\x20\x20if (p != NULL) {\n\
             #ifdef DENIM_CHECK_LEAKS\n\
             \x20\x20\x20\x20\x20\x20\x20\x20denim_rt_live_allocs -= 1;\n\
             #endif\n\
             \x20\x20\x20\x20\x20\x20\x20\x20free(p);\n\
             \x20\x20\x20\x20}\n\
             }\n",
        );
    }
}

fn print_type_decls(out: &mut String, file: &CFile) {
    // Forward struct declarations (for recursive structs/enums and ARC control blocks)
    if !file.forward_decls.is_empty() {
        out.push('\n');
        for name in &file.forward_decls {
            let _ = writeln!(out, "typedef struct {name} {name};");
        }
    }

    // Typedefs
    for td in &file.typedefs {
        out.push('\n');
        print_typedef(out, td);
    }

    // ARC control block struct bodies (emitted after user/container typedefs so `T val` is complete)
    for td in &file.rc_typedefs {
        out.push('\n');
        print_typedef(out, td);
    }
}

fn print_globals_and_protos(out: &mut String, file: &CFile) {
    // Globals (`const`)
    for g in &file.globals {
        out.push('\n');
        print_global(out, g);
    }

    // Mutable synchronized globals (`Atomic[T]` / `Lock[T]`, initialized in `main`)
    for (name, ty) in &file.mut_globals {
        out.push_str("\nstatic ");
        print_decl(out, name, ty);
        out.push_str(" = ");
        print_zero_init(out, ty);
        out.push_str(";\n");
    }

    // Non-null sentinel objects for empty `[]T` views (used by `Option[[]T]` niche)
    for (name, ty) in &file.empty_sentinels {
        out.push_str("\nstatic ");
        print_decl(out, name, ty);
        out.push_str(" = ");
        print_zero_init(out, ty);
        out.push_str(";\n");
    }

    // Forward declarations for runtime helpers and user functions
    if !file.rt_prototypes.is_empty() || !file.prototypes.is_empty() {
        out.push('\n');
        for proto in &file.rt_prototypes {
            print_proto(out, proto);
            out.push_str(";\n");
        }
        for proto in &file.prototypes {
            print_proto(out, proto);
            out.push_str(";\n");
        }
    }
}

fn print_helper(out: &mut String, helper: RuntimeHelper) {
    match helper {
        RuntimeHelper::CheckAdd(k) => print_checked_binop_helper(out, "add", k),
        RuntimeHelper::CheckSub(k) => print_checked_binop_helper(out, "sub", k),
        RuntimeHelper::CheckMul(k) => print_checked_binop_helper(out, "mul", k),
        RuntimeHelper::CheckNeg(k) => print_checked_neg_helper(out, k),
        RuntimeHelper::CheckDivZero { kind: k, is_rem } => {
            let ty = c_int_type(k);
            let suf = c_type_suffix(k);
            let (prefix, msg) = if is_rem {
                ("denim_rt_check_rem_zero", "remainder by zero")
            } else {
                ("denim_rt_check_div_zero", "division by zero")
            };
            let _ = write!(
                out,
                "static inline void {prefix}_{suf}({ty} b, const char *file, int32_t line, int32_t check_id) {{\n\
                 \x20\x20\x20\x20if (b == 0) {{ denim_rt_trap(file, line, check_id, \"{msg}\"); }}\n\
                 }}\n"
            );
        }
        RuntimeHelper::CheckDivOverflow(k) => {
            let ty = c_int_type(k);
            let suf = c_type_suffix(k);
            let min_s = signed_min_expr(k).unwrap_or("INT32_MIN");
            let tname = k.name();
            let _ = write!(
                out,
                "static inline void denim_rt_check_div_overflow_{suf}({ty} a, {ty} b, const char *file, int32_t line, int32_t check_id) {{\n\
                 \x20\x20\x20\x20if (a == {min_s} && b == ({ty})-1) {{ denim_rt_trap(file, line, check_id, \"%\" PRId64 \" / %\" PRId64 \" overflows {tname}\", (int64_t)a, (int64_t)b); }}\n\
                 }}\n"
            );
        }
        RuntimeHelper::CheckShiftRange(k) => print_shift_range_helper(out, k),
        RuntimeHelper::CheckShlOverflow(k) => print_shl_overflow_helper(out, k),
        RuntimeHelper::CheckConvert { from, to } => print_check_convert_helper(out, from, to),
        RuntimeHelper::ConvertFits { from, to } => print_convert_fits_helper(out, from, to),
        RuntimeHelper::CheckBounds => {
            out.push_str(
                "static inline void denim_rt_check_bounds(intptr_t idx, intptr_t len, const char *file, int32_t line, int32_t check_id) {\n\
                 \x20\x20\x20\x20if (idx < 0 || idx >= len) { denim_rt_trap(file, line, check_id, \"index %\" PRId64 \" is out of bounds for length %\" PRId64, (int64_t)idx, (int64_t)len); }\n\
                 }\n",
            );
        }
        RuntimeHelper::CheckSlice => {
            out.push_str(
                "static inline void denim_rt_check_slice(intptr_t start, intptr_t end, intptr_t len, bool inclusive, const char *file, int32_t line, int32_t check_id) {\n\
                 \x20\x20\x20\x20if (inclusive) {\n\
                 \x20\x20\x20\x20\x20\x20\x20\x20if (start < 0 || end < start || end >= len) { denim_rt_trap(file, line, check_id, \"slice bounds %\" PRId64 \"..=%\" PRId64 \" out of range for length %\" PRId64, (int64_t)start, (int64_t)end, (int64_t)len); }\n\
                 \x20\x20\x20\x20} else {\n\
                 \x20\x20\x20\x20\x20\x20\x20\x20if (start < 0 || end < start || end > len) { denim_rt_trap(file, line, check_id, \"slice bounds %\" PRId64 \"..%\" PRId64 \" out of range for length %\" PRId64, (int64_t)start, (int64_t)end, (int64_t)len); }\n\
                 \x20\x20\x20\x20}\n\
                 }\n",
            );
        }
        RuntimeHelper::CheckAssert => {
            out.push_str(
                "static inline void denim_rt_check_assert(bool cond, const char *file, int32_t line, int32_t check_id) {\n\
                 \x20\x20\x20\x20if (!cond) { denim_rt_trap(file, line, check_id, \"assertion failed\"); }\n\
                 }\n",
            );
        }
        RuntimeHelper::CheckBorrowDistinct => {
            out.push_str(
                "static inline void denim_rt_check_borrow_distinct(intptr_t a_lo, intptr_t a_hi, bool a_incl, intptr_t b_lo, intptr_t b_hi, bool b_incl, const char *file, int32_t line, int32_t check_id) {\n\
                 \x20\x20\x20\x20bool a_empty = a_incl ? (a_hi < a_lo) : (a_hi <= a_lo);\n\
                 \x20\x20\x20\x20bool b_empty = b_incl ? (b_hi < b_lo) : (b_hi <= b_lo);\n\
                 \x20\x20\x20\x20bool a_before_b = a_incl ? (a_hi < b_lo) : (a_hi <= b_lo);\n\
                 \x20\x20\x20\x20bool b_before_a = b_incl ? (b_hi < a_lo) : (b_hi <= a_lo);\n\
                 \x20\x20\x20\x20if (!a_empty && !b_empty && !a_before_b && !b_before_a) {\n\
                 \x20\x20\x20\x20\x20\x20\x20\x20if (a_incl && b_incl && a_lo == a_hi && b_lo == b_hi) {\n\
                 \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20denim_rt_trap(file, line, check_id, \"aliasing mutable borrow: indices %\" PRId64 \" and %\" PRId64 \" must be distinct\", (int64_t)a_lo, (int64_t)b_lo);\n\
                 \x20\x20\x20\x20\x20\x20\x20\x20}\n\
                 \x20\x20\x20\x20\x20\x20\x20\x20int64_t ae = (int64_t)a_hi + (a_incl ? 1 : 0);\n\
                 \x20\x20\x20\x20\x20\x20\x20\x20int64_t be = (int64_t)b_hi + (b_incl ? 1 : 0);\n\
                 \x20\x20\x20\x20\x20\x20\x20\x20denim_rt_trap(file, line, check_id, \"aliasing mutable borrow: ranges %\" PRId64 \"..%\" PRId64 \" and %\" PRId64 \"..%\" PRId64 \" overlap\", (int64_t)a_lo, ae, (int64_t)b_lo, be);\n\
                 \x20\x20\x20\x20}\n\
                 }\n",
            );
        }
        RuntimeHelper::SignedRem(k) => {
            let cty = c_int_type(k);
            let kname = k.name();
            let _ = writeln!(
                out,
                "static inline {cty} denim_rt_rem_{kname}({cty} a, {cty} b) {{\n\
                 \x20\x20\x20\x20return (b == ({cty})(-1)) ? ({cty})0 : ({cty})(a % b);\n\
                 }}"
            );
        }
    }
}

const fn int_fmt_cast(k: IntKind) -> (&'static str, &'static str) {
    if k.is_unsigned() {
        ("PRIu64", "(uint64_t)")
    } else {
        ("PRId64", "(int64_t)")
    }
}

fn binop_overflow_trap(op: &str, k: IntKind) -> String {
    let sym = match op {
        "add" => "+",
        "sub" => "-",
        _ => "*",
    };
    let (fmt, cast) = int_fmt_cast(k);
    let tname = k.name();
    format!(
        "denim_rt_trap(file, line, check_id, \"%\" {fmt} \" {sym} %\" {fmt} \" overflows {tname}\", {cast}a, {cast}b)"
    )
}

fn print_checked_neg_helper(out: &mut String, k: IntKind) {
    let ty = c_int_type(k);
    let uty = c_unsigned_for(k);
    let suf = c_type_suffix(k);
    let min_s = signed_min_expr(k).unwrap_or("INT32_MIN");
    let tname = k.name();
    let trap = format!(
        "denim_rt_trap(file, line, check_id, \"-(%\" PRId64 \") overflows {tname}\", (int64_t)a)"
    );
    let neg_expr = if k.bit_width() < 32 {
        format!("({ty})((uint32_t)0 - (uint32_t)({uty})a)")
    } else {
        format!("({ty})(({uty})0 - ({uty})a)")
    };
    let _ = write!(
        out,
        "static inline {ty} denim_rt_check_neg_{suf}({ty} a, const char *file, int32_t line, int32_t check_id) {{\n\
         #ifdef DENIM_HAS_OVERFLOW_BUILTINS\n\
         \x20\x20\x20\x20{ty} out = 0;\n\
         \x20\x20\x20\x20if (__builtin_sub_overflow(({ty})0, a, &out)) {{ {trap}; }}\n\
         \x20\x20\x20\x20return out;\n\
         #else\n\
         \x20\x20\x20\x20if (a == {min_s}) {{ {trap}; }}\n\
         \x20\x20\x20\x20return {neg_expr};\n\
         #endif\n\
         }}\n"
    );
}

fn print_checked_binop_helper(out: &mut String, op: &str, k: IntKind) {
    let ty = c_int_type(k);
    let suf = c_type_suffix(k);
    let trap = binop_overflow_trap(op, k);
    let _ = write!(
        out,
        "static inline {ty} denim_rt_check_{op}_{suf}({ty} a, {ty} b, const char *file, int32_t line, int32_t check_id) {{\n\
         #ifdef DENIM_HAS_OVERFLOW_BUILTINS\n\
         \x20\x20\x20\x20{ty} out = 0;\n\
         \x20\x20\x20\x20if (__builtin_{op}_overflow(a, b, &out)) {{ {trap}; }}\n\
         \x20\x20\x20\x20return out;\n\
         #else\n"
    );
    print_checked_binop_fallback(out, op, k, &trap);
    out.push_str("#endif\n}\n");
}

fn print_checked_binop_fallback(out: &mut String, op: &str, k: IntKind, trap: &str) {
    let ty = c_int_type(k);
    let uty = c_unsigned_for(k);
    let max_s = int_max_expr(k);
    if k.is_unsigned() {
        match op {
            "add" if k.bit_width() < 32 => {
                let _ = writeln!(out, "    uint32_t out = (uint32_t)a + (uint32_t)b;");
                let _ = writeln!(out, "    if (out > {max_s}) {{ {trap}; }}");
                let _ = writeln!(out, "    return ({ty})out;");
            }
            "add" => {
                let _ = writeln!(out, "    if (a > {max_s} - b) {{ {trap}; }}");
                let _ = writeln!(out, "    return ({ty})(a + b);");
            }
            "sub" => {
                let _ = writeln!(out, "    if (a < b) {{ {trap}; }}");
                let _ = writeln!(out, "    return ({ty})(a - b);");
            }
            "mul" if k.bit_width() < 32 => {
                let _ = writeln!(out, "    uint32_t out = (uint32_t)a * (uint32_t)b;");
                let _ = writeln!(out, "    if (out > {max_s}) {{ {trap}; }}");
                let _ = writeln!(out, "    return ({ty})out;");
            }
            _ => {
                let _ = writeln!(out, "    if (a != 0 && b > {max_s} / a) {{ {trap}; }}");
                let _ = writeln!(out, "    return ({ty})(a * b);");
            }
        }
        return;
    }

    let min_s = signed_min_expr(k).unwrap_or("INT32_MIN");
    if k.bit_width() < 32 {
        let sym = match op {
            "add" => "+",
            "sub" => "-",
            _ => "*",
        };
        let _ = writeln!(out, "    int32_t out = (int32_t)a {sym} (int32_t)b;");
        let _ = writeln!(out, "    if (out < {min_s} || out > {max_s}) {{ {trap}; }}");
        let _ = writeln!(out, "    return ({ty})out;");
        return;
    }

    match op {
        "add" => {
            let _ = writeln!(
                out,
                "    if ((b > 0 && a > {max_s} - b) || (b < 0 && a < {min_s} - b)) {{ {trap}; }}"
            );
            let _ = writeln!(out, "    return ({ty})(({uty})a + ({uty})b);");
        }
        "sub" => {
            let _ = writeln!(
                out,
                "    if ((b < 0 && a > {max_s} + b) || (b > 0 && a < {min_s} + b)) {{ {trap}; }}"
            );
            let _ = writeln!(out, "    return ({ty})(({uty})a - ({uty})b);");
        }
        _ => {
            let _ = writeln!(out, "    if (a > 0) {{");
            let _ = writeln!(
                out,
                "        if (b > 0 ? a > {max_s} / b : b < {min_s} / a) {{ {trap}; }}"
            );
            let _ = writeln!(out, "    }} else if (a < 0) {{");
            let _ = writeln!(
                out,
                "        if (b > 0 ? a < {min_s} / b : (b < 0 && a < {max_s} / b)) {{ {trap}; }}"
            );
            let _ = writeln!(out, "    }}");
            let _ = writeln!(out, "    return ({ty})(({uty})a * ({uty})b);");
        }
    }
}

fn print_shift_range_helper(out: &mut String, k: IntKind) {
    let suf = c_type_suffix(k);
    let tname = k.name();
    if k == IntKind::Int {
        let _ = write!(
            out,
            "static inline void denim_rt_check_shift_range_{suf}(int64_t b, const char *file, int32_t line, int32_t check_id) {{\n\
             \x20\x20\x20\x20if (b < 0 || b >= (int64_t)(sizeof(intptr_t) * 8)) {{ denim_rt_trap(file, line, check_id, \"shift count %\" PRId64 \" is out of range for {tname} (0..%\" PRId64 \")\", b, (int64_t)(sizeof(intptr_t) * 8)); }}\n\
             }}\n"
        );
    } else {
        let width = k.bit_width();
        let _ = write!(
            out,
            "static inline void denim_rt_check_shift_range_{suf}(int64_t b, const char *file, int32_t line, int32_t check_id) {{\n\
             \x20\x20\x20\x20if (b < 0 || b >= {width}) {{ denim_rt_trap(file, line, check_id, \"shift count %\" PRId64 \" is out of range for {tname} (0..{width})\", b); }}\n\
             }}\n"
        );
    }
}

fn print_shl_overflow_helper(out: &mut String, k: IntKind) {
    let ty = c_int_type(k);
    let uty = c_unsigned_for(k);
    let suf = c_type_suffix(k);
    let (fmt, cast) = int_fmt_cast(k);
    let tname = k.name();
    let trap = format!(
        "denim_rt_trap(file, line, check_id, \"%\" {fmt} \" << %\" PRId64 \" overflows {tname}\", {cast}a, b)"
    );
    if k == IntKind::Int {
        let _ = write!(
            out,
            "static inline void denim_rt_check_shl_overflow_{suf}(intptr_t a, int64_t b, const char *file, int32_t line, int32_t check_id) {{\n\
             \x20\x20\x20\x20uintptr_t ua = (uintptr_t)a;\n\
             \x20\x20\x20\x20uintptr_t limit = (uintptr_t)1 << ((unsigned)(sizeof(intptr_t) * 8 - 1) - (unsigned)b);\n\
             \x20\x20\x20\x20if (a >= 0) {{\n\
             \x20\x20\x20\x20\x20\x20\x20\x20if (ua >= limit) {{ {trap}; }}\n\
             \x20\x20\x20\x20}} else {{\n\
             \x20\x20\x20\x20\x20\x20\x20\x20uintptr_t mag = (uintptr_t)0 - ua;\n\
             \x20\x20\x20\x20\x20\x20\x20\x20if (mag > limit) {{ {trap}; }}\n\
             \x20\x20\x20\x20}}\n\
             }}\n"
        );
        return;
    }
    let width = k.bit_width();
    let promo = if width < 32 { "uint32_t" } else { uty };
    if k.is_unsigned() {
        let _ = write!(
            out,
            "static inline void denim_rt_check_shl_overflow_{suf}({ty} a, int64_t b, const char *file, int32_t line, int32_t check_id) {{\n\
             \x20\x20\x20\x20{ty} res = ({ty})(({promo})a << (unsigned)b);\n\
             \x20\x20\x20\x20if (({ty})(res >> (unsigned)b) != a) {{ {trap}; }}\n\
             }}\n"
        );
    } else {
        let max_shift = width - 1;
        let ua_init = if width < 32 {
            format!("({promo})({uty})a")
        } else {
            format!("({uty})a")
        };
        let mag_init = if width < 32 {
            format!("({promo})({uty})(({promo})0 - ua)")
        } else {
            format!("({uty})0 - ua")
        };
        let _ = write!(
            out,
            "static inline void denim_rt_check_shl_overflow_{suf}({ty} a, int64_t b, const char *file, int32_t line, int32_t check_id) {{\n\
             \x20\x20\x20\x20{promo} ua = {ua_init};\n\
             \x20\x20\x20\x20{promo} limit = ({promo})1 << ({max_shift}U - (unsigned)b);\n\
             \x20\x20\x20\x20if (a >= 0) {{\n\
             \x20\x20\x20\x20\x20\x20\x20\x20if (ua >= limit) {{ {trap}; }}\n\
             \x20\x20\x20\x20}} else {{\n\
             \x20\x20\x20\x20\x20\x20\x20\x20{promo} mag = {mag_init};\n\
             \x20\x20\x20\x20\x20\x20\x20\x20if (mag > limit) {{ {trap}; }}\n\
             \x20\x20\x20\x20}}\n\
             }}\n"
        );
    }
}

fn print_check_convert_helper(out: &mut String, from: IntKind, to: IntKind) {
    let from_ty = c_int_type(byte_kind(from));
    let from_s = c_type_suffix(from);
    let to_s = c_type_suffix(to);
    let (fmt, cast) = int_fmt_cast(byte_kind(from));
    let to_name = to.name();
    let trap = format!(
        "denim_rt_trap(file, line, check_id, \"integer conversion %\" {fmt} \" is out of range for {to_name}\", {cast}v)"
    );
    let mut checks = String::new();
    for condition in convert_range_conditions(byte_kind(from), to) {
        let _ = writeln!(checks, "    if ({condition}) {{ {trap}; }}");
    }
    let _ = write!(
        out,
        "static inline void denim_rt_check_conv_{from_s}_{to_s}({from_ty} v, const char *file, int32_t line, int32_t check_id) {{\n\
         {checks}\
         }}\n"
    );
}

fn print_convert_fits_helper(out: &mut String, from: IntKind, to: IntKind) {
    let from_ty = c_int_type(byte_kind(from));
    let from_s = c_type_suffix(from);
    let to_s = c_type_suffix(to);
    let conditions = convert_range_conditions(byte_kind(from), to);
    let mut checks = String::new();
    for condition in &conditions {
        let _ = writeln!(checks, "    if ({condition}) {{ return false; }}");
    }
    if conditions.is_empty() {
        checks.push_str("    (void)v;\n");
    }
    let _ = write!(
        out,
        "static inline bool denim_rt_int_fits_{from_s}_{to_s}({from_ty} v) {{\n\
         {checks}\
         \x20\x20\x20\x20return true;\n\
         }}\n"
    );
}

/// The conversion helpers take the byte of a `c_char` (`CExpr::read_int`), so they
/// treat it as the `u8` it is.
fn byte_kind(from: IntKind) -> IntKind {
    if from == IntKind::CChar {
        IntKind::U8
    } else {
        from
    }
}

/// Conditions that are false exactly when `v` of type `from` lies outside `to`'s range.
fn convert_range_conditions(from: IntKind, to: IntKind) -> Vec<String> {
    let mut conditions = Vec::new();
    if from.is_c_type() {
        // How wide `v` is depends on the target, so ask C whether it fits instead of
        // comparing it with a constant that can never be reached on some of them.
        let fits = |c_type: &str| format!("__builtin_add_overflow(v, 0, &({c_type}){{0}})");
        match to {
            IntKind::CChar => conditions.push(fits("uint8_t")),
            IntKind::CLong | IntKind::CSSize => conditions.push(fits("int32_t")),
            IntKind::CULong | IntKind::CSize => conditions.push(fits("uint32_t")),
            _ => conditions.push(fits(c_int_type(to))),
        }
    } else if from == IntKind::Int {
        if to.is_unsigned() {
            conditions.push("v < 0".to_string());
        } else if to.min_value() > i64::MIN as i128 {
            let mut min_lit = String::new();
            print_int_lit(&mut min_lit, to.min_value(), IntKind::I64);
            conditions.push(format!("(int64_t)v < {min_lit}"));
        }
        if to.max_value() < i64::MAX as i128 {
            let mut max_lit = String::new();
            print_int_lit(&mut max_lit, to.max_value(), IntKind::I64);
            conditions.push(format!("(int64_t)v > {max_lit}"));
        }
    } else if to == IntKind::Int {
        if from.is_signed() {
            if from.possible_min_value() < to.min_value() {
                conditions.push("(int64_t)v < (int64_t)INTPTR_MIN".to_string());
            }
            if from.possible_max_value() > to.max_value() {
                conditions.push("(int64_t)v > (int64_t)INTPTR_MAX".to_string());
            }
        } else if from.possible_max_value() > to.max_value() {
            conditions.push("(uint64_t)v > (uint64_t)INTPTR_MAX".to_string());
        }
    } else {
        if from.min_value() < to.min_value() {
            let mut min_lit = String::new();
            print_int_lit(&mut min_lit, to.min_value(), from);
            conditions.push(format!("v < {min_lit}"));
        }
        if from.max_value() > to.max_value() {
            let mut max_lit = String::new();
            print_int_lit(&mut max_lit, to.max_value(), from);
            conditions.push(format!("v > {max_lit}"));
        }
    }
    conditions
}

pub(crate) fn int_max_expr(k: IntKind) -> &'static str {
    match k {
        IntKind::I8 => "INT8_MAX",
        IntKind::I16 => "INT16_MAX",
        IntKind::I32 => "INT32_MAX",
        IntKind::Int => "INTPTR_MAX",
        IntKind::I64 => "INT64_MAX",
        IntKind::U8 | IntKind::W8 => "UINT8_MAX",
        IntKind::U16 | IntKind::W16 => "UINT16_MAX",
        IntKind::U32 | IntKind::W32 => "UINT32_MAX",
        IntKind::U64 | IntKind::W64 => "UINT64_MAX",
        IntKind::CChar => "UINT8_MAX",
        // The largest value that fits on every target.
        IntKind::CLong | IntKind::CSSize => "INT32_MAX",
        IntKind::CULong | IntKind::CSize => "UINT32_MAX",
    }
}

pub(crate) fn signed_min_expr(k: IntKind) -> Option<&'static str> {
    match k {
        IntKind::I8 => Some("INT8_MIN"),
        IntKind::I16 => Some("INT16_MIN"),
        IntKind::I32 => Some("INT32_MIN"),
        IntKind::Int => Some("INTPTR_MIN"),
        IntKind::I64 => Some("INT64_MIN"),
        IntKind::CLong | IntKind::CSSize => Some("INT32_MIN"),
        _ => None,
    }
}
