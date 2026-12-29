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
use self::stmt::{ColdTrapSink, print_line_directive};

/// Prints a `CFile` AST as clean, warning-free C11 source code.
#[must_use]
pub fn print_c_file(file: &CFile) -> String {
    let mut out = String::new();

    print_includes(&mut out, file);
    out.push_str(
        "\n#if defined(__clang__)\n\
         #define DENIM_ASSUME(x) __builtin_assume(x)\n\
         #elif defined(__GNUC__) && __GNUC__ >= 13\n\
         #define DENIM_ASSUME(x) __attribute__((assume(x)))\n\
         #else\n\
         #define DENIM_ASSUME(x) ((void)0)\n\
         #endif\n",
    );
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

    let mut cold_traps = ColdTrapSink::default();
    let mut fns_out = String::new();

    // On-demand runtime helpers (equality, drop, move, clone, list/ref/weak/lock/atomic/closure)
    for helper_fn in &file.eq_helpers {
        fns_out.push('\n');
        print_fn(&mut fns_out, helper_fn, &mut cold_traps);
    }

    // Function definitions
    for func in &file.functions {
        fns_out.push('\n');
        if let Some((fn_file, line)) = file.fn_starts.get(&func.name) {
            print_line_directive(&mut fns_out, fn_file, *line);
        }
        print_fn(&mut fns_out, func, &mut cold_traps);
    }

    if !cold_traps.defs.is_empty() {
        out.push('\n');
        out.push_str(&cold_traps.defs);
    }
    out.push_str(&fns_out);

    out
}

fn needs_any_sim(file: &CFile) -> bool {
    file.std_helpers.contains(&StdRuntimeHelper::SimDiskNew)
        || file.std_helpers.contains(&StdRuntimeHelper::SimDiskAdd)
        || file.std_helpers.contains(&StdRuntimeHelper::SimDiskFs)
        || file.std_helpers.contains(&StdRuntimeHelper::SimDiskDrop)
}

/// Writes through `WriteFile`, or as UTF-16 to a console; `std.io`'s shim has the same file.
const WIN_CONSOLE: &str = include_str!("../../runtime/win_console.h");

fn needs_write_all(file: &CFile) -> bool {
    file.std_helpers.contains(&StdRuntimeHelper::FmtStdout)
        || file.std_helpers.contains(&StdRuntimeHelper::FmtStderr)
}

fn needs_float_runtime(file: &CFile) -> bool {
    file.std_helpers.contains(&StdRuntimeHelper::FloatOps)
        || file.std_helpers.contains(&StdRuntimeHelper::FloatPrintF64)
        || file.std_helpers.contains(&StdRuntimeHelper::FloatPrintF32)
        || file
            .std_helpers
            .contains(&StdRuntimeHelper::FloatPrintFixed)
        || file.std_helpers.contains(&StdRuntimeHelper::FloatParseF64)
}

fn print_includes(out: &mut String, file: &CFile) {
    // Pure Denim output includes only freestanding C11 headers (alphabetical, minimal).
    if file.needs_trap || file.needs_eprintf {
        out.push_str("#include <stdarg.h>\n");
    }
    out.push_str("#include <stdbool.h>\n");
    let needs_alloc = runtime_mem::needs_alloc_runtime(file);
    let needs_float_rt = needs_float_runtime(file);
    let needs_fmt_int = file.std_helpers.contains(&StdRuntimeHelper::FmtI64)
        || file.std_helpers.contains(&StdRuntimeHelper::FmtU64);
    let needs_stddef = file.needs_stddef_h
        || needs_alloc
        || needs_float_rt
        || needs_fmt_int
        || file.needs_trap
        || file.needs_eprintf
        || file.needs_test_idx
        || needs_write_all(file)
        || file.needs_string_h
        || file.needs_argv
        || needs_any_sim(file)
        || file.std_helpers.contains(&StdRuntimeHelper::FsDir)
        || file.std_helpers.contains(&StdRuntimeHelper::FmtCstr)
        || file.std_helpers.contains(&StdRuntimeHelper::FmtBool);
    if needs_stddef {
        out.push_str("#include <stddef.h>\n");
    }
    out.push_str("#include <stdint.h>\n");
}

fn print_freestanding_externs(out: &mut String, file: &CFile) {
    let needs_alloc = runtime_mem::needs_alloc_runtime(file);
    let needs_float_rt = needs_float_runtime(file);
    let has_sim = needs_any_sim(file);
    let needs_mem = file.needs_string_h || needs_alloc || needs_float_rt || has_sim;
    let needs_heap = needs_alloc
        || file.needs_argv
        || has_sim
        || file.std_helpers.contains(&StdRuntimeHelper::FsDir);
    if needs_mem || needs_heap {
        out.push('\n');
    }
    if needs_mem {
        out.push_str(
            "extern void *(memcpy)(void *, const void *, size_t);\n\
             extern void *(memmove)(void *, const void *, size_t);\n\
             extern void *(memset)(void *, int, size_t);\n\
             extern int (memcmp)(const void *, const void *, size_t);\n",
        );
    }
    if needs_heap {
        out.push_str(
            "extern void *malloc(size_t);\n\
             extern void *realloc(void *, size_t);\n\
             extern void *calloc(size_t, size_t);\n\
             extern void free(void *);\n",
        );
    }
    let needs_linux_sys = file.needs_trap
        || file.needs_eprintf
        || needs_write_all(file)
        || file.std_helpers.contains(&StdRuntimeHelper::StreamWrite)
        || file.std_helpers.contains(&StdRuntimeHelper::StreamClose)
        || file.std_helpers.contains(&StdRuntimeHelper::StreamDrop)
        || file.std_helpers.contains(&StdRuntimeHelper::OsExit)
        || needs_alloc;
    if needs_linux_sys {
        out.push_str(
            "\n#if defined(DENIM_LINUX_SYSCALLS)\n\
             extern intptr_t denim_sys_write(int, const void *, size_t);\n\
             extern int denim_sys_open_trunc(const char *);\n\
             extern int denim_sys_close(int);\n\
             extern _Noreturn void denim_sys_exit(int);\n\
             extern void denim_sys_sigpipe_ignore(void);\n\
             extern _Noreturn void denim_sys_sigpipe_raise(void);\n\
             extern int denim_sys_backtrace(void **, int);\n\
             #endif\n",
        );
    }
}

fn print_str_and_env_helpers(out: &mut String, file: &CFile) {
    let needs_strlen = file.needs_trap
        || file.needs_eprintf
        || file.needs_argv
        || file.std_helpers.contains(&StdRuntimeHelper::FmtCstr)
        || file.std_helpers.contains(&StdRuntimeHelper::FmtBool);
    if needs_strlen {
        out.push_str(
            "\nstatic inline size_t denim_rt_strlen(const char *s) {\n\
             \x20\x20\x20\x20size_t n = 0;\n\
             \x20\x20\x20\x20while (s[n] != '\\0') { n++; }\n\
             \x20\x20\x20\x20return n;\n\
             }\n",
        );
    }
    if file.needs_trap || file.needs_argv {
        out.push_str(
            "\n__attribute__((unused)) static const char *denim_rt_getenv(const char *name) {\n\
             #if defined(DENIM_LINUX_SYSCALLS)\n\
             \x20\x20\x20\x20extern char **environ;\n\
             \x20\x20\x20\x20if (environ == NULL || name == NULL) { return NULL; }\n\
             \x20\x20\x20\x20size_t nlen = denim_rt_strlen(name);\n\
             \x20\x20\x20\x20for (char **ep = environ; *ep != NULL; ep++) {\n\
             \x20\x20\x20\x20\x20\x20\x20\x20const char *e = *ep;\n\
             \x20\x20\x20\x20\x20\x20\x20\x20size_t i = 0;\n\
             \x20\x20\x20\x20\x20\x20\x20\x20while (i < nlen && e[i] == name[i]) { i++; }\n\
             \x20\x20\x20\x20\x20\x20\x20\x20if (i == nlen && e[nlen] == '=') { return e + nlen + 1; }\n\
             \x20\x20\x20\x20}\n\
             \x20\x20\x20\x20return NULL;\n\
             #else\n\
             \x20\x20\x20\x20extern char *getenv(const char *);\n\
             \x20\x20\x20\x20return getenv(name);\n\
             #endif\n\
             }\n",
        );
    }
}

fn print_int_fmt_helpers(out: &mut String, file: &CFile) {
    let needs_u64 = file.needs_trap
        || file.needs_eprintf
        || file.std_helpers.contains(&StdRuntimeHelper::FmtU64)
        || file.std_helpers.contains(&StdRuntimeHelper::FmtI64)
        || runtime_mem::needs_alloc_runtime(file);
    let needs_i64 = file.needs_trap
        || file.needs_eprintf
        || file.std_helpers.contains(&StdRuntimeHelper::FmtI64)
        || runtime_mem::needs_alloc_runtime(file);
    if needs_u64 {
        out.push_str(
            "\n__attribute__((unused)) static size_t denim_rt_fmt_u64_buf(char *out, uint64_t v) {\n\
             \x20\x20\x20\x20char rev[24];\n\
             \x20\x20\x20\x20size_t len = 0;\n\
             \x20\x20\x20\x20do { rev[len++] = (char)('0' + (v % 10u)); v /= 10u; } while (v != 0u);\n\
             \x20\x20\x20\x20for (size_t i = 0; i < len; i++) { out[i] = rev[len - 1u - i]; }\n\
             \x20\x20\x20\x20return len;\n\
             }\n",
        );
    }
    if needs_i64 {
        out.push_str(
            "__attribute__((unused)) static size_t denim_rt_fmt_i64_buf(char *out, int64_t v) {\n\
             \x20\x20\x20\x20if (v < 0) {\n\
             \x20\x20\x20\x20\x20\x20\x20\x20out[0] = '-';\n\
             \x20\x20\x20\x20\x20\x20\x20\x20return 1u + denim_rt_fmt_u64_buf(out + 1, (uint64_t)0 - (uint64_t)v);\n\
             \x20\x20\x20\x20}\n\
             \x20\x20\x20\x20return denim_rt_fmt_u64_buf(out, (uint64_t)v);\n\
             }\n",
        );
    }
    if file.needs_trap {
        out.push_str(
            "static size_t denim_rt_fmt_hex_buf(char *out, uintptr_t v) {\n\
             \x20\x20\x20\x20static const char hex[] = \"0123456789abcdef\";\n\
             \x20\x20\x20\x20char rev[24];\n\
             \x20\x20\x20\x20size_t len = 0;\n\
             \x20\x20\x20\x20do { rev[len++] = hex[v & 0xfu]; v >>= 4; } while (v != 0u);\n\
             \x20\x20\x20\x20for (size_t i = 0; i < len; i++) { out[i] = rev[len - 1u - i]; }\n\
             \x20\x20\x20\x20return len;\n\
             }\n",
        );
    }
}

fn print_stderr_and_vfmt(out: &mut String, file: &CFile) {
    let needs_stderr =
        file.needs_trap || file.needs_eprintf || runtime_mem::needs_alloc_runtime(file);
    if needs_stderr {
        out.push_str(
            "\n__attribute__((unused)) static void denim_rt_stderr_write(const char *s, size_t n) {\n\
             \x20\x20\x20\x20if (n == 0) { return; }\n\
             #if defined(_WIN32)\n\
             \x20\x20\x20\x20DWORD wrote = 0;\n\
             \x20\x20\x20\x20(void)dwin_write(GetStdHandle(STD_ERROR_HANDLE), s, (DWORD)n, &wrote);\n\
             #elif defined(DENIM_LINUX_SYSCALLS)\n\
             \x20\x20\x20\x20size_t done = 0;\n\
             \x20\x20\x20\x20while (done < n) {\n\
             \x20\x20\x20\x20\x20\x20\x20\x20intptr_t w = denim_sys_write(2, s + done, n - done);\n\
             \x20\x20\x20\x20\x20\x20\x20\x20if (w > 0) { done += (size_t)w; } else if (w != -4) { break; }\n\
             \x20\x20\x20\x20}\n\
             #else\n\
             \x20\x20\x20\x20extern intptr_t write(int, const void *, size_t);\n\
             \x20\x20\x20\x20size_t done = 0;\n\
             \x20\x20\x20\x20while (done < n) {\n\
             \x20\x20\x20\x20\x20\x20\x20\x20intptr_t w = write(2, s + done, n - done);\n\
             \x20\x20\x20\x20\x20\x20\x20\x20if (w > 0) { done += (size_t)w; } else { break; }\n\
             \x20\x20\x20\x20}\n\
             #endif\n\
             }\n",
        );
    }
    if file.needs_trap || file.needs_eprintf {
        out.push_str(
            "static void denim_rt_vfmt(void (*emit)(void *, const char *, size_t), void *ctx, const char *fmt, va_list ap) {\n\
             \x20\x20\x20\x20char num[32];\n\
             \x20\x20\x20\x20const char *p = fmt;\n\
             \x20\x20\x20\x20while (*p != '\\0') {\n\
             \x20\x20\x20\x20\x20\x20\x20\x20const char *start = p;\n\
             \x20\x20\x20\x20\x20\x20\x20\x20while (*p != '\\0' && *p != '%') { p++; }\n\
             \x20\x20\x20\x20\x20\x20\x20\x20if (p > start) { emit(ctx, start, (size_t)(p - start)); }\n\
             \x20\x20\x20\x20\x20\x20\x20\x20if (*p == '\\0') { break; }\n\
             \x20\x20\x20\x20\x20\x20\x20\x20p++;\n\
             \x20\x20\x20\x20\x20\x20\x20\x20if (*p == '%') {\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20emit(ctx, \"%\", 1);\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20p++;\n\
             \x20\x20\x20\x20\x20\x20\x20\x20} else if (*p == 's') {\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20const char *s = va_arg(ap, const char *);\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (s == NULL) { s = \"(null)\"; }\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20emit(ctx, s, denim_rt_strlen(s));\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20p++;\n\
             \x20\x20\x20\x20\x20\x20\x20\x20} else if (p[0] == '.' && p[1] == '*' && p[2] == 's') {\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20int n = va_arg(ap, int);\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20const char *s = va_arg(ap, const char *);\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (n > 0 && s != NULL) { emit(ctx, s, (size_t)n); }\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20p += 3;\n\
             \x20\x20\x20\x20\x20\x20\x20\x20} else if (*p == 'd') {\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20size_t n = denim_rt_fmt_i64_buf(num, (int64_t)va_arg(ap, int));\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20emit(ctx, num, n);\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20p++;\n\
             \x20\x20\x20\x20\x20\x20\x20\x20} else if (*p == 'u') {\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20size_t n = denim_rt_fmt_u64_buf(num, (uint64_t)va_arg(ap, unsigned int));\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20emit(ctx, num, n);\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20p++;\n\
             \x20\x20\x20\x20\x20\x20\x20\x20} else if (p[0] == 'l' && p[1] == 'l' && p[2] == 'd') {\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20size_t n = denim_rt_fmt_i64_buf(num, va_arg(ap, int64_t));\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20emit(ctx, num, n);\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20p += 3;\n\
             \x20\x20\x20\x20\x20\x20\x20\x20} else if (p[0] == 'l' && p[1] == 'l' && p[2] == 'u') {\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20size_t n = denim_rt_fmt_u64_buf(num, va_arg(ap, uint64_t));\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20emit(ctx, num, n);\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20p += 3;\n\
             \x20\x20\x20\x20\x20\x20\x20\x20} else if (p[0] == 't' && p[1] == 'd') {\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20size_t n = denim_rt_fmt_i64_buf(num, (int64_t)va_arg(ap, intptr_t));\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20emit(ctx, num, n);\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20p += 2;\n\
             \x20\x20\x20\x20\x20\x20\x20\x20} else {\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20emit(ctx, \"%\", 1);\n\
             \x20\x20\x20\x20\x20\x20\x20\x20}\n\
             \x20\x20\x20\x20}\n\
             }\n",
        );
    }
}

/// How a crash report is written without `<stdio.h>`, `<stdlib.h>` or POSIX/Win32 headers.
fn print_trap_output(out: &mut String) {
    out.push_str(
        "\ntypedef struct {\n\
         #if defined(_WIN32)\n\
         \x20\x20\x20\x20HANDLE tf;\n\
         #else\n\
         \x20\x20\x20\x20int tf;\n\
         #endif\n\
         } denim_rt_trap_sink;\n\
         static void denim_rt_trap_file_write(const denim_rt_trap_sink *sink, const char *s, size_t n) {\n\
         \x20\x20\x20\x20if (n == 0) { return; }\n\
         #if defined(_WIN32)\n\
         \x20\x20\x20\x20if (sink->tf == (HANDLE)(uintptr_t)-1) { return; }\n\
         \x20\x20\x20\x20DWORD wrote = 0;\n\
         \x20\x20\x20\x20(void)WriteFile(sink->tf, s, (DWORD)n, &wrote, NULL);\n\
         #elif defined(DENIM_LINUX_SYSCALLS)\n\
         \x20\x20\x20\x20if (sink->tf < 0) { return; }\n\
         \x20\x20\x20\x20size_t done = 0;\n\
         \x20\x20\x20\x20while (done < n) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20intptr_t w = denim_sys_write(sink->tf, s + done, n - done);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (w > 0) { done += (size_t)w; } else if (w != -4) { break; }\n\
         \x20\x20\x20\x20}\n\
         #else\n\
         \x20\x20\x20\x20if (sink->tf < 0) { return; }\n\
         \x20\x20\x20\x20extern intptr_t write(int, const void *, size_t);\n\
         \x20\x20\x20\x20size_t done = 0;\n\
         \x20\x20\x20\x20while (done < n) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20intptr_t w = write(sink->tf, s + done, n - done);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (w > 0) { done += (size_t)w; } else { break; }\n\
         \x20\x20\x20\x20}\n\
         #endif\n\
         }\n\
         static void denim_rt_trap_both(const denim_rt_trap_sink *sink, const char *s, size_t n) {\n\
         \x20\x20\x20\x20denim_rt_stderr_write(s, n);\n\
         \x20\x20\x20\x20denim_rt_trap_file_write(sink, s, n);\n\
         }\n\
         static void denim_rt_trap_meta(const denim_rt_trap_sink *sink, bool to_stderr, const char *s, size_t n) {\n\
         \x20\x20\x20\x20if (to_stderr) { denim_rt_stderr_write(s, n); }\n\
         \x20\x20\x20\x20else { denim_rt_trap_file_write(sink, s, n); }\n\
         }\n\
         static void denim_rt_trap_emit_escaped(void *ctx, const char *s, size_t n) {\n\
         \x20\x20\x20\x20const denim_rt_trap_sink *sink = (const denim_rt_trap_sink *)ctx;\n\
         \x20\x20\x20\x20static const char hex[] = \"0123456789abcdef\";\n\
         \x20\x20\x20\x20for (size_t i = 0; i < n; i++) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20unsigned char c = (unsigned char)s[i];\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (c == '\\n') { denim_rt_trap_both(sink, \"\\\\n\", 2); }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20else if (c == '\\r') { denim_rt_trap_both(sink, \"\\\\r\", 2); }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20else if (c == '\\t') { denim_rt_trap_both(sink, \"\\\\t\", 2); }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20else if (c == '\\0') { denim_rt_trap_both(sink, \"\\\\0\", 2); }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20else if (c < 0x20 || c == 0x7f) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20char esc[4];\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20esc[0] = '\\\\'; esc[1] = 'x'; esc[2] = hex[c >> 4]; esc[3] = hex[c & 0xf];\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20denim_rt_trap_both(sink, esc, 4);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20} else {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20denim_rt_trap_both(sink, s + i, 1);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20}\n\
         }\n",
    );
}

fn print_trap_runtime(out: &mut String) {
    print_trap_output(out);
    out.push_str(
        "#if defined(__GNUC__) || defined(__clang__)\n\
         #define DENIM_COLD _Noreturn __attribute__((noinline))\n\
         #define DENIM_UNLIKELY(x) __builtin_expect(!!(x), 0)\n\
         #define DENIM_UNREACHABLE() __builtin_unreachable()\n\
         #define DENIM_UNUSED __attribute__((unused))\n\
         #else\n\
         #define DENIM_COLD _Noreturn\n\
         #define DENIM_UNLIKELY(x) (x)\n\
         #define DENIM_UNREACHABLE() ((void)0)\n\
         #define DENIM_UNUSED\n\
         #endif\n\
         static DENIM_COLD void denim_rt_trap(const char *file, int32_t line, int32_t check_id, const char *fmt, ...) {\n\
         \x20\x20\x20\x20denim_rt_trap_sink sink;\n\
         \x20\x20\x20\x20bool has_tf = false;\n\
         \x20\x20\x20\x20bool want_frames = false;\n\
         #if defined(_WIN32)\n\
         \x20\x20\x20\x20extern DWORD GetEnvironmentVariableW(const WCHAR *, WCHAR *, DWORD);\n\
         \x20\x20\x20\x20extern HANDLE CreateFileW(const WCHAR *, DWORD, DWORD, void *, DWORD, DWORD, HANDLE);\n\
         \x20\x20\x20\x20extern BOOL CloseHandle(HANDLE);\n\
         \x20\x20\x20\x20extern unsigned short RtlCaptureStackBackTrace(DWORD, DWORD, void **, DWORD *);\n\
         \x20\x20\x20\x20extern HANDLE GetModuleHandleW(const WCHAR *);\n\
         \x20\x20\x20\x20sink.tf = (HANDLE)(uintptr_t)-1;\n\
         \x20\x20\x20\x20WCHAR tf_path[1024];\n\
         \x20\x20\x20\x20DWORD tf_len = GetEnvironmentVariableW(L\"DENIM_TRAP_FILE\", tf_path, 1024);\n\
         \x20\x20\x20\x20if (tf_len > 0 && tf_len < 1024) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20sink.tf = CreateFileW(tf_path, 0x40000000UL, 3UL, NULL, 2UL, 0x80UL, NULL);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20has_tf = sink.tf != (HANDLE)(uintptr_t)-1;\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20WCHAR tf_flag[2];\n\
         \x20\x20\x20\x20want_frames = has_tf || GetEnvironmentVariableW(L\"DENIM_TRAP_FRAMES\", tf_flag, 2) > 0;\n\
         #else\n\
         \x20\x20\x20\x20sink.tf = -1;\n\
         \x20\x20\x20\x20const char *tf_path = denim_rt_getenv(\"DENIM_TRAP_FILE\");\n\
         \x20\x20\x20\x20if (tf_path != NULL && tf_path[0] != '\\0') {\n\
         #if defined(DENIM_LINUX_SYSCALLS)\n\
         \x20\x20\x20\x20\x20\x20\x20\x20sink.tf = denim_sys_open_trunc(tf_path);\n\
         #elif defined(__APPLE__)\n\
         \x20\x20\x20\x20\x20\x20\x20\x20extern int open(const char *, int, ...);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20sink.tf = open(tf_path, 0x0601, 0666);\n\
         #else\n\
         \x20\x20\x20\x20\x20\x20\x20\x20extern int open(const char *, int, ...);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20sink.tf = open(tf_path, 0x0241, 0666);\n\
         #endif\n\
         \x20\x20\x20\x20\x20\x20\x20\x20has_tf = sink.tf >= 0;\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20want_frames = has_tf || denim_rt_getenv(\"DENIM_TRAP_FRAMES\") != NULL;\n\
         #endif\n\
         \x20\x20\x20\x20char lbuf[24];\n\
         \x20\x20\x20\x20size_t llen = denim_rt_fmt_i64_buf(lbuf, (int64_t)line);\n\
         \x20\x20\x20\x20denim_rt_trap_both(&sink, file, denim_rt_strlen(file));\n\
         \x20\x20\x20\x20denim_rt_trap_both(&sink, \":\", 1);\n\
         \x20\x20\x20\x20denim_rt_trap_both(&sink, lbuf, llen);\n\
         \x20\x20\x20\x20denim_rt_trap_both(&sink, \": trap: \", 8);\n\
         \x20\x20\x20\x20va_list ap;\n\
         \x20\x20\x20\x20va_start(ap, fmt);\n\
         \x20\x20\x20\x20denim_rt_vfmt(denim_rt_trap_emit_escaped, &sink, fmt, ap);\n\
         \x20\x20\x20\x20va_end(ap);\n\
         \x20\x20\x20\x20denim_rt_trap_both(&sink, \"\\n\", 1);\n\
         \x20\x20\x20\x20if (want_frames) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20bool to_stderr = !has_tf;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (check_id > 0) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20char cbuf[24];\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20size_t clen = denim_rt_fmt_i64_buf(cbuf, (int64_t)check_id);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20denim_rt_trap_meta(&sink, to_stderr, \"denim-trap-check: \", 18);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20denim_rt_trap_meta(&sink, to_stderr, cbuf, clen);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20denim_rt_trap_meta(&sink, to_stderr, \"\\n\", 1);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20\x20\x20\x20\x20void *frames[64];\n\
         \x20\x20\x20\x20\x20\x20\x20\x20int n = 0;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20uintptr_t base = 0;\n\
         #if defined(_WIN32)\n\
         \x20\x20\x20\x20\x20\x20\x20\x20n = (int)RtlCaptureStackBackTrace(0, 62, frames, NULL);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20base = (uintptr_t)GetModuleHandleW(NULL);\n\
         #elif defined(DENIM_LINUX_SYSCALLS)\n\
         \x20\x20\x20\x20\x20\x20\x20\x20n = denim_sys_backtrace(frames, 64);\n\
         #elif defined(__APPLE__)\n\
         \x20\x20\x20\x20\x20\x20\x20\x20extern int backtrace(void **, int);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20extern const void *_dyld_get_image_header(uint32_t);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20n = backtrace(frames, 64);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20base = (uintptr_t)_dyld_get_image_header(0);\n\
         #else\n\
         \x20\x20\x20\x20\x20\x20\x20\x20extern int backtrace(void **, int);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20struct denim_dl_info { const char *f; void *b; const char *s; void *a; };\n\
         \x20\x20\x20\x20\x20\x20\x20\x20extern int dladdr(const void *, struct denim_dl_info *);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20static const int denim_rt_anchor = 0;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20struct denim_dl_info info;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20n = backtrace(frames, 64);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (dladdr(&denim_rt_anchor, &info) != 0) { base = (uintptr_t)info.b; }\n\
         #endif\n\
         \x20\x20\x20\x20\x20\x20\x20\x20char hbuf[24];\n\
         \x20\x20\x20\x20\x20\x20\x20\x20denim_rt_trap_meta(&sink, to_stderr, \"denim-trap-frames: 0x\", 21);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20denim_rt_trap_meta(&sink, to_stderr, hbuf, denim_rt_fmt_hex_buf(hbuf, base));\n\
         \x20\x20\x20\x20\x20\x20\x20\x20for (int i = 0; i < n; i++) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20denim_rt_trap_meta(&sink, to_stderr, \" 0x\", 3);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20denim_rt_trap_meta(&sink, to_stderr, hbuf, denim_rt_fmt_hex_buf(hbuf, (uintptr_t)frames[i]));\n\
         \x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20\x20\x20\x20\x20denim_rt_trap_meta(&sink, to_stderr, \"\\n\", 1);\n\
         \x20\x20\x20\x20}\n\
         #if defined(_WIN32)\n\
         \x20\x20\x20\x20if (has_tf) { (void)CloseHandle(sink.tf); }\n\
         #elif defined(DENIM_LINUX_SYSCALLS)\n\
         \x20\x20\x20\x20if (has_tf) { (void)denim_sys_close(sink.tf); }\n\
         #else\n\
         \x20\x20\x20\x20if (has_tf) { extern int close(int); (void)close(sink.tf); }\n\
         #endif\n",
    );
    let _ = writeln!(
        out,
        "#if defined(DENIM_LINUX_SYSCALLS)\n\
         \x20\x20\x20\x20denim_sys_exit({});\n\
         #else\n\
         \x20\x20\x20\x20extern _Noreturn void exit(int);\n\
         \x20\x20\x20\x20exit({});\n\
         #endif\n}}",
        crate::TRAP_EXIT_CODE,
        crate::TRAP_EXIT_CODE
    );
}

/// How `main` reports the `Err` it returns, without `<stdio.h>`.
fn print_eprintf(out: &mut String) {
    out.push_str(
        "\nstatic void denim_rt_eprintf_emit(void *ctx, const char *s, size_t n) {\n\
         \x20\x20\x20\x20(void)ctx;\n\
         \x20\x20\x20\x20denim_rt_stderr_write(s, n);\n\
         }\n\
         __attribute__((unused)) static void denim_rt_eprintf(const char *fmt, ...) {\n\
         \x20\x20\x20\x20va_list ap;\n\
         \x20\x20\x20\x20va_start(ap, fmt);\n\
         \x20\x20\x20\x20denim_rt_vfmt(denim_rt_eprintf_emit, NULL, fmt, ap);\n\
         \x20\x20\x20\x20va_end(ap);\n\
         }\n",
    );
}

fn print_runtime_preamble(out: &mut String, file: &CFile) {
    let needs_alloc = runtime_mem::needs_alloc_runtime(file);
    print_freestanding_externs(out, file);
    if file.needs_trap || file.needs_eprintf || needs_write_all(file) || needs_alloc {
        let _ = write!(out, "\n#if defined(_WIN32)\n{WIN_CONSOLE}#endif\n");
    }
    print_str_and_env_helpers(out, file);
    print_int_fmt_helpers(out, file);
    print_stderr_and_vfmt(out, file);
    if file.needs_eprintf {
        print_eprintf(out);
    }
    if file.needs_test_idx {
        out.push_str(
            "\nstatic int denim_rt_parse_test_idx(const char *s) {\n\
             \x20\x20\x20\x20if (s == NULL || *s < '0' || *s > '9') { return -1; }\n\
             \x20\x20\x20\x20int v = 0;\n\
             \x20\x20\x20\x20while (*s >= '0' && *s <= '9') { v = v * 10 + (*s - '0'); s++; }\n\
             \x20\x20\x20\x20return v;\n\
             }\n",
        );
    }

    // Runtime trap & checked helpers (emitted only when used)
    if file.needs_trap {
        print_trap_runtime(out);
    }

    if needs_alloc {
        out.push_str(
            "\n#ifdef DENIM_CHECK_LEAKS\n\
             static int64_t denim_rt_live_allocs = 0;\n\
             __attribute__((unused)) static void denim_rt_report_leaks(int64_t n) {\n\
             \x20\x20\x20\x20char buf[24];\n\
             \x20\x20\x20\x20denim_rt_stderr_write(\"leak: \", 6);\n\
             \x20\x20\x20\x20denim_rt_stderr_write(buf, denim_rt_fmt_i64_buf(buf, n));\n\
             \x20\x20\x20\x20denim_rt_stderr_write(\" allocations still live\\n\", 24);\n\
             }\n\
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
            let (prefix, fail_prefix, msg) = if is_rem {
                (
                    "denim_rt_check_rem_zero",
                    "denim_rt_fail_rem_zero",
                    "remainder by zero",
                )
            } else {
                (
                    "denim_rt_check_div_zero",
                    "denim_rt_fail_div_zero",
                    "division by zero",
                )
            };
            let _ = write!(
                out,
                "static DENIM_COLD void {fail_prefix}_{suf}(const char *file, int32_t line, int32_t check_id) {{\n\
                 \x20\x20\x20\x20denim_rt_trap(file, line, check_id, \"{msg}\");\n\
                 }}\n\
                 static inline void {prefix}_{suf}({ty} b, void (*fail)(void)) {{\n\
                 \x20\x20\x20\x20if (DENIM_UNLIKELY(b == 0)) {{ fail(); DENIM_UNREACHABLE(); }}\n\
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
                "static DENIM_COLD void denim_rt_fail_div_overflow_{suf}({ty} a, {ty} b, const char *file, int32_t line, int32_t check_id) {{\n\
                 \x20\x20\x20\x20denim_rt_trap(file, line, check_id, \"%lld / %lld overflows {tname}\", (int64_t)a, (int64_t)b);\n\
                 }}\n\
                 static inline void denim_rt_check_div_overflow_{suf}({ty} a, {ty} b, void (*fail)({ty}, {ty})) {{\n\
                 \x20\x20\x20\x20if (DENIM_UNLIKELY(a == {min_s} && b == ({ty})-1)) {{ fail(a, b); DENIM_UNREACHABLE(); }}\n\
                 }}\n"
            );
        }
        RuntimeHelper::CheckShiftRange(k) => print_shift_range_helper(out, k),
        RuntimeHelper::CheckShlOverflow(k) => print_shl_overflow_helper(out, k),
        RuntimeHelper::CheckConvert { from, to } => print_check_convert_helper(out, from, to),
        RuntimeHelper::ConvertFits { from, to } => print_convert_fits_helper(out, from, to),
        RuntimeHelper::CheckBounds => {
            out.push_str(
                "static DENIM_COLD void denim_rt_fail_bounds(intptr_t idx, intptr_t len, const char *file, int32_t line, int32_t check_id) {\n\
                 \x20\x20\x20\x20denim_rt_trap(file, line, check_id, \"index %lld is out of bounds for length %lld\", (int64_t)idx, (int64_t)len);\n\
                 }\n\
                 static inline void denim_rt_check_bounds(intptr_t idx, intptr_t len, void (*fail)(intptr_t, intptr_t)) {\n\
                 \x20\x20\x20\x20if (DENIM_UNLIKELY((uintptr_t)idx >= (uintptr_t)len)) { fail(idx, len); DENIM_UNREACHABLE(); }\n\
                 }\n",
            );
        }
        RuntimeHelper::CheckSlice => {
            out.push_str(
                "static DENIM_COLD void denim_rt_fail_slice(intptr_t start, intptr_t end, intptr_t len, bool inclusive, const char *file, int32_t line, int32_t check_id) {\n\
                 \x20\x20\x20\x20if (inclusive) { denim_rt_trap(file, line, check_id, \"slice bounds %lld..=%lld out of range for length %lld\", (int64_t)start, (int64_t)end, (int64_t)len); }\n\
                 \x20\x20\x20\x20denim_rt_trap(file, line, check_id, \"slice bounds %lld..%lld out of range for length %lld\", (int64_t)start, (int64_t)end, (int64_t)len);\n\
                 }\n\
                 static inline void denim_rt_check_slice(intptr_t start, intptr_t end, intptr_t len, bool inclusive, void (*fail)(intptr_t, intptr_t, intptr_t)) {\n\
                 \x20\x20\x20\x20if (inclusive) {\n\
                 \x20\x20\x20\x20\x20\x20\x20\x20if (DENIM_UNLIKELY(start < 0 || end < start || end >= len)) { fail(start, end, len); DENIM_UNREACHABLE(); }\n\
                 \x20\x20\x20\x20} else {\n\
                 \x20\x20\x20\x20\x20\x20\x20\x20if (DENIM_UNLIKELY(start < 0 || end < start || end > len)) { fail(start, end, len); DENIM_UNREACHABLE(); }\n\
                 \x20\x20\x20\x20}\n\
                 }\n",
            );
        }
        RuntimeHelper::CheckAssert => {
            out.push_str(
                "static DENIM_COLD void denim_rt_fail_assert(const char *file, int32_t line, int32_t check_id) {\n\
                 \x20\x20\x20\x20denim_rt_trap(file, line, check_id, \"assertion failed\");\n\
                 }\n\
                 static inline void denim_rt_check_assert(bool cond, void (*fail)(void)) {\n\
                 \x20\x20\x20\x20if (DENIM_UNLIKELY(!cond)) { fail(); DENIM_UNREACHABLE(); }\n\
                 }\n",
            );
        }
        RuntimeHelper::CheckBorrowDistinct => {
            out.push_str(
                "static DENIM_COLD void denim_rt_fail_borrow_distinct(intptr_t a_lo, intptr_t a_hi, bool a_incl, intptr_t b_lo, intptr_t b_hi, bool b_incl, const char *file, int32_t line, int32_t check_id) {\n\
                 \x20\x20\x20\x20if (a_incl && b_incl && a_lo == a_hi && b_lo == b_hi) {\n\
                 \x20\x20\x20\x20\x20\x20\x20\x20denim_rt_trap(file, line, check_id, \"aliasing mutable borrow: indices %lld and %lld must be distinct\", (int64_t)a_lo, (int64_t)b_lo);\n\
                 \x20\x20\x20\x20}\n\
                 \x20\x20\x20\x20int64_t ae = (int64_t)a_hi + (a_incl ? 1 : 0);\n\
                 \x20\x20\x20\x20int64_t be = (int64_t)b_hi + (b_incl ? 1 : 0);\n\
                 \x20\x20\x20\x20denim_rt_trap(file, line, check_id, \"aliasing mutable borrow: ranges %lld..%lld and %lld..%lld overlap\", (int64_t)a_lo, ae, (int64_t)b_lo, be);\n\
                 }\n\
                 static inline void denim_rt_check_borrow_distinct(intptr_t a_lo, intptr_t a_hi, bool a_incl, intptr_t b_lo, intptr_t b_hi, bool b_incl, void (*fail)(intptr_t, intptr_t, intptr_t, intptr_t)) {\n\
                 \x20\x20\x20\x20bool a_empty = a_incl ? (a_hi < a_lo) : (a_hi <= a_lo);\n\
                 \x20\x20\x20\x20bool b_empty = b_incl ? (b_hi < b_lo) : (b_hi <= b_lo);\n\
                 \x20\x20\x20\x20bool a_before_b = a_incl ? (a_hi < b_lo) : (a_hi <= b_lo);\n\
                 \x20\x20\x20\x20bool b_before_a = b_incl ? (b_hi < a_lo) : (b_hi <= a_lo);\n\
                 \x20\x20\x20\x20if (DENIM_UNLIKELY(!a_empty && !b_empty && !a_before_b && !b_before_a)) {\n\
                 \x20\x20\x20\x20\x20\x20\x20\x20fail(a_lo, a_hi, b_lo, b_hi); DENIM_UNREACHABLE();\n\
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
        ("llu", "(uint64_t)")
    } else {
        ("lld", "(int64_t)")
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
        "denim_rt_trap(file, line, check_id, \"%{fmt} {sym} %{fmt} overflows {tname}\", {cast}a, {cast}b)"
    )
}

fn print_checked_neg_helper(out: &mut String, k: IntKind) {
    let ty = c_int_type(k);
    let uty = c_unsigned_for(k);
    let suf = c_type_suffix(k);
    let min_s = signed_min_expr(k).unwrap_or("INT32_MIN");
    let tname = k.name();
    let neg_expr = if k.bit_width() < 32 {
        format!("({ty})((uint32_t)0 - (uint32_t)({uty})a)")
    } else {
        format!("({ty})(({uty})0 - ({uty})a)")
    };
    let _ = write!(
        out,
        "static DENIM_COLD void denim_rt_fail_neg_{suf}({ty} a, const char *file, int32_t line, int32_t check_id) {{\n\
         \x20\x20\x20\x20denim_rt_trap(file, line, check_id, \"-(%lld) overflows {tname}\", (int64_t)a);\n\
         }}\n\
         static inline {ty} denim_rt_check_neg_{suf}({ty} a, void (*fail)({ty})) {{\n\
         #ifdef DENIM_HAS_OVERFLOW_BUILTINS\n\
         \x20\x20\x20\x20{ty} out = 0;\n\
         \x20\x20\x20\x20if (DENIM_UNLIKELY(__builtin_sub_overflow(({ty})0, a, &out))) {{ fail(a); DENIM_UNREACHABLE(); }}\n\
         \x20\x20\x20\x20return out;\n\
         #else\n\
         \x20\x20\x20\x20if (DENIM_UNLIKELY(a == {min_s})) {{ fail(a); DENIM_UNREACHABLE(); }}\n\
         \x20\x20\x20\x20return {neg_expr};\n\
         #endif\n\
         }}\n"
    );
}

fn print_checked_binop_helper(out: &mut String, op: &str, k: IntKind) {
    let ty = c_int_type(k);
    let suf = c_type_suffix(k);
    let trap = binop_overflow_trap(op, k);
    let fail = "fail(a, b); DENIM_UNREACHABLE()";
    let _ = write!(
        out,
        "static DENIM_COLD void denim_rt_fail_{op}_{suf}({ty} a, {ty} b, const char *file, int32_t line, int32_t check_id) {{\n\
         \x20\x20\x20\x20{trap};\n\
         }}\n\
         DENIM_UNUSED static inline {ty} denim_rt_check_{op}_{suf}({ty} a, {ty} b, void (*fail)({ty}, {ty})) {{\n\
         #ifdef DENIM_HAS_OVERFLOW_BUILTINS\n\
         \x20\x20\x20\x20{ty} out = 0;\n\
         \x20\x20\x20\x20if (DENIM_UNLIKELY(__builtin_{op}_overflow(a, b, &out))) {{ {fail}; }}\n\
         \x20\x20\x20\x20return out;\n\
         #else\n"
    );
    print_checked_binop_fallback(out, op, k, fail);
    out.push_str("#endif\n}\n");
    if op == "add" {
        let loc_fail = format!("denim_rt_fail_add_{suf}(a, b, file, line, check_id)");
        let _ = write!(
            out,
            "DENIM_UNUSED static inline {ty} denim_rt_check_add_{suf}_loc({ty} a, {ty} b, const char *file, int32_t line, int32_t check_id) {{\n\
             #ifdef DENIM_HAS_OVERFLOW_BUILTINS\n\
             \x20\x20\x20\x20{ty} out = 0;\n\
             \x20\x20\x20\x20if (DENIM_UNLIKELY(__builtin_add_overflow(a, b, &out))) {{ {loc_fail}; }}\n\
             \x20\x20\x20\x20return out;\n\
             #else\n"
        );
        print_checked_binop_fallback(out, op, k, &loc_fail);
        out.push_str("#endif\n}\n");
    }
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
            "static DENIM_COLD void denim_rt_fail_shift_range_{suf}(int64_t b, const char *file, int32_t line, int32_t check_id) {{\n\
             \x20\x20\x20\x20denim_rt_trap(file, line, check_id, \"shift count %lld is out of range for {tname} (0..%lld)\", b, (int64_t)(sizeof(intptr_t) * 8));\n\
             }}\n\
             static inline void denim_rt_check_shift_range_{suf}(int64_t b, void (*fail)(int64_t)) {{\n\
             \x20\x20\x20\x20if (DENIM_UNLIKELY((uint64_t)b >= (uint64_t)(sizeof(intptr_t) * 8))) {{ fail(b); DENIM_UNREACHABLE(); }}\n\
             }}\n"
        );
    } else {
        let width = k.bit_width();
        let _ = write!(
            out,
            "static DENIM_COLD void denim_rt_fail_shift_range_{suf}(int64_t b, const char *file, int32_t line, int32_t check_id) {{\n\
             \x20\x20\x20\x20denim_rt_trap(file, line, check_id, \"shift count %lld is out of range for {tname} (0..{width})\", b);\n\
             }}\n\
             static inline void denim_rt_check_shift_range_{suf}(int64_t b, void (*fail)(int64_t)) {{\n\
             \x20\x20\x20\x20if (DENIM_UNLIKELY((uint64_t)b >= (uint64_t){width})) {{ fail(b); DENIM_UNREACHABLE(); }}\n\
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
        "denim_rt_trap(file, line, check_id, \"%{fmt} << %lld overflows {tname}\", {cast}a, b)"
    );
    let fail = "fail(a, b); DENIM_UNREACHABLE()";
    let _ = write!(
        out,
        "static DENIM_COLD void denim_rt_fail_shl_overflow_{suf}({ty} a, int64_t b, const char *file, int32_t line, int32_t check_id) {{\n\
         \x20\x20\x20\x20{trap};\n\
         }}\n"
    );
    if k == IntKind::Int {
        let _ = write!(
            out,
            "static inline void denim_rt_check_shl_overflow_{suf}(intptr_t a, int64_t b, void (*fail)(intptr_t, int64_t)) {{\n\
             \x20\x20\x20\x20uintptr_t ua = (uintptr_t)a;\n\
             \x20\x20\x20\x20uintptr_t limit = (uintptr_t)1 << ((unsigned)(sizeof(intptr_t) * 8 - 1) - (unsigned)b);\n\
             \x20\x20\x20\x20if (a >= 0) {{\n\
             \x20\x20\x20\x20\x20\x20\x20\x20if (DENIM_UNLIKELY(ua >= limit)) {{ {fail}; }}\n\
             \x20\x20\x20\x20}} else {{\n\
             \x20\x20\x20\x20\x20\x20\x20\x20uintptr_t mag = (uintptr_t)0 - ua;\n\
             \x20\x20\x20\x20\x20\x20\x20\x20if (DENIM_UNLIKELY(mag > limit)) {{ {fail}; }}\n\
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
            "static inline void denim_rt_check_shl_overflow_{suf}({ty} a, int64_t b, void (*fail)({ty}, int64_t)) {{\n\
             \x20\x20\x20\x20{ty} res = ({ty})(({promo})a << (unsigned)b);\n\
             \x20\x20\x20\x20if (DENIM_UNLIKELY(({ty})(res >> (unsigned)b) != a)) {{ {fail}; }}\n\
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
            "static inline void denim_rt_check_shl_overflow_{suf}({ty} a, int64_t b, void (*fail)({ty}, int64_t)) {{\n\
             \x20\x20\x20\x20{promo} ua = {ua_init};\n\
             \x20\x20\x20\x20{promo} limit = ({promo})1 << ({max_shift}U - (unsigned)b);\n\
             \x20\x20\x20\x20if (a >= 0) {{\n\
             \x20\x20\x20\x20\x20\x20\x20\x20if (DENIM_UNLIKELY(ua >= limit)) {{ {fail}; }}\n\
             \x20\x20\x20\x20}} else {{\n\
             \x20\x20\x20\x20\x20\x20\x20\x20{promo} mag = {mag_init};\n\
             \x20\x20\x20\x20\x20\x20\x20\x20if (DENIM_UNLIKELY(mag > limit)) {{ {fail}; }}\n\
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
    let conditions = convert_range_conditions(byte_kind(from), to);
    let mut checks = String::new();
    let _ = write!(
        out,
        "static DENIM_COLD void denim_rt_fail_conv_{from_s}_{to_s}({from_ty} v, const char *file, int32_t line, int32_t check_id) {{\n\
         \x20\x20\x20\x20denim_rt_trap(file, line, check_id, \"integer conversion %{fmt} is out of range for {to_name}\", {cast}v);\n\
         }}\n"
    );
    if conditions.is_empty() {
        checks.push_str("    (void)v;\n    (void)fail;\n");
    } else {
        for condition in conditions {
            let _ = writeln!(
                checks,
                "    if (DENIM_UNLIKELY({condition})) {{ fail(v); DENIM_UNREACHABLE(); }}"
            );
        }
    }
    let _ = write!(
        out,
        "static inline void denim_rt_check_conv_{from_s}_{to_s}({from_ty} v, void (*fail)({from_ty})) {{\n\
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
