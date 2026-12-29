//! C11 runtime preamble for capabilities, per-package context, and `std.{io,os,fs,sim}`.

use crate::c_ast::{CFile, StdRuntimeHelper};

/// Emits capability handle typedefs and the per-package context struct before user typedefs.
pub(super) fn print_cap_typedefs(out: &mut String, file: &CFile) {
    if !file.needs_cap_context {
        return;
    }
    out.push_str(
        "\ntypedef struct denim_rt_fs_vtable denim_rt_fs_vtable;\n\
         typedef struct { void *ctx; const denim_rt_fs_vtable *vt; } denim_rt_cap_Fs;\n\
         typedef struct denim_rt_net_vtable denim_rt_net_vtable;\n\
         typedef struct { void *ctx; const denim_rt_net_vtable *vt; } denim_rt_cap_Net;\n\
         typedef struct denim_rt_proc_vtable denim_rt_proc_vtable;\n\
         typedef struct { void *ctx; const denim_rt_proc_vtable *vt; } denim_rt_cap_Proc;\n\
         typedef struct denim_rt_vars_vtable denim_rt_vars_vtable;\n\
         typedef struct { void *ctx; const denim_rt_vars_vtable *vt; } denim_rt_cap_Vars;\n\
         typedef struct denim_rt_clock_vtable denim_rt_clock_vtable;\n\
         typedef struct { void *ctx; const denim_rt_clock_vtable *vt; } denim_rt_cap_Clock;\n\
         typedef struct denim_rt_random_vtable denim_rt_random_vtable;\n\
         typedef struct { void *ctx; const denim_rt_random_vtable *vt; } denim_rt_cap_Random;\n\
         typedef struct { void *ctx; const denim_rt_alloc_vtable *vt; } denim_rt_cap_Alloc;\n\
         typedef struct {\n\
         \x20\x20\x20\x20denim_rt_cap_Fs fs;\n\
         \x20\x20\x20\x20denim_rt_cap_Net net;\n\
         \x20\x20\x20\x20denim_rt_cap_Proc proc;\n\
         \x20\x20\x20\x20denim_rt_cap_Vars vars;\n\
         \x20\x20\x20\x20denim_rt_cap_Clock clock;\n\
         \x20\x20\x20\x20denim_rt_cap_Random random;\n\
         \x20\x20\x20\x20denim_rt_cap_Alloc alloc;\n\
         } denim_rt_context;\n\
         static denim_rt_context denim_rt_ctx;\n",
    );
}

/// Emits vtables, OS capability defaults, context init/cleanup, and `std` C11 shims
/// right after `denim_rt_str` and user typedefs are declared.
pub(super) fn print_std_runtime(out: &mut String, file: &CFile) {
    if file.needs_cap_context {
        print_cap_vtables_and_init(out, file);
    }
    let any_sim = file.std_helpers.contains(&StdRuntimeHelper::SimDiskNew)
        || file.std_helpers.contains(&StdRuntimeHelper::SimDiskAdd)
        || file.std_helpers.contains(&StdRuntimeHelper::SimDiskFs)
        || file.std_helpers.contains(&StdRuntimeHelper::SimDiskDrop);
    if any_sim {
        print_std_sim_disk_helpers(out, file);
    }
    print_std_io_helpers(out, file);
    print_std_os_helpers(out, file);
    print_std_fs_helpers(out, file);
}

fn print_cap_vtables_and_init(out: &mut String, file: &CFile) {
    let has = |h| file.std_helpers.contains(&h);
    let has_fs_dir = has(StdRuntimeHelper::FsDir);
    let has_sim_fs = has(StdRuntimeHelper::SimDiskFs);
    print_cap_vtable_defs(out);
    if has_fs_dir {
        print_fs_dir_type(out);
        if has_sim_fs {
            print_dir_entry_cmp_helper(out);
        }
    }
    print_cap_ctx_init(out);
}

fn print_cap_vtable_defs(out: &mut String) {
    out.push_str(
        "\ntypedef struct {\n\
         \x20\x20\x20\x20denim_rt_str name;\n\
         \x20\x20\x20\x20bool is_dir;\n\
         } denim_rt_dir_entry;\n\
         struct denim_rt_fs_vtable {\n\
         \x20\x20\x20\x20void (*drop)(void *ctx);\n\
         \x20\x20\x20\x20bool (*exists)(void *ctx, denim_rt_str path);\n\
         \x20\x20\x20\x20bool (*is_dir)(void *ctx, denim_rt_str path);\n\
         \x20\x20\x20\x20int (*stat)(void *ctx, denim_rt_str path, uint8_t *out_kind, int64_t *out_size, uint32_t *out_mode, int64_t *out_mtime_ns);\n\
         \x20\x20\x20\x20int (*read)(void *ctx, denim_rt_str path, denim_rt_str *out_data);\n\
         \x20\x20\x20\x20int (*write)(void *ctx, denim_rt_str path, denim_rt_str data);\n\
         \x20\x20\x20\x20int (*open_file)(void *ctx, denim_rt_str path, int mode, intptr_t *out_fd, intptr_t *out_sim);\n\
         \x20\x20\x20\x20int (*open_dir)(void *ctx, denim_rt_str path, intptr_t *out_handle);\n\
         \x20\x20\x20\x20int (*link)(void *ctx, denim_rt_str target, denim_rt_str at);\n\
         \x20\x20\x20\x20int (*read_link)(void *ctx, denim_rt_str path, denim_rt_str *out_target);\n\
         \x20\x20\x20\x20int (*set_mode)(void *ctx, denim_rt_str path, uint32_t mode);\n\
         \x20\x20\x20\x20int (*set_len)(void *ctx, denim_rt_str path, int64_t len);\n\
         \x20\x20\x20\x20denim_rt_str (*temp_dir)(void *ctx);\n\
         };\n\
         struct denim_rt_vars_vtable { void (*drop)(void *ctx); };\n\
         struct denim_rt_net_vtable { void (*drop)(void *ctx); };\n\
         struct denim_rt_proc_vtable { void (*drop)(void *ctx); };\n\
         struct denim_rt_clock_vtable { void (*drop)(void *ctx); };\n\
         struct denim_rt_random_vtable { void (*drop)(void *ctx); };\n\
",
    );
}

fn print_dir_entry_cmp_helper(out: &mut String) {
    out.push_str(
        "static int denim_rt_dir_entry_cmp(const denim_rt_dir_entry *ea, const denim_rt_dir_entry *eb) {\n\
         \x20\x20\x20\x20const unsigned char *sa = (const unsigned char *)(ea->name.data != NULL ? ea->name.data : \"\");\n\
         \x20\x20\x20\x20const unsigned char *sb = (const unsigned char *)(eb->name.data != NULL ? eb->name.data : \"\");\n\
         \x20\x20\x20\x20while (*sa != 0 && *sa == *sb) { sa++; sb++; }\n\
         \x20\x20\x20\x20return (int)*sa - (int)*sb;\n\
         }\n\
         static void denim_rt_dir_sift_down(denim_rt_dir_entry *a, size_t start, size_t end) {\n\
         \x20\x20\x20\x20size_t root = start;\n\
         \x20\x20\x20\x20while (root * 2 + 1 < end) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20size_t child = root * 2 + 1;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (child + 1 < end && denim_rt_dir_entry_cmp(&a[child], &a[child + 1]) < 0) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20child += 1;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (denim_rt_dir_entry_cmp(&a[root], &a[child]) >= 0) { break; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20denim_rt_dir_entry tmp = a[root];\n\
         \x20\x20\x20\x20\x20\x20\x20\x20a[root] = a[child];\n\
         \x20\x20\x20\x20\x20\x20\x20\x20a[child] = tmp;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20root = child;\n\
         \x20\x20\x20\x20}\n\
         }\n\
         static void denim_rt_sort_dir_entries(denim_rt_dir_entry *a, size_t n) {\n\
         \x20\x20\x20\x20if (n < 2) { return; }\n\
         \x20\x20\x20\x20for (size_t i = n / 2; i > 0; i--) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20denim_rt_dir_sift_down(a, i - 1, n);\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20for (size_t end = n - 1; end > 0; end--) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20denim_rt_dir_entry tmp = a[0];\n\
         \x20\x20\x20\x20\x20\x20\x20\x20a[0] = a[end];\n\
         \x20\x20\x20\x20\x20\x20\x20\x20a[end] = tmp;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20denim_rt_dir_sift_down(a, 0, end);\n\
         \x20\x20\x20\x20}\n\
         }\n",
    );
}

fn print_cap_ctx_init(out: &mut String) {
    out.push_str(
        "static const denim_rt_fs_vtable denim_rt_os_fs_vt = { 0 };\n\
         static const denim_rt_vars_vtable denim_rt_os_vars_vt = { NULL };\n\
         static const denim_rt_net_vtable denim_rt_os_net_vt = { NULL };\n\
         static const denim_rt_proc_vtable denim_rt_os_proc_vt = { NULL };\n\
         static const denim_rt_clock_vtable denim_rt_os_clock_vt = { NULL };\n\
         static const denim_rt_random_vtable denim_rt_os_random_vt = { NULL };\n\
         static inline void denim_rt_ctx_init(void) {\n\
         \x20\x20\x20\x20denim_rt_ctx.fs = (denim_rt_cap_Fs){ NULL, &denim_rt_os_fs_vt };\n\
         \x20\x20\x20\x20denim_rt_ctx.net = (denim_rt_cap_Net){ NULL, &denim_rt_os_net_vt };\n\
         \x20\x20\x20\x20denim_rt_ctx.proc = (denim_rt_cap_Proc){ NULL, &denim_rt_os_proc_vt };\n\
         \x20\x20\x20\x20denim_rt_ctx.vars = (denim_rt_cap_Vars){ NULL, &denim_rt_os_vars_vt };\n\
         \x20\x20\x20\x20denim_rt_ctx.clock = (denim_rt_cap_Clock){ NULL, &denim_rt_os_clock_vt };\n\
         \x20\x20\x20\x20denim_rt_ctx.random = (denim_rt_cap_Random){ NULL, &denim_rt_os_random_vt };\n\
         \x20\x20\x20\x20denim_rt_ctx.alloc = (denim_rt_cap_Alloc){ &denim_rt_heap_hdr, &denim_rt_heap_vt };\n\
         }\n\
         static inline void denim_rt_ctx_cleanup(void) {\n\
         }\n",
    );
}

fn print_std_io_helpers(out: &mut String, file: &CFile) {
    let prints = file.std_helpers.contains(&StdRuntimeHelper::FmtStdout)
        || file.std_helpers.contains(&StdRuntimeHelper::FmtStderr);
    // `std.io` writes real streams itself, and needs no more than the signal ignored.
    if prints || file.std_helpers.contains(&StdRuntimeHelper::StreamWrite) {
        out.push_str(
            "\nstatic inline void denim_rt_ignore_sigpipe(void) {\n\
             #if defined(DENIM_LINUX_SYSCALLS)\n\
             \x20\x20\x20\x20denim_sys_sigpipe_ignore();\n\
             #elif !defined(_WIN32)\n\
             \x20\x20\x20\x20extern void (*signal(int, void (*)(int)))(int);\n\
             \x20\x20\x20\x20(void)signal(13, (void (*)(int))1);\n\
             #endif\n\
             }\n",
        );
    }
    if prints {
        print_win_write_all(out);
        out.push_str(
            "#elif defined(DENIM_LINUX_SYSCALLS)\n\
             static inline int denim_rt_write_all(int fd, const void *buf, size_t n, intptr_t *out_n) {\n\
             \x20\x20\x20\x20const uint8_t *p = (const uint8_t *)buf;\n\
             \x20\x20\x20\x20size_t total = 0;\n\
             \x20\x20\x20\x20while (total < n) {\n\
             \x20\x20\x20\x20\x20\x20\x20\x20intptr_t w = denim_sys_write(fd, p + total, n - total);\n\
             \x20\x20\x20\x20\x20\x20\x20\x20if (w > 0) {\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20total += (size_t)w;\n\
             \x20\x20\x20\x20\x20\x20\x20\x20} else if (w == -4) {\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20continue;\n\
             \x20\x20\x20\x20\x20\x20\x20\x20} else {\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (out_n != NULL) { *out_n = (intptr_t)total; }\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20return w == -32 ? 2 : 1;\n\
             \x20\x20\x20\x20\x20\x20\x20\x20}\n\
             \x20\x20\x20\x20}\n\
             \x20\x20\x20\x20if (out_n != NULL) { *out_n = (intptr_t)total; }\n\
             \x20\x20\x20\x20return 0;\n\
             }\n\
             #else\n\
             static inline int denim_rt_write_all(int fd, const void *buf, size_t n, intptr_t *out_n) {\n\
             \x20\x20\x20\x20extern intptr_t write(int, const void *, size_t);\n\
             #if defined(__APPLE__)\n\
             \x20\x20\x20\x20extern int *__error(void);\n\
             #define DENIM_RT_ERRNO (*__error())\n\
             #else\n\
             \x20\x20\x20\x20extern int *__errno_location(void);\n\
             #define DENIM_RT_ERRNO (*__errno_location())\n\
             #endif\n\
             \x20\x20\x20\x20const uint8_t *p = (const uint8_t *)buf;\n\
             \x20\x20\x20\x20size_t total = 0;\n\
             \x20\x20\x20\x20while (total < n) {\n\
             \x20\x20\x20\x20\x20\x20\x20\x20intptr_t w = write(fd, p + total, n - total);\n\
             \x20\x20\x20\x20\x20\x20\x20\x20if (w > 0) {\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20total += (size_t)w;\n\
             \x20\x20\x20\x20\x20\x20\x20\x20} else if (w < 0 && DENIM_RT_ERRNO == 4) {\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20continue;\n\
             \x20\x20\x20\x20\x20\x20\x20\x20} else {\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20int err = DENIM_RT_ERRNO;\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (out_n != NULL) { *out_n = (intptr_t)total; }\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20return err == 32 ? 2 : 1;\n\
             \x20\x20\x20\x20\x20\x20\x20\x20}\n\
             \x20\x20\x20\x20}\n\
             #undef DENIM_RT_ERRNO\n\
             \x20\x20\x20\x20if (out_n != NULL) { *out_n = (intptr_t)total; }\n\
             \x20\x20\x20\x20return 0;\n\
             }\n\
             #endif\n",
        );
    }
    let has_sim_stream = file.std_helpers.contains(&StdRuntimeHelper::SimDiskFs)
        && file.std_helpers.contains(&StdRuntimeHelper::FsOpen);
    // `std.io` reads and writes real streams itself, so these serve simulated ones alone.
    // Without a simulated disk there is no such stream, and the call cannot be reached.
    if file.std_helpers.contains(&StdRuntimeHelper::StreamWrite) {
        let body = if has_sim_stream {
            "\x20\x20\x20\x20(void)fd;\n\x20\x20\x20\x20return denim_rt_sim_stream_write(sim, data, len, out_n);\n"
        } else {
            "\x20\x20\x20\x20(void)fd; (void)sim; (void)data; (void)len; (void)out_n;\n\x20\x20\x20\x20return 2;\n"
        };
        out.push_str(&format!(
            "static inline int denim_rt_stream_write_raw(intptr_t fd, intptr_t sim, const uint8_t *data, intptr_t len, intptr_t *out_n) {{\n{body}}}\n"
        ));
    }
    if file.std_helpers.contains(&StdRuntimeHelper::StreamRead) {
        let body = if has_sim_stream {
            "\x20\x20\x20\x20(void)fd;\n\x20\x20\x20\x20return denim_rt_sim_stream_read(sim, buf, len, out_n);\n"
        } else {
            "\x20\x20\x20\x20(void)fd; (void)sim; (void)buf; (void)len; (void)out_n;\n\x20\x20\x20\x20return 2;\n"
        };
        out.push_str(&format!(
            "static inline int denim_rt_stream_read_raw(intptr_t fd, intptr_t sim, uint8_t *buf, intptr_t len, intptr_t *out_n) {{\n{body}}}\n"
        ));
    }
    if file.std_helpers.contains(&StdRuntimeHelper::StreamClose)
        || file.std_helpers.contains(&StdRuntimeHelper::StreamDrop)
    {
        let sim_dispatch = if has_sim_stream {
            "\x20\x20\x20\x20if (sim != 0) { return denim_rt_sim_stream_close(sim); }\n"
        } else {
            "\x20\x20\x20\x20(void)sim;\n"
        };
        out.push_str(&format!(
            "static inline int denim_rt_stream_close_raw(intptr_t fd, bool owned, intptr_t sim) {{\n\
             {sim_dispatch}\
             \x20\x20\x20\x20if (fd < 0) {{ return 2; }}\n\
             \x20\x20\x20\x20if (owned) {{\n\
             #if defined(_WIN32)\n\
             \x20\x20\x20\x20\x20\x20\x20\x20extern int _close(int);\n\
             \x20\x20\x20\x20\x20\x20\x20\x20return _close((int)fd) == 0 ? 0 : 1;\n\
             #elif defined(DENIM_LINUX_SYSCALLS)\n\
             \x20\x20\x20\x20\x20\x20\x20\x20return denim_sys_close((int)fd) == 0 ? 0 : 1;\n\
             #else\n\
             \x20\x20\x20\x20\x20\x20\x20\x20extern int close(int);\n\
             \x20\x20\x20\x20\x20\x20\x20\x20return close((int)fd) == 0 ? 0 : 1;\n\
             #endif\n\
             \x20\x20\x20\x20}}\n\
             \x20\x20\x20\x20return 0;\n\
             }}\n"
        ));
    }
    if file.std_helpers.contains(&StdRuntimeHelper::StreamDrop) {
        out.push_str(
            "static inline void denim_rt_stream_drop_raw(intptr_t fd, bool owned, intptr_t sim) {\n\
             \x20\x20\x20\x20(void)denim_rt_stream_close_raw(fd, owned, sim);\n\
             }\n",
        );
    }
}

/// `denim_rt_write_all` for Windows, with the same results: 0, 1 for a failure, and 2 when
/// nobody reads the pipe any more. The C runtime's `write` would turn `\n` into `\r\n`.
fn print_win_write_all(out: &mut String) {
    out.push_str(
        "#if defined(_WIN32)\n\
         static inline int denim_rt_write_all(int fd, const void *buf, size_t n, intptr_t *out_n) {\n\
         \x20\x20\x20\x20HANDLE file = GetStdHandle(fd == 2 ? STD_ERROR_HANDLE : STD_OUTPUT_HANDLE);\n\
         \x20\x20\x20\x20const uint8_t *p = (const uint8_t *)buf;\n\
         \x20\x20\x20\x20size_t total = 0;\n\
         \x20\x20\x20\x20while (total < n) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20size_t left = n - total;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20DWORD ask = left < 0x40000000u ? (DWORD)left : 0x40000000u;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20DWORD wrote = 0;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20int ok = dwin_write(file, p + total, ask, &wrote);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (!ok || wrote == 0) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20DWORD why = ok ? 0 : GetLastError();\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (out_n != NULL) { *out_n = (intptr_t)total; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20return why == ERROR_BROKEN_PIPE || why == ERROR_NO_DATA ? 2 : 1;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20\x20\x20\x20\x20total += wrote;\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20if (out_n != NULL) { *out_n = (intptr_t)total; }\n\
         \x20\x20\x20\x20return 0;\n\
         }\n",
    );
}

fn print_std_os_helpers(out: &mut String, file: &CFile) {
    if file.needs_argv {
        out.push_str(
            "\nstatic denim_rt_str *denim_rt_argv_buf = NULL;\n\
             static intptr_t denim_rt_argv_len = 0;\n\
             static inline void denim_rt_argv_init(int argc, char **argv) {\n\
             \x20\x20\x20\x20if (argc <= 0 || argv == NULL) { denim_rt_argv_buf = NULL; denim_rt_argv_len = 0; return; }\n\
             \x20\x20\x20\x20denim_rt_argv_buf = (denim_rt_str *)malloc((size_t)argc * sizeof(denim_rt_str));\n\
             \x20\x20\x20\x20if (denim_rt_argv_buf == NULL) { denim_rt_argv_len = 0; return; }\n\
             \x20\x20\x20\x20denim_rt_argv_len = (intptr_t)argc;\n\
             \x20\x20\x20\x20for (int i = 0; i < argc; i++) {\n\
             \x20\x20\x20\x20\x20\x20\x20\x20const char *s = argv[i] != NULL ? argv[i] : \"\";\n\
             \x20\x20\x20\x20\x20\x20\x20\x20denim_rt_argv_buf[i] = (denim_rt_str){ s, (intptr_t)denim_rt_strlen(s), NULL };\n\
             \x20\x20\x20\x20}\n\
             \x20\x20\x20\x20/* `denim run` starts the program from its cache; this is the name it would have after `denim build`. */\n\
             \x20\x20\x20\x20const char *run_argv0 = denim_rt_getenv(\"DENIM_RUN_ARGV0\");\n\
             \x20\x20\x20\x20if (run_argv0 != NULL) { denim_rt_argv_buf[0] = (denim_rt_str){ run_argv0, (intptr_t)denim_rt_strlen(run_argv0), NULL }; }\n\
             }\n\
             static inline void denim_rt_argv_cleanup(void) {\n\
             \x20\x20\x20\x20free(denim_rt_argv_buf);\n\
             \x20\x20\x20\x20denim_rt_argv_buf = NULL;\n\
             \x20\x20\x20\x20denim_rt_argv_len = 0;\n\
             }\n",
        );
    }
    if file.std_helpers.contains(&StdRuntimeHelper::OsExit) {
        out.push_str(
            "\nstatic _Noreturn void denim_rt_os_exit(intptr_t code) {\n\
             #if defined(DENIM_LINUX_SYSCALLS)\n\
             \x20\x20\x20\x20denim_sys_exit((int)code);\n\
             #else\n\
             \x20\x20\x20\x20extern _Noreturn void exit(int);\n\
             \x20\x20\x20\x20exit((int)code);\n\
             #endif\n\
             }\n",
        );
    }
}

fn print_std_fs_helpers(out: &mut String, file: &CFile) {
    if file.std_helpers.contains(&StdRuntimeHelper::FsExists) {
        out.push_str(
            "\nstatic inline bool denim_rt_fs_exists_raw(denim_rt_str path) {\n\
             \x20\x20\x20\x20if (denim_rt_ctx.fs.vt->exists == NULL) { return false; }\n\
             \x20\x20\x20\x20return denim_rt_ctx.fs.vt->exists(denim_rt_ctx.fs.ctx, path);\n\
             }\n",
        );
    }
    if file.std_helpers.contains(&StdRuntimeHelper::FsIsDir) {
        out.push_str(
            "\nstatic inline bool denim_rt_fs_is_dir_raw(denim_rt_str path) {\n\
             \x20\x20\x20\x20if (denim_rt_ctx.fs.vt->is_dir == NULL) { return false; }\n\
             \x20\x20\x20\x20return denim_rt_ctx.fs.vt->is_dir(denim_rt_ctx.fs.ctx, path);\n\
             }\n",
        );
    }
    if file.std_helpers.contains(&StdRuntimeHelper::FsStat) {
        out.push_str(
            "\nstatic inline int denim_rt_fs_stat_raw(denim_rt_str path, uint8_t *out_kind, int64_t *out_size, uint32_t *out_mode, int64_t *out_mtime_ns) {\n\
             \x20\x20\x20\x20if (denim_rt_ctx.fs.vt->stat == NULL) { return 3; }\n\
             \x20\x20\x20\x20return denim_rt_ctx.fs.vt->stat(denim_rt_ctx.fs.ctx, path, out_kind, out_size, out_mode, out_mtime_ns);\n\
             }\n",
        );
    }
    if file.std_helpers.contains(&StdRuntimeHelper::FsRead) {
        out.push_str(
            "\nstatic inline int denim_rt_fs_read_raw(denim_rt_str path, denim_rt_str *out_data) {\n\
             \x20\x20\x20\x20return denim_rt_ctx.fs.vt->read(denim_rt_ctx.fs.ctx, path, out_data);\n\
             }\n",
        );
    }
    if file.std_helpers.contains(&StdRuntimeHelper::FsWrite) {
        out.push_str(
            "\nstatic inline int denim_rt_fs_write_raw(denim_rt_str path, denim_rt_str data) {\n\
             \x20\x20\x20\x20return denim_rt_ctx.fs.vt->write(denim_rt_ctx.fs.ctx, path, data);\n\
             }\n",
        );
    }
    if file.std_helpers.contains(&StdRuntimeHelper::FsOpen) {
        out.push_str(
            "\nstatic inline int denim_rt_fs_open_raw(denim_rt_str path, int mode, intptr_t fd, intptr_t *out_fd, intptr_t *out_sim) {\n\
             \x20\x20\x20\x20if (denim_rt_ctx.fs.vt->open_file == NULL) { *out_fd = fd; *out_sim = 0; return 0; }\n\
             \x20\x20\x20\x20return denim_rt_ctx.fs.vt->open_file(denim_rt_ctx.fs.ctx, path, mode, out_fd, out_sim);\n\
             }\n",
        );
    }
    if file.std_helpers.contains(&StdRuntimeHelper::FsDir) {
        print_std_fs_dir_helpers(out);
    }
    print_std_fs_mut_helpers(out, file);
}

fn print_std_fs_mut_helpers(out: &mut String, file: &CFile) {
    let has = |h| file.std_helpers.contains(&h);
    if has(StdRuntimeHelper::FsLink) {
        out.push_str(
            "\nstatic inline int denim_rt_fs_link_raw(denim_rt_str target, denim_rt_str at) {\n\
             \x20\x20\x20\x20if (denim_rt_ctx.fs.vt->link == NULL) { return 3; }\n\
             \x20\x20\x20\x20return denim_rt_ctx.fs.vt->link(denim_rt_ctx.fs.ctx, target, at);\n\
             }\n",
        );
    }
    if has(StdRuntimeHelper::FsReadLink) {
        out.push_str(
            "\nstatic inline int denim_rt_fs_read_link_raw(denim_rt_str path, denim_rt_str *out_target) {\n\
             \x20\x20\x20\x20if (denim_rt_ctx.fs.vt->read_link == NULL) { return 3; }\n\
             \x20\x20\x20\x20return denim_rt_ctx.fs.vt->read_link(denim_rt_ctx.fs.ctx, path, out_target);\n\
             }\n",
        );
    }
    if has(StdRuntimeHelper::FsSetMode) {
        out.push_str(
            "\nstatic inline int denim_rt_fs_set_mode_raw(denim_rt_str path, uint32_t mode) {\n\
             \x20\x20\x20\x20if (denim_rt_ctx.fs.vt->set_mode == NULL) { return 3; }\n\
             \x20\x20\x20\x20return denim_rt_ctx.fs.vt->set_mode(denim_rt_ctx.fs.ctx, path, mode);\n\
             }\n",
        );
    }
    if has(StdRuntimeHelper::FsSetLen) {
        out.push_str(
            "\nstatic inline int denim_rt_fs_set_len_raw(denim_rt_str path, int64_t len) {\n\
             \x20\x20\x20\x20if (denim_rt_ctx.fs.vt->set_len == NULL) { return 3; }\n\
             \x20\x20\x20\x20return denim_rt_ctx.fs.vt->set_len(denim_rt_ctx.fs.ctx, path, len);\n\
             }\n",
        );
    }
    if has(StdRuntimeHelper::FsTempDir) {
        out.push_str(
            "\nstatic inline denim_rt_str denim_rt_fs_temp_dir_raw(void) {\n\
             \x20\x20\x20\x20if (denim_rt_ctx.fs.vt->temp_dir == NULL) { return (denim_rt_str){ \"\", 0, NULL }; }\n\
             \x20\x20\x20\x20return denim_rt_ctx.fs.vt->temp_dir(denim_rt_ctx.fs.ctx);\n\
             }\n",
        );
    }
}

fn print_std_fs_dir_helpers(out: &mut String) {
    out.push_str(
        "\nstatic inline int denim_rt_fs_dir_open_raw(denim_rt_str path, intptr_t *out_handle) {\n\
         \x20\x20\x20\x20if (denim_rt_ctx.fs.vt->open_dir == NULL) { return 3; }\n\
         \x20\x20\x20\x20return denim_rt_ctx.fs.vt->open_dir(denim_rt_ctx.fs.ctx, path, out_handle);\n\
         }\n\
         static inline bool denim_rt_fs_dir_next_raw(intptr_t handle, denim_rt_dir_entry *out_ent) {\n\
         \x20\x20\x20\x20denim_rt_fs_dir *d = (denim_rt_fs_dir *)handle;\n\
         \x20\x20\x20\x20if (d == NULL || d->idx >= d->len) { return false; }\n\
         \x20\x20\x20\x20void *al = denim_rt_cur_alloc();\n\
         \x20\x20\x20\x20denim_rt_dir_entry src = d->items[d->idx++];\n\
         \x20\x20\x20\x20size_t nlen = src.name.len > 0 ? (size_t)src.name.len : 0;\n\
         \x20\x20\x20\x20char *nbuf = (char *)denim_rt_a_alloc(al, nlen + 1);\n\
         \x20\x20\x20\x20if (nbuf == NULL) { return false; }\n\
         \x20\x20\x20\x20if (nlen > 0 && src.name.data != NULL) { memcpy(nbuf, src.name.data, nlen); }\n\
         \x20\x20\x20\x20nbuf[nlen] = '\\0';\n\
         \x20\x20\x20\x20out_ent->name = (denim_rt_str){ nbuf, (intptr_t)nlen, al };\n\
         \x20\x20\x20\x20out_ent->is_dir = src.is_dir;\n\
         \x20\x20\x20\x20return true;\n\
         }\n\
         static inline void denim_rt_fs_dir_drop_raw(intptr_t handle) {\n\
         \x20\x20\x20\x20denim_rt_fs_dir *d = (denim_rt_fs_dir *)handle;\n\
         \x20\x20\x20\x20if (d == NULL) { return; }\n\
         \x20\x20\x20\x20for (size_t i = 0; i < d->len; i++) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20free((void *)(uintptr_t)d->items[i].name.data);\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20free(d->items);\n\
         \x20\x20\x20\x20free(d);\n\
         }\n",
    );
}

/// What a listing of a simulated folder holds.
fn print_fs_dir_type(out: &mut String) {
    out.push_str(
        "typedef struct {\n\
         \x20\x20\x20\x20denim_rt_dir_entry *items;\n\
         \x20\x20\x20\x20size_t len;\n\
         \x20\x20\x20\x20size_t idx;\n\
         } denim_rt_fs_dir;\n",
    );
}

fn print_std_sim_disk_helpers(out: &mut String, file: &CFile) {
    out.push_str(
        "\ntypedef struct {\n\
         \x20\x20\x20\x20denim_rt_str *paths;\n\
         \x20\x20\x20\x20denim_rt_str *vals;\n\
         \x20\x20\x20\x20uint8_t *kinds;\n\
         \x20\x20\x20\x20uint32_t *modes;\n\
         \x20\x20\x20\x20int64_t *mtimes_ns;\n\
         \x20\x20\x20\x20int64_t next_mtime_ns;\n\
         \x20\x20\x20\x20size_t len;\n\
         \x20\x20\x20\x20size_t cap;\n\
         } denim_rt_sim_fs_state;\n",
    );
    let need_write = file.std_helpers.contains(&StdRuntimeHelper::SimDiskAdd)
        || file.std_helpers.contains(&StdRuntimeHelper::SimDiskFs);
    if need_write {
        print_sim_disk_rw_helpers(out);
    }
    if file.std_helpers.contains(&StdRuntimeHelper::SimDiskNew) {
        out.push_str(
            "static inline intptr_t denim_rt_sim_disk_new(void) {\n\
             \x20\x20\x20\x20return (intptr_t)calloc(1, sizeof(denim_rt_sim_fs_state));\n\
             }\n",
        );
    }
    if file.std_helpers.contains(&StdRuntimeHelper::SimDiskAdd) {
        out.push_str(
            "static inline intptr_t denim_rt_sim_disk_add(intptr_t handle, denim_rt_str path, denim_rt_str content) {\n\
             \x20\x20\x20\x20denim_rt_sim_fs_state *st = (denim_rt_sim_fs_state *)handle;\n\
             \x20\x20\x20\x20if (st == NULL) { st = (denim_rt_sim_fs_state *)calloc(1, sizeof(denim_rt_sim_fs_state)); }\n\
             \x20\x20\x20\x20if (st != NULL) { (void)denim_rt_sim_fs_write(st, path, content); }\n\
             \x20\x20\x20\x20return (intptr_t)st;\n\
             }\n",
        );
    }
    if file.std_helpers.contains(&StdRuntimeHelper::SimDiskFs) {
        print_sim_disk_fs_vtable(out, file);
    }
    if file.std_helpers.contains(&StdRuntimeHelper::SimDiskDrop) {
        out.push_str(
            "static inline void denim_rt_sim_disk_drop(intptr_t handle) {\n\
             \x20\x20\x20\x20denim_rt_sim_fs_state *st = (denim_rt_sim_fs_state *)handle;\n\
             \x20\x20\x20\x20if (st == NULL) { return; }\n\
             \x20\x20\x20\x20for (size_t i = 0; i < st->len; i++) {\n\
             \x20\x20\x20\x20\x20\x20\x20\x20free((void *)(uintptr_t)st->paths[i].data);\n\
             \x20\x20\x20\x20\x20\x20\x20\x20free((void *)(uintptr_t)st->vals[i].data);\n\
             \x20\x20\x20\x20}\n\
             \x20\x20\x20\x20free(st->paths);\n\
             \x20\x20\x20\x20free(st->vals);\n\
             \x20\x20\x20\x20free(st->kinds);\n\
             \x20\x20\x20\x20free(st->modes);\n\
             \x20\x20\x20\x20free(st->mtimes_ns);\n\
             \x20\x20\x20\x20free(st);\n\
             }\n",
        );
    }
}

fn print_sim_disk_stat_helpers(out: &mut String, has_fs_exists: bool, has_fs_is_dir: bool) {
    out.push_str(
        "static int denim_rt_sim_fs_stat(void *ctx, denim_rt_str path, uint8_t *out_kind, int64_t *out_size, uint32_t *out_mode, int64_t *out_mtime_ns) {\n\
         \x20\x20\x20\x20denim_rt_sim_fs_state *st = (denim_rt_sim_fs_state *)ctx;\n\
         \x20\x20\x20\x20if (st == NULL || st->len == 0) { return 1; }\n\
         \x20\x20\x20\x20int idx = denim_rt_sim_find_raw(st, path);\n\
         \x20\x20\x20\x20if (idx >= 0) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20size_t i = (size_t)idx;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20*out_kind = st->kinds[i];\n\
         \x20\x20\x20\x20\x20\x20\x20\x20*out_size = st->vals[i].len > 0 ? (int64_t)st->vals[i].len : 0;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20*out_mode = st->modes[i];\n\
         \x20\x20\x20\x20\x20\x20\x20\x20*out_mtime_ns = st->mtimes_ns[i];\n\
         \x20\x20\x20\x20\x20\x20\x20\x20return 0;\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20const char *q = path.data != NULL ? path.data : \"\";\n\
         \x20\x20\x20\x20size_t qlen = path.len > 0 ? (size_t)path.len : 0;\n\
         \x20\x20\x20\x20while (qlen > 1 && q[qlen - 1] == '/') { qlen -= 1; }\n\
         \x20\x20\x20\x20bool is_root = (qlen == 0 || (qlen == 1 && q[0] == '.'));\n\
         \x20\x20\x20\x20bool is_slash = (qlen == 1 && q[0] == '/');\n\
         \x20\x20\x20\x20if (!is_root && !is_slash && qlen >= 2 && q[0] == '.' && q[1] == '/') { q += 2; qlen -= 2; }\n\
         \x20\x20\x20\x20for (size_t i = 0; i < st->len; i++) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20const char *p = st->paths[i].data != NULL ? st->paths[i].data : \"\";\n\
         \x20\x20\x20\x20\x20\x20\x20\x20size_t plen = st->paths[i].len > 0 ? (size_t)st->paths[i].len : 0;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (!is_slash && plen >= 2 && p[0] == '.' && p[1] == '/') { p += 2; plen -= 2; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (is_root) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (plen > 0 && p[0] != '/') { *out_kind = 2; *out_size = 0; *out_mode = 0755u; *out_mtime_ns = 0; return 0; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20} else if (is_slash) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (plen > 1 && p[0] == '/') { *out_kind = 2; *out_size = 0; *out_mode = 0755u; *out_mtime_ns = 0; return 0; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20} else if (plen > qlen + 1 && memcmp(p, q, qlen) == 0 && p[qlen] == '/') {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20*out_kind = 2; *out_size = 0; *out_mode = 0755u; *out_mtime_ns = 0; return 0;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20return 1;\n\
         }\n",
    );
    if has_fs_exists {
        out.push_str(
            "static bool denim_rt_sim_fs_exists(void *ctx, denim_rt_str path) {\n\
             \x20\x20\x20\x20uint8_t kind = 0;\n\
             \x20\x20\x20\x20int64_t sz = 0;\n\
             \x20\x20\x20\x20uint32_t mode = 0;\n\
             \x20\x20\x20\x20int64_t mtime_ns = 0;\n\
             \x20\x20\x20\x20return denim_rt_sim_fs_stat(ctx, path, &kind, &sz, &mode, &mtime_ns) == 0;\n\
             }\n",
        );
    }
    if has_fs_is_dir {
        out.push_str(
            "static bool denim_rt_sim_fs_is_dir(void *ctx, denim_rt_str path) {\n\
             \x20\x20\x20\x20if (path.len <= 0) { return false; }\n\
             \x20\x20\x20\x20uint8_t kind = 0;\n\
             \x20\x20\x20\x20int64_t sz = 0;\n\
             \x20\x20\x20\x20uint32_t mode = 0;\n\
             \x20\x20\x20\x20int64_t mtime_ns = 0;\n\
             \x20\x20\x20\x20return denim_rt_sim_fs_stat(ctx, path, &kind, &sz, &mode, &mtime_ns) == 0 && kind == 2;\n\
             }\n",
        );
    }
}

fn print_sim_disk_fs_vtable(out: &mut String, file: &CFile) {
    let has_fs_exists = file.std_helpers.contains(&StdRuntimeHelper::FsExists);
    let has_fs_is_dir = file.std_helpers.contains(&StdRuntimeHelper::FsIsDir);
    let has_fs_stat = file.std_helpers.contains(&StdRuntimeHelper::FsStat);
    let has_fs_open = file.std_helpers.contains(&StdRuntimeHelper::FsOpen);
    let has_fs_dir = file.std_helpers.contains(&StdRuntimeHelper::FsDir);
    let has_fs_link = file.std_helpers.contains(&StdRuntimeHelper::FsLink);
    let has_fs_read_link = file.std_helpers.contains(&StdRuntimeHelper::FsReadLink);
    let has_fs_set_mode = file.std_helpers.contains(&StdRuntimeHelper::FsSetMode);
    let has_fs_set_len = file.std_helpers.contains(&StdRuntimeHelper::FsSetLen);
    if has_fs_exists || has_fs_is_dir || has_fs_stat {
        print_sim_disk_stat_helpers(out, has_fs_exists, has_fs_is_dir);
    }
    if has_fs_dir {
        print_sim_disk_collect_dir_helper(out);
    }
    if has_fs_open {
        print_sim_stream_open_helper(out);
        print_sim_stream_io_helpers(out, file);
    }
    if has_fs_dir {
        print_sim_dir_open_helper(out);
    }
    if has_fs_link {
        out.push_str(
            "static int denim_rt_sim_fs_link(void *ctx, denim_rt_str target, denim_rt_str at) {\n\
             \x20\x20\x20\x20denim_rt_sim_fs_state *st = (denim_rt_sim_fs_state *)ctx;\n\
             \x20\x20\x20\x20if (st == NULL) { return 3; }\n\
             \x20\x20\x20\x20if (denim_rt_sim_find_raw(st, at) >= 0) { return 4; }\n\
             \x20\x20\x20\x20return denim_rt_sim_append(st, at, target, 3, 0777u);\n\
             }\n",
        );
    }
    if has_fs_read_link {
        out.push_str(
            "static int denim_rt_sim_fs_read_link(void *ctx, denim_rt_str path, denim_rt_str *out_target) {\n\
             \x20\x20\x20\x20denim_rt_sim_fs_state *st = (denim_rt_sim_fs_state *)ctx;\n\
             \x20\x20\x20\x20if (st == NULL) { return 1; }\n\
             \x20\x20\x20\x20int idx = denim_rt_sim_find_raw(st, path);\n\
             \x20\x20\x20\x20if (idx < 0) { return 1; }\n\
             \x20\x20\x20\x20if (st->kinds[idx] != 3) { return 3; }\n\
             \x20\x20\x20\x20denim_rt_str v = st->vals[idx];\n\
             \x20\x20\x20\x20size_t n = v.len > 0 ? (size_t)v.len : 0;\n\
             \x20\x20\x20\x20void *al = denim_rt_cur_alloc();\n\
             \x20\x20\x20\x20char *buf = (char *)denim_rt_a_alloc(al, n + 1);\n\
             \x20\x20\x20\x20if (buf == NULL) { return 3; }\n\
             \x20\x20\x20\x20if (n > 0 && v.data != NULL) { memcpy(buf, v.data, n); }\n\
             \x20\x20\x20\x20buf[n] = '\\0';\n\
             \x20\x20\x20\x20*out_target = (denim_rt_str){ buf, v.len, al };\n\
             \x20\x20\x20\x20return 0;\n\
             }\n",
        );
    }
    if has_fs_set_mode {
        out.push_str(
            "static int denim_rt_sim_fs_set_mode(void *ctx, denim_rt_str path, uint32_t mode) {\n\
             \x20\x20\x20\x20denim_rt_sim_fs_state *st = (denim_rt_sim_fs_state *)ctx;\n\
             \x20\x20\x20\x20if (st == NULL) { return 1; }\n\
             \x20\x20\x20\x20int idx = denim_rt_sim_resolve_idx(st, path, true);\n\
             \x20\x20\x20\x20if (idx < 0) { return 1; }\n\
             \x20\x20\x20\x20st->modes[idx] = mode & 07777u;\n\
             \x20\x20\x20\x20return 0;\n\
             }\n",
        );
    }
    if has_fs_set_len {
        out.push_str(
            "static int denim_rt_sim_fs_set_len(void *ctx, denim_rt_str path, int64_t len) {\n\
             \x20\x20\x20\x20if (len < 0) { return 3; }\n\
             \x20\x20\x20\x20denim_rt_sim_fs_state *st = (denim_rt_sim_fs_state *)ctx;\n\
             \x20\x20\x20\x20if (st == NULL) { return 1; }\n\
             \x20\x20\x20\x20int idx = denim_rt_sim_resolve_idx(st, path, true);\n\
             \x20\x20\x20\x20if (idx < 0) { return 1; }\n\
             \x20\x20\x20\x20if (st->kinds[idx] != 1) { return 3; }\n\
             \x20\x20\x20\x20size_t n = (size_t)len;\n\
             \x20\x20\x20\x20char *buf = (char *)calloc(n + 1, 1);\n\
             \x20\x20\x20\x20if (buf == NULL) { return 3; }\n\
             \x20\x20\x20\x20size_t old_n = st->vals[idx].len > 0 ? (size_t)st->vals[idx].len : 0;\n\
             \x20\x20\x20\x20size_t copy_n = old_n < n ? old_n : n;\n\
             \x20\x20\x20\x20if (copy_n > 0 && st->vals[idx].data != NULL) { memcpy(buf, st->vals[idx].data, copy_n); }\n\
             \x20\x20\x20\x20free((void *)(uintptr_t)st->vals[idx].data);\n\
             \x20\x20\x20\x20st->vals[idx] = (denim_rt_str){ buf, (intptr_t)n, NULL };\n\
             \x20\x20\x20\x20st->next_mtime_ns += 1;\n\
             \x20\x20\x20\x20st->mtimes_ns[idx] = st->next_mtime_ns;\n\
             \x20\x20\x20\x20return 0;\n\
             }\n",
        );
    }
    let sim_exists_fn = if has_fs_exists {
        "denim_rt_sim_fs_exists"
    } else {
        "NULL"
    };
    let sim_is_dir_fn = if has_fs_is_dir {
        "denim_rt_sim_fs_is_dir"
    } else {
        "NULL"
    };
    let sim_stat_fn = if has_fs_exists || has_fs_is_dir || has_fs_stat {
        "denim_rt_sim_fs_stat"
    } else {
        "NULL"
    };
    let sim_open_fn = if has_fs_open {
        "denim_rt_sim_fs_open"
    } else {
        "NULL"
    };
    let sim_dir_fn = if has_fs_dir {
        "denim_rt_sim_fs_dir_open"
    } else {
        "NULL"
    };
    let sim_link_fn = if has_fs_link {
        "denim_rt_sim_fs_link"
    } else {
        "NULL"
    };
    let sim_read_link_fn = if has_fs_read_link {
        "denim_rt_sim_fs_read_link"
    } else {
        "NULL"
    };
    let sim_set_mode_fn = if has_fs_set_mode {
        "denim_rt_sim_fs_set_mode"
    } else {
        "NULL"
    };
    let sim_set_len_fn = if has_fs_set_len {
        "denim_rt_sim_fs_set_len"
    } else {
        "NULL"
    };
    let sim_temp_dir_fn = if file.std_helpers.contains(&StdRuntimeHelper::FsTempDir) {
        out.push_str(
            "static denim_rt_str denim_rt_sim_fs_temp_dir(void *ctx) {\n\
             \x20\x20\x20\x20(void)ctx;\n\
             \x20\x20\x20\x20return (denim_rt_str){ \"/tmp\", 4, NULL };\n\
             }\n",
        );
        "denim_rt_sim_fs_temp_dir"
    } else {
        "NULL"
    };
    out.push_str(&format!(
        "static int denim_rt_sim_fs_read(void *ctx, denim_rt_str path, denim_rt_str *out_data) {{\n\
         \x20\x20\x20\x20denim_rt_sim_fs_state *st = (denim_rt_sim_fs_state *)ctx;\n\
         \x20\x20\x20\x20if (st == NULL) {{ return 1; }}\n\
         \x20\x20\x20\x20int idx = denim_rt_sim_resolve_idx(st, path, true);\n\
         \x20\x20\x20\x20if (idx < 0 || st->kinds[idx] != 1) {{ return 1; }}\n\
         \x20\x20\x20\x20denim_rt_str v = st->vals[idx];\n\
         \x20\x20\x20\x20size_t n = v.len > 0 ? (size_t)v.len : 0;\n\
         \x20\x20\x20\x20void *al = denim_rt_cur_alloc();\n\
         \x20\x20\x20\x20char *buf = (char *)denim_rt_a_alloc(al, n + 1);\n\
         \x20\x20\x20\x20if (buf == NULL) {{ return 3; }}\n\
         \x20\x20\x20\x20if (n > 0 && v.data != NULL) {{ memcpy(buf, v.data, n); }}\n\
         \x20\x20\x20\x20buf[n] = '\\0';\n\
         \x20\x20\x20\x20*out_data = (denim_rt_str){{ buf, v.len, al }};\n\
         \x20\x20\x20\x20return 0;\n\
         }}\n\
         static const denim_rt_fs_vtable denim_rt_sim_fs_vt = {{ NULL, {sim_exists_fn}, {sim_is_dir_fn}, {sim_stat_fn}, denim_rt_sim_fs_read, denim_rt_sim_fs_write, {sim_open_fn}, {sim_dir_fn}, {sim_link_fn}, {sim_read_link_fn}, {sim_set_mode_fn}, {sim_set_len_fn}, {sim_temp_dir_fn} }};\n\
         static inline denim_rt_cap_Fs denim_rt_sim_disk_fs(intptr_t handle) {{\n\
         \x20\x20\x20\x20return (denim_rt_cap_Fs){{ (void *)handle, &denim_rt_sim_fs_vt }};\n\
         }}\n",
    ));
}

fn print_sim_disk_collect_dir_helper(out: &mut String) {
    out.push_str(
        "static int denim_rt_sim_fs_collect_dir(denim_rt_sim_fs_state *st, denim_rt_str path, void *al, denim_rt_dir_entry **out_items, size_t *out_count) {\n\
         \x20\x20\x20\x20if (st == NULL || st->len == 0) { return 1; }\n\
         \x20\x20\x20\x20const char *q = path.data != NULL ? path.data : \"\";\n\
         \x20\x20\x20\x20size_t qlen = path.len > 0 ? (size_t)path.len : 0;\n\
         \x20\x20\x20\x20while (qlen > 1 && q[qlen - 1] == '/') { qlen -= 1; }\n\
         \x20\x20\x20\x20bool is_root = (qlen == 0 || (qlen == 1 && q[0] == '.'));\n\
         \x20\x20\x20\x20bool is_slash = (qlen == 1 && q[0] == '/');\n\
         \x20\x20\x20\x20if (!is_root && !is_slash && qlen >= 2 && q[0] == '.' && q[1] == '/') { q += 2; qlen -= 2; }\n\
         \x20\x20\x20\x20denim_rt_dir_entry *items = NULL;\n\
         \x20\x20\x20\x20size_t count = 0, cap = 0;\n\
         \x20\x20\x20\x20for (size_t i = 0; i < st->len; i++) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20const char *p = st->paths[i].data != NULL ? st->paths[i].data : \"\";\n\
         \x20\x20\x20\x20\x20\x20\x20\x20size_t plen = st->paths[i].len > 0 ? (size_t)st->paths[i].len : 0;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (!is_slash && plen >= 2 && p[0] == '.' && p[1] == '/') { p += 2; plen -= 2; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20const char *rem = NULL;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20size_t rlen = 0;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (is_root) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (plen > 0 && p[0] != '/') { rem = p; rlen = plen; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20} else if (is_slash) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (plen > 1 && p[0] == '/') { rem = p + 1; rlen = plen - 1; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20} else if (plen > qlen + 1 && memcmp(p, q, qlen) == 0 && p[qlen] == '/') {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20rem = p + qlen + 1; rlen = plen - qlen - 1;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (rem == NULL || rlen == 0) { continue; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20size_t nlen = rlen;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20bool is_dir = false;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20for (size_t k = 0; k < rlen; k++) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (rem[k] == '/') { nlen = k; is_dir = true; break; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (nlen == 0) { continue; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20bool dup = false;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20for (size_t j = 0; j < count; j++) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if ((size_t)items[j].name.len == nlen && memcmp(items[j].name.data, rem, nlen) == 0) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20items[j].is_dir = items[j].is_dir || is_dir; dup = true; break;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (dup) { continue; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (count == cap) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20size_t ncap = cap == 0 ? 8 : cap * 2;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20denim_rt_dir_entry *ni = (denim_rt_dir_entry *)realloc(items, ncap * sizeof(denim_rt_dir_entry));\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (ni == NULL) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20for (size_t j = 0; j < count; j++) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (al != NULL) { denim_rt_a_free(al, (void *)(uintptr_t)items[j].name.data, (size_t)items[j].name.len + 1); }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20else { free((void *)(uintptr_t)items[j].name.data); }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20free(items); return 3;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20items = ni; cap = ncap;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20\x20\x20\x20\x20char *nbuf = al != NULL ? (char *)denim_rt_a_alloc(al, nlen + 1) : (char *)malloc(nlen + 1);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (nbuf == NULL) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20for (size_t j = 0; j < count; j++) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (al != NULL) { denim_rt_a_free(al, (void *)(uintptr_t)items[j].name.data, (size_t)items[j].name.len + 1); }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20else { free((void *)(uintptr_t)items[j].name.data); }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20free(items); return 3;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20\x20\x20\x20\x20memcpy(nbuf, rem, nlen);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20nbuf[nlen] = '\\0';\n\
         \x20\x20\x20\x20\x20\x20\x20\x20items[count].name = (denim_rt_str){ nbuf, (intptr_t)nlen, al };\n\
         \x20\x20\x20\x20\x20\x20\x20\x20items[count].is_dir = is_dir;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20count += 1;\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20if (count == 0) { free(items); return 1; }\n\
         \x20\x20\x20\x20if (count > 1) { denim_rt_sort_dir_entries(items, count); }\n\
         \x20\x20\x20\x20*out_items = items;\n\
         \x20\x20\x20\x20*out_count = count;\n\
         \x20\x20\x20\x20return 0;\n\
         }\n",
    );
}

fn print_sim_dir_open_helper(out: &mut String) {
    out.push_str(
        "static int denim_rt_sim_fs_dir_open(void *ctx, denim_rt_str path, intptr_t *out_handle) {\n\
         \x20\x20\x20\x20denim_rt_dir_entry *items = NULL;\n\
         \x20\x20\x20\x20size_t count = 0;\n\
         \x20\x20\x20\x20int rc = denim_rt_sim_fs_collect_dir((denim_rt_sim_fs_state *)ctx, path, NULL, &items, &count);\n\
         \x20\x20\x20\x20if (rc != 0) { return rc; }\n\
         \x20\x20\x20\x20denim_rt_fs_dir *d = (denim_rt_fs_dir *)calloc(1, sizeof(denim_rt_fs_dir));\n\
         \x20\x20\x20\x20if (d == NULL) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20for (size_t i = 0; i < count; i++) { free((void *)(uintptr_t)items[i].name.data); }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20free(items); return 3;\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20d->items = items;\n\
         \x20\x20\x20\x20d->len = count;\n\
         \x20\x20\x20\x20*out_handle = (intptr_t)d;\n\
         \x20\x20\x20\x20return 0;\n\
         }\n",
    );
}

fn print_sim_stream_open_helper(out: &mut String) {
    out.push_str(
        "typedef struct {\n\
         \x20\x20\x20\x20denim_rt_sim_fs_state *st;\n\
         \x20\x20\x20\x20denim_rt_str path;\n\
         \x20\x20\x20\x20size_t pos;\n\
         \x20\x20\x20\x20int mode;\n\
         } denim_rt_sim_stream;\n\
         static int denim_rt_sim_find_idx(denim_rt_sim_fs_state *st, denim_rt_str path) {\n\
         \x20\x20\x20\x20if (st == NULL) { return -1; }\n\
         \x20\x20\x20\x20for (size_t i = 0; i < st->len; i++) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (denim_rt_sim_str_eq(st->paths[i], path)) { return (int)i; }\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20return -1;\n\
         }\n\
         static int denim_rt_sim_fs_open(void *ctx, denim_rt_str path, int mode, intptr_t *out_fd, intptr_t *out_sim) {\n\
         \x20\x20\x20\x20denim_rt_sim_fs_state *st = (denim_rt_sim_fs_state *)ctx;\n\
         \x20\x20\x20\x20if (st == NULL) { return mode == 0 ? 1 : 3; }\n\
         \x20\x20\x20\x20int idx = denim_rt_sim_find_idx(st, path);\n\
         \x20\x20\x20\x20if (mode == 0) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (idx < 0) { return 1; }\n\
         \x20\x20\x20\x20} else if (mode == 1) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20denim_rt_str empty = { \"\", 0, NULL };\n\
         \x20\x20\x20\x20\x20\x20\x20\x20int rc = denim_rt_sim_fs_write(st, path, empty);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (rc != 0) { return rc; }\n\
         \x20\x20\x20\x20} else if (idx < 0) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20denim_rt_str empty = { \"\", 0, NULL };\n\
         \x20\x20\x20\x20\x20\x20\x20\x20int rc = denim_rt_sim_fs_write(st, path, empty);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (rc != 0) { return rc; }\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20idx = denim_rt_sim_find_idx(st, path);\n\
         \x20\x20\x20\x20if (idx < 0) { return 3; }\n\
         \x20\x20\x20\x20denim_rt_sim_stream *sf = (denim_rt_sim_stream *)calloc(1, sizeof(denim_rt_sim_stream));\n\
         \x20\x20\x20\x20if (sf == NULL) { return 3; }\n\
         \x20\x20\x20\x20char *pdup = denim_rt_sim_dup(path);\n\
         \x20\x20\x20\x20if (pdup == NULL) { free(sf); return 3; }\n\
         \x20\x20\x20\x20sf->st = st;\n\
         \x20\x20\x20\x20sf->path = (denim_rt_str){ pdup, path.len, NULL };\n\
         \x20\x20\x20\x20sf->mode = mode;\n\
         \x20\x20\x20\x20sf->pos = mode == 2 ? (size_t)st->vals[idx].len : 0;\n\
         \x20\x20\x20\x20*out_fd = -1;\n\
         \x20\x20\x20\x20*out_sim = (intptr_t)sf;\n\
         \x20\x20\x20\x20return 0;\n\
         }\n",
    );
}

fn print_sim_stream_io_helpers(out: &mut String, file: &CFile) {
    if file.std_helpers.contains(&StdRuntimeHelper::StreamRead) {
        out.push_str(
            "static inline int denim_rt_sim_stream_read(intptr_t sim, uint8_t *buf, intptr_t len, intptr_t *out_n) {\n\
             \x20\x20\x20\x20denim_rt_sim_stream *sf = (denim_rt_sim_stream *)sim;\n\
             \x20\x20\x20\x20if (sf == NULL) { return 2; }\n\
             \x20\x20\x20\x20if (sf->mode != 0) { return 3; }\n\
             \x20\x20\x20\x20if (len <= 0 || buf == NULL) { *out_n = 0; return 0; }\n\
             \x20\x20\x20\x20int idx = denim_rt_sim_find_idx(sf->st, sf->path);\n\
             \x20\x20\x20\x20if (idx < 0) { return 1; }\n\
             \x20\x20\x20\x20denim_rt_str v = sf->st->vals[idx];\n\
             \x20\x20\x20\x20size_t vlen = v.len > 0 ? (size_t)v.len : 0;\n\
             \x20\x20\x20\x20if (sf->pos >= vlen) { *out_n = 0; return 0; }\n\
             \x20\x20\x20\x20size_t rem = vlen - sf->pos;\n\
             \x20\x20\x20\x20size_t take = (size_t)len < rem ? (size_t)len : rem;\n\
             \x20\x20\x20\x20memcpy(buf, v.data + sf->pos, take);\n\
             \x20\x20\x20\x20sf->pos += take;\n\
             \x20\x20\x20\x20*out_n = (intptr_t)take;\n\
             \x20\x20\x20\x20return 0;\n\
             }\n",
        );
    }
    if file.std_helpers.contains(&StdRuntimeHelper::StreamWrite) {
        out.push_str(
            "static inline int denim_rt_sim_stream_write(intptr_t sim, const uint8_t *data, intptr_t len, intptr_t *out_n) {\n\
             \x20\x20\x20\x20denim_rt_sim_stream *sf = (denim_rt_sim_stream *)sim;\n\
             \x20\x20\x20\x20if (sf == NULL) { return 2; }\n\
             \x20\x20\x20\x20if (sf->mode == 0) { return 3; }\n\
             \x20\x20\x20\x20int idx = denim_rt_sim_find_idx(sf->st, sf->path);\n\
             \x20\x20\x20\x20if (idx < 0) { return 1; }\n\
             \x20\x20\x20\x20size_t n = (len > 0 && data != NULL) ? (size_t)len : 0;\n\
             \x20\x20\x20\x20size_t cur_len = sf->st->vals[idx].len > 0 ? (size_t)sf->st->vals[idx].len : 0;\n\
             \x20\x20\x20\x20if (sf->mode == 2) { sf->pos = cur_len; }\n\
             \x20\x20\x20\x20size_t new_len = sf->pos + n > cur_len ? sf->pos + n : cur_len;\n\
             \x20\x20\x20\x20char *nb = (char *)malloc(new_len + 1);\n\
             \x20\x20\x20\x20if (nb == NULL) { return 1; }\n\
             \x20\x20\x20\x20if (cur_len > 0 && sf->st->vals[idx].data != NULL) { memcpy(nb, sf->st->vals[idx].data, cur_len); }\n\
             \x20\x20\x20\x20if (n > 0) { memcpy(nb + sf->pos, data, n); }\n\
             \x20\x20\x20\x20nb[new_len] = '\\0';\n\
             \x20\x20\x20\x20free((void *)(uintptr_t)sf->st->vals[idx].data);\n\
             \x20\x20\x20\x20sf->st->vals[idx] = (denim_rt_str){ nb, (intptr_t)new_len, NULL };\n\
             \x20\x20\x20\x20sf->pos += n;\n\
             \x20\x20\x20\x20if (out_n != NULL) { *out_n = (intptr_t)n; }\n\
             \x20\x20\x20\x20return 0;\n\
             }\n",
        );
    }
    if file.std_helpers.contains(&StdRuntimeHelper::StreamClose)
        || file.std_helpers.contains(&StdRuntimeHelper::StreamDrop)
    {
        out.push_str(
            "static inline int denim_rt_sim_stream_close(intptr_t sim) {\n\
             \x20\x20\x20\x20denim_rt_sim_stream *sf = (denim_rt_sim_stream *)sim;\n\
             \x20\x20\x20\x20if (sf == NULL) { return 2; }\n\
             \x20\x20\x20\x20free((void *)(uintptr_t)sf->path.data);\n\
             \x20\x20\x20\x20free(sf);\n\
             \x20\x20\x20\x20return 0;\n\
             }\n",
        );
    }
}

fn print_sim_disk_rw_helpers(out: &mut String) {
    out.push_str(
        "static char *denim_rt_sim_dup(denim_rt_str s) {\n\
         \x20\x20\x20\x20size_t n = s.len > 0 ? (size_t)s.len : 0;\n\
         \x20\x20\x20\x20char *p = (char *)malloc(n + 1);\n\
         \x20\x20\x20\x20if (p == NULL) { return NULL; }\n\
         \x20\x20\x20\x20if (n > 0 && s.data != NULL) { memcpy(p, s.data, n); }\n\
         \x20\x20\x20\x20p[n] = '\\0';\n\
         \x20\x20\x20\x20return p;\n\
         }\n\
         static bool denim_rt_sim_str_eq(denim_rt_str a, denim_rt_str b) {\n\
         \x20\x20\x20\x20if (a.len != b.len) { return false; }\n\
         \x20\x20\x20\x20if (a.len <= 0) { return true; }\n\
         \x20\x20\x20\x20return memcmp(a.data, b.data, (size_t)a.len) == 0;\n\
         }\n\
         static int denim_rt_sim_find_raw(denim_rt_sim_fs_state *st, denim_rt_str path) {\n\
         \x20\x20\x20\x20if (st == NULL) { return -1; }\n\
         \x20\x20\x20\x20for (size_t i = 0; i < st->len; i++) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (denim_rt_sim_str_eq(st->paths[i], path)) { return (int)i; }\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20const char *q = path.data != NULL ? path.data : \"\";\n\
         \x20\x20\x20\x20size_t qlen = path.len > 0 ? (size_t)path.len : 0;\n\
         \x20\x20\x20\x20if (qlen >= 2 && q[0] == '.' && q[1] == '/') { q += 2; qlen -= 2; }\n\
         \x20\x20\x20\x20for (size_t i = 0; i < st->len; i++) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20const char *p = st->paths[i].data != NULL ? st->paths[i].data : \"\";\n\
         \x20\x20\x20\x20\x20\x20\x20\x20size_t plen = st->paths[i].len > 0 ? (size_t)st->paths[i].len : 0;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (plen >= 2 && p[0] == '.' && p[1] == '/') { p += 2; plen -= 2; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (plen == qlen && (qlen == 0 || memcmp(p, q, qlen) == 0)) { return (int)i; }\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20return -1;\n\
         }\n\
         static int denim_rt_sim_resolve_idx(denim_rt_sim_fs_state *st, denim_rt_str path, bool follow) {\n\
         \x20\x20\x20\x20int idx = denim_rt_sim_find_raw(st, path);\n\
         \x20\x20\x20\x20if (!follow || idx < 0) { return idx; }\n\
         \x20\x20\x20\x20for (int hop = 0; hop < 16 && idx >= 0 && st->kinds[idx] == 3; hop++) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20denim_rt_str tgt = st->vals[idx];\n\
         \x20\x20\x20\x20\x20\x20\x20\x20int next = denim_rt_sim_find_raw(st, tgt);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (next < 0 && tgt.len > 0 && tgt.data != NULL && tgt.data[0] != '/') {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20const char *lp = st->paths[idx].data;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20size_t lplen = st->paths[idx].len > 0 ? (size_t)st->paths[idx].len : 0;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20size_t slash = 0;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20for (size_t k = 0; k < lplen; k++) { if (lp[k] == '/') { slash = k + 1; } }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (slash > 0) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20size_t jlen = slash + (size_t)tgt.len;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20char *jbuf = (char *)malloc(jlen + 1);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (jbuf != NULL) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20memcpy(jbuf, lp, slash);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20memcpy(jbuf + slash, tgt.data, (size_t)tgt.len);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20jbuf[jlen] = '\\0';\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20next = denim_rt_sim_find_raw(st, (denim_rt_str){ jbuf, (intptr_t)jlen, NULL });\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20free(jbuf);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20\x20\x20\x20\x20idx = next;\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20if (idx >= 0 && st->kinds[idx] == 3) { return -1; }\n\
         \x20\x20\x20\x20return idx;\n\
         }\n\
         static int denim_rt_sim_append(denim_rt_sim_fs_state *st, denim_rt_str path, denim_rt_str val, uint8_t kind, uint32_t mode) {\n\
         \x20\x20\x20\x20if (st->len == st->cap) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20size_t ncap = st->cap == 0 ? 4 : st->cap * 2;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20denim_rt_str *np = (denim_rt_str *)realloc(st->paths, ncap * sizeof(denim_rt_str));\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (np != NULL) { st->paths = np; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20denim_rt_str *nv = (denim_rt_str *)realloc(st->vals, ncap * sizeof(denim_rt_str));\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (nv != NULL) { st->vals = nv; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20uint8_t *nk = (uint8_t *)realloc(st->kinds, ncap * sizeof(uint8_t));\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (nk != NULL) { st->kinds = nk; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20uint32_t *nm = (uint32_t *)realloc(st->modes, ncap * sizeof(uint32_t));\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (nm != NULL) { st->modes = nm; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20int64_t *nt = (int64_t *)realloc(st->mtimes_ns, ncap * sizeof(int64_t));\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (nt != NULL) { st->mtimes_ns = nt; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (np == NULL || nv == NULL || nk == NULL || nm == NULL || nt == NULL) { return 3; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20st->cap = ncap;\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20char *kp = denim_rt_sim_dup(path);\n\
         \x20\x20\x20\x20char *vp = denim_rt_sim_dup(val);\n\
         \x20\x20\x20\x20if (kp == NULL || vp == NULL) { free(kp); free(vp); return 3; }\n\
         \x20\x20\x20\x20st->paths[st->len] = (denim_rt_str){ kp, path.len, NULL };\n\
         \x20\x20\x20\x20st->vals[st->len] = (denim_rt_str){ vp, val.len, NULL };\n\
         \x20\x20\x20\x20st->kinds[st->len] = kind;\n\
         \x20\x20\x20\x20st->modes[st->len] = mode & 07777u;\n\
         \x20\x20\x20\x20st->next_mtime_ns += 1;\n\
         \x20\x20\x20\x20st->mtimes_ns[st->len] = st->next_mtime_ns;\n\
         \x20\x20\x20\x20st->len += 1;\n\
         \x20\x20\x20\x20return 0;\n\
         }\n\
         static int denim_rt_sim_fs_write(void *ctx, denim_rt_str path, denim_rt_str data) {\n\
         \x20\x20\x20\x20denim_rt_sim_fs_state *st = (denim_rt_sim_fs_state *)ctx;\n\
         \x20\x20\x20\x20if (st == NULL) { return 3; }\n\
         \x20\x20\x20\x20int idx = denim_rt_sim_resolve_idx(st, path, true);\n\
         \x20\x20\x20\x20if (idx >= 0) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20char *nv = denim_rt_sim_dup(data);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (nv == NULL) { return 3; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20free((void *)(uintptr_t)st->vals[idx].data);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20st->vals[idx] = (denim_rt_str){ nv, data.len, NULL };\n\
         \x20\x20\x20\x20\x20\x20\x20\x20st->next_mtime_ns += 1;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20st->mtimes_ns[idx] = st->next_mtime_ns;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20return 0;\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20return denim_rt_sim_append(st, path, data, 1, 0644u);\n\
         }\n",
    );
}
