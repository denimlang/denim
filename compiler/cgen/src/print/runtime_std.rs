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
    print_std_proc_helpers(out, file);
}

fn print_cap_vtables_and_init(out: &mut String, file: &CFile) {
    let has = |h| file.std_helpers.contains(&h);
    let has_fs_list = has(StdRuntimeHelper::FsList);
    let has_fs_dir = has(StdRuntimeHelper::FsDir);
    let has_sim_fs = has(StdRuntimeHelper::SimDiskFs);
    print_cap_vtable_defs(out);
    print_os_fs_and_vars_impls(out);
    if has(StdRuntimeHelper::FsExists) {
        print_os_fs_exists_impl(out);
    }
    if has(StdRuntimeHelper::FsIsDir) {
        print_os_fs_is_dir_impl(out);
    }
    if has(StdRuntimeHelper::FsStat) {
        print_os_fs_stat_impl(out);
    }
    if has(StdRuntimeHelper::OsVars) {
        print_os_vars_list_impl(out);
    }
    if has_fs_list || (has_fs_dir && has_sim_fs) {
        print_dir_entry_cmp_helper(out);
    }
    if has_fs_list {
        print_os_fs_list_impl(out);
    }
    if has(StdRuntimeHelper::FsOpen) {
        print_os_fs_open_impl(out);
    }
    if has_fs_dir {
        print_os_fs_dir_impl(out);
    }
    print_os_fs_mut_impls(out, file);
    if has(StdRuntimeHelper::ProcRun) || has(StdRuntimeHelper::ProcStatus) {
        print_os_proc_run_support(out);
    }
    if has(StdRuntimeHelper::ProcRun) {
        print_os_proc_run_helpers(out);
        print_os_proc_run_impl(out);
    }
    if has(StdRuntimeHelper::ProcStatus) {
        print_os_proc_status_impl(out);
    }
    print_cap_ctx_init(out, file);
}

fn print_cap_vtable_defs(out: &mut String) {
    out.push_str(
        "\ntypedef struct {\n\
         \x20\x20\x20\x20denim_rt_str name;\n\
         \x20\x20\x20\x20bool is_dir;\n\
         } denim_rt_dir_entry;\n\
         typedef struct {\n\
         \x20\x20\x20\x20denim_rt_str name;\n\
         \x20\x20\x20\x20denim_rt_str value;\n\
         } denim_rt_env_var;\n\
         struct denim_rt_fs_vtable {\n\
         \x20\x20\x20\x20void (*drop)(void *ctx);\n\
         \x20\x20\x20\x20bool (*exists)(void *ctx, denim_rt_str path);\n\
         \x20\x20\x20\x20bool (*is_dir)(void *ctx, denim_rt_str path);\n\
         \x20\x20\x20\x20int (*stat)(void *ctx, denim_rt_str path, uint8_t *out_kind, int64_t *out_size, uint32_t *out_mode, int64_t *out_mtime_ns);\n\
         \x20\x20\x20\x20int (*read)(void *ctx, denim_rt_str path, denim_rt_str *out_data);\n\
         \x20\x20\x20\x20int (*write)(void *ctx, denim_rt_str path, denim_rt_str data);\n\
         \x20\x20\x20\x20int (*list)(void *ctx, denim_rt_str path, denim_rt_dir_entry **out_items, intptr_t *out_len, void **out_alloc);\n\
         \x20\x20\x20\x20int (*open_file)(void *ctx, denim_rt_str path, int mode, intptr_t *out_fd, intptr_t *out_sim);\n\
         \x20\x20\x20\x20int (*open_dir)(void *ctx, denim_rt_str path, intptr_t *out_handle);\n\
         \x20\x20\x20\x20int (*mkdir)(void *ctx, denim_rt_str path);\n\
         \x20\x20\x20\x20int (*mkdir_all)(void *ctx, denim_rt_str path);\n\
         \x20\x20\x20\x20int (*remove)(void *ctx, denim_rt_str path);\n\
         \x20\x20\x20\x20int (*remove_all)(void *ctx, denim_rt_str path);\n\
         \x20\x20\x20\x20int (*rename)(void *ctx, denim_rt_str from, denim_rt_str to, int *out_which);\n\
         \x20\x20\x20\x20int (*copy)(void *ctx, denim_rt_str from, denim_rt_str to, int *out_which);\n\
         \x20\x20\x20\x20int (*copy_all)(void *ctx, denim_rt_str from, denim_rt_str to, int *out_which);\n\
         \x20\x20\x20\x20int (*link)(void *ctx, denim_rt_str target, denim_rt_str at);\n\
         \x20\x20\x20\x20int (*read_link)(void *ctx, denim_rt_str path, denim_rt_str *out_target);\n\
         \x20\x20\x20\x20int (*set_mode)(void *ctx, denim_rt_str path, uint32_t mode);\n\
         \x20\x20\x20\x20int (*set_len)(void *ctx, denim_rt_str path, int64_t len);\n\
         \x20\x20\x20\x20int (*real_path)(void *ctx, denim_rt_str path, denim_rt_str *out_path);\n\
         \x20\x20\x20\x20denim_rt_str (*temp_dir)(void *ctx);\n\
         \x20\x20\x20\x20int (*make_temp_dir)(void *ctx, denim_rt_str prefix, denim_rt_str *out_path);\n\
         };\n\
         struct denim_rt_vars_vtable {\n\
         \x20\x20\x20\x20void (*drop)(void *ctx);\n\
         \x20\x20\x20\x20bool (*get)(void *ctx, denim_rt_str name, denim_rt_str *out_val);\n\
         \x20\x20\x20\x20int (*list)(void *ctx, denim_rt_env_var **out_items, intptr_t *out_len, void **out_alloc);\n\
         };\n\
         struct denim_rt_net_vtable { void (*drop)(void *ctx); };\n\
         struct denim_rt_proc_vtable {\n\
         \x20\x20\x20\x20void (*drop)(void *ctx);\n\
         \x20\x20\x20\x20int (*run)(void *ctx, denim_rt_str bin, const denim_rt_str *args, intptr_t args_len, bool has_dir, denim_rt_str dir, bool has_env, const denim_rt_env_var *env, intptr_t env_len, denim_rt_str input, uint8_t *out_exit_tag, intptr_t *out_exit_val, denim_rt_str *out_stdout, denim_rt_str *out_stderr);\n\
         \x20\x20\x20\x20int (*status)(void *ctx, denim_rt_str bin, const denim_rt_str *args, intptr_t args_len, bool has_dir, denim_rt_str dir, bool has_env, const denim_rt_env_var *env, intptr_t env_len, denim_rt_str input, uint8_t *out_exit_tag, intptr_t *out_exit_val);\n\
         };\n\
         struct denim_rt_clock_vtable { void (*drop)(void *ctx); };\n\
         struct denim_rt_random_vtable { void (*drop)(void *ctx); };\n\
         static char *denim_rt_to_cstr(denim_rt_str s) {\n\
         \x20\x20\x20\x20size_t n = s.len > 0 ? (size_t)s.len : 0;\n\
         \x20\x20\x20\x20char *buf = (char *)malloc(n + 1);\n\
         \x20\x20\x20\x20if (buf == NULL) { return NULL; }\n\
         \x20\x20\x20\x20if (n > 0 && s.data != NULL) { memcpy(buf, s.data, n); }\n\
         \x20\x20\x20\x20buf[n] = '\\0';\n\
         \x20\x20\x20\x20return buf;\n\
         }\n",
    );
}

fn print_os_fs_and_vars_impls(out: &mut String) {
    out.push_str(
        "static int denim_rt_errno_to_fs_err(int err) {\n\
         \x20\x20\x20\x20if (err == ENOENT) { return 1; }\n\
         \x20\x20\x20\x20if (err == EACCES) { return 2; }\n\
         \x20\x20\x20\x20if (err == EEXIST) { return 4; }\n\
         \x20\x20\x20\x20return 3;\n\
         }\n\
         static int denim_rt_os_fs_read(void *ctx, denim_rt_str path, denim_rt_str *out_data) {\n\
         \x20\x20\x20\x20(void)ctx;\n\
         \x20\x20\x20\x20char *cpath = denim_rt_to_cstr(path);\n\
         \x20\x20\x20\x20if (cpath == NULL) { return 3; }\n\
         \x20\x20\x20\x20FILE *f = fopen(cpath, \"rb\");\n\
         \x20\x20\x20\x20free(cpath);\n\
         \x20\x20\x20\x20if (f == NULL) { return denim_rt_errno_to_fs_err(errno); }\n\
         \x20\x20\x20\x20if (fseek(f, 0, SEEK_END) != 0) { fclose(f); return 3; }\n\
         \x20\x20\x20\x20long sz = ftell(f);\n\
         \x20\x20\x20\x20if (sz < 0 || fseek(f, 0, SEEK_SET) != 0) { fclose(f); return 3; }\n\
         \x20\x20\x20\x20size_t n = (size_t)sz;\n\
         \x20\x20\x20\x20void *al = denim_rt_cur_alloc();\n\
         \x20\x20\x20\x20char *buf = (char *)denim_rt_a_alloc(al, n + 1);\n\
         \x20\x20\x20\x20if (buf == NULL) { fclose(f); return 3; }\n\
         \x20\x20\x20\x20size_t got = n > 0 ? fread(buf, 1, n, f) : 0;\n\
         \x20\x20\x20\x20int had_err = ferror(f);\n\
         \x20\x20\x20\x20fclose(f);\n\
         \x20\x20\x20\x20if (had_err) { denim_rt_a_free(al, buf, n + 1); return 3; }\n\
         \x20\x20\x20\x20buf[got] = '\\0';\n\
         \x20\x20\x20\x20out_data->data = buf;\n\
         \x20\x20\x20\x20out_data->len = (intptr_t)got;\n\
         \x20\x20\x20\x20out_data->alloc = al;\n\
         \x20\x20\x20\x20return 0;\n\
         }\n\
         static int denim_rt_os_fs_write(void *ctx, denim_rt_str path, denim_rt_str data) {\n\
         \x20\x20\x20\x20(void)ctx;\n\
         \x20\x20\x20\x20char *cpath = denim_rt_to_cstr(path);\n\
         \x20\x20\x20\x20if (cpath == NULL) { return 3; }\n\
         \x20\x20\x20\x20FILE *f = fopen(cpath, \"wb\");\n\
         \x20\x20\x20\x20free(cpath);\n\
         \x20\x20\x20\x20if (f == NULL) { return denim_rt_errno_to_fs_err(errno); }\n\
         \x20\x20\x20\x20size_t n = data.len > 0 ? (size_t)data.len : 0;\n\
         \x20\x20\x20\x20size_t wrote = (n > 0 && data.data != NULL) ? fwrite(data.data, 1, n, f) : 0;\n\
         \x20\x20\x20\x20int close_rc = fclose(f);\n\
         \x20\x20\x20\x20if (wrote != n || close_rc != 0) { return 3; }\n\
         \x20\x20\x20\x20return 0;\n\
         }\n\
         static bool denim_rt_os_vars_get(void *ctx, denim_rt_str name, denim_rt_str *out_val) {\n\
         \x20\x20\x20\x20(void)ctx;\n\
         \x20\x20\x20\x20char *cname = denim_rt_to_cstr(name);\n\
         \x20\x20\x20\x20if (cname == NULL) { return false; }\n\
         \x20\x20\x20\x20const char *val = getenv(cname);\n\
         \x20\x20\x20\x20free(cname);\n\
         \x20\x20\x20\x20if (val == NULL) { return false; }\n\
         \x20\x20\x20\x20out_val->data = val;\n\
         \x20\x20\x20\x20out_val->len = (intptr_t)strlen(val);\n\
         \x20\x20\x20\x20out_val->alloc = NULL;\n\
         \x20\x20\x20\x20return true;\n\
         }\n",
    );
}

fn print_os_fs_exists_impl(out: &mut String) {
    out.push_str(
        "static bool denim_rt_os_fs_exists(void *ctx, denim_rt_str path) {\n\
         \x20\x20\x20\x20(void)ctx;\n\
         \x20\x20\x20\x20char *cpath = denim_rt_to_cstr(path);\n\
         \x20\x20\x20\x20if (cpath == NULL) { return false; }\n\
         \x20\x20\x20\x20struct stat st;\n\
         \x20\x20\x20\x20int rc = lstat(cpath, &st);\n\
         \x20\x20\x20\x20free(cpath);\n\
         \x20\x20\x20\x20return rc == 0;\n\
         }\n",
    );
}

fn print_os_fs_is_dir_impl(out: &mut String) {
    out.push_str(
        "static bool denim_rt_os_fs_is_dir(void *ctx, denim_rt_str path) {\n\
         \x20\x20\x20\x20(void)ctx;\n\
         \x20\x20\x20\x20if (path.len <= 0 || path.data == NULL || memchr(path.data, '\\0', (size_t)path.len) != NULL) { return false; }\n\
         \x20\x20\x20\x20char *cpath = denim_rt_to_cstr(path);\n\
         \x20\x20\x20\x20if (cpath == NULL) { return false; }\n\
         \x20\x20\x20\x20struct stat st;\n\
         \x20\x20\x20\x20int rc = stat(cpath, &st);\n\
         \x20\x20\x20\x20free(cpath);\n\
         \x20\x20\x20\x20return rc == 0 && S_ISDIR(st.st_mode);\n\
         }\n",
    );
}

fn print_os_fs_stat_impl(out: &mut String) {
    out.push_str(
        "static int64_t denim_rt_timespec_to_ns_clamped(int64_t sec, int64_t nsec) {\n\
         #if defined(__SIZEOF_INT128__)\n\
         \x20\x20\x20\x20__extension__ typedef __int128 denim_i128;\n\
         \x20\x20\x20\x20denim_i128 total = (denim_i128)sec * (denim_i128)1000000000LL + (denim_i128)nsec;\n\
         \x20\x20\x20\x20if (total > (denim_i128)INT64_MAX) { return INT64_MAX; }\n\
         \x20\x20\x20\x20if (total < (denim_i128)INT64_MIN) { return INT64_MIN; }\n\
         \x20\x20\x20\x20return (int64_t)total;\n\
         #else\n\
         \x20\x20\x20\x20const uint64_t bill = 1000000000ULL;\n\
         \x20\x20\x20\x20bool neg = sec < 0;\n\
         \x20\x20\x20\x20uint64_t asec = neg ? (uint64_t)(-(sec + 1)) + 1ULL : (uint64_t)sec;\n\
         \x20\x20\x20\x20uint64_t lo = (asec & 0xFFFFFFFFULL) * bill;\n\
         \x20\x20\x20\x20uint64_t hi = (asec >> 32) * bill + (lo >> 32);\n\
         \x20\x20\x20\x20uint64_t res_hi = hi >> 32;\n\
         \x20\x20\x20\x20uint64_t res_lo = (hi << 32) | (lo & 0xFFFFFFFFULL);\n\
         \x20\x20\x20\x20uint64_t ns = nsec > 0 ? (uint64_t)nsec : 0ULL;\n\
         \x20\x20\x20\x20if (!neg) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (res_lo > UINT64_MAX - ns) { res_hi += 1ULL; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20res_lo += ns;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (res_hi != 0ULL || res_lo > (uint64_t)INT64_MAX) { return INT64_MAX; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20return (int64_t)res_lo;\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20if (res_lo < ns) { res_hi -= 1ULL; }\n\
         \x20\x20\x20\x20res_lo -= ns;\n\
         \x20\x20\x20\x20uint64_t limit = (uint64_t)INT64_MAX + 1ULL;\n\
         \x20\x20\x20\x20if (res_hi != 0ULL || res_lo >= limit) { return INT64_MIN; }\n\
         \x20\x20\x20\x20return -(int64_t)res_lo;\n\
         #endif\n\
         }\n\
         static int denim_rt_os_fs_stat(void *ctx, denim_rt_str path, uint8_t *out_kind, int64_t *out_size, uint32_t *out_mode, int64_t *out_mtime_ns) {\n\
         \x20\x20\x20\x20(void)ctx;\n\
         \x20\x20\x20\x20char *cpath = denim_rt_to_cstr(path);\n\
         \x20\x20\x20\x20if (cpath == NULL) { return 3; }\n\
         #ifdef _WIN32\n\
         \x20\x20\x20\x20WIN32_FILE_ATTRIBUTE_DATA fad;\n\
         \x20\x20\x20\x20if (!GetFileAttributesExA(cpath, GetFileExInfoStandard, &fad)) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20DWORD e = GetLastError();\n\
         \x20\x20\x20\x20\x20\x20\x20\x20free(cpath);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (e == ERROR_FILE_NOT_FOUND || e == ERROR_PATH_NOT_FOUND) { return 1; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (e == ERROR_ACCESS_DENIED) { return 2; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20return 3;\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20free(cpath);\n\
         \x20\x20\x20\x20bool is_dir = (fad.dwFileAttributes & FILE_ATTRIBUTE_DIRECTORY) != 0;\n\
         \x20\x20\x20\x20bool is_ro = (fad.dwFileAttributes & FILE_ATTRIBUTE_READONLY) != 0;\n\
         \x20\x20\x20\x20if ((fad.dwFileAttributes & FILE_ATTRIBUTE_REPARSE_POINT) != 0) { *out_kind = 3; }\n\
         \x20\x20\x20\x20else if (is_dir) { *out_kind = 2; }\n\
         \x20\x20\x20\x20else { *out_kind = 1; }\n\
         \x20\x20\x20\x20uint64_t fsz = ((uint64_t)fad.nFileSizeHigh << 32) | (uint64_t)fad.nFileSizeLow;\n\
         \x20\x20\x20\x20*out_size = fsz > (uint64_t)INT64_MAX ? INT64_MAX : (int64_t)fsz;\n\
         \x20\x20\x20\x20*out_mode = is_ro ? (is_dir ? 0555u : 0444u) : (is_dir ? 0777u : 0666u);\n\
         \x20\x20\x20\x20uint64_t ft = ((uint64_t)fad.ftLastWriteTime.dwHighDateTime << 32) | (uint64_t)fad.ftLastWriteTime.dwLowDateTime;\n\
         \x20\x20\x20\x20int64_t m_sec = (int64_t)(ft / 10000000ULL) - 11644473600LL;\n\
         \x20\x20\x20\x20int64_t m_nsec = (int64_t)(ft % 10000000ULL) * 100LL;\n\
         \x20\x20\x20\x20*out_mtime_ns = denim_rt_timespec_to_ns_clamped(m_sec, m_nsec);\n\
         \x20\x20\x20\x20return 0;\n\
         #else\n\
         \x20\x20\x20\x20struct stat st;\n\
         \x20\x20\x20\x20int rc = lstat(cpath, &st);\n\
         \x20\x20\x20\x20int err = errno;\n\
         \x20\x20\x20\x20free(cpath);\n\
         \x20\x20\x20\x20if (rc != 0) { return denim_rt_errno_to_fs_err(err); }\n\
         \x20\x20\x20\x20if (S_ISLNK(st.st_mode)) { *out_kind = 3; }\n\
         \x20\x20\x20\x20else if (S_ISDIR(st.st_mode)) { *out_kind = 2; }\n\
         \x20\x20\x20\x20else { *out_kind = 1; }\n\
         \x20\x20\x20\x20*out_size = st.st_size > 0 ? (int64_t)st.st_size : 0;\n\
         \x20\x20\x20\x20*out_mode = (uint32_t)(st.st_mode & 07777u);\n\
         #if defined(__APPLE__)\n\
         \x20\x20\x20\x20int64_t m_sec = (int64_t)st.st_mtimespec.tv_sec;\n\
         \x20\x20\x20\x20int64_t m_nsec = (int64_t)st.st_mtimespec.tv_nsec;\n\
         #else\n\
         \x20\x20\x20\x20int64_t m_sec = (int64_t)st.st_mtim.tv_sec;\n\
         \x20\x20\x20\x20int64_t m_nsec = (int64_t)st.st_mtim.tv_nsec;\n\
         #endif\n\
         \x20\x20\x20\x20*out_mtime_ns = denim_rt_timespec_to_ns_clamped(m_sec, m_nsec);\n\
         \x20\x20\x20\x20return 0;\n\
         #endif\n\
         }\n",
    );
}

fn print_os_vars_list_impl(out: &mut String) {
    out.push_str(
        "extern char **environ;\n\
         static int denim_rt_env_var_cmp(const void *a, const void *b) {\n\
         \x20\x20\x20\x20const denim_rt_env_var *ea = (const denim_rt_env_var *)a;\n\
         \x20\x20\x20\x20const denim_rt_env_var *eb = (const denim_rt_env_var *)b;\n\
         \x20\x20\x20\x20const char *sa = ea->name.data != NULL ? ea->name.data : \"\";\n\
         \x20\x20\x20\x20const char *sb = eb->name.data != NULL ? eb->name.data : \"\";\n\
         \x20\x20\x20\x20return strcmp(sa, sb);\n\
         }\n\
         static void denim_rt_env_vars_free(denim_rt_env_var *items, size_t count, void *al) {\n\
         \x20\x20\x20\x20for (size_t i = 0; i < count; i++) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20denim_rt_a_free(al, (void *)(uintptr_t)items[i].name.data, (size_t)items[i].name.len + 1);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20denim_rt_a_free(al, (void *)(uintptr_t)items[i].value.data, (size_t)items[i].value.len + 1);\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20free(items);\n\
         }\n\
         static int denim_rt_os_vars_list(void *ctx, denim_rt_env_var **out_items, intptr_t *out_len, void **out_alloc) {\n\
         \x20\x20\x20\x20(void)ctx;\n\
         \x20\x20\x20\x20void *al = denim_rt_cur_alloc();\n\
         \x20\x20\x20\x20denim_rt_env_var *items = NULL;\n\
         \x20\x20\x20\x20size_t count = 0;\n\
         \x20\x20\x20\x20size_t cap = 0;\n\
         \x20\x20\x20\x20char **ep = environ;\n\
         \x20\x20\x20\x20if (ep != NULL) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20for (; *ep != NULL; ep++) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20const char *entry = *ep;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20const char *eq = strchr(entry, '=');\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20size_t nlen = eq != NULL ? (size_t)(eq - entry) : strlen(entry);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20const char *vptr = eq != NULL ? (eq + 1) : \"\";\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20size_t vlen = strlen(vptr);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (count == cap) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20size_t ncap = cap == 0 ? 16 : cap * 2;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20denim_rt_env_var *ni = (denim_rt_env_var *)realloc(items, ncap * sizeof(denim_rt_env_var));\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (ni == NULL) { denim_rt_env_vars_free(items, count, al); return 1; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20items = ni;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20cap = ncap;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20char *nbuf = (char *)denim_rt_a_alloc(al, nlen + 1);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (nbuf == NULL) { denim_rt_env_vars_free(items, count, al); return 1; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (nlen > 0) { memcpy(nbuf, entry, nlen); }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20nbuf[nlen] = '\\0';\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20char *vbuf = (char *)denim_rt_a_alloc(al, vlen + 1);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (vbuf == NULL) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20denim_rt_a_free(al, nbuf, nlen + 1);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20denim_rt_env_vars_free(items, count, al);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20return 1;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (vlen > 0) { memcpy(vbuf, vptr, vlen); }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20vbuf[vlen] = '\\0';\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20items[count].name = (denim_rt_str){ nbuf, (intptr_t)nlen, al };\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20items[count].value = (denim_rt_str){ vbuf, (intptr_t)vlen, al };\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20count += 1;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20if (count > 1) { qsort(items, count, sizeof(denim_rt_env_var), denim_rt_env_var_cmp); }\n\
         \x20\x20\x20\x20*out_items = items;\n\
         \x20\x20\x20\x20*out_len = (intptr_t)count;\n\
         \x20\x20\x20\x20*out_alloc = al;\n\
         \x20\x20\x20\x20return 0;\n\
         }\n",
    );
}

fn print_dir_entry_cmp_helper(out: &mut String) {
    out.push_str(
        "static int denim_rt_dir_entry_cmp(const void *a, const void *b) {\n\
         \x20\x20\x20\x20const denim_rt_dir_entry *ea = (const denim_rt_dir_entry *)a;\n\
         \x20\x20\x20\x20const denim_rt_dir_entry *eb = (const denim_rt_dir_entry *)b;\n\
         \x20\x20\x20\x20const char *sa = ea->name.data != NULL ? ea->name.data : \"\";\n\
         \x20\x20\x20\x20const char *sb = eb->name.data != NULL ? eb->name.data : \"\";\n\
         \x20\x20\x20\x20return strcmp(sa, sb);\n\
         }\n",
    );
}

fn print_os_fs_list_impl(out: &mut String) {
    out.push_str(
        "static void denim_rt_dir_entries_free(denim_rt_dir_entry *items, size_t count, void *al) {\n\
         \x20\x20\x20\x20for (size_t i = 0; i < count; i++) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20denim_rt_a_free(al, (void *)(uintptr_t)items[i].name.data, (size_t)items[i].name.len + 1);\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20free(items);\n\
         }\n\
         static int denim_rt_os_fs_list(void *ctx, denim_rt_str path, denim_rt_dir_entry **out_items, intptr_t *out_len, void **out_alloc) {\n\
         \x20\x20\x20\x20(void)ctx;\n\
         \x20\x20\x20\x20char *cpath = denim_rt_to_cstr(path);\n\
         \x20\x20\x20\x20if (cpath == NULL) { return 3; }\n\
         \x20\x20\x20\x20DIR *dir = opendir(cpath);\n\
         \x20\x20\x20\x20if (dir == NULL) { int err = errno; free(cpath); return denim_rt_errno_to_fs_err(err); }\n\
         \x20\x20\x20\x20size_t plen = strlen(cpath);\n\
         \x20\x20\x20\x20void *al = denim_rt_cur_alloc();\n\
         \x20\x20\x20\x20denim_rt_dir_entry *items = NULL;\n\
         \x20\x20\x20\x20size_t count = 0;\n\
         \x20\x20\x20\x20size_t cap = 0;\n\
         \x20\x20\x20\x20for (;;) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20errno = 0;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20struct dirent *ent = readdir(dir);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (ent == NULL) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (errno != 0) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20int err = errno;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20denim_rt_dir_entries_free(items, count, al);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20closedir(dir); free(cpath);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20return denim_rt_errno_to_fs_err(err);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20break;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (strcmp(ent->d_name, \".\") == 0 || strcmp(ent->d_name, \"..\") == 0) { continue; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20size_t nlen = strlen(ent->d_name);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20char *full = (char *)malloc(plen + 1 + nlen + 1);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (full == NULL) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20denim_rt_dir_entries_free(items, count, al);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20closedir(dir); free(cpath); return 3;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (plen > 0) { memcpy(full, cpath, plen); }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20full[plen] = '/';\n\
         \x20\x20\x20\x20\x20\x20\x20\x20memcpy(full + plen + 1, ent->d_name, nlen + 1);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20struct stat st;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20bool is_dir = (stat(full, &st) == 0 && S_ISDIR(st.st_mode));\n\
         \x20\x20\x20\x20\x20\x20\x20\x20free(full);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (count == cap) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20size_t ncap = cap == 0 ? 8 : cap * 2;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20denim_rt_dir_entry *ni = (denim_rt_dir_entry *)realloc(items, ncap * sizeof(denim_rt_dir_entry));\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (ni == NULL) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20denim_rt_dir_entries_free(items, count, al);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20closedir(dir); free(cpath); return 3;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20items = ni;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20cap = ncap;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20\x20\x20\x20\x20char *nbuf = (char *)denim_rt_a_alloc(al, nlen + 1);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (nbuf == NULL) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20denim_rt_dir_entries_free(items, count, al);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20closedir(dir); free(cpath); return 3;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (nlen > 0) { memcpy(nbuf, ent->d_name, nlen); }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20nbuf[nlen] = '\\0';\n\
         \x20\x20\x20\x20\x20\x20\x20\x20items[count].name = (denim_rt_str){ nbuf, (intptr_t)nlen, al };\n\
         \x20\x20\x20\x20\x20\x20\x20\x20items[count].is_dir = is_dir;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20count += 1;\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20closedir(dir);\n\
         \x20\x20\x20\x20free(cpath);\n\
         \x20\x20\x20\x20if (count > 1) { qsort(items, count, sizeof(denim_rt_dir_entry), denim_rt_dir_entry_cmp); }\n\
         \x20\x20\x20\x20*out_items = items;\n\
         \x20\x20\x20\x20*out_len = (intptr_t)count;\n\
         \x20\x20\x20\x20*out_alloc = al;\n\
         \x20\x20\x20\x20return 0;\n\
         }\n",
    );
}

fn print_os_proc_run_helpers(out: &mut String) {
    out.push_str(
        "typedef struct { char *data; size_t len; size_t cap; } denim_rt_pbuf;\n\
         static bool denim_rt_pbuf_append(denim_rt_pbuf *b, const char *src, size_t n) {\n\
         \x20\x20\x20\x20if (n == 0) { return true; }\n\
         \x20\x20\x20\x20if (b->len + n > b->cap) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20size_t ncap = b->cap == 0 ? 256 : b->cap * 2;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20while (ncap < b->len + n) { ncap *= 2; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20char *nd = (char *)realloc(b->data, ncap);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (nd == NULL) { return false; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20b->data = nd;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20b->cap = ncap;\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20memcpy(b->data + b->len, src, n);\n\
         \x20\x20\x20\x20b->len += n;\n\
         \x20\x20\x20\x20return true;\n\
         }\n\
         static bool denim_rt_pbuf_to_str(const denim_rt_pbuf *b, void *al, denim_rt_str *out_s) {\n\
         \x20\x20\x20\x20char *buf = (char *)denim_rt_a_alloc(al, b->len + 1);\n\
         \x20\x20\x20\x20if (buf == NULL) { return false; }\n\
         \x20\x20\x20\x20if (b->len > 0 && b->data != NULL) { memcpy(buf, b->data, b->len); }\n\
         \x20\x20\x20\x20buf[b->len] = '\\0';\n\
         \x20\x20\x20\x20*out_s = (denim_rt_str){ buf, (intptr_t)b->len, al };\n\
         \x20\x20\x20\x20return true;\n\
         }\n\
         static void denim_rt_proc_set_nonblock(int fd) {\n\
         \x20\x20\x20\x20int fl = fcntl(fd, F_GETFL, 0);\n\
         \x20\x20\x20\x20if (fl >= 0) { (void)fcntl(fd, F_SETFL, fl | O_NONBLOCK); }\n\
         }\n\
         static int denim_rt_proc_pump(int in_fd, denim_rt_str input, int out_fd, int err_fd, denim_rt_pbuf *ob, denim_rt_pbuf *eb) {\n\
         \x20\x20\x20\x20size_t in_len = input.len > 0 ? (size_t)input.len : 0;\n\
         \x20\x20\x20\x20size_t in_off = 0;\n\
         \x20\x20\x20\x20if (in_len == 0 && in_fd >= 0) { close(in_fd); in_fd = -1; }\n\
         \x20\x20\x20\x20struct sigaction sa_ign, sa_old;\n\
         \x20\x20\x20\x20memset(&sa_ign, 0, sizeof(sa_ign));\n\
         \x20\x20\x20\x20sa_ign.sa_handler = SIG_IGN;\n\
         \x20\x20\x20\x20(void)sigaction(SIGPIPE, &sa_ign, &sa_old);\n\
         \x20\x20\x20\x20int rc = 0;\n\
         \x20\x20\x20\x20char tmp[4096];\n\
         \x20\x20\x20\x20while (in_fd >= 0 || out_fd >= 0 || err_fd >= 0) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20struct pollfd pfds[3];\n\
         \x20\x20\x20\x20\x20\x20\x20\x20nfds_t nfds = 0;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20int idx_in = -1, idx_out = -1, idx_err = -1;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (in_fd >= 0) { idx_in = (int)nfds; pfds[nfds].fd = in_fd; pfds[nfds].events = POLLOUT; pfds[nfds].revents = 0; nfds++; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (out_fd >= 0) { idx_out = (int)nfds; pfds[nfds].fd = out_fd; pfds[nfds].events = POLLIN; pfds[nfds].revents = 0; nfds++; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (err_fd >= 0) { idx_err = (int)nfds; pfds[nfds].fd = err_fd; pfds[nfds].events = POLLIN; pfds[nfds].revents = 0; nfds++; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20int pr = poll(pfds, nfds, -1);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (pr < 0) { if (errno == EINTR) { continue; } rc = 4; break; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (idx_in >= 0 && pfds[idx_in].revents != 0) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (pfds[idx_in].revents & (POLLERR | POLLHUP | POLLNVAL)) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20close(in_fd); in_fd = -1;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20} else if (pfds[idx_in].revents & POLLOUT) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20ssize_t w = write(in_fd, input.data + in_off, in_len - in_off);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (w > 0) { in_off += (size_t)w; if (in_off >= in_len) { close(in_fd); in_fd = -1; } }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20else if (w < 0 && errno != EAGAIN && errno != EWOULDBLOCK && errno != EINTR) { close(in_fd); in_fd = -1; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (idx_out >= 0 && pfds[idx_out].revents != 0) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20ssize_t r = read(out_fd, tmp, sizeof(tmp));\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (r > 0) { if (!denim_rt_pbuf_append(ob, tmp, (size_t)r)) { rc = 5; break; } }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20else if (r == 0 || (errno != EAGAIN && errno != EWOULDBLOCK && errno != EINTR)) { close(out_fd); out_fd = -1; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (idx_err >= 0 && pfds[idx_err].revents != 0) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20ssize_t r = read(err_fd, tmp, sizeof(tmp));\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (r > 0) { if (!denim_rt_pbuf_append(eb, tmp, (size_t)r)) { rc = 5; break; } }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20else if (r == 0 || (errno != EAGAIN && errno != EWOULDBLOCK && errno != EINTR)) { close(err_fd); err_fd = -1; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20if (in_fd >= 0) { close(in_fd); }\n\
         \x20\x20\x20\x20if (out_fd >= 0) { close(out_fd); }\n\
         \x20\x20\x20\x20if (err_fd >= 0) { close(err_fd); }\n\
         \x20\x20\x20\x20(void)sigaction(SIGPIPE, &sa_old, NULL);\n\
         \x20\x20\x20\x20return rc;\n\
         }\n",
    );
}

fn print_os_proc_run_support(out: &mut String) {
    out.push_str(
        "extern char **environ;\n\
         typedef struct { int phase; int err; } denim_rt_exec_err;\n\
         static int denim_rt_errno_to_proc_err(int phase, int err) {\n\
         \x20\x20\x20\x20if (phase == 1) { return 2; }\n\
         \x20\x20\x20\x20if (err == ENOENT || err == ENOTDIR) { return 1; }\n\
         \x20\x20\x20\x20if (err == EACCES || err == EPERM) { return 3; }\n\
         \x20\x20\x20\x20return 4;\n\
         }\n\
         static void denim_rt_free_argv(char **argv, size_t n) {\n\
         \x20\x20\x20\x20if (argv == NULL) { return; }\n\
         \x20\x20\x20\x20for (size_t i = 0; i < n; i++) { free(argv[i]); }\n\
         \x20\x20\x20\x20free(argv);\n\
         }\n\
         static char *denim_rt_format_env_kv(denim_rt_str name, denim_rt_str value) {\n\
         \x20\x20\x20\x20size_t nlen = name.len > 0 ? (size_t)name.len : 0;\n\
         \x20\x20\x20\x20size_t vlen = value.len > 0 ? (size_t)value.len : 0;\n\
         \x20\x20\x20\x20char *kv = (char *)malloc(nlen + 1 + vlen + 1);\n\
         \x20\x20\x20\x20if (kv == NULL) { return NULL; }\n\
         \x20\x20\x20\x20if (nlen > 0 && name.data != NULL) { memcpy(kv, name.data, nlen); }\n\
         \x20\x20\x20\x20kv[nlen] = '=';\n\
         \x20\x20\x20\x20if (vlen > 0 && value.data != NULL) { memcpy(kv + nlen + 1, value.data, vlen); }\n\
         \x20\x20\x20\x20kv[nlen + 1 + vlen] = '\\0';\n\
         \x20\x20\x20\x20return kv;\n\
         }\n\
         static bool denim_rt_env_key_eq(const char *entry, denim_rt_str name) {\n\
         \x20\x20\x20\x20size_t nlen = name.len > 0 ? (size_t)name.len : 0;\n\
         \x20\x20\x20\x20if (entry == NULL) { return false; }\n\
         \x20\x20\x20\x20for (size_t i = 0; i < nlen; i++) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (entry[i] == '\\0' || entry[i] == '=' || entry[i] != name.data[i]) { return false; }\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20return entry[nlen] == '=';\n\
         }\n\
         static char **denim_rt_build_envp(const denim_rt_env_var *env, size_t n_env, size_t *out_len) {\n\
         \x20\x20\x20\x20size_t base_n = 0;\n\
         \x20\x20\x20\x20if (environ != NULL) { while (environ[base_n] != NULL) { base_n++; } }\n\
         \x20\x20\x20\x20char **envp = (char **)calloc(base_n + n_env + 1, sizeof(char *));\n\
         \x20\x20\x20\x20if (envp == NULL) { return NULL; }\n\
         \x20\x20\x20\x20size_t count = 0;\n\
         \x20\x20\x20\x20for (size_t i = 0; i < base_n; i++) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20size_t len = strlen(environ[i]);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20char *dup = (char *)malloc(len + 1);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (dup == NULL) { denim_rt_free_argv(envp, count); return NULL; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20memcpy(dup, environ[i], len + 1);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20envp[count++] = dup;\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20for (size_t i = 0; i < n_env; i++) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20char *kv = denim_rt_format_env_kv(env[i].name, env[i].value);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (kv == NULL) { denim_rt_free_argv(envp, count); return NULL; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20size_t hit = count;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20for (size_t j = 0; j < count; j++) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (denim_rt_env_key_eq(envp[j], env[i].name)) { hit = j; break; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (hit < count) { free(envp[hit]); envp[hit] = kv; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20else { envp[count++] = kv; }\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20*out_len = count;\n\
         \x20\x20\x20\x20return envp;\n\
         }\n",
    );
}

fn print_os_proc_run_impl(out: &mut String) {
    out.push_str(
        "static int denim_rt_os_proc_run(void *ctx, denim_rt_str bin, const denim_rt_str *args, intptr_t args_len, bool has_dir, denim_rt_str dir, bool has_env, const denim_rt_env_var *env, intptr_t env_len, denim_rt_str input, uint8_t *out_exit_tag, intptr_t *out_exit_val, denim_rt_str *out_stdout, denim_rt_str *out_stderr) {\n\
         \x20\x20\x20\x20(void)ctx;\n\
         \x20\x20\x20\x20size_t n_args = args_len > 0 ? (size_t)args_len : 0;\n\
         \x20\x20\x20\x20size_t argc = 1 + n_args;\n\
         \x20\x20\x20\x20char **argv = (char **)calloc(argc + 1, sizeof(char *));\n\
         \x20\x20\x20\x20if (argv == NULL) { return 5; }\n\
         \x20\x20\x20\x20argv[0] = denim_rt_to_cstr(bin);\n\
         \x20\x20\x20\x20if (argv[0] == NULL) { denim_rt_free_argv(argv, argc); return 5; }\n\
         \x20\x20\x20\x20for (size_t i = 0; i < n_args; i++) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20argv[1 + i] = denim_rt_to_cstr(args[i]);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (argv[1 + i] == NULL) { denim_rt_free_argv(argv, argc); return 5; }\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20char *cdir = NULL;\n\
         \x20\x20\x20\x20if (has_dir) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20cdir = denim_rt_to_cstr(dir);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (cdir == NULL) { denim_rt_free_argv(argv, argc); return 5; }\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20size_t n_env = (has_env && env_len > 0) ? (size_t)env_len : 0;\n\
         \x20\x20\x20\x20char **envp = NULL;\n\
         \x20\x20\x20\x20size_t envp_len = 0;\n\
         \x20\x20\x20\x20if (has_env && n_env > 0) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20envp = denim_rt_build_envp(env, n_env, &envp_len);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (envp == NULL) { free(cdir); denim_rt_free_argv(argv, argc); return 5; }\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20int in_p[2] = {-1, -1}, out_p[2] = {-1, -1}, err_p[2] = {-1, -1}, exec_p[2] = {-1, -1};\n\
         \x20\x20\x20\x20if (pipe(in_p) != 0 || pipe(out_p) != 0 || pipe(err_p) != 0 || pipe(exec_p) != 0) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (in_p[0] >= 0) { close(in_p[0]); close(in_p[1]); }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (out_p[0] >= 0) { close(out_p[0]); close(out_p[1]); }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (err_p[0] >= 0) { close(err_p[0]); close(err_p[1]); }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (exec_p[0] >= 0) { close(exec_p[0]); close(exec_p[1]); }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20denim_rt_free_argv(envp, envp_len); free(cdir); denim_rt_free_argv(argv, argc); return 4;\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20(void)fcntl(exec_p[0], F_SETFD, FD_CLOEXEC);\n\
         \x20\x20\x20\x20(void)fcntl(exec_p[1], F_SETFD, FD_CLOEXEC);\n\
         \x20\x20\x20\x20pid_t pid = fork();\n\
         \x20\x20\x20\x20if (pid < 0) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20close(in_p[0]); close(in_p[1]); close(out_p[0]); close(out_p[1]);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20close(err_p[0]); close(err_p[1]); close(exec_p[0]); close(exec_p[1]);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20denim_rt_free_argv(envp, envp_len); free(cdir); denim_rt_free_argv(argv, argc); return 4;\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20if (pid == 0) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20(void)signal(SIGPIPE, SIG_DFL);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20close(in_p[1]); close(out_p[0]); close(err_p[0]); close(exec_p[0]);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20(void)dup2(in_p[0], STDIN_FILENO); (void)dup2(out_p[1], STDOUT_FILENO); (void)dup2(err_p[1], STDERR_FILENO);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20close(in_p[0]); close(out_p[1]); close(err_p[1]);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (cdir != NULL && chdir(cdir) != 0) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20denim_rt_exec_err ce = { 1, errno }; ssize_t wr = write(exec_p[1], &ce, sizeof(ce)); (void)wr; close(exec_p[1]); _exit(127);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (envp != NULL) { environ = envp; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20execvp(argv[0], argv);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20denim_rt_exec_err ce = { 2, errno }; ssize_t wr = write(exec_p[1], &ce, sizeof(ce)); (void)wr; close(exec_p[1]); _exit(127);\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20close(in_p[0]); close(out_p[1]); close(err_p[1]); close(exec_p[1]);\n\
         \x20\x20\x20\x20denim_rt_free_argv(envp, envp_len); free(cdir); denim_rt_free_argv(argv, argc);\n\
         \x20\x20\x20\x20denim_rt_proc_set_nonblock(in_p[1]); denim_rt_proc_set_nonblock(out_p[0]); denim_rt_proc_set_nonblock(err_p[0]);\n\
         \x20\x20\x20\x20denim_rt_pbuf ob = { NULL, 0, 0 }, eb = { NULL, 0, 0 };\n\
         \x20\x20\x20\x20int pump_rc = denim_rt_proc_pump(in_p[1], input, out_p[0], err_p[0], &ob, &eb);\n\
         \x20\x20\x20\x20denim_rt_exec_err child_err = { 0, 0 }; ssize_t got_err = 0;\n\
         \x20\x20\x20\x20while (got_err < (ssize_t)sizeof(child_err)) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20ssize_t r = read(exec_p[0], ((char *)&child_err) + got_err, sizeof(child_err) - (size_t)got_err);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (r > 0) { got_err += r; } else if (r < 0 && errno == EINTR) { continue; } else { break; }\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20close(exec_p[0]);\n\
         \x20\x20\x20\x20int wstatus = 0;\n\
         \x20\x20\x20\x20while (waitpid(pid, &wstatus, 0) < 0 && errno == EINTR) {}\n\
         \x20\x20\x20\x20if (got_err == (ssize_t)sizeof(child_err)) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20free(ob.data); free(eb.data); return denim_rt_errno_to_proc_err(child_err.phase, child_err.err);\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20if (pump_rc != 0) { free(ob.data); free(eb.data); return pump_rc; }\n\
         \x20\x20\x20\x20void *al = denim_rt_cur_alloc();\n\
         \x20\x20\x20\x20denim_rt_str so = { NULL, 0, NULL }, se = { NULL, 0, NULL };\n\
         \x20\x20\x20\x20if (!denim_rt_pbuf_to_str(&ob, al, &so)) { free(ob.data); free(eb.data); return 5; }\n\
         \x20\x20\x20\x20if (!denim_rt_pbuf_to_str(&eb, al, &se)) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20denim_rt_a_free(al, (void *)(uintptr_t)so.data, (size_t)so.len + 1);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20free(ob.data); free(eb.data); return 5;\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20free(ob.data); free(eb.data);\n\
         \x20\x20\x20\x20if (WIFEXITED(wstatus)) { *out_exit_tag = 1; *out_exit_val = (intptr_t)WEXITSTATUS(wstatus); }\n\
         \x20\x20\x20\x20else if (WIFSIGNALED(wstatus)) { *out_exit_tag = 2; *out_exit_val = (intptr_t)WTERMSIG(wstatus); }\n\
         \x20\x20\x20\x20else { *out_exit_tag = 1; *out_exit_val = 255; }\n\
         \x20\x20\x20\x20*out_stdout = so;\n\
         \x20\x20\x20\x20*out_stderr = se;\n\
         \x20\x20\x20\x20return 0;\n\
         }\n",
    );
}

fn print_os_proc_status_impl(out: &mut String) {
    out.push_str(
        "static int denim_rt_os_proc_status(void *ctx, denim_rt_str bin, const denim_rt_str *args, intptr_t args_len, bool has_dir, denim_rt_str dir, bool has_env, const denim_rt_env_var *env, intptr_t env_len, denim_rt_str input, uint8_t *out_exit_tag, intptr_t *out_exit_val) {\n\
         \x20\x20\x20\x20(void)ctx;\n\
         \x20\x20\x20\x20size_t n_args = args_len > 0 ? (size_t)args_len : 0;\n\
         \x20\x20\x20\x20size_t argc = 1 + n_args;\n\
         \x20\x20\x20\x20char **argv = (char **)calloc(argc + 1, sizeof(char *));\n\
         \x20\x20\x20\x20if (argv == NULL) { return 5; }\n\
         \x20\x20\x20\x20argv[0] = denim_rt_to_cstr(bin);\n\
         \x20\x20\x20\x20if (argv[0] == NULL) { denim_rt_free_argv(argv, argc); return 5; }\n\
         \x20\x20\x20\x20for (size_t i = 0; i < n_args; i++) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20argv[1 + i] = denim_rt_to_cstr(args[i]);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (argv[1 + i] == NULL) { denim_rt_free_argv(argv, argc); return 5; }\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20char *cdir = NULL;\n\
         \x20\x20\x20\x20if (has_dir) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20cdir = denim_rt_to_cstr(dir);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (cdir == NULL) { denim_rt_free_argv(argv, argc); return 5; }\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20size_t n_env = (has_env && env_len > 0) ? (size_t)env_len : 0;\n\
         \x20\x20\x20\x20char **envp = NULL;\n\
         \x20\x20\x20\x20size_t envp_len = 0;\n\
         \x20\x20\x20\x20if (has_env && n_env > 0) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20envp = denim_rt_build_envp(env, n_env, &envp_len);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (envp == NULL) { free(cdir); denim_rt_free_argv(argv, argc); return 5; }\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20bool has_input = input.len > 0 && input.data != NULL;\n\
         \x20\x20\x20\x20int in_p[2] = {-1, -1}, exec_p[2] = {-1, -1};\n\
         \x20\x20\x20\x20if ((has_input && pipe(in_p) != 0) || pipe(exec_p) != 0) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (in_p[0] >= 0) { close(in_p[0]); close(in_p[1]); }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (exec_p[0] >= 0) { close(exec_p[0]); close(exec_p[1]); }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20denim_rt_free_argv(envp, envp_len); free(cdir); denim_rt_free_argv(argv, argc); return 4;\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20(void)fcntl(exec_p[0], F_SETFD, FD_CLOEXEC);\n\
         \x20\x20\x20\x20(void)fcntl(exec_p[1], F_SETFD, FD_CLOEXEC);\n\
         \x20\x20\x20\x20pid_t pid = fork();\n\
         \x20\x20\x20\x20if (pid < 0) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (has_input) { close(in_p[0]); close(in_p[1]); }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20close(exec_p[0]); close(exec_p[1]);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20denim_rt_free_argv(envp, envp_len); free(cdir); denim_rt_free_argv(argv, argc); return 4;\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20if (pid == 0) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20(void)signal(SIGPIPE, SIG_DFL);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20close(exec_p[0]);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (has_input) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20close(in_p[1]);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20(void)dup2(in_p[0], STDIN_FILENO);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20close(in_p[0]);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (cdir != NULL && chdir(cdir) != 0) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20denim_rt_exec_err ce = { 1, errno }; ssize_t wr = write(exec_p[1], &ce, sizeof(ce)); (void)wr; close(exec_p[1]); _exit(127);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (envp != NULL) { extern char **environ; environ = envp; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20execvp(argv[0], argv);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20denim_rt_exec_err ce = { 2, errno }; ssize_t wr = write(exec_p[1], &ce, sizeof(ce)); (void)wr; close(exec_p[1]); _exit(127);\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20close(exec_p[1]);\n\
         \x20\x20\x20\x20if (has_input) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20close(in_p[0]);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20const uint8_t *ip = (const uint8_t *)input.data;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20size_t rem = (size_t)input.len;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20while (rem > 0) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20ssize_t nw = write(in_p[1], ip, rem);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (nw < 0) { if (errno == EINTR) { continue; } break; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20ip += (size_t)nw; rem -= (size_t)nw;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20\x20\x20\x20\x20close(in_p[1]);\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20denim_rt_exec_err ce = { 0, 0 };\n\
         \x20\x20\x20\x20ssize_t er = 0;\n\
         \x20\x20\x20\x20while ((er = read(exec_p[0], &ce, sizeof(ce))) < 0 && errno == EINTR) {}\n\
         \x20\x20\x20\x20close(exec_p[0]);\n\
         \x20\x20\x20\x20int wstatus = 0;\n\
         \x20\x20\x20\x20while (waitpid(pid, &wstatus, 0) < 0 && errno == EINTR) {}\n\
         \x20\x20\x20\x20denim_rt_free_argv(envp, envp_len); free(cdir); denim_rt_free_argv(argv, argc);\n\
         \x20\x20\x20\x20if (er == (ssize_t)sizeof(ce)) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20return denim_rt_errno_to_proc_err(ce.phase, ce.err);\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20if (WIFEXITED(wstatus)) { *out_exit_tag = 1; *out_exit_val = (intptr_t)WEXITSTATUS(wstatus); }\n\
         \x20\x20\x20\x20else if (WIFSIGNALED(wstatus)) { *out_exit_tag = 2; *out_exit_val = (intptr_t)WTERMSIG(wstatus); }\n\
         \x20\x20\x20\x20else { *out_exit_tag = 1; *out_exit_val = 255; }\n\
         \x20\x20\x20\x20return 0;\n\
         }\n",
    );
}

fn print_os_fs_open_impl(out: &mut String) {
    out.push_str(
        "static int denim_rt_os_fs_open(void *ctx, denim_rt_str path, int mode, intptr_t *out_fd, intptr_t *out_sim) {\n\
         \x20\x20\x20\x20(void)ctx;\n\
         \x20\x20\x20\x20char *cpath = denim_rt_to_cstr(path);\n\
         \x20\x20\x20\x20if (cpath == NULL) { return 3; }\n\
         \x20\x20\x20\x20int flags = mode == 0 ? O_RDONLY : (mode == 1 ? (O_WRONLY | O_CREAT | O_TRUNC) : (O_WRONLY | O_CREAT | O_APPEND));\n\
         \x20\x20\x20\x20int fd = open(cpath, flags, 0666);\n\
         \x20\x20\x20\x20int err = errno;\n\
         \x20\x20\x20\x20free(cpath);\n\
         \x20\x20\x20\x20if (fd < 0) { return denim_rt_errno_to_fs_err(err); }\n\
         \x20\x20\x20\x20*out_fd = (intptr_t)fd;\n\
         \x20\x20\x20\x20*out_sim = 0;\n\
         \x20\x20\x20\x20return 0;\n\
         }\n",
    );
}

fn print_os_fs_dir_impl(out: &mut String) {
    out.push_str(
        "typedef struct {\n\
         \x20\x20\x20\x20bool is_sim;\n\
         \x20\x20\x20\x20DIR *dp;\n\
         \x20\x20\x20\x20char *path;\n\
         \x20\x20\x20\x20size_t path_len;\n\
         \x20\x20\x20\x20denim_rt_dir_entry *sim_items;\n\
         \x20\x20\x20\x20size_t sim_len;\n\
         \x20\x20\x20\x20size_t sim_idx;\n\
         } denim_rt_fs_dir;\n\
         static int denim_rt_os_fs_dir_open(void *ctx, denim_rt_str path, intptr_t *out_handle) {\n\
         \x20\x20\x20\x20(void)ctx;\n\
         \x20\x20\x20\x20char *cpath = denim_rt_to_cstr(path);\n\
         \x20\x20\x20\x20if (cpath == NULL) { return 3; }\n\
         \x20\x20\x20\x20DIR *dp = opendir(cpath);\n\
         \x20\x20\x20\x20if (dp == NULL) { int err = errno; free(cpath); return denim_rt_errno_to_fs_err(err); }\n\
         \x20\x20\x20\x20denim_rt_fs_dir *d = (denim_rt_fs_dir *)calloc(1, sizeof(denim_rt_fs_dir));\n\
         \x20\x20\x20\x20if (d == NULL) { closedir(dp); free(cpath); return 3; }\n\
         \x20\x20\x20\x20d->dp = dp;\n\
         \x20\x20\x20\x20d->path = cpath;\n\
         \x20\x20\x20\x20d->path_len = strlen(cpath);\n\
         \x20\x20\x20\x20*out_handle = (intptr_t)d;\n\
         \x20\x20\x20\x20return 0;\n\
         }\n",
    );
}

fn print_os_fs_mut_impls(out: &mut String, file: &CFile) {
    let has = |h| file.std_helpers.contains(&h);
    if has(StdRuntimeHelper::FsMkdir) {
        print_os_fs_mkdir_impl(out);
    }
    if has(StdRuntimeHelper::FsMkdirAll) {
        print_os_fs_mkdir_all_impl(out);
    }
    if has(StdRuntimeHelper::FsRemove) {
        print_os_fs_remove_impl(out);
    }
    if has(StdRuntimeHelper::FsRemoveAll) {
        print_os_fs_remove_all_impl(out);
    }
    if has(StdRuntimeHelper::FsRename) {
        print_os_fs_rename_impl(out);
    }
    if has(StdRuntimeHelper::FsCopy) || has(StdRuntimeHelper::FsCopyAll) {
        print_os_fs_copy_file_helper(out);
    }
    if has(StdRuntimeHelper::FsCopy) {
        print_os_fs_copy_impl(out);
    }
    if has(StdRuntimeHelper::FsCopyAll) {
        print_os_fs_copy_all_impl(out);
    }
    if has(StdRuntimeHelper::FsLink) {
        print_os_fs_link_impl(out);
    }
    if has(StdRuntimeHelper::FsReadLink) {
        print_os_fs_read_link_impl(out);
    }
    if has(StdRuntimeHelper::FsSetMode) {
        print_os_fs_set_mode_impl(out);
    }
    if has(StdRuntimeHelper::FsSetLen) {
        print_os_fs_set_len_impl(out);
    }
    if has(StdRuntimeHelper::FsRealPath) {
        print_os_fs_real_path_impl(out);
    }
    if has(StdRuntimeHelper::FsTempDir) {
        print_os_fs_temp_dir_impl(out);
    }
    if has(StdRuntimeHelper::FsMakeTempDir) {
        print_os_fs_make_temp_dir_impl(out);
    }
}

fn print_os_fs_mkdir_impl(out: &mut String) {
    out.push_str(
        "static int denim_rt_os_fs_mkdir(void *ctx, denim_rt_str path) {\n\
         \x20\x20\x20\x20(void)ctx;\n\
         \x20\x20\x20\x20char *cpath = denim_rt_to_cstr(path);\n\
         \x20\x20\x20\x20if (cpath == NULL) { return 3; }\n\
         \x20\x20\x20\x20int rc = mkdir(cpath, 0777);\n\
         \x20\x20\x20\x20int err = errno;\n\
         \x20\x20\x20\x20free(cpath);\n\
         \x20\x20\x20\x20return rc == 0 ? 0 : denim_rt_errno_to_fs_err(err);\n\
         }\n",
    );
}

fn print_os_fs_mkdir_all_impl(out: &mut String) {
    out.push_str(
        "static int denim_rt_os_fs_mkdir_all(void *ctx, denim_rt_str path) {\n\
         \x20\x20\x20\x20(void)ctx;\n\
         \x20\x20\x20\x20if (path.len <= 0) { return 3; }\n\
         \x20\x20\x20\x20char *cpath = denim_rt_to_cstr(path);\n\
         \x20\x20\x20\x20if (cpath == NULL) { return 3; }\n\
         \x20\x20\x20\x20size_t n = strlen(cpath);\n\
         \x20\x20\x20\x20for (size_t i = 1; i < n; i++) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (cpath[i] != '/') { continue; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20cpath[i] = '\\0';\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (mkdir(cpath, 0777) != 0) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20int err = errno;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (err != EEXIST) { free(cpath); return denim_rt_errno_to_fs_err(err); }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20struct stat st;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (stat(cpath, &st) != 0 || !S_ISDIR(st.st_mode)) { free(cpath); return 3; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20\x20\x20\x20\x20cpath[i] = '/';\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20if (cpath[n - 1] != '/' && mkdir(cpath, 0777) != 0) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20int err = errno;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (err != EEXIST) { free(cpath); return denim_rt_errno_to_fs_err(err); }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20struct stat st;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (stat(cpath, &st) != 0 || !S_ISDIR(st.st_mode)) { free(cpath); return 3; }\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20free(cpath);\n\
         \x20\x20\x20\x20return 0;\n\
         }\n",
    );
}

fn print_os_fs_remove_impl(out: &mut String) {
    out.push_str(
        "static int denim_rt_os_fs_remove(void *ctx, denim_rt_str path) {\n\
         \x20\x20\x20\x20(void)ctx;\n\
         \x20\x20\x20\x20char *cpath = denim_rt_to_cstr(path);\n\
         \x20\x20\x20\x20if (cpath == NULL) { return 3; }\n\
         \x20\x20\x20\x20if (unlink(cpath) == 0) { free(cpath); return 0; }\n\
         \x20\x20\x20\x20int err = errno;\n\
         \x20\x20\x20\x20if (err == EISDIR || err == EPERM) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20struct stat st;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (lstat(cpath, &st) == 0 && S_ISDIR(st.st_mode)) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20int rc = rmdir(cpath);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20int rerr = errno;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20free(cpath);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20return rc == 0 ? 0 : denim_rt_errno_to_fs_err(rerr);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20free(cpath);\n\
         \x20\x20\x20\x20return denim_rt_errno_to_fs_err(err);\n\
         }\n",
    );
}

fn print_os_fs_remove_all_impl(out: &mut String) {
    out.push_str(
        "static int denim_rt_os_remove_all_c(const char *cpath) {\n\
         \x20\x20\x20\x20struct stat st;\n\
         \x20\x20\x20\x20if (lstat(cpath, &st) != 0) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20return errno == ENOENT ? 0 : denim_rt_errno_to_fs_err(errno);\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20if (!S_ISDIR(st.st_mode)) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20return unlink(cpath) == 0 ? 0 : denim_rt_errno_to_fs_err(errno);\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20DIR *d = opendir(cpath);\n\
         \x20\x20\x20\x20if (d == NULL) { return denim_rt_errno_to_fs_err(errno); }\n\
         \x20\x20\x20\x20size_t plen = strlen(cpath);\n\
         \x20\x20\x20\x20int rc = 0;\n\
         \x20\x20\x20\x20for (;;) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20struct dirent *ent = readdir(d);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (ent == NULL) { break; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (strcmp(ent->d_name, \".\") == 0 || strcmp(ent->d_name, \"..\") == 0) { continue; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20size_t nlen = strlen(ent->d_name);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20char *full = (char *)malloc(plen + 1 + nlen + 1);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (full == NULL) { rc = 3; break; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20memcpy(full, cpath, plen);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20full[plen] = '/';\n\
         \x20\x20\x20\x20\x20\x20\x20\x20memcpy(full + plen + 1, ent->d_name, nlen + 1);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20rc = denim_rt_os_remove_all_c(full);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20free(full);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (rc != 0) { break; }\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20closedir(d);\n\
         \x20\x20\x20\x20if (rc != 0) { return rc; }\n\
         \x20\x20\x20\x20return rmdir(cpath) == 0 ? 0 : denim_rt_errno_to_fs_err(errno);\n\
         }\n\
         static int denim_rt_os_fs_remove_all(void *ctx, denim_rt_str path) {\n\
         \x20\x20\x20\x20(void)ctx;\n\
         \x20\x20\x20\x20char *cpath = denim_rt_to_cstr(path);\n\
         \x20\x20\x20\x20if (cpath == NULL) { return 3; }\n\
         \x20\x20\x20\x20int rc = denim_rt_os_remove_all_c(cpath);\n\
         \x20\x20\x20\x20free(cpath);\n\
         \x20\x20\x20\x20return rc;\n\
         }\n",
    );
}

fn print_os_fs_rename_impl(out: &mut String) {
    out.push_str(
        "static int denim_rt_os_fs_rename(void *ctx, denim_rt_str from, denim_rt_str to, int *out_which) {\n\
         \x20\x20\x20\x20(void)ctx;\n\
         \x20\x20\x20\x20*out_which = 0;\n\
         \x20\x20\x20\x20char *cfrom = denim_rt_to_cstr(from);\n\
         \x20\x20\x20\x20char *cto = denim_rt_to_cstr(to);\n\
         \x20\x20\x20\x20if (cfrom == NULL || cto == NULL) { free(cfrom); free(cto); return 3; }\n\
         \x20\x20\x20\x20if (rename(cfrom, cto) == 0) { free(cfrom); free(cto); return 0; }\n\
         \x20\x20\x20\x20int err = errno;\n\
         \x20\x20\x20\x20struct stat st;\n\
         \x20\x20\x20\x20if (lstat(cfrom, &st) == 0) { *out_which = 1; }\n\
         \x20\x20\x20\x20free(cfrom); free(cto);\n\
         \x20\x20\x20\x20return denim_rt_errno_to_fs_err(err);\n\
         }\n",
    );
}

fn print_os_fs_copy_file_helper(out: &mut String) {
    out.push_str(
        "static int denim_rt_os_copy_file_c(const char *cfrom, const char *cto, int *out_which) {\n\
         \x20\x20\x20\x20*out_which = 0;\n\
         \x20\x20\x20\x20struct stat st;\n\
         \x20\x20\x20\x20if (stat(cfrom, &st) != 0) { return denim_rt_errno_to_fs_err(errno); }\n\
         \x20\x20\x20\x20if (S_ISDIR(st.st_mode)) { return 3; }\n\
         \x20\x20\x20\x20FILE *in = fopen(cfrom, \"rb\");\n\
         \x20\x20\x20\x20if (in == NULL) { return denim_rt_errno_to_fs_err(errno); }\n\
         \x20\x20\x20\x20*out_which = 1;\n\
         \x20\x20\x20\x20FILE *out = fopen(cto, \"wb\");\n\
         \x20\x20\x20\x20if (out == NULL) { int err = errno; fclose(in); return err == EISDIR ? 4 : denim_rt_errno_to_fs_err(err); }\n\
         \x20\x20\x20\x20uint8_t buf[8192];\n\
         \x20\x20\x20\x20int rc = 0;\n\
         \x20\x20\x20\x20for (;;) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20size_t n = fread(buf, 1, sizeof(buf), in);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (n > 0 && fwrite(buf, 1, n, out) != n) { *out_which = 1; rc = 3; break; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (n < sizeof(buf)) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (ferror(in)) { *out_which = 0; rc = 3; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20break;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20int cerr = fclose(out);\n\
         \x20\x20\x20\x20fclose(in);\n\
         \x20\x20\x20\x20if (rc != 0) { return rc; }\n\
         \x20\x20\x20\x20if (cerr != 0) { *out_which = 1; return 3; }\n\
         \x20\x20\x20\x20(void)chmod(cto, st.st_mode & 0777);\n\
         \x20\x20\x20\x20return 0;\n\
         }\n",
    );
}

fn print_os_fs_copy_impl(out: &mut String) {
    out.push_str(
        "static int denim_rt_os_fs_copy(void *ctx, denim_rt_str from, denim_rt_str to, int *out_which) {\n\
         \x20\x20\x20\x20(void)ctx;\n\
         \x20\x20\x20\x20*out_which = 0;\n\
         \x20\x20\x20\x20char *cfrom = denim_rt_to_cstr(from);\n\
         \x20\x20\x20\x20char *cto = denim_rt_to_cstr(to);\n\
         \x20\x20\x20\x20if (cfrom == NULL || cto == NULL) { free(cfrom); free(cto); return 3; }\n\
         \x20\x20\x20\x20int rc = denim_rt_os_copy_file_c(cfrom, cto, out_which);\n\
         \x20\x20\x20\x20free(cfrom); free(cto);\n\
         \x20\x20\x20\x20return rc;\n\
         }\n",
    );
}

fn print_os_fs_copy_all_impl(out: &mut String) {
    out.push_str(
        "static int denim_rt_os_copy_all_c(const char *cfrom, const char *cto, int *out_which) {\n\
         \x20\x20\x20\x20*out_which = 0;\n\
         \x20\x20\x20\x20struct stat st;\n\
         \x20\x20\x20\x20if (lstat(cfrom, &st) != 0) { return denim_rt_errno_to_fs_err(errno); }\n\
         \x20\x20\x20\x20if (S_ISLNK(st.st_mode)) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20size_t cap = st.st_size > 0 ? (size_t)st.st_size + 1 : 256;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20char *tbuf = (char *)malloc(cap);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (tbuf == NULL) { return 3; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20ssize_t n = readlink(cfrom, tbuf, cap - 1);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (n < 0) { int err = errno; free(tbuf); return denim_rt_errno_to_fs_err(err); }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20tbuf[n] = '\\0';\n\
         \x20\x20\x20\x20\x20\x20\x20\x20*out_which = 1;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20int rc = symlink(tbuf, cto);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20int err = errno;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20free(tbuf);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20return rc == 0 ? 0 : denim_rt_errno_to_fs_err(err);\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20if (!S_ISDIR(st.st_mode)) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20return denim_rt_os_copy_file_c(cfrom, cto, out_which);\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20*out_which = 1;\n\
         \x20\x20\x20\x20if (mkdir(cto, 0777) != 0 && errno != EEXIST) { return denim_rt_errno_to_fs_err(errno); }\n\
         \x20\x20\x20\x20*out_which = 0;\n\
         \x20\x20\x20\x20DIR *d = opendir(cfrom);\n\
         \x20\x20\x20\x20if (d == NULL) { return denim_rt_errno_to_fs_err(errno); }\n\
         \x20\x20\x20\x20size_t flen = strlen(cfrom);\n\
         \x20\x20\x20\x20size_t tlen = strlen(cto);\n\
         \x20\x20\x20\x20int rc = 0;\n\
         \x20\x20\x20\x20for (;;) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20struct dirent *ent = readdir(d);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (ent == NULL) { break; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (strcmp(ent->d_name, \".\") == 0 || strcmp(ent->d_name, \"..\") == 0) { continue; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20size_t nlen = strlen(ent->d_name);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20char *sf = (char *)malloc(flen + 1 + nlen + 1);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20char *st2 = (char *)malloc(tlen + 1 + nlen + 1);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (sf == NULL || st2 == NULL) { free(sf); free(st2); rc = 3; break; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20memcpy(sf, cfrom, flen); sf[flen] = '/'; memcpy(sf + flen + 1, ent->d_name, nlen + 1);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20memcpy(st2, cto, tlen); st2[tlen] = '/'; memcpy(st2 + tlen + 1, ent->d_name, nlen + 1);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20rc = denim_rt_os_copy_all_c(sf, st2, out_which);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20free(sf); free(st2);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (rc != 0) { break; }\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20closedir(d);\n\
         \x20\x20\x20\x20return rc;\n\
         }\n\
         static int denim_rt_os_fs_copy_all(void *ctx, denim_rt_str from, denim_rt_str to, int *out_which) {\n\
         \x20\x20\x20\x20(void)ctx;\n\
         \x20\x20\x20\x20*out_which = 0;\n\
         \x20\x20\x20\x20char *cfrom = denim_rt_to_cstr(from);\n\
         \x20\x20\x20\x20char *cto = denim_rt_to_cstr(to);\n\
         \x20\x20\x20\x20if (cfrom == NULL || cto == NULL) { free(cfrom); free(cto); return 3; }\n\
         \x20\x20\x20\x20int rc = denim_rt_os_copy_all_c(cfrom, cto, out_which);\n\
         \x20\x20\x20\x20free(cfrom); free(cto);\n\
         \x20\x20\x20\x20return rc;\n\
         }\n",
    );
}

fn print_os_fs_link_impl(out: &mut String) {
    out.push_str(
        "static int denim_rt_os_fs_link(void *ctx, denim_rt_str target, denim_rt_str at) {\n\
         \x20\x20\x20\x20(void)ctx;\n\
         \x20\x20\x20\x20char *ctarget = denim_rt_to_cstr(target);\n\
         \x20\x20\x20\x20char *cat = denim_rt_to_cstr(at);\n\
         \x20\x20\x20\x20if (ctarget == NULL || cat == NULL) { free(ctarget); free(cat); return 3; }\n\
         #ifdef _WIN32\n\
         \x20\x20\x20\x20DWORD attr = GetFileAttributesA(ctarget);\n\
         \x20\x20\x20\x20int rc = 3;\n\
         \x20\x20\x20\x20if (attr != INVALID_FILE_ATTRIBUTES && (attr & FILE_ATTRIBUTE_DIRECTORY) != 0) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (CreateDirectoryA(cat, NULL)) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20HANDLE h = CreateFileA(cat, GENERIC_WRITE, 0, NULL, OPEN_EXISTING, FILE_FLAG_BACKUP_SEMANTICS | FILE_FLAG_OPEN_REPARSE_POINT, NULL);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (h != INVALID_HANDLE_VALUE) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20wchar_t wbuf[MAX_PATH + 8];\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20wbuf[0] = L'\\\\'; wbuf[1] = L'?'; wbuf[2] = L'?'; wbuf[3] = L'\\\\';\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20int wn = MultiByteToWideChar(CP_UTF8, 0, ctarget, -1, wbuf + 4, MAX_PATH);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (wn > 0) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20size_t sub_bytes = (size_t)(wn + 3) * sizeof(wchar_t);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20size_t prt_bytes = (size_t)(wn - 1) * sizeof(wchar_t);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20size_t total = 16 + sub_bytes + 2 + prt_bytes + 2;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20unsigned char *rp = (unsigned char *)calloc(1, total);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (rp != NULL) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20uint32_t tag = 0xA0000003u;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20uint16_t dlen = (uint16_t)(total - 8);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20uint16_t slen = (uint16_t)sub_bytes;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20uint16_t poff = (uint16_t)(sub_bytes + 2);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20uint16_t plen = (uint16_t)prt_bytes;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20memcpy(rp, &tag, 4); memcpy(rp + 4, &dlen, 2);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20memcpy(rp + 10, &slen, 2); memcpy(rp + 12, &poff, 2); memcpy(rp + 14, &plen, 2);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20memcpy(rp + 16, wbuf, sub_bytes);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20memcpy(rp + 16 + poff, wbuf + 4, prt_bytes);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20DWORD got = 0;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (DeviceIoControl(h, 0x000900A4u, rp, (DWORD)total, NULL, 0, &got, NULL)) { rc = 0; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20free(rp);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20CloseHandle(h);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (rc != 0) { RemoveDirectoryA(cat); }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20} else {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20rc = CreateSymbolicLinkA(cat, ctarget, 0) ? 0 : 3;\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20free(ctarget); free(cat);\n\
         \x20\x20\x20\x20return rc;\n\
         #else\n\
         \x20\x20\x20\x20int rc = symlink(ctarget, cat);\n\
         \x20\x20\x20\x20int err = errno;\n\
         \x20\x20\x20\x20free(ctarget); free(cat);\n\
         \x20\x20\x20\x20return rc == 0 ? 0 : denim_rt_errno_to_fs_err(err);\n\
         #endif\n\
         }\n",
    );
}

fn print_os_fs_read_link_impl(out: &mut String) {
    out.push_str(
        "static int denim_rt_os_fs_read_link(void *ctx, denim_rt_str path, denim_rt_str *out_target) {\n\
         \x20\x20\x20\x20(void)ctx;\n\
         \x20\x20\x20\x20char *cpath = denim_rt_to_cstr(path);\n\
         \x20\x20\x20\x20if (cpath == NULL) { return 3; }\n\
         #ifdef _WIN32\n\
         \x20\x20\x20\x20HANDLE h = CreateFileA(cpath, 0, FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE, NULL, OPEN_EXISTING, FILE_FLAG_BACKUP_SEMANTICS | FILE_FLAG_OPEN_REPARSE_POINT, NULL);\n\
         \x20\x20\x20\x20if (h == INVALID_HANDLE_VALUE) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20DWORD e = GetLastError(); free(cpath);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (e == ERROR_FILE_NOT_FOUND || e == ERROR_PATH_NOT_FOUND) { return 1; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (e == ERROR_ACCESS_DENIED) { return 2; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20return 3;\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20free(cpath);\n\
         \x20\x20\x20\x20unsigned char rbuf[16384];\n\
         \x20\x20\x20\x20DWORD got = 0;\n\
         \x20\x20\x20\x20BOOL ok = DeviceIoControl(h, 0x000900A8u, NULL, 0, rbuf, (DWORD)sizeof(rbuf), &got, NULL);\n\
         \x20\x20\x20\x20CloseHandle(h);\n\
         \x20\x20\x20\x20if (!ok || got < 16) { return 3; }\n\
         \x20\x20\x20\x20uint32_t tag = 0; memcpy(&tag, rbuf, 4);\n\
         \x20\x20\x20\x20size_t hdr = (tag == 0xA000000Cu) ? 20u : ((tag == 0xA0000003u) ? 16u : 0u);\n\
         \x20\x20\x20\x20if (hdr == 0u || got < hdr) { return 3; }\n\
         \x20\x20\x20\x20uint16_t soff = 0, slen = 0, poff = 0, plen = 0;\n\
         \x20\x20\x20\x20memcpy(&soff, rbuf + 8, 2); memcpy(&slen, rbuf + 10, 2);\n\
         \x20\x20\x20\x20memcpy(&poff, rbuf + 12, 2); memcpy(&plen, rbuf + 14, 2);\n\
         \x20\x20\x20\x20size_t off = plen > 0 ? (size_t)poff : (size_t)soff;\n\
         \x20\x20\x20\x20size_t blen = plen > 0 ? (size_t)plen : (size_t)slen;\n\
         \x20\x20\x20\x20if (hdr + off + blen > (size_t)got) { return 3; }\n\
         \x20\x20\x20\x20const wchar_t *wsrc = (const wchar_t *)(rbuf + hdr + off);\n\
         \x20\x20\x20\x20int wlen = (int)(blen / sizeof(wchar_t));\n\
         \x20\x20\x20\x20if (plen == 0 && wlen >= 4 && wsrc[0] == L'\\' && wsrc[1] == L'?' && wsrc[2] == L'?' && wsrc[3] == L'\\') { wsrc += 4; wlen -= 4; }\n\
         \x20\x20\x20\x20int need = wlen > 0 ? WideCharToMultiByte(CP_UTF8, 0, wsrc, wlen, NULL, 0, NULL, NULL) : 0;\n\
         \x20\x20\x20\x20if (need < 0) { return 3; }\n\
         \x20\x20\x20\x20void *al = denim_rt_cur_alloc();\n\
         \x20\x20\x20\x20char *buf = (char *)denim_rt_a_alloc(al, (size_t)need + 1);\n\
         \x20\x20\x20\x20if (buf == NULL) { return 3; }\n\
         \x20\x20\x20\x20if (need > 0) { WideCharToMultiByte(CP_UTF8, 0, wsrc, wlen, buf, need, NULL, NULL); }\n\
         \x20\x20\x20\x20buf[need] = '\\0';\n\
         \x20\x20\x20\x20*out_target = (denim_rt_str){ buf, (intptr_t)need, al };\n\
         \x20\x20\x20\x20return 0;\n\
         #else\n\
         \x20\x20\x20\x20size_t cap = 256;\n\
         \x20\x20\x20\x20char *tmp = (char *)malloc(cap);\n\
         \x20\x20\x20\x20if (tmp == NULL) { free(cpath); return 3; }\n\
         \x20\x20\x20\x20for (;;) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20ssize_t n = readlink(cpath, tmp, cap);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (n < 0) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20int err = errno;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20free(tmp); free(cpath);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20return err == EINVAL ? 3 : denim_rt_errno_to_fs_err(err);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if ((size_t)n < cap) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20void *al = denim_rt_cur_alloc();\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20char *buf = (char *)denim_rt_a_alloc(al, (size_t)n + 1);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (buf == NULL) { free(tmp); free(cpath); return 3; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (n > 0) { memcpy(buf, tmp, (size_t)n); }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20buf[n] = '\\0';\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20free(tmp); free(cpath);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20*out_target = (denim_rt_str){ buf, (intptr_t)n, al };\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20return 0;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (cap > ((size_t)1 << 20)) { free(tmp); free(cpath); return 3; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20cap *= 2;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20char *next = (char *)realloc(tmp, cap);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (next == NULL) { free(tmp); free(cpath); return 3; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20tmp = next;\n\
         \x20\x20\x20\x20}\n\
         #endif\n\
         }\n",
    );
}

fn print_os_fs_set_mode_impl(out: &mut String) {
    out.push_str(
        "static int denim_rt_os_fs_set_mode(void *ctx, denim_rt_str path, uint32_t mode) {\n\
         \x20\x20\x20\x20(void)ctx;\n\
         \x20\x20\x20\x20char *cpath = denim_rt_to_cstr(path);\n\
         \x20\x20\x20\x20if (cpath == NULL) { return 3; }\n\
         #ifdef _WIN32\n\
         \x20\x20\x20\x20DWORD attr = GetFileAttributesA(cpath);\n\
         \x20\x20\x20\x20if (attr == INVALID_FILE_ATTRIBUTES) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20DWORD e = GetLastError(); free(cpath);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (e == ERROR_FILE_NOT_FOUND || e == ERROR_PATH_NOT_FOUND) { return 1; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (e == ERROR_ACCESS_DENIED) { return 2; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20return 3;\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20if ((mode & 0222u) == 0u) { attr |= FILE_ATTRIBUTE_READONLY; }\n\
         \x20\x20\x20\x20else { attr &= ~FILE_ATTRIBUTE_READONLY; }\n\
         \x20\x20\x20\x20BOOL ok = SetFileAttributesA(cpath, attr);\n\
         \x20\x20\x20\x20DWORD e = ok ? 0 : GetLastError();\n\
         \x20\x20\x20\x20free(cpath);\n\
         \x20\x20\x20\x20return ok ? 0 : (e == ERROR_ACCESS_DENIED ? 2 : 3);\n\
         #else\n\
         \x20\x20\x20\x20int rc = chmod(cpath, (mode_t)(mode & 07777u));\n\
         \x20\x20\x20\x20int err = errno;\n\
         \x20\x20\x20\x20free(cpath);\n\
         \x20\x20\x20\x20return rc == 0 ? 0 : denim_rt_errno_to_fs_err(err);\n\
         #endif\n\
         }\n",
    );
}

fn print_os_fs_set_len_impl(out: &mut String) {
    out.push_str(
        "static int denim_rt_os_fs_set_len(void *ctx, denim_rt_str path, int64_t len) {\n\
         \x20\x20\x20\x20(void)ctx;\n\
         \x20\x20\x20\x20if (len < 0) { return 3; }\n\
         \x20\x20\x20\x20char *cpath = denim_rt_to_cstr(path);\n\
         \x20\x20\x20\x20if (cpath == NULL) { return 3; }\n\
         #ifdef _WIN32\n\
         \x20\x20\x20\x20HANDLE h = CreateFileA(cpath, GENERIC_WRITE, FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE, NULL, OPEN_EXISTING, FILE_ATTRIBUTE_NORMAL, NULL);\n\
         \x20\x20\x20\x20if (h == INVALID_HANDLE_VALUE) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20DWORD e = GetLastError(); free(cpath);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (e == ERROR_FILE_NOT_FOUND || e == ERROR_PATH_NOT_FOUND) { return 1; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (e == ERROR_ACCESS_DENIED) { return 2; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20return 3;\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20LARGE_INTEGER li;\n\
         \x20\x20\x20\x20li.QuadPart = (LONGLONG)len;\n\
         \x20\x20\x20\x20BOOL ok = SetFilePointerEx(h, li, NULL, FILE_BEGIN) && SetEndOfFile(h);\n\
         \x20\x20\x20\x20DWORD e = ok ? 0 : GetLastError();\n\
         \x20\x20\x20\x20CloseHandle(h); free(cpath);\n\
         \x20\x20\x20\x20return ok ? 0 : (e == ERROR_ACCESS_DENIED ? 2 : 3);\n\
         #else\n\
         \x20\x20\x20\x20int rc = truncate(cpath, (off_t)len);\n\
         \x20\x20\x20\x20int err = errno;\n\
         \x20\x20\x20\x20free(cpath);\n\
         \x20\x20\x20\x20return rc == 0 ? 0 : denim_rt_errno_to_fs_err(err);\n\
         #endif\n\
         }\n",
    );
}

fn print_os_fs_real_path_impl(out: &mut String) {
    out.push_str(
        "static int denim_rt_os_fs_real_path(void *ctx, denim_rt_str path, denim_rt_str *out_path) {\n\
         \x20\x20\x20\x20(void)ctx;\n\
         \x20\x20\x20\x20char *cpath = denim_rt_to_cstr(path);\n\
         \x20\x20\x20\x20if (cpath == NULL) { return 3; }\n\
         \x20\x20\x20\x20char *resolved = realpath(cpath, NULL);\n\
         \x20\x20\x20\x20int err = errno;\n\
         \x20\x20\x20\x20free(cpath);\n\
         \x20\x20\x20\x20if (resolved == NULL) { return denim_rt_errno_to_fs_err(err); }\n\
         \x20\x20\x20\x20size_t len = strlen(resolved);\n\
         \x20\x20\x20\x20void *al = denim_rt_cur_alloc();\n\
         \x20\x20\x20\x20char *buf = (char *)denim_rt_a_alloc(al, len + 1);\n\
         \x20\x20\x20\x20if (buf == NULL) { free(resolved); return 3; }\n\
         \x20\x20\x20\x20if (len > 0) { memcpy(buf, resolved, len); }\n\
         \x20\x20\x20\x20buf[len] = '\\0';\n\
         \x20\x20\x20\x20free(resolved);\n\
         \x20\x20\x20\x20*out_path = (denim_rt_str){ buf, (intptr_t)len, al };\n\
         \x20\x20\x20\x20return 0;\n\
         }\n",
    );
}

fn print_os_fs_temp_dir_impl(out: &mut String) {
    out.push_str(
        "static denim_rt_str denim_rt_os_fs_temp_dir(void *ctx) {\n\
         \x20\x20\x20\x20(void)ctx;\n\
         \x20\x20\x20\x20const char *t = getenv(\"TMPDIR\");\n\
         \x20\x20\x20\x20if (t == NULL || t[0] == '\\0') { t = \"/tmp\"; }\n\
         \x20\x20\x20\x20size_t len = strlen(t);\n\
         \x20\x20\x20\x20while (len > 1 && t[len - 1] == '/') { len -= 1; }\n\
         \x20\x20\x20\x20void *al = denim_rt_cur_alloc();\n\
         \x20\x20\x20\x20char *buf = (char *)denim_rt_a_alloc(al, len + 1);\n\
         \x20\x20\x20\x20if (buf == NULL) { denim_rt_trap(\"std/fs/fs.den\", 1, 0, \"out of memory\"); }\n\
         \x20\x20\x20\x20memcpy(buf, t, len);\n\
         \x20\x20\x20\x20buf[len] = '\\0';\n\
         \x20\x20\x20\x20return (denim_rt_str){ buf, (intptr_t)len, al };\n\
         }\n",
    );
}

fn print_os_fs_make_temp_dir_impl(out: &mut String) {
    out.push_str(
        "static int denim_rt_os_fs_make_temp_dir(void *ctx, denim_rt_str prefix, denim_rt_str *out_path) {\n\
         \x20\x20\x20\x20(void)ctx;\n\
         \x20\x20\x20\x20const char *t = getenv(\"TMPDIR\");\n\
         \x20\x20\x20\x20if (t == NULL || t[0] == '\\0') { t = \"/tmp\"; }\n\
         \x20\x20\x20\x20size_t tlen = strlen(t);\n\
         \x20\x20\x20\x20while (tlen > 1 && t[tlen - 1] == '/') { tlen -= 1; }\n\
         \x20\x20\x20\x20size_t plen = prefix.len > 0 ? (size_t)prefix.len : 0;\n\
         \x20\x20\x20\x20size_t sep = (tlen == 1 && t[0] == '/') ? 0 : 1;\n\
         \x20\x20\x20\x20size_t total = tlen + sep + plen + 6;\n\
         \x20\x20\x20\x20char *tmpl = (char *)malloc(total + 1);\n\
         \x20\x20\x20\x20if (tmpl == NULL) { return 3; }\n\
         \x20\x20\x20\x20memcpy(tmpl, t, tlen);\n\
         \x20\x20\x20\x20if (sep) { tmpl[tlen] = '/'; }\n\
         \x20\x20\x20\x20if (plen > 0 && prefix.data != NULL) { memcpy(tmpl + tlen + sep, prefix.data, plen); }\n\
         \x20\x20\x20\x20memcpy(tmpl + tlen + sep + plen, \"XXXXXX\", 6);\n\
         \x20\x20\x20\x20tmpl[total] = '\\0';\n\
         \x20\x20\x20\x20char *res = mkdtemp(tmpl);\n\
         \x20\x20\x20\x20if (res == NULL) { int err = errno; free(tmpl); return denim_rt_errno_to_fs_err(err); }\n\
         \x20\x20\x20\x20void *al = denim_rt_cur_alloc();\n\
         \x20\x20\x20\x20char *buf = (char *)denim_rt_a_alloc(al, total + 1);\n\
         \x20\x20\x20\x20if (buf == NULL) { free(tmpl); return 3; }\n\
         \x20\x20\x20\x20memcpy(buf, res, total + 1);\n\
         \x20\x20\x20\x20free(tmpl);\n\
         \x20\x20\x20\x20*out_path = (denim_rt_str){ buf, (intptr_t)total, al };\n\
         \x20\x20\x20\x20return 0;\n\
         }\n",
    );
}

fn print_cap_ctx_init(out: &mut String, file: &CFile) {
    let slot = |h, name: &'static str| {
        if file.std_helpers.contains(&h) {
            name
        } else {
            "NULL"
        }
    };
    let fs_exists_fn = slot(StdRuntimeHelper::FsExists, "denim_rt_os_fs_exists");
    let fs_is_dir_fn = slot(StdRuntimeHelper::FsIsDir, "denim_rt_os_fs_is_dir");
    let fs_stat_fn = slot(StdRuntimeHelper::FsStat, "denim_rt_os_fs_stat");
    let fs_list_fn = slot(StdRuntimeHelper::FsList, "denim_rt_os_fs_list");
    let fs_open_fn = slot(StdRuntimeHelper::FsOpen, "denim_rt_os_fs_open");
    let fs_dir_fn = slot(StdRuntimeHelper::FsDir, "denim_rt_os_fs_dir_open");
    let fs_mkdir_fn = slot(StdRuntimeHelper::FsMkdir, "denim_rt_os_fs_mkdir");
    let fs_mkdir_all_fn = slot(StdRuntimeHelper::FsMkdirAll, "denim_rt_os_fs_mkdir_all");
    let fs_remove_fn = slot(StdRuntimeHelper::FsRemove, "denim_rt_os_fs_remove");
    let fs_remove_all_fn = slot(StdRuntimeHelper::FsRemoveAll, "denim_rt_os_fs_remove_all");
    let fs_rename_fn = slot(StdRuntimeHelper::FsRename, "denim_rt_os_fs_rename");
    let fs_copy_fn = slot(StdRuntimeHelper::FsCopy, "denim_rt_os_fs_copy");
    let fs_copy_all_fn = slot(StdRuntimeHelper::FsCopyAll, "denim_rt_os_fs_copy_all");
    let fs_link_fn = slot(StdRuntimeHelper::FsLink, "denim_rt_os_fs_link");
    let fs_read_link_fn = slot(StdRuntimeHelper::FsReadLink, "denim_rt_os_fs_read_link");
    let fs_set_mode_fn = slot(StdRuntimeHelper::FsSetMode, "denim_rt_os_fs_set_mode");
    let fs_set_len_fn = slot(StdRuntimeHelper::FsSetLen, "denim_rt_os_fs_set_len");
    let fs_real_path_fn = slot(StdRuntimeHelper::FsRealPath, "denim_rt_os_fs_real_path");
    let fs_temp_dir_fn = slot(StdRuntimeHelper::FsTempDir, "denim_rt_os_fs_temp_dir");
    let fs_make_temp_dir_fn = slot(
        StdRuntimeHelper::FsMakeTempDir,
        "denim_rt_os_fs_make_temp_dir",
    );
    let vars_list_fn = slot(StdRuntimeHelper::OsVars, "denim_rt_os_vars_list");
    let proc_run_fn = slot(StdRuntimeHelper::ProcRun, "denim_rt_os_proc_run");
    let proc_status_fn = slot(StdRuntimeHelper::ProcStatus, "denim_rt_os_proc_status");
    out.push_str(&format!(
        "static const denim_rt_fs_vtable denim_rt_os_fs_vt = {{ NULL, {fs_exists_fn}, {fs_is_dir_fn}, {fs_stat_fn}, denim_rt_os_fs_read, denim_rt_os_fs_write, {fs_list_fn}, {fs_open_fn}, {fs_dir_fn}, {fs_mkdir_fn}, {fs_mkdir_all_fn}, {fs_remove_fn}, {fs_remove_all_fn}, {fs_rename_fn}, {fs_copy_fn}, {fs_copy_all_fn}, {fs_link_fn}, {fs_read_link_fn}, {fs_set_mode_fn}, {fs_set_len_fn}, {fs_real_path_fn}, {fs_temp_dir_fn}, {fs_make_temp_dir_fn} }};\n\
         static const denim_rt_vars_vtable denim_rt_os_vars_vt = {{ NULL, denim_rt_os_vars_get, {vars_list_fn} }};\n\
         static const denim_rt_net_vtable denim_rt_os_net_vt = {{ NULL }};\n\
         static const denim_rt_proc_vtable denim_rt_os_proc_vt = {{ NULL, {proc_run_fn}, {proc_status_fn} }};\n\
         static const denim_rt_clock_vtable denim_rt_os_clock_vt = {{ NULL }};\n\
         static const denim_rt_random_vtable denim_rt_os_random_vt = {{ NULL }};\n\
         static inline void denim_rt_ctx_init(void) {{\n\
         \x20\x20\x20\x20denim_rt_ctx.fs = (denim_rt_cap_Fs){{ NULL, &denim_rt_os_fs_vt }};\n\
         \x20\x20\x20\x20denim_rt_ctx.net = (denim_rt_cap_Net){{ NULL, &denim_rt_os_net_vt }};\n\
         \x20\x20\x20\x20denim_rt_ctx.proc = (denim_rt_cap_Proc){{ NULL, &denim_rt_os_proc_vt }};\n\
         \x20\x20\x20\x20denim_rt_ctx.vars = (denim_rt_cap_Vars){{ NULL, &denim_rt_os_vars_vt }};\n\
         \x20\x20\x20\x20denim_rt_ctx.clock = (denim_rt_cap_Clock){{ NULL, &denim_rt_os_clock_vt }};\n\
         \x20\x20\x20\x20denim_rt_ctx.random = (denim_rt_cap_Random){{ NULL, &denim_rt_os_random_vt }};\n\
         \x20\x20\x20\x20denim_rt_ctx.alloc = (denim_rt_cap_Alloc){{ &denim_rt_heap_hdr, &denim_rt_heap_vt }};\n\
         }}\n\
         static inline void denim_rt_ctx_cleanup(void) {{\n\
         }}\n",
    ));
}

fn print_std_io_helpers(out: &mut String, file: &CFile) {
    let needs_write_all = file.std_helpers.contains(&StdRuntimeHelper::StreamWrite)
        || file.std_helpers.contains(&StdRuntimeHelper::FmtStdout)
        || file.std_helpers.contains(&StdRuntimeHelper::FmtStderr)
        || file.needs_fmt_stream;
    if needs_write_all {
        out.push_str(
            "\nstatic inline void denim_rt_ignore_sigpipe(void) {\n\
             #ifdef SIGPIPE\n\
             \x20\x20\x20\x20(void)signal(SIGPIPE, SIG_IGN);\n\
             #endif\n\
             }\n\
             static inline int denim_rt_write_all(int fd, const void *buf, size_t n, intptr_t *out_n) {\n\
             \x20\x20\x20\x20const uint8_t *p = (const uint8_t *)buf;\n\
             \x20\x20\x20\x20size_t total = 0;\n\
             \x20\x20\x20\x20while (total < n) {\n\
             \x20\x20\x20\x20\x20\x20\x20\x20ssize_t w = write(fd, p + total, n - total);\n\
             \x20\x20\x20\x20\x20\x20\x20\x20if (w > 0) {\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20total += (size_t)w;\n\
             \x20\x20\x20\x20\x20\x20\x20\x20} else if (w < 0 && errno == EINTR) {\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20continue;\n\
             \x20\x20\x20\x20\x20\x20\x20\x20} else {\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20int err = errno;\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (out_n != NULL) { *out_n = (intptr_t)total; }\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20return err == EPIPE ? 2 : 1;\n\
             \x20\x20\x20\x20\x20\x20\x20\x20}\n\
             \x20\x20\x20\x20}\n\
             \x20\x20\x20\x20if (out_n != NULL) { *out_n = (intptr_t)total; }\n\
             \x20\x20\x20\x20return 0;\n\
             }\n",
        );
    }
    let has_sim_stream = file.std_helpers.contains(&StdRuntimeHelper::SimDiskFs)
        && file.std_helpers.contains(&StdRuntimeHelper::FsOpen);
    if file.std_helpers.contains(&StdRuntimeHelper::StreamWrite) {
        let sim_dispatch = if has_sim_stream {
            "\x20\x20\x20\x20if (sim != 0) { return denim_rt_sim_stream_write(sim, data, len, out_n); }\n"
        } else {
            "\x20\x20\x20\x20(void)sim;\n"
        };
        out.push_str(&format!(
            "static inline int denim_rt_stream_write_raw(intptr_t fd, intptr_t sim, const uint8_t *data, intptr_t len, intptr_t *out_n) {{\n\
             {sim_dispatch}\
             \x20\x20\x20\x20if (fd < 0) {{ return 2; }}\n\
             \x20\x20\x20\x20if (fd == 0) {{ return 3; }}\n\
             \x20\x20\x20\x20size_t n = (len > 0 && data != NULL) ? (size_t)len : 0;\n\
             \x20\x20\x20\x20return denim_rt_write_all((int)fd, data, n, out_n);\n\
             }}\n"
        ));
    }
    if file.std_helpers.contains(&StdRuntimeHelper::StreamRead) {
        let sim_dispatch = if has_sim_stream {
            "\x20\x20\x20\x20if (sim != 0) { return denim_rt_sim_stream_read(sim, buf, len, out_n); }\n"
        } else {
            "\x20\x20\x20\x20(void)sim;\n"
        };
        out.push_str(&format!(
            "static inline int denim_rt_stream_read_raw(intptr_t fd, intptr_t sim, uint8_t *buf, intptr_t len, intptr_t *out_n) {{\n\
             {sim_dispatch}\
             \x20\x20\x20\x20if (fd < 0) {{ return 2; }}\n\
             \x20\x20\x20\x20if (fd == 1 || fd == 2) {{ return 3; }}\n\
             \x20\x20\x20\x20if (len <= 0 || buf == NULL) {{ *out_n = 0; return 0; }}\n\
             \x20\x20\x20\x20ssize_t got = 0;\n\
             \x20\x20\x20\x20do {{\n\
             \x20\x20\x20\x20\x20\x20\x20\x20got = read((int)fd, buf, (size_t)len);\n\
             \x20\x20\x20\x20}} while (got < 0 && errno == EINTR);\n\
             \x20\x20\x20\x20if (got < 0) {{ return 1; }}\n\
             \x20\x20\x20\x20*out_n = (intptr_t)got;\n\
             \x20\x20\x20\x20return 0;\n\
             }}\n"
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
             \x20\x20\x20\x20if (owned) {{ return close((int)fd) == 0 ? 0 : 1; }}\n\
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
    if file.std_helpers.contains(&StdRuntimeHelper::StreamIsTty) {
        out.push_str(
            "static inline bool denim_rt_stream_is_tty_raw(intptr_t fd, intptr_t sim) {\n\
             \x20\x20\x20\x20return sim == 0 && fd >= 0 && isatty((int)fd) != 0;\n\
             }\n",
        );
    }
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
             \x20\x20\x20\x20\x20\x20\x20\x20denim_rt_argv_buf[i] = (denim_rt_str){ s, (intptr_t)strlen(s), NULL };\n\
             \x20\x20\x20\x20}\n\
             \x20\x20\x20\x20/* `denim run` starts the program from its cache; this is the name it would have after `denim build`. */\n\
             \x20\x20\x20\x20const char *run_argv0 = getenv(\"DENIM_RUN_ARGV0\");\n\
             \x20\x20\x20\x20if (run_argv0 != NULL) { denim_rt_argv_buf[0] = (denim_rt_str){ run_argv0, (intptr_t)strlen(run_argv0), NULL }; }\n\
             }\n\
             static inline void denim_rt_argv_cleanup(void) {\n\
             \x20\x20\x20\x20free(denim_rt_argv_buf);\n\
             \x20\x20\x20\x20denim_rt_argv_buf = NULL;\n\
             \x20\x20\x20\x20denim_rt_argv_len = 0;\n\
             }\n",
        );
    }
    if file.std_helpers.contains(&StdRuntimeHelper::OsCwd) {
        out.push_str(
            "\nstatic inline denim_rt_str denim_rt_os_cwd(void) {\n\
             \x20\x20\x20\x20size_t cap = 256;\n\
             \x20\x20\x20\x20char *tmp = (char *)malloc(cap);\n\
             \x20\x20\x20\x20if (tmp == NULL) { denim_rt_trap(\"std/os/os.den\", 1, 0, \"out of memory\"); }\n\
             \x20\x20\x20\x20for (;;) {\n\
             \x20\x20\x20\x20\x20\x20\x20\x20if (getcwd(tmp, cap) != NULL) {\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20size_t len = strlen(tmp);\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20void *al = denim_rt_cur_alloc();\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20char *buf = (char *)denim_rt_a_alloc(al, len + 1);\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (buf == NULL) { free(tmp); denim_rt_trap(\"std/os/os.den\", 1, 0, \"out of memory\"); }\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (len > 0) { memcpy(buf, tmp, len); }\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20buf[len] = '\\0';\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20free(tmp);\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20return (denim_rt_str){ buf, (intptr_t)len, al };\n\
             \x20\x20\x20\x20\x20\x20\x20\x20}\n\
             \x20\x20\x20\x20\x20\x20\x20\x20if (errno != ERANGE || cap > ((size_t)1 << 20)) {\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20free(tmp);\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20return (denim_rt_str){ \"\", 0, NULL };\n\
             \x20\x20\x20\x20\x20\x20\x20\x20}\n\
             \x20\x20\x20\x20\x20\x20\x20\x20cap *= 2;\n\
             \x20\x20\x20\x20\x20\x20\x20\x20char *next = (char *)realloc(tmp, cap);\n\
             \x20\x20\x20\x20\x20\x20\x20\x20if (next == NULL) { free(tmp); denim_rt_trap(\"std/os/os.den\", 1, 0, \"out of memory\"); }\n\
             \x20\x20\x20\x20\x20\x20\x20\x20tmp = next;\n\
             \x20\x20\x20\x20}\n\
             }\n",
        );
    }
    if file.std_helpers.contains(&StdRuntimeHelper::OsVar) {
        out.push_str(
            "\nstatic inline bool denim_rt_os_var_raw(denim_rt_str name, denim_rt_str *out_val) {\n\
             \x20\x20\x20\x20return denim_rt_ctx.vars.vt->get(denim_rt_ctx.vars.ctx, name, out_val);\n\
             }\n",
        );
    }
    if file.std_helpers.contains(&StdRuntimeHelper::OsVars) {
        out.push_str(
            "\nstatic inline int denim_rt_os_vars_raw(denim_rt_env_var **out_items, intptr_t *out_len, void **out_alloc) {\n\
             \x20\x20\x20\x20if (denim_rt_ctx.vars.vt->list == NULL) { return 1; }\n\
             \x20\x20\x20\x20return denim_rt_ctx.vars.vt->list(denim_rt_ctx.vars.ctx, out_items, out_len, out_alloc);\n\
             }\n",
        );
    }
    if file.std_helpers.contains(&StdRuntimeHelper::OsEuid) {
        out.push_str(
            "\nstatic inline bool denim_rt_os_euid_raw(uint32_t *out_uid) {\n\
             #ifdef _WIN32\n\
             \x20\x20\x20\x20(void)out_uid;\n\
             \x20\x20\x20\x20return false;\n\
             #else\n\
             \x20\x20\x20\x20*out_uid = (uint32_t)geteuid();\n\
             \x20\x20\x20\x20return true;\n\
             #endif\n\
             }\n",
        );
    }
    if file.std_helpers.contains(&StdRuntimeHelper::OsExit) {
        out.push_str(
            "\nstatic _Noreturn void denim_rt_os_exit(intptr_t code) {\n\
             \x20\x20\x20\x20exit((int)code);\n\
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
    if file.std_helpers.contains(&StdRuntimeHelper::FsList) {
        out.push_str(
            "\nstatic inline int denim_rt_fs_list_raw(denim_rt_str path, denim_rt_dir_entry **out_items, intptr_t *out_len, void **out_alloc) {\n\
             \x20\x20\x20\x20if (denim_rt_ctx.fs.vt->list == NULL) { return 3; }\n\
             \x20\x20\x20\x20return denim_rt_ctx.fs.vt->list(denim_rt_ctx.fs.ctx, path, out_items, out_len, out_alloc);\n\
             }\n",
        );
    }
    if file.std_helpers.contains(&StdRuntimeHelper::FsOpen) {
        out.push_str(
            "\nstatic inline int denim_rt_fs_open_raw(denim_rt_str path, int mode, intptr_t *out_fd, intptr_t *out_sim) {\n\
             \x20\x20\x20\x20if (denim_rt_ctx.fs.vt->open_file == NULL) { return 3; }\n\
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
    for (helper, fn_name, slot) in [
        (StdRuntimeHelper::FsMkdir, "denim_rt_fs_mkdir_raw", "mkdir"),
        (
            StdRuntimeHelper::FsMkdirAll,
            "denim_rt_fs_mkdir_all_raw",
            "mkdir_all",
        ),
        (
            StdRuntimeHelper::FsRemove,
            "denim_rt_fs_remove_raw",
            "remove",
        ),
        (
            StdRuntimeHelper::FsRemoveAll,
            "denim_rt_fs_remove_all_raw",
            "remove_all",
        ),
    ] {
        if has(helper) {
            out.push_str(&format!(
                "\nstatic inline int {fn_name}(denim_rt_str path) {{\n\
                 \x20\x20\x20\x20if (denim_rt_ctx.fs.vt->{slot} == NULL) {{ return 3; }}\n\
                 \x20\x20\x20\x20return denim_rt_ctx.fs.vt->{slot}(denim_rt_ctx.fs.ctx, path);\n\
                 }}\n"
            ));
        }
    }
    for (helper, fn_name, slot) in [
        (
            StdRuntimeHelper::FsRename,
            "denim_rt_fs_rename_raw",
            "rename",
        ),
        (StdRuntimeHelper::FsCopy, "denim_rt_fs_copy_raw", "copy"),
        (
            StdRuntimeHelper::FsCopyAll,
            "denim_rt_fs_copy_all_raw",
            "copy_all",
        ),
    ] {
        if has(helper) {
            out.push_str(&format!(
                "\nstatic inline int {fn_name}(denim_rt_str from, denim_rt_str to, int *out_which) {{\n\
                 \x20\x20\x20\x20if (denim_rt_ctx.fs.vt->{slot} == NULL) {{ *out_which = 0; return 3; }}\n\
                 \x20\x20\x20\x20return denim_rt_ctx.fs.vt->{slot}(denim_rt_ctx.fs.ctx, from, to, out_which);\n\
                 }}\n"
            ));
        }
    }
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
    if has(StdRuntimeHelper::FsRealPath) {
        out.push_str(
            "\nstatic inline int denim_rt_fs_real_path_raw(denim_rt_str path, denim_rt_str *out_path) {\n\
             \x20\x20\x20\x20if (denim_rt_ctx.fs.vt->real_path == NULL) { return 3; }\n\
             \x20\x20\x20\x20return denim_rt_ctx.fs.vt->real_path(denim_rt_ctx.fs.ctx, path, out_path);\n\
             }\n",
        );
    }
    if has(StdRuntimeHelper::FsTempDir) {
        out.push_str(
            "\nstatic inline denim_rt_str denim_rt_fs_temp_dir_raw(void) {\n\
             \x20\x20\x20\x20if (denim_rt_ctx.fs.vt->temp_dir == NULL) { return (denim_rt_str){ \"/tmp\", 4, NULL }; }\n\
             \x20\x20\x20\x20return denim_rt_ctx.fs.vt->temp_dir(denim_rt_ctx.fs.ctx);\n\
             }\n",
        );
    }
    if has(StdRuntimeHelper::FsMakeTempDir) {
        out.push_str(
            "\nstatic inline int denim_rt_fs_make_temp_dir_raw(denim_rt_str prefix, denim_rt_str *out_path) {\n\
             \x20\x20\x20\x20if (denim_rt_ctx.fs.vt->make_temp_dir == NULL) { return 3; }\n\
             \x20\x20\x20\x20return denim_rt_ctx.fs.vt->make_temp_dir(denim_rt_ctx.fs.ctx, prefix, out_path);\n\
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
         \x20\x20\x20\x20if (d == NULL) { return false; }\n\
         \x20\x20\x20\x20void *al = denim_rt_cur_alloc();\n\
         \x20\x20\x20\x20if (d->is_sim) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (d->sim_idx >= d->sim_len) { return false; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20denim_rt_dir_entry src = d->sim_items[d->sim_idx++];\n\
         \x20\x20\x20\x20\x20\x20\x20\x20size_t nlen = src.name.len > 0 ? (size_t)src.name.len : 0;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20char *nbuf = (char *)denim_rt_a_alloc(al, nlen + 1);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (nbuf == NULL) { return false; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (nlen > 0 && src.name.data != NULL) { memcpy(nbuf, src.name.data, nlen); }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20nbuf[nlen] = '\\0';\n\
         \x20\x20\x20\x20\x20\x20\x20\x20out_ent->name = (denim_rt_str){ nbuf, (intptr_t)nlen, al };\n\
         \x20\x20\x20\x20\x20\x20\x20\x20out_ent->is_dir = src.is_dir;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20return true;\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20if (d->dp == NULL) { return false; }\n\
         \x20\x20\x20\x20for (;;) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20struct dirent *ent = readdir(d->dp);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (ent == NULL) { return false; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (strcmp(ent->d_name, \".\") == 0 || strcmp(ent->d_name, \"..\") == 0) { continue; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20size_t nlen = strlen(ent->d_name);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20char *full = (char *)malloc(d->path_len + 1 + nlen + 1);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (full == NULL) { return false; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (d->path_len > 0) { memcpy(full, d->path, d->path_len); }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20full[d->path_len] = '/';\n\
         \x20\x20\x20\x20\x20\x20\x20\x20memcpy(full + d->path_len + 1, ent->d_name, nlen + 1);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20struct stat st;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20bool is_dir = (stat(full, &st) == 0 && S_ISDIR(st.st_mode));\n\
         \x20\x20\x20\x20\x20\x20\x20\x20free(full);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20char *nbuf = (char *)denim_rt_a_alloc(al, nlen + 1);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (nbuf == NULL) { return false; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (nlen > 0) { memcpy(nbuf, ent->d_name, nlen); }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20nbuf[nlen] = '\\0';\n\
         \x20\x20\x20\x20\x20\x20\x20\x20out_ent->name = (denim_rt_str){ nbuf, (intptr_t)nlen, al };\n\
         \x20\x20\x20\x20\x20\x20\x20\x20out_ent->is_dir = is_dir;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20return true;\n\
         \x20\x20\x20\x20}\n\
         }\n\
         static inline int denim_rt_fs_dir_close_raw(intptr_t handle, denim_rt_str *out_path) {\n\
         \x20\x20\x20\x20denim_rt_fs_dir *d = (denim_rt_fs_dir *)handle;\n\
         \x20\x20\x20\x20if (d == NULL) { return 0; }\n\
         \x20\x20\x20\x20int rc = 0;\n\
         \x20\x20\x20\x20if (d->is_sim) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20for (size_t i = 0; i < d->sim_len; i++) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20free((void *)(uintptr_t)d->sim_items[i].name.data);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20\x20\x20\x20\x20free(d->sim_items);\n\
         \x20\x20\x20\x20} else if (d->dp != NULL) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (closedir(d->dp) != 0) { rc = denim_rt_errno_to_fs_err(errno); }\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20if (rc != 0 && out_path != NULL && d->path != NULL) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20void *al = denim_rt_cur_alloc();\n\
         \x20\x20\x20\x20\x20\x20\x20\x20char *pbuf = (char *)denim_rt_a_alloc(al, d->path_len + 1);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (pbuf != NULL) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20memcpy(pbuf, d->path, d->path_len + 1);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20*out_path = (denim_rt_str){ pbuf, (intptr_t)d->path_len, al };\n\
         \x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20free(d->path);\n\
         \x20\x20\x20\x20free(d);\n\
         \x20\x20\x20\x20return rc;\n\
         }\n\
         static inline void denim_rt_fs_dir_drop_raw(intptr_t handle) {\n\
         \x20\x20\x20\x20(void)denim_rt_fs_dir_close_raw(handle, NULL);\n\
         }\n",
    );
}

fn print_std_proc_helpers(out: &mut String, file: &CFile) {
    if file.std_helpers.contains(&StdRuntimeHelper::ProcRun) {
        out.push_str(
            "\nstatic inline int denim_rt_proc_run_raw(denim_rt_str bin, const denim_rt_str *args, intptr_t args_len, bool has_dir, denim_rt_str dir, bool has_env, const denim_rt_env_var *env, intptr_t env_len, denim_rt_str input, uint8_t *out_exit_tag, intptr_t *out_exit_val, denim_rt_str *out_stdout, denim_rt_str *out_stderr) {\n\
             \x20\x20\x20\x20if (denim_rt_ctx.proc.vt->run == NULL) { return 4; }\n\
             \x20\x20\x20\x20return denim_rt_ctx.proc.vt->run(denim_rt_ctx.proc.ctx, bin, args, args_len, has_dir, dir, has_env, env, env_len, input, out_exit_tag, out_exit_val, out_stdout, out_stderr);\n\
             }\n",
        );
    }
    if file.std_helpers.contains(&StdRuntimeHelper::ProcStatus) {
        out.push_str(
            "\nstatic inline int denim_rt_proc_status_raw(denim_rt_str bin, const denim_rt_str *args, intptr_t args_len, bool has_dir, denim_rt_str dir, bool has_env, const denim_rt_env_var *env, intptr_t env_len, denim_rt_str input, uint8_t *out_exit_tag, intptr_t *out_exit_val) {\n\
             \x20\x20\x20\x20if (denim_rt_ctx.proc.vt->status == NULL) { return 4; }\n\
             \x20\x20\x20\x20return denim_rt_ctx.proc.vt->status(denim_rt_ctx.proc.ctx, bin, args, args_len, has_dir, dir, has_env, env, env_len, input, out_exit_tag, out_exit_val);\n\
             }\n",
        );
    }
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
    let has_fs_list = file.std_helpers.contains(&StdRuntimeHelper::FsList);
    let has_fs_open = file.std_helpers.contains(&StdRuntimeHelper::FsOpen);
    let has_fs_dir = file.std_helpers.contains(&StdRuntimeHelper::FsDir);
    let has_fs_link = file.std_helpers.contains(&StdRuntimeHelper::FsLink);
    let has_fs_read_link = file.std_helpers.contains(&StdRuntimeHelper::FsReadLink);
    let has_fs_set_mode = file.std_helpers.contains(&StdRuntimeHelper::FsSetMode);
    let has_fs_set_len = file.std_helpers.contains(&StdRuntimeHelper::FsSetLen);
    if has_fs_exists || has_fs_is_dir || has_fs_stat {
        print_sim_disk_stat_helpers(out, has_fs_exists, has_fs_is_dir);
    }
    if has_fs_list || has_fs_dir {
        print_sim_disk_collect_dir_helper(out);
    }
    if has_fs_list {
        print_sim_disk_list_helper(out);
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
    let sim_list_fn = if has_fs_list {
        "denim_rt_sim_fs_list"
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
         static const denim_rt_fs_vtable denim_rt_sim_fs_vt = {{ NULL, {sim_exists_fn}, {sim_is_dir_fn}, {sim_stat_fn}, denim_rt_sim_fs_read, denim_rt_sim_fs_write, {sim_list_fn}, {sim_open_fn}, {sim_dir_fn}, NULL, NULL, NULL, NULL, NULL, NULL, NULL, {sim_link_fn}, {sim_read_link_fn}, {sim_set_mode_fn}, {sim_set_len_fn}, NULL, NULL, NULL }};\n\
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
         \x20\x20\x20\x20if (count > 1) { qsort(items, count, sizeof(denim_rt_dir_entry), denim_rt_dir_entry_cmp); }\n\
         \x20\x20\x20\x20*out_items = items;\n\
         \x20\x20\x20\x20*out_count = count;\n\
         \x20\x20\x20\x20return 0;\n\
         }\n",
    );
}

fn print_sim_disk_list_helper(out: &mut String) {
    out.push_str(
        "static int denim_rt_sim_fs_list(void *ctx, denim_rt_str path, denim_rt_dir_entry **out_items, intptr_t *out_len, void **out_alloc) {\n\
         \x20\x20\x20\x20void *al = denim_rt_cur_alloc();\n\
         \x20\x20\x20\x20denim_rt_dir_entry *items = NULL;\n\
         \x20\x20\x20\x20size_t count = 0;\n\
         \x20\x20\x20\x20int rc = denim_rt_sim_fs_collect_dir((denim_rt_sim_fs_state *)ctx, path, al, &items, &count);\n\
         \x20\x20\x20\x20if (rc != 0) { return rc; }\n\
         \x20\x20\x20\x20*out_items = items;\n\
         \x20\x20\x20\x20*out_len = (intptr_t)count;\n\
         \x20\x20\x20\x20*out_alloc = al;\n\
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
         \x20\x20\x20\x20d->is_sim = true;\n\
         \x20\x20\x20\x20d->path = denim_rt_sim_dup(path);\n\
         \x20\x20\x20\x20d->path_len = path.len > 0 ? (size_t)path.len : 0;\n\
         \x20\x20\x20\x20d->sim_items = items;\n\
         \x20\x20\x20\x20d->sim_len = count;\n\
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
    if file.std_helpers.contains(&StdRuntimeHelper::StreamWrite) || file.needs_fmt_stream {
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
