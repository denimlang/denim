//! C11 runtime preamble for capabilities, per-package context, and `std.{io,os,fs,sim}`.

use crate::c_ast::{CFile, StdRuntimeHelper};

/// Emits capability handle typedefs and the per-package context struct before user typedefs.
pub(super) fn print_cap_typedefs(out: &mut String, file: &CFile) {
    if !file.needs_cap_context {
        return;
    }
    out.push_str(
        "\ntypedef struct proto_rt_fs_vtable proto_rt_fs_vtable;\n\
         typedef struct { void *ctx; const proto_rt_fs_vtable *vt; } proto_rt_cap_Fs;\n\
         typedef struct proto_rt_net_vtable proto_rt_net_vtable;\n\
         typedef struct { void *ctx; const proto_rt_net_vtable *vt; } proto_rt_cap_Net;\n\
         typedef struct proto_rt_proc_vtable proto_rt_proc_vtable;\n\
         typedef struct { void *ctx; const proto_rt_proc_vtable *vt; } proto_rt_cap_Proc;\n\
         typedef struct proto_rt_vars_vtable proto_rt_vars_vtable;\n\
         typedef struct { void *ctx; const proto_rt_vars_vtable *vt; } proto_rt_cap_Vars;\n\
         typedef struct proto_rt_clock_vtable proto_rt_clock_vtable;\n\
         typedef struct { void *ctx; const proto_rt_clock_vtable *vt; } proto_rt_cap_Clock;\n\
         typedef struct proto_rt_random_vtable proto_rt_random_vtable;\n\
         typedef struct { void *ctx; const proto_rt_random_vtable *vt; } proto_rt_cap_Random;\n\
         typedef struct { void *ctx; const proto_rt_alloc_vtable *vt; } proto_rt_cap_Alloc;\n\
         typedef struct {\n\
         \x20\x20\x20\x20proto_rt_cap_Fs fs;\n\
         \x20\x20\x20\x20proto_rt_cap_Net net;\n\
         \x20\x20\x20\x20proto_rt_cap_Proc proc;\n\
         \x20\x20\x20\x20proto_rt_cap_Vars vars;\n\
         \x20\x20\x20\x20proto_rt_cap_Clock clock;\n\
         \x20\x20\x20\x20proto_rt_cap_Random random;\n\
         \x20\x20\x20\x20proto_rt_cap_Alloc alloc;\n\
         } proto_rt_context;\n\
         static proto_rt_context proto_rt_ctx;\n",
    );
}

/// Emits vtables, OS capability defaults, context init/cleanup, and `std` C11 shims
/// right after `proto_rt_str` and user typedefs are declared.
pub(super) fn print_std_runtime(out: &mut String, file: &CFile) {
    if file.needs_cap_context {
        print_cap_vtables_and_init(out, file);
    }
    print_std_io_helpers(out, file);
    print_std_os_helpers(out, file);
    print_std_fs_helpers(out, file);
    print_std_proc_helpers(out, file);
    let any_sim = file.std_helpers.contains(&StdRuntimeHelper::SimDiskAdd)
        || file.std_helpers.contains(&StdRuntimeHelper::SimDiskFs)
        || file.std_helpers.contains(&StdRuntimeHelper::SimDiskDrop);
    if any_sim {
        print_std_sim_disk_helpers(out, file);
    }
}

fn print_cap_vtables_and_init(out: &mut String, file: &CFile) {
    let has_fs_list = file.std_helpers.contains(&StdRuntimeHelper::FsList);
    let has_os_vars = file.std_helpers.contains(&StdRuntimeHelper::OsVars);
    let has_proc_run = file.std_helpers.contains(&StdRuntimeHelper::ProcRun);
    print_cap_vtable_defs(out);
    print_os_fs_and_vars_impls(out);
    if has_os_vars {
        print_os_vars_list_impl(out);
    }
    if has_fs_list {
        print_os_fs_list_impl(out);
    }
    if has_proc_run {
        print_os_proc_run_helpers(out);
        print_os_proc_run_impl(out);
    }
    print_cap_ctx_init(out, has_fs_list, has_os_vars, has_proc_run);
}

fn print_cap_vtable_defs(out: &mut String) {
    out.push_str(
        "\ntypedef struct {\n\
         \x20\x20\x20\x20proto_rt_str name;\n\
         \x20\x20\x20\x20bool is_dir;\n\
         } proto_rt_dir_entry;\n\
         typedef struct {\n\
         \x20\x20\x20\x20proto_rt_str name;\n\
         \x20\x20\x20\x20proto_rt_str value;\n\
         } proto_rt_env_var;\n\
         struct proto_rt_fs_vtable {\n\
         \x20\x20\x20\x20void (*drop)(void *ctx);\n\
         \x20\x20\x20\x20int (*read)(void *ctx, proto_rt_str path, proto_rt_str *out_data);\n\
         \x20\x20\x20\x20int (*write)(void *ctx, proto_rt_str path, proto_rt_str data);\n\
         \x20\x20\x20\x20int (*list)(void *ctx, proto_rt_str path, proto_rt_dir_entry **out_items, intptr_t *out_len, void **out_alloc);\n\
         };\n\
         struct proto_rt_vars_vtable {\n\
         \x20\x20\x20\x20void (*drop)(void *ctx);\n\
         \x20\x20\x20\x20bool (*get)(void *ctx, proto_rt_str name, proto_rt_str *out_val);\n\
         \x20\x20\x20\x20int (*list)(void *ctx, proto_rt_env_var **out_items, intptr_t *out_len, void **out_alloc);\n\
         };\n\
         struct proto_rt_net_vtable { void (*drop)(void *ctx); };\n\
         struct proto_rt_proc_vtable {\n\
         \x20\x20\x20\x20void (*drop)(void *ctx);\n\
         \x20\x20\x20\x20int (*run)(void *ctx, proto_rt_str bin, const proto_rt_str *args, intptr_t args_len, bool has_dir, proto_rt_str dir, bool has_env, const proto_rt_env_var *env, intptr_t env_len, proto_rt_str input, uint8_t *out_exit_tag, intptr_t *out_exit_val, proto_rt_str *out_stdout, proto_rt_str *out_stderr);\n\
         };\n\
         struct proto_rt_clock_vtable { void (*drop)(void *ctx); };\n\
         struct proto_rt_random_vtable { void (*drop)(void *ctx); };\n\
         static char *proto_rt_to_cstr(proto_rt_str s) {\n\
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
        "static int proto_rt_errno_to_fs_err(int err) {\n\
         \x20\x20\x20\x20if (err == ENOENT) { return 1; }\n\
         \x20\x20\x20\x20if (err == EACCES) { return 2; }\n\
         \x20\x20\x20\x20return 3;\n\
         }\n\
         static int proto_rt_os_fs_read(void *ctx, proto_rt_str path, proto_rt_str *out_data) {\n\
         \x20\x20\x20\x20(void)ctx;\n\
         \x20\x20\x20\x20char *cpath = proto_rt_to_cstr(path);\n\
         \x20\x20\x20\x20if (cpath == NULL) { return 3; }\n\
         \x20\x20\x20\x20FILE *f = fopen(cpath, \"rb\");\n\
         \x20\x20\x20\x20free(cpath);\n\
         \x20\x20\x20\x20if (f == NULL) { return proto_rt_errno_to_fs_err(errno); }\n\
         \x20\x20\x20\x20if (fseek(f, 0, SEEK_END) != 0) { fclose(f); return 3; }\n\
         \x20\x20\x20\x20long sz = ftell(f);\n\
         \x20\x20\x20\x20if (sz < 0 || fseek(f, 0, SEEK_SET) != 0) { fclose(f); return 3; }\n\
         \x20\x20\x20\x20size_t n = (size_t)sz;\n\
         \x20\x20\x20\x20void *al = proto_rt_cur_alloc();\n\
         \x20\x20\x20\x20char *buf = (char *)proto_rt_a_alloc(al, n + 1);\n\
         \x20\x20\x20\x20if (buf == NULL) { fclose(f); return 3; }\n\
         \x20\x20\x20\x20size_t got = n > 0 ? fread(buf, 1, n, f) : 0;\n\
         \x20\x20\x20\x20int had_err = ferror(f);\n\
         \x20\x20\x20\x20fclose(f);\n\
         \x20\x20\x20\x20if (had_err) { proto_rt_a_free(al, buf, n + 1); return 3; }\n\
         \x20\x20\x20\x20buf[got] = '\\0';\n\
         \x20\x20\x20\x20out_data->data = buf;\n\
         \x20\x20\x20\x20out_data->len = (intptr_t)got;\n\
         \x20\x20\x20\x20out_data->alloc = al;\n\
         \x20\x20\x20\x20return 0;\n\
         }\n\
         static int proto_rt_os_fs_write(void *ctx, proto_rt_str path, proto_rt_str data) {\n\
         \x20\x20\x20\x20(void)ctx;\n\
         \x20\x20\x20\x20char *cpath = proto_rt_to_cstr(path);\n\
         \x20\x20\x20\x20if (cpath == NULL) { return 3; }\n\
         \x20\x20\x20\x20FILE *f = fopen(cpath, \"wb\");\n\
         \x20\x20\x20\x20free(cpath);\n\
         \x20\x20\x20\x20if (f == NULL) { return proto_rt_errno_to_fs_err(errno); }\n\
         \x20\x20\x20\x20size_t n = data.len > 0 ? (size_t)data.len : 0;\n\
         \x20\x20\x20\x20size_t wrote = (n > 0 && data.data != NULL) ? fwrite(data.data, 1, n, f) : 0;\n\
         \x20\x20\x20\x20int close_rc = fclose(f);\n\
         \x20\x20\x20\x20if (wrote != n || close_rc != 0) { return 3; }\n\
         \x20\x20\x20\x20return 0;\n\
         }\n\
         static bool proto_rt_os_vars_get(void *ctx, proto_rt_str name, proto_rt_str *out_val) {\n\
         \x20\x20\x20\x20(void)ctx;\n\
         \x20\x20\x20\x20char *cname = proto_rt_to_cstr(name);\n\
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

fn print_os_vars_list_impl(out: &mut String) {
    out.push_str(
        "extern char **environ;\n\
         static int proto_rt_env_var_cmp(const void *a, const void *b) {\n\
         \x20\x20\x20\x20const proto_rt_env_var *ea = (const proto_rt_env_var *)a;\n\
         \x20\x20\x20\x20const proto_rt_env_var *eb = (const proto_rt_env_var *)b;\n\
         \x20\x20\x20\x20const char *sa = ea->name.data != NULL ? ea->name.data : \"\";\n\
         \x20\x20\x20\x20const char *sb = eb->name.data != NULL ? eb->name.data : \"\";\n\
         \x20\x20\x20\x20return strcmp(sa, sb);\n\
         }\n\
         static void proto_rt_env_vars_free(proto_rt_env_var *items, size_t count, void *al) {\n\
         \x20\x20\x20\x20for (size_t i = 0; i < count; i++) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20proto_rt_a_free(al, (void *)(uintptr_t)items[i].name.data, (size_t)items[i].name.len + 1);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20proto_rt_a_free(al, (void *)(uintptr_t)items[i].value.data, (size_t)items[i].value.len + 1);\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20free(items);\n\
         }\n\
         static int proto_rt_os_vars_list(void *ctx, proto_rt_env_var **out_items, intptr_t *out_len, void **out_alloc) {\n\
         \x20\x20\x20\x20(void)ctx;\n\
         \x20\x20\x20\x20void *al = proto_rt_cur_alloc();\n\
         \x20\x20\x20\x20proto_rt_env_var *items = NULL;\n\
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
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20proto_rt_env_var *ni = (proto_rt_env_var *)realloc(items, ncap * sizeof(proto_rt_env_var));\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (ni == NULL) { proto_rt_env_vars_free(items, count, al); return 1; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20items = ni;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20cap = ncap;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20char *nbuf = (char *)proto_rt_a_alloc(al, nlen + 1);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (nbuf == NULL) { proto_rt_env_vars_free(items, count, al); return 1; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (nlen > 0) { memcpy(nbuf, entry, nlen); }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20nbuf[nlen] = '\\0';\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20char *vbuf = (char *)proto_rt_a_alloc(al, vlen + 1);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (vbuf == NULL) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20proto_rt_a_free(al, nbuf, nlen + 1);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20proto_rt_env_vars_free(items, count, al);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20return 1;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (vlen > 0) { memcpy(vbuf, vptr, vlen); }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20vbuf[vlen] = '\\0';\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20items[count].name = (proto_rt_str){ nbuf, (intptr_t)nlen, al };\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20items[count].value = (proto_rt_str){ vbuf, (intptr_t)vlen, al };\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20count += 1;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20if (count > 1) { qsort(items, count, sizeof(proto_rt_env_var), proto_rt_env_var_cmp); }\n\
         \x20\x20\x20\x20*out_items = items;\n\
         \x20\x20\x20\x20*out_len = (intptr_t)count;\n\
         \x20\x20\x20\x20*out_alloc = al;\n\
         \x20\x20\x20\x20return 0;\n\
         }\n",
    );
}

fn print_os_fs_list_impl(out: &mut String) {
    out.push_str(
        "static int proto_rt_dir_entry_cmp(const void *a, const void *b) {\n\
         \x20\x20\x20\x20const proto_rt_dir_entry *ea = (const proto_rt_dir_entry *)a;\n\
         \x20\x20\x20\x20const proto_rt_dir_entry *eb = (const proto_rt_dir_entry *)b;\n\
         \x20\x20\x20\x20const char *sa = ea->name.data != NULL ? ea->name.data : \"\";\n\
         \x20\x20\x20\x20const char *sb = eb->name.data != NULL ? eb->name.data : \"\";\n\
         \x20\x20\x20\x20return strcmp(sa, sb);\n\
         }\n\
         static void proto_rt_dir_entries_free(proto_rt_dir_entry *items, size_t count, void *al) {\n\
         \x20\x20\x20\x20for (size_t i = 0; i < count; i++) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20proto_rt_a_free(al, (void *)(uintptr_t)items[i].name.data, (size_t)items[i].name.len + 1);\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20free(items);\n\
         }\n\
         static int proto_rt_os_fs_list(void *ctx, proto_rt_str path, proto_rt_dir_entry **out_items, intptr_t *out_len, void **out_alloc) {\n\
         \x20\x20\x20\x20(void)ctx;\n\
         \x20\x20\x20\x20char *cpath = proto_rt_to_cstr(path);\n\
         \x20\x20\x20\x20if (cpath == NULL) { return 3; }\n\
         \x20\x20\x20\x20DIR *dir = opendir(cpath);\n\
         \x20\x20\x20\x20if (dir == NULL) { int err = errno; free(cpath); return proto_rt_errno_to_fs_err(err); }\n\
         \x20\x20\x20\x20size_t plen = strlen(cpath);\n\
         \x20\x20\x20\x20void *al = proto_rt_cur_alloc();\n\
         \x20\x20\x20\x20proto_rt_dir_entry *items = NULL;\n\
         \x20\x20\x20\x20size_t count = 0;\n\
         \x20\x20\x20\x20size_t cap = 0;\n\
         \x20\x20\x20\x20for (;;) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20errno = 0;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20struct dirent *ent = readdir(dir);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (ent == NULL) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (errno != 0) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20int err = errno;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20proto_rt_dir_entries_free(items, count, al);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20closedir(dir); free(cpath);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20return proto_rt_errno_to_fs_err(err);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20break;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (strcmp(ent->d_name, \".\") == 0 || strcmp(ent->d_name, \"..\") == 0) { continue; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20size_t nlen = strlen(ent->d_name);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20char *full = (char *)malloc(plen + 1 + nlen + 1);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (full == NULL) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20proto_rt_dir_entries_free(items, count, al);\n\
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
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20proto_rt_dir_entry *ni = (proto_rt_dir_entry *)realloc(items, ncap * sizeof(proto_rt_dir_entry));\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (ni == NULL) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20proto_rt_dir_entries_free(items, count, al);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20closedir(dir); free(cpath); return 3;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20items = ni;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20cap = ncap;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20\x20\x20\x20\x20char *nbuf = (char *)proto_rt_a_alloc(al, nlen + 1);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (nbuf == NULL) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20proto_rt_dir_entries_free(items, count, al);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20closedir(dir); free(cpath); return 3;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (nlen > 0) { memcpy(nbuf, ent->d_name, nlen); }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20nbuf[nlen] = '\\0';\n\
         \x20\x20\x20\x20\x20\x20\x20\x20items[count].name = (proto_rt_str){ nbuf, (intptr_t)nlen, al };\n\
         \x20\x20\x20\x20\x20\x20\x20\x20items[count].is_dir = is_dir;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20count += 1;\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20closedir(dir);\n\
         \x20\x20\x20\x20free(cpath);\n\
         \x20\x20\x20\x20if (count > 1) { qsort(items, count, sizeof(proto_rt_dir_entry), proto_rt_dir_entry_cmp); }\n\
         \x20\x20\x20\x20*out_items = items;\n\
         \x20\x20\x20\x20*out_len = (intptr_t)count;\n\
         \x20\x20\x20\x20*out_alloc = al;\n\
         \x20\x20\x20\x20return 0;\n\
         }\n",
    );
}

fn print_os_proc_run_helpers(out: &mut String) {
    out.push_str(
        "typedef struct { char *data; size_t len; size_t cap; } proto_rt_pbuf;\n\
         static bool proto_rt_pbuf_append(proto_rt_pbuf *b, const char *src, size_t n) {\n\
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
         static bool proto_rt_pbuf_to_str(const proto_rt_pbuf *b, void *al, proto_rt_str *out_s) {\n\
         \x20\x20\x20\x20char *buf = (char *)proto_rt_a_alloc(al, b->len + 1);\n\
         \x20\x20\x20\x20if (buf == NULL) { return false; }\n\
         \x20\x20\x20\x20if (b->len > 0 && b->data != NULL) { memcpy(buf, b->data, b->len); }\n\
         \x20\x20\x20\x20buf[b->len] = '\\0';\n\
         \x20\x20\x20\x20*out_s = (proto_rt_str){ buf, (intptr_t)b->len, al };\n\
         \x20\x20\x20\x20return true;\n\
         }\n\
         static void proto_rt_proc_set_nonblock(int fd) {\n\
         \x20\x20\x20\x20int fl = fcntl(fd, F_GETFL, 0);\n\
         \x20\x20\x20\x20if (fl >= 0) { (void)fcntl(fd, F_SETFL, fl | O_NONBLOCK); }\n\
         }\n\
         static int proto_rt_proc_pump(int in_fd, proto_rt_str input, int out_fd, int err_fd, proto_rt_pbuf *ob, proto_rt_pbuf *eb) {\n\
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
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (r > 0) { if (!proto_rt_pbuf_append(ob, tmp, (size_t)r)) { rc = 5; break; } }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20else if (r == 0 || (errno != EAGAIN && errno != EWOULDBLOCK && errno != EINTR)) { close(out_fd); out_fd = -1; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (idx_err >= 0 && pfds[idx_err].revents != 0) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20ssize_t r = read(err_fd, tmp, sizeof(tmp));\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (r > 0) { if (!proto_rt_pbuf_append(eb, tmp, (size_t)r)) { rc = 5; break; } }\n\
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
         typedef struct { int phase; int err; } proto_rt_exec_err;\n\
         static int proto_rt_errno_to_proc_err(int phase, int err) {\n\
         \x20\x20\x20\x20if (phase == 1) { return 2; }\n\
         \x20\x20\x20\x20if (err == ENOENT || err == ENOTDIR) { return 1; }\n\
         \x20\x20\x20\x20if (err == EACCES || err == EPERM) { return 3; }\n\
         \x20\x20\x20\x20return 4;\n\
         }\n\
         static void proto_rt_free_argv(char **argv, size_t n) {\n\
         \x20\x20\x20\x20if (argv == NULL) { return; }\n\
         \x20\x20\x20\x20for (size_t i = 0; i < n; i++) { free(argv[i]); }\n\
         \x20\x20\x20\x20free(argv);\n\
         }\n\
         static char *proto_rt_format_env_kv(proto_rt_str name, proto_rt_str value) {\n\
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
         static bool proto_rt_env_key_eq(const char *entry, proto_rt_str name) {\n\
         \x20\x20\x20\x20size_t nlen = name.len > 0 ? (size_t)name.len : 0;\n\
         \x20\x20\x20\x20if (entry == NULL) { return false; }\n\
         \x20\x20\x20\x20for (size_t i = 0; i < nlen; i++) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (entry[i] == '\\0' || entry[i] == '=' || entry[i] != name.data[i]) { return false; }\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20return entry[nlen] == '=';\n\
         }\n\
         static char **proto_rt_build_envp(const proto_rt_env_var *env, size_t n_env, size_t *out_len) {\n\
         \x20\x20\x20\x20size_t base_n = 0;\n\
         \x20\x20\x20\x20if (environ != NULL) { while (environ[base_n] != NULL) { base_n++; } }\n\
         \x20\x20\x20\x20char **envp = (char **)calloc(base_n + n_env + 1, sizeof(char *));\n\
         \x20\x20\x20\x20if (envp == NULL) { return NULL; }\n\
         \x20\x20\x20\x20size_t count = 0;\n\
         \x20\x20\x20\x20for (size_t i = 0; i < base_n; i++) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20size_t len = strlen(environ[i]);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20char *dup = (char *)malloc(len + 1);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (dup == NULL) { proto_rt_free_argv(envp, count); return NULL; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20memcpy(dup, environ[i], len + 1);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20envp[count++] = dup;\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20for (size_t i = 0; i < n_env; i++) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20char *kv = proto_rt_format_env_kv(env[i].name, env[i].value);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (kv == NULL) { proto_rt_free_argv(envp, count); return NULL; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20size_t hit = count;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20for (size_t j = 0; j < count; j++) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (proto_rt_env_key_eq(envp[j], env[i].name)) { hit = j; break; }\n\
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
    print_os_proc_run_support(out);
    out.push_str(
        "static int proto_rt_os_proc_run(void *ctx, proto_rt_str bin, const proto_rt_str *args, intptr_t args_len, bool has_dir, proto_rt_str dir, bool has_env, const proto_rt_env_var *env, intptr_t env_len, proto_rt_str input, uint8_t *out_exit_tag, intptr_t *out_exit_val, proto_rt_str *out_stdout, proto_rt_str *out_stderr) {\n\
         \x20\x20\x20\x20(void)ctx;\n\
         \x20\x20\x20\x20size_t n_args = args_len > 0 ? (size_t)args_len : 0;\n\
         \x20\x20\x20\x20size_t argc = 1 + n_args;\n\
         \x20\x20\x20\x20char **argv = (char **)calloc(argc + 1, sizeof(char *));\n\
         \x20\x20\x20\x20if (argv == NULL) { return 5; }\n\
         \x20\x20\x20\x20argv[0] = proto_rt_to_cstr(bin);\n\
         \x20\x20\x20\x20if (argv[0] == NULL) { proto_rt_free_argv(argv, argc); return 5; }\n\
         \x20\x20\x20\x20for (size_t i = 0; i < n_args; i++) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20argv[1 + i] = proto_rt_to_cstr(args[i]);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (argv[1 + i] == NULL) { proto_rt_free_argv(argv, argc); return 5; }\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20char *cdir = NULL;\n\
         \x20\x20\x20\x20if (has_dir) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20cdir = proto_rt_to_cstr(dir);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (cdir == NULL) { proto_rt_free_argv(argv, argc); return 5; }\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20size_t n_env = (has_env && env_len > 0) ? (size_t)env_len : 0;\n\
         \x20\x20\x20\x20char **envp = NULL;\n\
         \x20\x20\x20\x20size_t envp_len = 0;\n\
         \x20\x20\x20\x20if (has_env && n_env > 0) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20envp = proto_rt_build_envp(env, n_env, &envp_len);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (envp == NULL) { free(cdir); proto_rt_free_argv(argv, argc); return 5; }\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20int in_p[2] = {-1, -1}, out_p[2] = {-1, -1}, err_p[2] = {-1, -1}, exec_p[2] = {-1, -1};\n\
         \x20\x20\x20\x20if (pipe(in_p) != 0 || pipe(out_p) != 0 || pipe(err_p) != 0 || pipe(exec_p) != 0) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (in_p[0] >= 0) { close(in_p[0]); close(in_p[1]); }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (out_p[0] >= 0) { close(out_p[0]); close(out_p[1]); }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (err_p[0] >= 0) { close(err_p[0]); close(err_p[1]); }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (exec_p[0] >= 0) { close(exec_p[0]); close(exec_p[1]); }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20proto_rt_free_argv(envp, envp_len); free(cdir); proto_rt_free_argv(argv, argc); return 4;\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20(void)fcntl(exec_p[0], F_SETFD, FD_CLOEXEC);\n\
         \x20\x20\x20\x20(void)fcntl(exec_p[1], F_SETFD, FD_CLOEXEC);\n\
         \x20\x20\x20\x20pid_t pid = fork();\n\
         \x20\x20\x20\x20if (pid < 0) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20close(in_p[0]); close(in_p[1]); close(out_p[0]); close(out_p[1]);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20close(err_p[0]); close(err_p[1]); close(exec_p[0]); close(exec_p[1]);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20proto_rt_free_argv(envp, envp_len); free(cdir); proto_rt_free_argv(argv, argc); return 4;\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20if (pid == 0) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20(void)signal(SIGPIPE, SIG_DFL);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20close(in_p[1]); close(out_p[0]); close(err_p[0]); close(exec_p[0]);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20(void)dup2(in_p[0], STDIN_FILENO); (void)dup2(out_p[1], STDOUT_FILENO); (void)dup2(err_p[1], STDERR_FILENO);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20close(in_p[0]); close(out_p[1]); close(err_p[1]);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (cdir != NULL && chdir(cdir) != 0) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20proto_rt_exec_err ce = { 1, errno }; ssize_t wr = write(exec_p[1], &ce, sizeof(ce)); (void)wr; close(exec_p[1]); _exit(127);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (envp != NULL) { environ = envp; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20execvp(argv[0], argv);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20proto_rt_exec_err ce = { 2, errno }; ssize_t wr = write(exec_p[1], &ce, sizeof(ce)); (void)wr; close(exec_p[1]); _exit(127);\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20close(in_p[0]); close(out_p[1]); close(err_p[1]); close(exec_p[1]);\n\
         \x20\x20\x20\x20proto_rt_free_argv(envp, envp_len); free(cdir); proto_rt_free_argv(argv, argc);\n\
         \x20\x20\x20\x20proto_rt_proc_set_nonblock(in_p[1]); proto_rt_proc_set_nonblock(out_p[0]); proto_rt_proc_set_nonblock(err_p[0]);\n\
         \x20\x20\x20\x20proto_rt_pbuf ob = { NULL, 0, 0 }, eb = { NULL, 0, 0 };\n\
         \x20\x20\x20\x20int pump_rc = proto_rt_proc_pump(in_p[1], input, out_p[0], err_p[0], &ob, &eb);\n\
         \x20\x20\x20\x20proto_rt_exec_err child_err = { 0, 0 }; ssize_t got_err = 0;\n\
         \x20\x20\x20\x20while (got_err < (ssize_t)sizeof(child_err)) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20ssize_t r = read(exec_p[0], ((char *)&child_err) + got_err, sizeof(child_err) - (size_t)got_err);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (r > 0) { got_err += r; } else if (r < 0 && errno == EINTR) { continue; } else { break; }\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20close(exec_p[0]);\n\
         \x20\x20\x20\x20int wstatus = 0;\n\
         \x20\x20\x20\x20while (waitpid(pid, &wstatus, 0) < 0 && errno == EINTR) {}\n\
         \x20\x20\x20\x20if (got_err == (ssize_t)sizeof(child_err)) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20free(ob.data); free(eb.data); return proto_rt_errno_to_proc_err(child_err.phase, child_err.err);\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20if (pump_rc != 0) { free(ob.data); free(eb.data); return pump_rc; }\n\
         \x20\x20\x20\x20void *al = proto_rt_cur_alloc();\n\
         \x20\x20\x20\x20proto_rt_str so = { NULL, 0, NULL }, se = { NULL, 0, NULL };\n\
         \x20\x20\x20\x20if (!proto_rt_pbuf_to_str(&ob, al, &so)) { free(ob.data); free(eb.data); return 5; }\n\
         \x20\x20\x20\x20if (!proto_rt_pbuf_to_str(&eb, al, &se)) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20proto_rt_a_free(al, (void *)(uintptr_t)so.data, (size_t)so.len + 1);\n\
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

fn print_cap_ctx_init(out: &mut String, has_fs_list: bool, has_os_vars: bool, has_proc_run: bool) {
    let fs_list_fn = if has_fs_list {
        "proto_rt_os_fs_list"
    } else {
        "NULL"
    };
    let vars_list_fn = if has_os_vars {
        "proto_rt_os_vars_list"
    } else {
        "NULL"
    };
    let proc_run_fn = if has_proc_run {
        "proto_rt_os_proc_run"
    } else {
        "NULL"
    };
    out.push_str(&format!(
        "static const proto_rt_fs_vtable proto_rt_os_fs_vt = {{ NULL, proto_rt_os_fs_read, proto_rt_os_fs_write, {fs_list_fn} }};\n\
         static const proto_rt_vars_vtable proto_rt_os_vars_vt = {{ NULL, proto_rt_os_vars_get, {vars_list_fn} }};\n\
         static const proto_rt_net_vtable proto_rt_os_net_vt = {{ NULL }};\n\
         static const proto_rt_proc_vtable proto_rt_os_proc_vt = {{ NULL, {proc_run_fn} }};\n\
         static const proto_rt_clock_vtable proto_rt_os_clock_vt = {{ NULL }};\n\
         static const proto_rt_random_vtable proto_rt_os_random_vt = {{ NULL }};\n\
         static inline void proto_rt_ctx_init(void) {{\n\
         \x20\x20\x20\x20proto_rt_ctx.fs = (proto_rt_cap_Fs){{ NULL, &proto_rt_os_fs_vt }};\n\
         \x20\x20\x20\x20proto_rt_ctx.net = (proto_rt_cap_Net){{ NULL, &proto_rt_os_net_vt }};\n\
         \x20\x20\x20\x20proto_rt_ctx.proc = (proto_rt_cap_Proc){{ NULL, &proto_rt_os_proc_vt }};\n\
         \x20\x20\x20\x20proto_rt_ctx.vars = (proto_rt_cap_Vars){{ NULL, &proto_rt_os_vars_vt }};\n\
         \x20\x20\x20\x20proto_rt_ctx.clock = (proto_rt_cap_Clock){{ NULL, &proto_rt_os_clock_vt }};\n\
         \x20\x20\x20\x20proto_rt_ctx.random = (proto_rt_cap_Random){{ NULL, &proto_rt_os_random_vt }};\n\
         \x20\x20\x20\x20proto_rt_ctx.alloc = (proto_rt_cap_Alloc){{ &proto_rt_heap_hdr, &proto_rt_heap_vt }};\n\
         }}\n\
         static inline void proto_rt_ctx_cleanup(void) {{\n\
         }}\n",
    ));
}

fn print_std_io_helpers(out: &mut String, file: &CFile) {
    let needs_write_all = file.std_helpers.contains(&StdRuntimeHelper::StreamWrite)
        || file.std_helpers.contains(&StdRuntimeHelper::FmtStdout)
        || file.needs_fmt_stream;
    if needs_write_all {
        out.push_str(
            "\nstatic inline void proto_rt_ignore_sigpipe(void) {\n\
             #ifdef SIGPIPE\n\
             \x20\x20\x20\x20(void)signal(SIGPIPE, SIG_IGN);\n\
             #endif\n\
             }\n\
             static inline int proto_rt_write_all(int fd, const void *buf, size_t n, intptr_t *out_n) {\n\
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
    if file.std_helpers.contains(&StdRuntimeHelper::StreamWrite) {
        out.push_str(
            "static inline int proto_rt_stream_write_raw(intptr_t fd, const uint8_t *data, intptr_t len, intptr_t *out_n) {\n\
             \x20\x20\x20\x20if (fd < 0) { return 2; }\n\
             \x20\x20\x20\x20if (fd == 0) { return 3; }\n\
             \x20\x20\x20\x20size_t n = (len > 0 && data != NULL) ? (size_t)len : 0;\n\
             \x20\x20\x20\x20return proto_rt_write_all((int)fd, data, n, out_n);\n\
             }\n",
        );
    }
    if file.std_helpers.contains(&StdRuntimeHelper::StreamRead) {
        out.push_str(
            "static inline int proto_rt_stream_read_raw(intptr_t fd, uint8_t *buf, intptr_t len, intptr_t *out_n) {\n\
             \x20\x20\x20\x20if (fd < 0) { return 2; }\n\
             \x20\x20\x20\x20if (fd == 1 || fd == 2) { return 3; }\n\
             \x20\x20\x20\x20if (len <= 0 || buf == NULL) { *out_n = 0; return 0; }\n\
             \x20\x20\x20\x20ssize_t got = 0;\n\
             \x20\x20\x20\x20do {\n\
             \x20\x20\x20\x20\x20\x20\x20\x20got = read((int)fd, buf, (size_t)len);\n\
             \x20\x20\x20\x20} while (got < 0 && errno == EINTR);\n\
             \x20\x20\x20\x20if (got < 0) { return 1; }\n\
             \x20\x20\x20\x20*out_n = (intptr_t)got;\n\
             \x20\x20\x20\x20return 0;\n\
             }\n",
        );
    }
    if file.std_helpers.contains(&StdRuntimeHelper::StreamClose)
        || file.std_helpers.contains(&StdRuntimeHelper::StreamDrop)
    {
        out.push_str(
            "static inline int proto_rt_stream_close_raw(intptr_t fd, bool owned) {\n\
             \x20\x20\x20\x20if (fd < 0) { return 2; }\n\
             \x20\x20\x20\x20if (owned) { return close((int)fd) == 0 ? 0 : 1; }\n\
             \x20\x20\x20\x20return 0;\n\
             }\n",
        );
    }
    if file.std_helpers.contains(&StdRuntimeHelper::StreamDrop) {
        out.push_str(
            "static inline void proto_rt_stream_drop_raw(intptr_t fd, bool owned) {\n\
             \x20\x20\x20\x20(void)proto_rt_stream_close_raw(fd, owned);\n\
             }\n",
        );
    }
}

fn print_std_os_helpers(out: &mut String, file: &CFile) {
    if file.needs_argv {
        out.push_str(
            "\nstatic proto_rt_str *proto_rt_argv_buf = NULL;\n\
             static intptr_t proto_rt_argv_len = 0;\n\
             static inline void proto_rt_argv_init(int argc, char **argv) {\n\
             \x20\x20\x20\x20if (argc <= 0 || argv == NULL) { proto_rt_argv_buf = NULL; proto_rt_argv_len = 0; return; }\n\
             \x20\x20\x20\x20proto_rt_argv_buf = (proto_rt_str *)malloc((size_t)argc * sizeof(proto_rt_str));\n\
             \x20\x20\x20\x20if (proto_rt_argv_buf == NULL) { proto_rt_argv_len = 0; return; }\n\
             \x20\x20\x20\x20proto_rt_argv_len = (intptr_t)argc;\n\
             \x20\x20\x20\x20for (int i = 0; i < argc; i++) {\n\
             \x20\x20\x20\x20\x20\x20\x20\x20const char *s = argv[i] != NULL ? argv[i] : \"\";\n\
             \x20\x20\x20\x20\x20\x20\x20\x20proto_rt_argv_buf[i] = (proto_rt_str){ s, (intptr_t)strlen(s), NULL };\n\
             \x20\x20\x20\x20}\n\
             \x20\x20\x20\x20/* `proto run` starts the program from its cache; this is the name it would have after `proto build`. */\n\
             \x20\x20\x20\x20const char *run_argv0 = getenv(\"PROTO_RUN_ARGV0\");\n\
             \x20\x20\x20\x20if (run_argv0 != NULL) { proto_rt_argv_buf[0] = (proto_rt_str){ run_argv0, (intptr_t)strlen(run_argv0), NULL }; }\n\
             }\n\
             static inline void proto_rt_argv_cleanup(void) {\n\
             \x20\x20\x20\x20free(proto_rt_argv_buf);\n\
             \x20\x20\x20\x20proto_rt_argv_buf = NULL;\n\
             \x20\x20\x20\x20proto_rt_argv_len = 0;\n\
             }\n",
        );
    }
    if file.std_helpers.contains(&StdRuntimeHelper::OsVar) {
        out.push_str(
            "\nstatic inline bool proto_rt_os_var_raw(proto_rt_str name, proto_rt_str *out_val) {\n\
             \x20\x20\x20\x20return proto_rt_ctx.vars.vt->get(proto_rt_ctx.vars.ctx, name, out_val);\n\
             }\n",
        );
    }
    if file.std_helpers.contains(&StdRuntimeHelper::OsVars) {
        out.push_str(
            "\nstatic inline int proto_rt_os_vars_raw(proto_rt_env_var **out_items, intptr_t *out_len, void **out_alloc) {\n\
             \x20\x20\x20\x20if (proto_rt_ctx.vars.vt->list == NULL) { return 1; }\n\
             \x20\x20\x20\x20return proto_rt_ctx.vars.vt->list(proto_rt_ctx.vars.ctx, out_items, out_len, out_alloc);\n\
             }\n",
        );
    }
    if file.std_helpers.contains(&StdRuntimeHelper::OsExit) {
        out.push_str(
            "\nstatic _Noreturn void proto_rt_os_exit(intptr_t code) {\n\
             \x20\x20\x20\x20exit((int)code);\n\
             }\n",
        );
    }
}

fn print_std_fs_helpers(out: &mut String, file: &CFile) {
    if file.std_helpers.contains(&StdRuntimeHelper::FsRead) {
        out.push_str(
            "\nstatic inline int proto_rt_fs_read_raw(proto_rt_str path, proto_rt_str *out_data) {\n\
             \x20\x20\x20\x20return proto_rt_ctx.fs.vt->read(proto_rt_ctx.fs.ctx, path, out_data);\n\
             }\n",
        );
    }
    if file.std_helpers.contains(&StdRuntimeHelper::FsWrite) {
        out.push_str(
            "\nstatic inline int proto_rt_fs_write_raw(proto_rt_str path, proto_rt_str data) {\n\
             \x20\x20\x20\x20return proto_rt_ctx.fs.vt->write(proto_rt_ctx.fs.ctx, path, data);\n\
             }\n",
        );
    }
    if file.std_helpers.contains(&StdRuntimeHelper::FsList) {
        out.push_str(
            "\nstatic inline int proto_rt_fs_list_raw(proto_rt_str path, proto_rt_dir_entry **out_items, intptr_t *out_len, void **out_alloc) {\n\
             \x20\x20\x20\x20if (proto_rt_ctx.fs.vt->list == NULL) { return 3; }\n\
             \x20\x20\x20\x20return proto_rt_ctx.fs.vt->list(proto_rt_ctx.fs.ctx, path, out_items, out_len, out_alloc);\n\
             }\n",
        );
    }
}

fn print_std_proc_helpers(out: &mut String, file: &CFile) {
    if file.std_helpers.contains(&StdRuntimeHelper::ProcRun) {
        out.push_str(
            "\nstatic inline int proto_rt_proc_run_raw(proto_rt_str bin, const proto_rt_str *args, intptr_t args_len, bool has_dir, proto_rt_str dir, bool has_env, const proto_rt_env_var *env, intptr_t env_len, proto_rt_str input, uint8_t *out_exit_tag, intptr_t *out_exit_val, proto_rt_str *out_stdout, proto_rt_str *out_stderr) {\n\
             \x20\x20\x20\x20if (proto_rt_ctx.proc.vt->run == NULL) { return 4; }\n\
             \x20\x20\x20\x20return proto_rt_ctx.proc.vt->run(proto_rt_ctx.proc.ctx, bin, args, args_len, has_dir, dir, has_env, env, env_len, input, out_exit_tag, out_exit_val, out_stdout, out_stderr);\n\
             }\n",
        );
    }
}

fn print_std_sim_disk_helpers(out: &mut String, file: &CFile) {
    out.push_str(
        "\ntypedef struct {\n\
         \x20\x20\x20\x20proto_rt_str *paths;\n\
         \x20\x20\x20\x20proto_rt_str *vals;\n\
         \x20\x20\x20\x20size_t len;\n\
         \x20\x20\x20\x20size_t cap;\n\
         } proto_rt_sim_fs_state;\n",
    );
    let need_write = file.std_helpers.contains(&StdRuntimeHelper::SimDiskAdd)
        || file.std_helpers.contains(&StdRuntimeHelper::SimDiskFs);
    if need_write {
        print_sim_disk_rw_helpers(out);
    }
    if file.std_helpers.contains(&StdRuntimeHelper::SimDiskAdd) {
        out.push_str(
            "static inline intptr_t proto_rt_sim_disk_add(intptr_t handle, proto_rt_str path, proto_rt_str content) {\n\
             \x20\x20\x20\x20proto_rt_sim_fs_state *st = (proto_rt_sim_fs_state *)handle;\n\
             \x20\x20\x20\x20if (st == NULL) { st = (proto_rt_sim_fs_state *)calloc(1, sizeof(proto_rt_sim_fs_state)); }\n\
             \x20\x20\x20\x20if (st != NULL) { (void)proto_rt_sim_fs_write(st, path, content); }\n\
             \x20\x20\x20\x20return (intptr_t)st;\n\
             }\n",
        );
    }
    if file.std_helpers.contains(&StdRuntimeHelper::SimDiskFs) {
        let has_fs_list = file.std_helpers.contains(&StdRuntimeHelper::FsList);
        if has_fs_list {
            print_sim_disk_list_helper(out);
        }
        let sim_list_fn = if has_fs_list {
            "proto_rt_sim_fs_list"
        } else {
            "NULL"
        };
        out.push_str(&format!(
            "static int proto_rt_sim_fs_read(void *ctx, proto_rt_str path, proto_rt_str *out_data) {{\n\
             \x20\x20\x20\x20proto_rt_sim_fs_state *st = (proto_rt_sim_fs_state *)ctx;\n\
             \x20\x20\x20\x20if (st == NULL) {{ return 1; }}\n\
             \x20\x20\x20\x20for (size_t i = 0; i < st->len; i++) {{\n\
             \x20\x20\x20\x20\x20\x20\x20\x20if (proto_rt_sim_str_eq(st->paths[i], path)) {{\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20proto_rt_str v = st->vals[i];\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20size_t n = v.len > 0 ? (size_t)v.len : 0;\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20void *al = proto_rt_cur_alloc();\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20char *buf = (char *)proto_rt_a_alloc(al, n + 1);\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (buf == NULL) {{ return 3; }}\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (n > 0 && v.data != NULL) {{ memcpy(buf, v.data, n); }}\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20buf[n] = '\\0';\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20*out_data = (proto_rt_str){{ buf, v.len, al }};\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20return 0;\n\
             \x20\x20\x20\x20\x20\x20\x20\x20}}\n\
             \x20\x20\x20\x20}}\n\
             \x20\x20\x20\x20return 1;\n\
             }}\n\
             static const proto_rt_fs_vtable proto_rt_sim_fs_vt = {{ NULL, proto_rt_sim_fs_read, proto_rt_sim_fs_write, {sim_list_fn} }};\n\
             static inline proto_rt_cap_Fs proto_rt_sim_disk_fs(intptr_t handle) {{\n\
             \x20\x20\x20\x20return (proto_rt_cap_Fs){{ (void *)handle, &proto_rt_sim_fs_vt }};\n\
             }}\n",
        ));
    }
    if file.std_helpers.contains(&StdRuntimeHelper::SimDiskDrop) {
        out.push_str(
            "static inline void proto_rt_sim_disk_drop(intptr_t handle) {\n\
             \x20\x20\x20\x20proto_rt_sim_fs_state *st = (proto_rt_sim_fs_state *)handle;\n\
             \x20\x20\x20\x20if (st == NULL) { return; }\n\
             \x20\x20\x20\x20for (size_t i = 0; i < st->len; i++) {\n\
             \x20\x20\x20\x20\x20\x20\x20\x20free((void *)(uintptr_t)st->paths[i].data);\n\
             \x20\x20\x20\x20\x20\x20\x20\x20free((void *)(uintptr_t)st->vals[i].data);\n\
             \x20\x20\x20\x20}\n\
             \x20\x20\x20\x20free(st->paths);\n\
             \x20\x20\x20\x20free(st->vals);\n\
             \x20\x20\x20\x20free(st);\n\
             }\n",
        );
    }
}

fn print_sim_disk_list_helper(out: &mut String) {
    out.push_str(
        "static int proto_rt_sim_fs_list(void *ctx, proto_rt_str path, proto_rt_dir_entry **out_items, intptr_t *out_len, void **out_alloc) {\n\
         \x20\x20\x20\x20proto_rt_sim_fs_state *st = (proto_rt_sim_fs_state *)ctx;\n\
         \x20\x20\x20\x20if (st == NULL || st->len == 0) { return 1; }\n\
         \x20\x20\x20\x20const char *q = path.data != NULL ? path.data : \"\";\n\
         \x20\x20\x20\x20size_t qlen = path.len > 0 ? (size_t)path.len : 0;\n\
         \x20\x20\x20\x20while (qlen > 1 && q[qlen - 1] == '/') { qlen -= 1; }\n\
         \x20\x20\x20\x20bool is_root = (qlen == 0 || (qlen == 1 && q[0] == '.'));\n\
         \x20\x20\x20\x20bool is_slash = (qlen == 1 && q[0] == '/');\n\
         \x20\x20\x20\x20if (!is_root && !is_slash && qlen >= 2 && q[0] == '.' && q[1] == '/') { q += 2; qlen -= 2; }\n\
         \x20\x20\x20\x20void *al = proto_rt_cur_alloc();\n\
         \x20\x20\x20\x20proto_rt_dir_entry *items = NULL;\n\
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
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20proto_rt_dir_entry *ni = (proto_rt_dir_entry *)realloc(items, ncap * sizeof(proto_rt_dir_entry));\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (ni == NULL) { proto_rt_dir_entries_free(items, count, al); return 3; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20items = ni; cap = ncap;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20\x20\x20\x20\x20char *nbuf = (char *)proto_rt_a_alloc(al, nlen + 1);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (nbuf == NULL) { proto_rt_dir_entries_free(items, count, al); return 3; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20memcpy(nbuf, rem, nlen);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20nbuf[nlen] = '\\0';\n\
         \x20\x20\x20\x20\x20\x20\x20\x20items[count].name = (proto_rt_str){ nbuf, (intptr_t)nlen, al };\n\
         \x20\x20\x20\x20\x20\x20\x20\x20items[count].is_dir = is_dir;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20count += 1;\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20if (count == 0) { free(items); return 1; }\n\
         \x20\x20\x20\x20if (count > 1) { qsort(items, count, sizeof(proto_rt_dir_entry), proto_rt_dir_entry_cmp); }\n\
         \x20\x20\x20\x20*out_items = items;\n\
         \x20\x20\x20\x20*out_len = (intptr_t)count;\n\
         \x20\x20\x20\x20*out_alloc = al;\n\
         \x20\x20\x20\x20return 0;\n\
         }\n",
    );
}

fn print_sim_disk_rw_helpers(out: &mut String) {
    out.push_str(
        "static char *proto_rt_sim_dup(proto_rt_str s) {\n\
         \x20\x20\x20\x20size_t n = s.len > 0 ? (size_t)s.len : 0;\n\
         \x20\x20\x20\x20char *p = (char *)malloc(n + 1);\n\
         \x20\x20\x20\x20if (p == NULL) { return NULL; }\n\
         \x20\x20\x20\x20if (n > 0 && s.data != NULL) { memcpy(p, s.data, n); }\n\
         \x20\x20\x20\x20p[n] = '\\0';\n\
         \x20\x20\x20\x20return p;\n\
         }\n\
         static bool proto_rt_sim_str_eq(proto_rt_str a, proto_rt_str b) {\n\
         \x20\x20\x20\x20if (a.len != b.len) { return false; }\n\
         \x20\x20\x20\x20if (a.len <= 0) { return true; }\n\
         \x20\x20\x20\x20return memcmp(a.data, b.data, (size_t)a.len) == 0;\n\
         }\n\
         static int proto_rt_sim_fs_write(void *ctx, proto_rt_str path, proto_rt_str data) {\n\
         \x20\x20\x20\x20proto_rt_sim_fs_state *st = (proto_rt_sim_fs_state *)ctx;\n\
         \x20\x20\x20\x20if (st == NULL) { return 3; }\n\
         \x20\x20\x20\x20for (size_t i = 0; i < st->len; i++) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (proto_rt_sim_str_eq(st->paths[i], path)) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20char *nv = proto_rt_sim_dup(data);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (nv == NULL) { return 3; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20free((void *)(uintptr_t)st->vals[i].data);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20st->vals[i] = (proto_rt_str){ nv, data.len, NULL };\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20return 0;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20if (st->len == st->cap) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20size_t ncap = st->cap == 0 ? 4 : st->cap * 2;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20proto_rt_str *np = (proto_rt_str *)realloc(st->paths, ncap * sizeof(proto_rt_str));\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (np != NULL) { st->paths = np; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20proto_rt_str *nv = (proto_rt_str *)realloc(st->vals, ncap * sizeof(proto_rt_str));\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (nv != NULL) { st->vals = nv; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (np == NULL || nv == NULL) { return 3; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20st->cap = ncap;\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20char *kp = proto_rt_sim_dup(path);\n\
         \x20\x20\x20\x20char *vp = proto_rt_sim_dup(data);\n\
         \x20\x20\x20\x20if (kp == NULL || vp == NULL) { free(kp); free(vp); return 3; }\n\
         \x20\x20\x20\x20st->paths[st->len] = (proto_rt_str){ kp, path.len, NULL };\n\
         \x20\x20\x20\x20st->vals[st->len] = (proto_rt_str){ vp, data.len, NULL };\n\
         \x20\x20\x20\x20st->len += 1;\n\
         \x20\x20\x20\x20return 0;\n\
         }\n",
    );
}
