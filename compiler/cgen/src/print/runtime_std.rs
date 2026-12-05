//! C11 runtime preamble for M4a capabilities, per-package context, and `std.{io,os,fs,fake}`.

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
        print_cap_vtables_and_init(out);
    }
    print_std_io_helpers(out, file);
    print_std_os_helpers(out, file);
    print_std_fs_helpers(out, file);
    let any_fake = file.std_helpers.contains(&StdRuntimeHelper::FakeDiskAdd)
        || file.std_helpers.contains(&StdRuntimeHelper::FakeDiskFs)
        || file.std_helpers.contains(&StdRuntimeHelper::FakeDiskDrop);
    if any_fake {
        print_std_fake_disk_helpers(out, file);
    }
}

fn print_cap_vtables_and_init(out: &mut String) {
    print_cap_vtable_defs(out);
    print_os_fs_and_vars_impls(out);
    print_cap_ctx_init(out);
}

fn print_cap_vtable_defs(out: &mut String) {
    out.push_str(
        "\nstruct proto_rt_fs_vtable {\n\
         \x20\x20\x20\x20void (*drop)(void *ctx);\n\
         \x20\x20\x20\x20int (*read)(void *ctx, proto_rt_str path, proto_rt_str *out_data);\n\
         \x20\x20\x20\x20int (*write)(void *ctx, proto_rt_str path, proto_rt_str data);\n\
         };\n\
         struct proto_rt_vars_vtable {\n\
         \x20\x20\x20\x20void (*drop)(void *ctx);\n\
         \x20\x20\x20\x20bool (*get)(void *ctx, proto_rt_str name, proto_rt_str *out_val);\n\
         };\n\
         struct proto_rt_net_vtable { void (*drop)(void *ctx); };\n\
         struct proto_rt_proc_vtable { void (*drop)(void *ctx); };\n\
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

fn print_cap_ctx_init(out: &mut String) {
    out.push_str(
        "static const proto_rt_fs_vtable proto_rt_os_fs_vt = { NULL, proto_rt_os_fs_read, proto_rt_os_fs_write };\n\
         static const proto_rt_vars_vtable proto_rt_os_vars_vt = { NULL, proto_rt_os_vars_get };\n\
         static const proto_rt_net_vtable proto_rt_os_net_vt = { NULL };\n\
         static const proto_rt_proc_vtable proto_rt_os_proc_vt = { NULL };\n\
         static const proto_rt_clock_vtable proto_rt_os_clock_vt = { NULL };\n\
         static const proto_rt_random_vtable proto_rt_os_random_vt = { NULL };\n\
         static inline void proto_rt_ctx_init(void) {\n\
         \x20\x20\x20\x20proto_rt_ctx.fs = (proto_rt_cap_Fs){ NULL, &proto_rt_os_fs_vt };\n\
         \x20\x20\x20\x20proto_rt_ctx.net = (proto_rt_cap_Net){ NULL, &proto_rt_os_net_vt };\n\
         \x20\x20\x20\x20proto_rt_ctx.proc = (proto_rt_cap_Proc){ NULL, &proto_rt_os_proc_vt };\n\
         \x20\x20\x20\x20proto_rt_ctx.vars = (proto_rt_cap_Vars){ NULL, &proto_rt_os_vars_vt };\n\
         \x20\x20\x20\x20proto_rt_ctx.clock = (proto_rt_cap_Clock){ NULL, &proto_rt_os_clock_vt };\n\
         \x20\x20\x20\x20proto_rt_ctx.random = (proto_rt_cap_Random){ NULL, &proto_rt_os_random_vt };\n\
         \x20\x20\x20\x20proto_rt_ctx.alloc = (proto_rt_cap_Alloc){ &proto_rt_heap_hdr, &proto_rt_heap_vt };\n\
         }\n\
         static inline void proto_rt_ctx_cleanup(void) {\n\
         }\n",
    );
}

fn print_std_io_helpers(out: &mut String, file: &CFile) {
    let any_io = file.std_helpers.contains(&StdRuntimeHelper::StreamWrite)
        || file.std_helpers.contains(&StdRuntimeHelper::StreamRead)
        || file.std_helpers.contains(&StdRuntimeHelper::StreamClose)
        || file.std_helpers.contains(&StdRuntimeHelper::StreamDrop);
    if !any_io {
        return;
    }
    out.push_str(
        "\nstatic inline FILE *proto_rt_stream_file(intptr_t fd) {\n\
         \x20\x20\x20\x20if (fd == 0) { return stdin; }\n\
         \x20\x20\x20\x20if (fd == 1) { return stdout; }\n\
         \x20\x20\x20\x20if (fd == 2) { return stderr; }\n\
         \x20\x20\x20\x20return NULL;\n\
         }\n",
    );
    if file.std_helpers.contains(&StdRuntimeHelper::StreamWrite) {
        out.push_str(
            "static inline int proto_rt_stream_write_raw(intptr_t fd, proto_rt_str data, intptr_t *out_n) {\n\
             \x20\x20\x20\x20if (fd < 0) { return 2; }\n\
             \x20\x20\x20\x20FILE *f = proto_rt_stream_file(fd);\n\
             \x20\x20\x20\x20if (f == NULL || fd == 0) { return 3; }\n\
             \x20\x20\x20\x20if (fd == 2) { (void)fflush(stdout); }\n\
             \x20\x20\x20\x20size_t n = data.len > 0 ? (size_t)data.len : 0;\n\
             \x20\x20\x20\x20size_t wrote = (n > 0 && data.data != NULL) ? fwrite(data.data, 1, n, f) : 0;\n\
             \x20\x20\x20\x20if (wrote != n && ferror(f)) { return 1; }\n\
             \x20\x20\x20\x20*out_n = (intptr_t)wrote;\n\
             \x20\x20\x20\x20return 0;\n\
             }\n",
        );
    }
    if file.std_helpers.contains(&StdRuntimeHelper::StreamRead) {
        out.push_str(
            "static inline int proto_rt_stream_read_raw(intptr_t fd, uint8_t *buf, intptr_t len, intptr_t *out_n) {\n\
             \x20\x20\x20\x20if (fd < 0) { return 2; }\n\
             \x20\x20\x20\x20FILE *f = proto_rt_stream_file(fd);\n\
             \x20\x20\x20\x20if (f == NULL || fd != 0) { return 3; }\n\
             \x20\x20\x20\x20size_t n = len > 0 ? (size_t)len : 0;\n\
             \x20\x20\x20\x20size_t got = (n > 0 && buf != NULL) ? fread(buf, 1, n, f) : 0;\n\
             \x20\x20\x20\x20if (got == 0 && ferror(f)) { return 1; }\n\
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
             \x20\x20\x20\x20FILE *f = proto_rt_stream_file(fd);\n\
             \x20\x20\x20\x20if (f == NULL) { return 0; }\n\
             \x20\x20\x20\x20if (owned) { return fclose(f) == 0 ? 0 : 1; }\n\
             \x20\x20\x20\x20if (fd == 1 || fd == 2) { (void)fflush(f); }\n\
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
}

fn print_std_fake_disk_helpers(out: &mut String, file: &CFile) {
    out.push_str(
        "\ntypedef struct {\n\
         \x20\x20\x20\x20proto_rt_str *paths;\n\
         \x20\x20\x20\x20proto_rt_str *vals;\n\
         \x20\x20\x20\x20size_t len;\n\
         \x20\x20\x20\x20size_t cap;\n\
         } proto_rt_fake_fs_state;\n",
    );
    let need_write = file.std_helpers.contains(&StdRuntimeHelper::FakeDiskAdd)
        || file.std_helpers.contains(&StdRuntimeHelper::FakeDiskFs);
    if need_write {
        print_fake_disk_rw_helpers(out);
    }
    if file.std_helpers.contains(&StdRuntimeHelper::FakeDiskAdd) {
        out.push_str(
            "static inline intptr_t proto_rt_fake_disk_add(intptr_t handle, proto_rt_str path, proto_rt_str content) {\n\
             \x20\x20\x20\x20proto_rt_fake_fs_state *st = (proto_rt_fake_fs_state *)handle;\n\
             \x20\x20\x20\x20if (st == NULL) { st = (proto_rt_fake_fs_state *)calloc(1, sizeof(proto_rt_fake_fs_state)); }\n\
             \x20\x20\x20\x20if (st != NULL) { (void)proto_rt_fake_fs_write(st, path, content); }\n\
             \x20\x20\x20\x20return (intptr_t)st;\n\
             }\n",
        );
    }
    if file.std_helpers.contains(&StdRuntimeHelper::FakeDiskFs) {
        out.push_str(
            "static int proto_rt_fake_fs_read(void *ctx, proto_rt_str path, proto_rt_str *out_data) {\n\
             \x20\x20\x20\x20proto_rt_fake_fs_state *st = (proto_rt_fake_fs_state *)ctx;\n\
             \x20\x20\x20\x20if (st == NULL) { return 1; }\n\
             \x20\x20\x20\x20for (size_t i = 0; i < st->len; i++) {\n\
             \x20\x20\x20\x20\x20\x20\x20\x20if (proto_rt_fake_str_eq(st->paths[i], path)) {\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20proto_rt_str v = st->vals[i];\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20size_t n = v.len > 0 ? (size_t)v.len : 0;\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20void *al = proto_rt_cur_alloc();\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20char *buf = (char *)proto_rt_a_alloc(al, n + 1);\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (buf == NULL) { return 3; }\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (n > 0 && v.data != NULL) { memcpy(buf, v.data, n); }\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20buf[n] = '\\0';\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20*out_data = (proto_rt_str){ buf, v.len, al };\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20return 0;\n\
             \x20\x20\x20\x20\x20\x20\x20\x20}\n\
             \x20\x20\x20\x20}\n\
             \x20\x20\x20\x20return 1;\n\
             }\n\
             static const proto_rt_fs_vtable proto_rt_fake_fs_vt = { NULL, proto_rt_fake_fs_read, proto_rt_fake_fs_write };\n\
             static inline proto_rt_cap_Fs proto_rt_fake_disk_fs(intptr_t handle) {\n\
             \x20\x20\x20\x20return (proto_rt_cap_Fs){ (void *)handle, &proto_rt_fake_fs_vt };\n\
             }\n",
        );
    }
    if file.std_helpers.contains(&StdRuntimeHelper::FakeDiskDrop) {
        out.push_str(
            "static inline void proto_rt_fake_disk_drop(intptr_t handle) {\n\
             \x20\x20\x20\x20proto_rt_fake_fs_state *st = (proto_rt_fake_fs_state *)handle;\n\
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

fn print_fake_disk_rw_helpers(out: &mut String) {
    out.push_str(
        "static char *proto_rt_fake_dup(proto_rt_str s) {\n\
         \x20\x20\x20\x20size_t n = s.len > 0 ? (size_t)s.len : 0;\n\
         \x20\x20\x20\x20char *p = (char *)malloc(n + 1);\n\
         \x20\x20\x20\x20if (p == NULL) { return NULL; }\n\
         \x20\x20\x20\x20if (n > 0 && s.data != NULL) { memcpy(p, s.data, n); }\n\
         \x20\x20\x20\x20p[n] = '\\0';\n\
         \x20\x20\x20\x20return p;\n\
         }\n\
         static bool proto_rt_fake_str_eq(proto_rt_str a, proto_rt_str b) {\n\
         \x20\x20\x20\x20if (a.len != b.len) { return false; }\n\
         \x20\x20\x20\x20if (a.len <= 0) { return true; }\n\
         \x20\x20\x20\x20return memcmp(a.data, b.data, (size_t)a.len) == 0;\n\
         }\n\
         static int proto_rt_fake_fs_write(void *ctx, proto_rt_str path, proto_rt_str data) {\n\
         \x20\x20\x20\x20proto_rt_fake_fs_state *st = (proto_rt_fake_fs_state *)ctx;\n\
         \x20\x20\x20\x20if (st == NULL) { return 3; }\n\
         \x20\x20\x20\x20for (size_t i = 0; i < st->len; i++) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (proto_rt_fake_str_eq(st->paths[i], path)) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20char *nv = proto_rt_fake_dup(data);\n\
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
         \x20\x20\x20\x20char *kp = proto_rt_fake_dup(path);\n\
         \x20\x20\x20\x20char *vp = proto_rt_fake_dup(data);\n\
         \x20\x20\x20\x20if (kp == NULL || vp == NULL) { free(kp); free(vp); return 3; }\n\
         \x20\x20\x20\x20st->paths[st->len] = (proto_rt_str){ kp, path.len, NULL };\n\
         \x20\x20\x20\x20st->vals[st->len] = (proto_rt_str){ vp, data.len, NULL };\n\
         \x20\x20\x20\x20st->len += 1;\n\
         \x20\x20\x20\x20return 0;\n\
         }\n",
    );
}
