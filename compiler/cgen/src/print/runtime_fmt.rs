//! C11 runtime preamble for `{expr}` string formatting and `{expr=}` debug layout (`LEX-12`).

use crate::c_ast::{CFile, StdRuntimeHelper};

/// Emits `proto_rt_fmt_writer` and on-demand formatting helpers after `std` runtime.
pub(super) fn print_fmt_runtime(out: &mut String, file: &CFile) {
    if !file.needs_fmt_writer {
        return;
    }
    print_fmt_writer_core(out, file);
    print_fmt_scalar_helpers(out, file);
    if file.needs_fmt_stream {
        print_fmt_stream_init(out);
    }
    if file.needs_fmt_str {
        print_fmt_str_init_finish(out);
    }
}

fn print_fmt_writer_core(out: &mut String, file: &CFile) {
    out.push_str(
        "\ntypedef struct {\n\
         \x20\x20\x20\x20FILE *file;\n\
         \x20\x20\x20\x20char *buf;\n\
         \x20\x20\x20\x20size_t len;\n\
         \x20\x20\x20\x20size_t cap;\n\
         \x20\x20\x20\x20void *alloc;\n\
         \x20\x20\x20\x20int err;\n\
         \x20\x20\x20\x20intptr_t written;\n\
         \x20\x20\x20\x20int col;\n\
         \x20\x20\x20\x20bool measure_only;\n\
         \x20\x20\x20\x20bool overflow;\n\
         \x20\x20\x20\x20const char *trap_file;\n\
         \x20\x20\x20\x20int32_t trap_line;\n\
         } proto_rt_fmt_writer;\n",
    );
    if file.std_helpers.contains(&StdRuntimeHelper::FmtStdout) {
        out.push_str(
            "static inline proto_rt_fmt_writer proto_rt_fmt_writer_stdout(void) {\n\
             \x20\x20\x20\x20proto_rt_fmt_writer w = {0};\n\
             \x20\x20\x20\x20w.file = stdout;\n\
             \x20\x20\x20\x20return w;\n\
             }\n",
        );
    }
    if file.std_helpers.contains(&StdRuntimeHelper::FmtMeasure) {
        out.push_str(
            "static inline proto_rt_fmt_writer proto_rt_fmt_writer_measure(int start_col) {\n\
             \x20\x20\x20\x20proto_rt_fmt_writer w = {0};\n\
             \x20\x20\x20\x20w.col = start_col;\n\
             \x20\x20\x20\x20w.measure_only = true;\n\
             \x20\x20\x20\x20return w;\n\
             }\n",
        );
    }
    out.push_str(
        "static inline void proto_rt_fmt_write_bytes(proto_rt_fmt_writer *w, const char *s, size_t n) {\n\
         \x20\x20\x20\x20if (n == 0 || w->err != 0 || w->overflow) { return; }\n\
         \x20\x20\x20\x20for (size_t i = 0; i < n; i++) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (s[i] == '\\n') { w->col = 0; } else { w->col += 1; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (w->measure_only && w->col > 80) { w->overflow = true; return; }\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20if (w->measure_only) { return; }\n\
         \x20\x20\x20\x20if (w->file != NULL) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20size_t wrote = fwrite(s, 1, n, w->file);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20w->written += (intptr_t)wrote;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (wrote != n && ferror(w->file)) { w->err = 1; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20return;\n\
         \x20\x20\x20\x20}\n",
    );
    if file.needs_fmt_str {
        out.push_str(
            "\x20\x20\x20\x20if (w->len + n + 1 > w->cap) {\n\
             \x20\x20\x20\x20\x20\x20\x20\x20size_t new_cap = w->cap == 0 ? 32u : w->cap;\n\
             \x20\x20\x20\x20\x20\x20\x20\x20while (new_cap < w->len + n + 1) { new_cap *= 2u; }\n\
             \x20\x20\x20\x20\x20\x20\x20\x20char *nb = (char *)proto_rt_a_realloc(w->alloc, w->buf, w->cap, new_cap);\n\
             \x20\x20\x20\x20\x20\x20\x20\x20if (nb == NULL) { proto_rt_trap(w->trap_file, w->trap_line, \"out of memory\"); }\n\
             \x20\x20\x20\x20\x20\x20\x20\x20w->buf = nb;\n\
             \x20\x20\x20\x20\x20\x20\x20\x20w->cap = new_cap;\n\
             \x20\x20\x20\x20}\n\
             \x20\x20\x20\x20memcpy(w->buf + w->len, s, n);\n\
             \x20\x20\x20\x20w->len += n;\n\
             \x20\x20\x20\x20w->buf[w->len] = '\\0';\n",
        );
    }
    out.push_str("}\n");
}

fn print_fmt_scalar_helpers(out: &mut String, file: &CFile) {
    let has = |h: StdRuntimeHelper| file.std_helpers.contains(&h);
    if has(StdRuntimeHelper::FmtCstr) || has(StdRuntimeHelper::FmtBool) {
        out.push_str(
            "static inline void proto_rt_fmt_cstr(proto_rt_fmt_writer *w, const char *s) {\n\
             \x20\x20\x20\x20proto_rt_fmt_write_bytes(w, s, strlen(s));\n\
             }\n",
        );
    }
    if has(StdRuntimeHelper::FmtStr) {
        out.push_str(
            "static inline void proto_rt_fmt_str(proto_rt_fmt_writer *w, proto_rt_str s) {\n\
             \x20\x20\x20\x20if (s.len > 0 && s.data != NULL) {\n\
             \x20\x20\x20\x20\x20\x20\x20\x20proto_rt_fmt_write_bytes(w, s.data, (size_t)s.len);\n\
             \x20\x20\x20\x20}\n\
             }\n",
        );
    }
    if has(StdRuntimeHelper::FmtQuoted) {
        out.push_str(
            "static inline void proto_rt_fmt_quoted(proto_rt_fmt_writer *w, proto_rt_str s) {\n\
             \x20\x20\x20\x20proto_rt_fmt_write_bytes(w, \"\\\"\", 1);\n\
             \x20\x20\x20\x20size_t n = (s.len > 0 && s.data != NULL) ? (size_t)s.len : 0;\n\
             \x20\x20\x20\x20for (size_t i = 0; i < n; i++) {\n\
             \x20\x20\x20\x20\x20\x20\x20\x20unsigned char c = (unsigned char)s.data[i];\n\
             \x20\x20\x20\x20\x20\x20\x20\x20if (c == '\\\\') { proto_rt_fmt_write_bytes(w, \"\\\\\\\\\", 2); }\n\
             \x20\x20\x20\x20\x20\x20\x20\x20else if (c == '\"') { proto_rt_fmt_write_bytes(w, \"\\\\\\\"\", 2); }\n\
             \x20\x20\x20\x20\x20\x20\x20\x20else if (c == '\\n') { proto_rt_fmt_write_bytes(w, \"\\\\n\", 2); }\n\
             \x20\x20\x20\x20\x20\x20\x20\x20else if (c == '\\r') { proto_rt_fmt_write_bytes(w, \"\\\\r\", 2); }\n\
             \x20\x20\x20\x20\x20\x20\x20\x20else if (c == '\\t') { proto_rt_fmt_write_bytes(w, \"\\\\t\", 2); }\n\
             \x20\x20\x20\x20\x20\x20\x20\x20else if (c == '\\0') { proto_rt_fmt_write_bytes(w, \"\\\\0\", 2); }\n\
             \x20\x20\x20\x20\x20\x20\x20\x20else if (c < 0x20 || c == 0x7f) {\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20char esc[5];\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20static const char hex[] = \"0123456789abcdef\";\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20esc[0] = '\\\\'; esc[1] = 'x'; esc[2] = hex[c >> 4]; esc[3] = hex[c & 0xf]; esc[4] = '\\0';\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20proto_rt_fmt_write_bytes(w, esc, 4);\n\
             \x20\x20\x20\x20\x20\x20\x20\x20} else {\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20char ch = (char)c;\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20proto_rt_fmt_write_bytes(w, &ch, 1);\n\
             \x20\x20\x20\x20\x20\x20\x20\x20}\n\
             \x20\x20\x20\x20}\n\
             \x20\x20\x20\x20proto_rt_fmt_write_bytes(w, \"\\\"\", 1);\n\
             }\n",
        );
    }
    if has(StdRuntimeHelper::FmtI64) {
        out.push_str(
            "static inline void proto_rt_fmt_i64(proto_rt_fmt_writer *w, int64_t v) {\n\
             \x20\x20\x20\x20char tmp[32];\n\
             \x20\x20\x20\x20int n = snprintf(tmp, sizeof(tmp), \"%\" PRId64, v);\n\
             \x20\x20\x20\x20if (n > 0) { proto_rt_fmt_write_bytes(w, tmp, (size_t)n); }\n\
             }\n",
        );
    }
    if has(StdRuntimeHelper::FmtU64) {
        out.push_str(
            "static inline void proto_rt_fmt_u64(proto_rt_fmt_writer *w, uint64_t v) {\n\
             \x20\x20\x20\x20char tmp[32];\n\
             \x20\x20\x20\x20int n = snprintf(tmp, sizeof(tmp), \"%\" PRIu64, v);\n\
             \x20\x20\x20\x20if (n > 0) { proto_rt_fmt_write_bytes(w, tmp, (size_t)n); }\n\
             }\n",
        );
    }
    if has(StdRuntimeHelper::FmtBool) {
        out.push_str(
            "static inline void proto_rt_fmt_bool(proto_rt_fmt_writer *w, bool v) {\n\
             \x20\x20\x20\x20proto_rt_fmt_cstr(w, v ? \"true\" : \"false\");\n\
             }\n",
        );
    }
    if has(StdRuntimeHelper::FmtNlIndent) {
        out.push_str(
            "static inline void proto_rt_fmt_nl_indent(proto_rt_fmt_writer *w, int indent) {\n\
             \x20\x20\x20\x20proto_rt_fmt_write_bytes(w, \"\\n\", 1);\n\
             \x20\x20\x20\x20for (int i = 0; i < indent; i++) {\n\
             \x20\x20\x20\x20\x20\x20\x20\x20proto_rt_fmt_write_bytes(w, \" \", 1);\n\
             \x20\x20\x20\x20}\n\
             }\n",
        );
    }
}

fn print_fmt_stream_init(out: &mut String) {
    out.push_str(
        "static inline proto_rt_fmt_writer proto_rt_fmt_writer_stream(intptr_t fd) {\n\
         \x20\x20\x20\x20proto_rt_fmt_writer w = {0};\n\
         \x20\x20\x20\x20if (fd < 0) { w.err = 2; return w; }\n\
         \x20\x20\x20\x20FILE *f = (fd == 1) ? stdout : ((fd == 2) ? stderr : NULL);\n\
         \x20\x20\x20\x20if (f == NULL) { w.err = 3; return w; }\n\
         \x20\x20\x20\x20if (fd == 2) { (void)fflush(stdout); }\n\
         \x20\x20\x20\x20w.file = f;\n\
         \x20\x20\x20\x20return w;\n\
         }\n",
    );
}

fn print_fmt_str_init_finish(out: &mut String) {
    out.push_str(
        "static inline proto_rt_fmt_writer proto_rt_fmt_writer_alloc(void *al, const char *file, int32_t line) {\n\
         \x20\x20\x20\x20proto_rt_fmt_writer w = {0};\n\
         \x20\x20\x20\x20w.alloc = al;\n\
         \x20\x20\x20\x20w.trap_file = file;\n\
         \x20\x20\x20\x20w.trap_line = line;\n\
         \x20\x20\x20\x20return w;\n\
         }\n\
         static inline proto_rt_str proto_rt_fmt_finish_str(proto_rt_fmt_writer *w) {\n\
         \x20\x20\x20\x20if (w->buf == NULL) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20return (proto_rt_str){ \"\", 0, NULL };\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20if (w->cap > w->len + 1) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20char *sb = (char *)proto_rt_a_realloc(w->alloc, w->buf, w->cap, w->len + 1);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (sb != NULL) { w->buf = sb; w->cap = w->len + 1; }\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20return (proto_rt_str){ w->buf, (intptr_t)w->len, w->alloc };\n\
         }\n",
    );
}
