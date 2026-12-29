//! C11 runtime preamble for `{expr}` string formatting and `{expr=}` debug layout.

use crate::c_ast::{CFile, StdRuntimeHelper};

/// Emits `denim_rt_fmt_writer` and on-demand formatting helpers after `std` runtime.
pub(super) fn print_fmt_runtime(out: &mut String, file: &CFile) {
    if !file.needs_fmt_writer {
        return;
    }
    print_fmt_writer_core(out, file);
    print_fmt_scalar_helpers(out, file);
    if file.needs_fmt_str {
        print_fmt_str_init_finish(out);
    }
}

fn print_fmt_writer_struct(
    out: &mut String,
    has_fd_fmt: bool,
    has_sim_stream: bool,
    has_fixed_fmt: bool,
    has_padded: bool,
    has_cb: bool,
) {
    if has_fd_fmt || has_fixed_fmt || has_cb {
        out.push_str("\ntypedef struct { char data[1024]; } denim_rt_io_buf;\n");
    }
    if has_cb {
        out.push_str("\ntypedef bool (*denim_rt_fmt_cb_fn)(void *ctx, const char *s, size_t n);\n");
    }
    out.push_str(
        "\ntypedef struct {\n\
         \x20\x20\x20\x20bool to_fd;\n",
    );
    if has_fixed_fmt {
        out.push_str("\x20\x20\x20\x20bool to_fixed;\n");
    }
    if has_cb {
        out.push_str(
            "\x20\x20\x20\x20denim_rt_fmt_cb_fn cb;\n\
             \x20\x20\x20\x20void *cb_ctx;\n",
        );
    }
    out.push_str(
        "\x20\x20\x20\x20bool is_print;\n\
         \x20\x20\x20\x20int fd;\n",
    );
    if has_sim_stream {
        out.push_str("\x20\x20\x20\x20intptr_t sim;\n");
    }
    out.push_str(
        "\x20\x20\x20\x20char *sbuf;\n\
         \x20\x20\x20\x20size_t slen;\n\
         \x20\x20\x20\x20size_t scap;\n\
         \x20\x20\x20\x20char *buf;\n\
         \x20\x20\x20\x20size_t len;\n\
         \x20\x20\x20\x20size_t cap;\n\
         \x20\x20\x20\x20void *alloc;\n\
         \x20\x20\x20\x20int err;\n\
         \x20\x20\x20\x20intptr_t written;\n\
         \x20\x20\x20\x20int col;\n\
         \x20\x20\x20\x20bool measure_only;\n",
    );
    if has_padded {
        out.push_str(
            "\x20\x20\x20\x20bool count_chars;\n\
             \x20\x20\x20\x20size_t char_count;\n",
        );
    }
    out.push_str(
        "\x20\x20\x20\x20bool overflow;\n\
         \x20\x20\x20\x20bool fallible;\n\
         \x20\x20\x20\x20const char *trap_file;\n\
         \x20\x20\x20\x20int32_t trap_line;\n\
         } denim_rt_fmt_writer;\n",
    );
}

fn print_fmt_writer_core(out: &mut String, file: &CFile) {
    let has_fd_fmt = file.std_helpers.contains(&StdRuntimeHelper::FmtStdout)
        || file.std_helpers.contains(&StdRuntimeHelper::FmtStderr);
    let has_sim_stream = file.std_helpers.contains(&StdRuntimeHelper::SimDiskFs)
        && file.std_helpers.contains(&StdRuntimeHelper::FsOpen);
    let has_fixed_fmt = file.std_helpers.contains(&StdRuntimeHelper::FmtFixed);
    let has_padded = file.std_helpers.contains(&StdRuntimeHelper::FmtPadded);
    let has_cb = file.needs_fmt_cb;
    print_fmt_writer_struct(
        out,
        has_fd_fmt,
        has_sim_stream,
        has_fixed_fmt,
        has_padded,
        has_cb,
    );
    if has_cb {
        out.push_str(
            "static inline void denim_rt_fmt_cb_flush(denim_rt_fmt_writer *w) {\n\
             \x20\x20\x20\x20if (w->cb == NULL || w->err != 0 || w->slen == 0) { return; }\n\
             \x20\x20\x20\x20size_t len = w->slen;\n\
             \x20\x20\x20\x20w->slen = 0;\n\
             \x20\x20\x20\x20if (!w->cb(w->cb_ctx, w->sbuf, len)) { w->err = 1; }\n\
             }\n\
             static inline denim_rt_fmt_writer denim_rt_fmt_writer_cb(denim_rt_fmt_cb_fn cb, void *cb_ctx, char *sbuf, size_t scap) {\n\
             \x20\x20\x20\x20denim_rt_fmt_writer w = {0};\n\
             \x20\x20\x20\x20w.cb = cb;\n\
             \x20\x20\x20\x20w.cb_ctx = cb_ctx;\n\
             \x20\x20\x20\x20w.sbuf = sbuf;\n\
             \x20\x20\x20\x20w.scap = scap;\n\
             \x20\x20\x20\x20return w;\n\
             }\n",
        );
    }
    if has_fd_fmt {
        let flush_write_call = if has_sim_stream {
            "w->sim != 0 ? denim_rt_sim_stream_write(w->sim, (const uint8_t *)w->sbuf, (intptr_t)w->slen, &wrote) : denim_rt_write_all(w->fd, w->sbuf, w->slen, &wrote)"
        } else {
            "denim_rt_write_all(w->fd, w->sbuf, w->slen, &wrote)"
        };
        out.push_str(&format!(
            "static inline _Noreturn void denim_rt_die_sigpipe(void) {{\n\
             #if defined(DENIM_LINUX_SYSCALLS)\n\
             \x20\x20\x20\x20denim_sys_sigpipe_raise();\n\
             #elif defined(_WIN32)\n\
             \x20\x20\x20\x20extern _Noreturn void _exit(int);\n\
             \x20\x20\x20\x20_exit(141);\n\
             #else\n\
             \x20\x20\x20\x20extern void (*signal(int, void (*)(int)))(int);\n\
             \x20\x20\x20\x20extern int raise(int);\n\
             \x20\x20\x20\x20extern _Noreturn void _exit(int);\n\
             \x20\x20\x20\x20(void)signal(13, (void (*)(int))0);\n\
             \x20\x20\x20\x20(void)raise(13);\n\
             \x20\x20\x20\x20_exit(141);\n\
             #endif\n\
             }}\n\
             static inline void denim_rt_fmt_flush(denim_rt_fmt_writer *w) {{\n\
             \x20\x20\x20\x20if (!w->to_fd || w->err != 0 || w->slen == 0) {{ return; }}\n\
             \x20\x20\x20\x20intptr_t wrote = 0;\n\
             \x20\x20\x20\x20int rc = {flush_write_call};\n\
             \x20\x20\x20\x20if (rc != 0) {{\n\
             \x20\x20\x20\x20\x20\x20\x20\x20if (w->is_print && rc == 2) {{ denim_rt_die_sigpipe(); }}\n\
             \x20\x20\x20\x20\x20\x20\x20\x20w->err = rc;\n\
             \x20\x20\x20\x20}}\n\
             \x20\x20\x20\x20w->written += wrote;\n\
             \x20\x20\x20\x20w->slen = 0;\n\
             }}\n"
        ));
    }
    if file.std_helpers.contains(&StdRuntimeHelper::FmtStdout) {
        out.push_str(
            "static inline denim_rt_fmt_writer denim_rt_fmt_writer_stdout(char *sbuf, size_t scap) {\n\
             \x20\x20\x20\x20denim_rt_fmt_writer w = {0};\n\
             \x20\x20\x20\x20w.to_fd = true;\n\
             \x20\x20\x20\x20w.is_print = true;\n\
             \x20\x20\x20\x20w.fd = 1;\n\
             \x20\x20\x20\x20w.sbuf = sbuf;\n\
             \x20\x20\x20\x20w.scap = scap;\n\
             \x20\x20\x20\x20return w;\n\
             }\n",
        );
    }
    if file.std_helpers.contains(&StdRuntimeHelper::FmtStderr) {
        out.push_str(
            "static inline denim_rt_fmt_writer denim_rt_fmt_writer_stderr(char *sbuf, size_t scap) {\n\
             \x20\x20\x20\x20denim_rt_fmt_writer w = {0};\n\
             \x20\x20\x20\x20w.to_fd = true;\n\
             \x20\x20\x20\x20w.is_print = false;\n\
             \x20\x20\x20\x20w.fd = 2;\n\
             \x20\x20\x20\x20w.sbuf = sbuf;\n\
             \x20\x20\x20\x20w.scap = scap;\n\
             \x20\x20\x20\x20return w;\n\
             }\n",
        );
    }
    if file.std_helpers.contains(&StdRuntimeHelper::FmtMeasure) {
        out.push_str(
            "static inline denim_rt_fmt_writer denim_rt_fmt_writer_measure(int start_col) {\n\
             \x20\x20\x20\x20denim_rt_fmt_writer w = {0};\n\
             \x20\x20\x20\x20w.col = start_col;\n\
             \x20\x20\x20\x20w.measure_only = true;\n\
             \x20\x20\x20\x20return w;\n\
             }\n",
        );
    }
    if has_fixed_fmt {
        out.push_str(
            "static inline denim_rt_fmt_writer denim_rt_fmt_writer_fixed(char *sbuf, size_t scap) {\n\
             \x20\x20\x20\x20denim_rt_fmt_writer w = {0};\n\
             \x20\x20\x20\x20w.to_fixed = true;\n\
             \x20\x20\x20\x20w.sbuf = sbuf;\n\
             \x20\x20\x20\x20w.scap = scap;\n\
             \x20\x20\x20\x20if (sbuf != NULL && scap > 0u) { sbuf[0] = '\\0'; }\n\
             \x20\x20\x20\x20return w;\n\
             }\n",
        );
    }
    if has_padded {
        print_fmt_count_chars(out);
    }
    print_fmt_write_bytes(out, file, has_fd_fmt, has_fixed_fmt, has_padded);
    if file.std_helpers.contains(&StdRuntimeHelper::FmtWriteByte) {
        out.push_str(
            "static inline void denim_rt_fmt_write_byte(denim_rt_fmt_writer *w, uint8_t b) {\n\
             \x20\x20\x20\x20char c = (char)b;\n\
             \x20\x20\x20\x20denim_rt_fmt_write_bytes(w, &c, 1u);\n\
             }\n",
        );
    }
}

fn print_fmt_count_chars(out: &mut String) {
    out.push_str(
        "static inline size_t denim_rt_fmt_count_chars(const char *s, size_t n) {\n\
         \x20\x20\x20\x20const unsigned char *p = (const unsigned char *)s;\n\
         \x20\x20\x20\x20size_t i = 0u;\n\
         \x20\x20\x20\x20size_t count = 0u;\n\
         \x20\x20\x20\x20while (i < n) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20unsigned char b0 = p[i];\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (b0 < 0x80u) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20i += 1u;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20} else if (b0 >= 0xC2u && b0 <= 0xDFu) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (i + 1u < n && (p[i + 1u] & 0xC0u) == 0x80u) { i += 2u; } else { i += 1u; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20} else if (b0 >= 0xE0u && b0 <= 0xEFu) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (i + 2u < n && (p[i + 1u] & 0xC0u) == 0x80u && (p[i + 2u] & 0xC0u) == 0x80u\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20&& !(b0 == 0xE0u && p[i + 1u] < 0xA0u) && !(b0 == 0xEDu && p[i + 1u] > 0x9Fu)) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20i += 3u;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20} else {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20i += 1u;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20\x20\x20\x20\x20} else if (b0 >= 0xF0u && b0 <= 0xF4u) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (i + 3u < n && (p[i + 1u] & 0xC0u) == 0x80u && (p[i + 2u] & 0xC0u) == 0x80u\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20&& (p[i + 3u] & 0xC0u) == 0x80u\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20&& !(b0 == 0xF0u && p[i + 1u] < 0x90u) && !(b0 == 0xF4u && p[i + 1u] > 0x8Fu)) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20i += 4u;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20} else {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20i += 1u;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20\x20\x20\x20\x20} else {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20i += 1u;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20\x20\x20\x20\x20count += 1u;\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20return count;\n\
         }\n",
    );
}

fn print_fmt_write_bytes(
    out: &mut String,
    file: &CFile,
    has_fd_fmt: bool,
    has_fixed_fmt: bool,
    has_padded: bool,
) {
    out.push_str(
        "static inline void denim_rt_fmt_write_bytes(denim_rt_fmt_writer *w, const char *s, size_t n) {\n\
         \x20\x20\x20\x20if (n == 0 || w->err != 0 || w->overflow) { return; }\n",
    );
    if has_padded {
        out.push_str(
            "\x20\x20\x20\x20if (w->count_chars) {\n\
             \x20\x20\x20\x20\x20\x20\x20\x20w->char_count += denim_rt_fmt_count_chars(s, n);\n\
             \x20\x20\x20\x20\x20\x20\x20\x20if (w->measure_only) { return; }\n\
             \x20\x20\x20\x20}\n",
        );
    }
    out.push_str(
        "\x20\x20\x20\x20for (size_t i = 0; i < n; i++) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (s[i] == '\\n') { w->col = 0; } else { w->col += 1; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (w->measure_only && w->col > 80) { w->overflow = true; return; }\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20if (w->measure_only) { return; }\n",
    );
    if has_fixed_fmt {
        out.push_str(
            "\x20\x20\x20\x20if (w->to_fixed) {\n\
             \x20\x20\x20\x20\x20\x20\x20\x20if (w->sbuf != NULL && w->scap > 1u && w->slen < w->scap - 1u) {\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20size_t avail = (w->scap - 1u) - w->slen;\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20size_t copy = n < avail ? n : avail;\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20memcpy(w->sbuf + w->slen, s, copy);\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20w->slen += copy;\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20w->sbuf[w->slen] = '\\0';\n\
             \x20\x20\x20\x20\x20\x20\x20\x20}\n\
             \x20\x20\x20\x20\x20\x20\x20\x20return;\n\
             \x20\x20\x20\x20}\n",
        );
    }
    if has_fd_fmt {
        let direct_write_call = if file.std_helpers.contains(&StdRuntimeHelper::SimDiskFs)
            && file.std_helpers.contains(&StdRuntimeHelper::FsOpen)
        {
            "w->sim != 0 ? denim_rt_sim_stream_write(w->sim, (const uint8_t *)s, (intptr_t)n, &wrote) : denim_rt_write_all(w->fd, s, n, &wrote)"
        } else {
            "denim_rt_write_all(w->fd, s, n, &wrote)"
        };
        out.push_str(&format!(
            "\x20\x20\x20\x20if (w->to_fd) {{\n\
             \x20\x20\x20\x20\x20\x20\x20\x20if (w->sbuf != NULL && w->scap > 0) {{\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (n <= w->scap - w->slen) {{\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20memcpy(w->sbuf + w->slen, s, n);\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20w->slen += n;\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20return;\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20}}\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20denim_rt_fmt_flush(w);\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (w->err != 0) {{ return; }}\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (n < w->scap) {{\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20memcpy(w->sbuf, s, n);\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20w->slen = n;\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20return;\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20}}\n\
             \x20\x20\x20\x20\x20\x20\x20\x20}}\n\
             \x20\x20\x20\x20\x20\x20\x20\x20intptr_t wrote = 0;\n\
             \x20\x20\x20\x20\x20\x20\x20\x20int rc = {direct_write_call};\n\
             \x20\x20\x20\x20\x20\x20\x20\x20if (rc != 0) {{\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (w->is_print && rc == 2) {{ denim_rt_die_sigpipe(); }}\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20w->err = rc;\n\
             \x20\x20\x20\x20\x20\x20\x20\x20}}\n\
             \x20\x20\x20\x20\x20\x20\x20\x20w->written += wrote;\n\
             \x20\x20\x20\x20\x20\x20\x20\x20return;\n\
             \x20\x20\x20\x20}}\n"
        ));
    }
    if file.needs_fmt_cb {
        out.push_str(
            "\x20\x20\x20\x20if (w->cb != NULL) {\n\
             \x20\x20\x20\x20\x20\x20\x20\x20if (w->err != 0) { return; }\n\
             \x20\x20\x20\x20\x20\x20\x20\x20if (w->sbuf != NULL && w->scap > 0) {\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (n <= w->scap - w->slen) {\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20memcpy(w->sbuf + w->slen, s, n);\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20w->slen += n;\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20return;\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20}\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20denim_rt_fmt_cb_flush(w);\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (w->err != 0) { return; }\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (n < w->scap) {\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20memcpy(w->sbuf, s, n);\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20w->slen = n;\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20return;\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20}\n\
             \x20\x20\x20\x20\x20\x20\x20\x20}\n\
             \x20\x20\x20\x20\x20\x20\x20\x20if (!w->cb(w->cb_ctx, s, n)) { w->err = 1; }\n\
             \x20\x20\x20\x20\x20\x20\x20\x20return;\n\
             \x20\x20\x20\x20}\n",
        );
    }
    if file.needs_fmt_str {
        let oom_branch = if file.needs_trap {
            "\x20\x20\x20\x20\x20\x20\x20\x20if (nb == NULL) {\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (w->fallible) { w->err = 1; return; }\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20denim_rt_trap(w->trap_file, w->trap_line, 0, \"out of memory\");\n\
             \x20\x20\x20\x20\x20\x20\x20\x20}\n"
        } else {
            "\x20\x20\x20\x20\x20\x20\x20\x20if (nb == NULL) { w->err = 1; return; }\n"
        };
        out.push_str(
            "\x20\x20\x20\x20if (w->len + n + 1 > w->cap) {\n\
             \x20\x20\x20\x20\x20\x20\x20\x20size_t need = w->len + n + 1;\n\
             \x20\x20\x20\x20\x20\x20\x20\x20size_t new_cap = w->cap == 0 ? 32u : w->cap;\n\
             \x20\x20\x20\x20\x20\x20\x20\x20while (new_cap < need) {\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (new_cap > SIZE_MAX / 2u) { new_cap = need; break; }\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20new_cap *= 2u;\n\
             \x20\x20\x20\x20\x20\x20\x20\x20}\n\
             \x20\x20\x20\x20\x20\x20\x20\x20char *nb = (char *)denim_rt_a_realloc(w->alloc, w->buf, w->cap, new_cap);\n",
        );
        out.push_str(oom_branch);
        out.push_str(
            "\x20\x20\x20\x20\x20\x20\x20\x20w->buf = nb;\n\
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
            "static inline void denim_rt_fmt_cstr(denim_rt_fmt_writer *w, const char *s) {\n\
             \x20\x20\x20\x20denim_rt_fmt_write_bytes(w, s, denim_rt_strlen(s));\n\
             }\n",
        );
    }
    if has(StdRuntimeHelper::FmtStr) {
        out.push_str(
            "static inline void denim_rt_fmt_str(denim_rt_fmt_writer *w, denim_rt_str s) {\n\
             \x20\x20\x20\x20if (s.len > 0 && s.data != NULL) {\n\
             \x20\x20\x20\x20\x20\x20\x20\x20denim_rt_fmt_write_bytes(w, s.data, (size_t)s.len);\n\
             \x20\x20\x20\x20}\n\
             }\n",
        );
    }
    if has(StdRuntimeHelper::FmtQuoted) {
        out.push_str(
            "static inline void denim_rt_fmt_quoted(denim_rt_fmt_writer *w, denim_rt_str s) {\n\
             \x20\x20\x20\x20denim_rt_fmt_write_bytes(w, \"\\\"\", 1);\n\
             \x20\x20\x20\x20size_t n = (s.len > 0 && s.data != NULL) ? (size_t)s.len : 0;\n\
             \x20\x20\x20\x20for (size_t i = 0; i < n; i++) {\n\
             \x20\x20\x20\x20\x20\x20\x20\x20unsigned char c = (unsigned char)s.data[i];\n\
             \x20\x20\x20\x20\x20\x20\x20\x20if (c == '\\\\') { denim_rt_fmt_write_bytes(w, \"\\\\\\\\\", 2); }\n\
             \x20\x20\x20\x20\x20\x20\x20\x20else if (c == '\"') { denim_rt_fmt_write_bytes(w, \"\\\\\\\"\", 2); }\n\
             \x20\x20\x20\x20\x20\x20\x20\x20else if (c == '\\n') { denim_rt_fmt_write_bytes(w, \"\\\\n\", 2); }\n\
             \x20\x20\x20\x20\x20\x20\x20\x20else if (c == '\\r') { denim_rt_fmt_write_bytes(w, \"\\\\r\", 2); }\n\
             \x20\x20\x20\x20\x20\x20\x20\x20else if (c == '\\t') { denim_rt_fmt_write_bytes(w, \"\\\\t\", 2); }\n\
             \x20\x20\x20\x20\x20\x20\x20\x20else if (c == '\\0') { denim_rt_fmt_write_bytes(w, \"\\\\0\", 2); }\n\
             \x20\x20\x20\x20\x20\x20\x20\x20else if (c < 0x20 || c == 0x7f) {\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20char esc[5];\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20static const char hex[] = \"0123456789abcdef\";\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20esc[0] = '\\\\'; esc[1] = 'x'; esc[2] = hex[c >> 4]; esc[3] = hex[c & 0xf]; esc[4] = '\\0';\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20denim_rt_fmt_write_bytes(w, esc, 4);\n\
             \x20\x20\x20\x20\x20\x20\x20\x20} else {\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20char ch = (char)c;\n\
             \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20denim_rt_fmt_write_bytes(w, &ch, 1);\n\
             \x20\x20\x20\x20\x20\x20\x20\x20}\n\
             \x20\x20\x20\x20}\n\
             \x20\x20\x20\x20denim_rt_fmt_write_bytes(w, \"\\\"\", 1);\n\
             }\n",
        );
    }
    if has(StdRuntimeHelper::FmtI64) {
        out.push_str(
            "static inline void denim_rt_fmt_i64(denim_rt_fmt_writer *w, int64_t v) {\n\
             \x20\x20\x20\x20char tmp[32];\n\
             \x20\x20\x20\x20size_t n = denim_rt_fmt_i64_buf(tmp, v);\n\
             \x20\x20\x20\x20denim_rt_fmt_write_bytes(w, tmp, n);\n\
             }\n",
        );
    }
    if has(StdRuntimeHelper::FmtU64) {
        out.push_str(
            "static inline void denim_rt_fmt_u64(denim_rt_fmt_writer *w, uint64_t v) {\n\
             \x20\x20\x20\x20char tmp[32];\n\
             \x20\x20\x20\x20size_t n = denim_rt_fmt_u64_buf(tmp, v);\n\
             \x20\x20\x20\x20denim_rt_fmt_write_bytes(w, tmp, n);\n\
             }\n",
        );
    }
    if has(StdRuntimeHelper::FmtBool) {
        out.push_str(
            "static inline void denim_rt_fmt_bool(denim_rt_fmt_writer *w, bool v) {\n\
             \x20\x20\x20\x20denim_rt_fmt_cstr(w, v ? \"true\" : \"false\");\n\
             }\n",
        );
    }
    if has(StdRuntimeHelper::FmtNlIndent) {
        out.push_str(
            "static inline void denim_rt_fmt_nl_indent(denim_rt_fmt_writer *w, int indent) {\n\
             \x20\x20\x20\x20denim_rt_fmt_write_bytes(w, \"\\n\", 1);\n\
             \x20\x20\x20\x20for (int i = 0; i < indent; i++) {\n\
             \x20\x20\x20\x20\x20\x20\x20\x20denim_rt_fmt_write_bytes(w, \" \", 1);\n\
             \x20\x20\x20\x20}\n\
             }\n",
        );
    }
    let has_int_spec = has(StdRuntimeHelper::FmtI64Spec) || has(StdRuntimeHelper::FmtU64Spec);
    let has_float_fmt = has(StdRuntimeHelper::FmtFloatBuf);
    if has(StdRuntimeHelper::FmtPadded) || has_int_spec || has_float_fmt {
        print_fmt_padded_helpers(out, file);
    }
    if has_int_spec || has_float_fmt {
        print_fmt_pad_zeros_helper(out);
    }
    if has_int_spec {
        print_fmt_int_spec_helpers(out, file);
    }
    if has_float_fmt {
        print_fmt_float_helpers(out, file);
    }
}

fn print_fmt_padded_helpers(out: &mut String, file: &CFile) {
    let has = |h: StdRuntimeHelper| file.std_helpers.contains(&h);
    out.push_str(
        "static inline void denim_rt_fmt_pad_spaces(denim_rt_fmt_writer *w, size_t n) {\n\
         \x20\x20\x20\x20static const char spaces[] = \"                \";\n\
         \x20\x20\x20\x20while (n > 0u) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20size_t chunk = n < 16u ? n : 16u;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20denim_rt_fmt_write_bytes(w, spaces, chunk);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20n -= chunk;\n\
         \x20\x20\x20\x20}\n\
         }\n",
    );
    if has(StdRuntimeHelper::FmtStrPadded) || has(StdRuntimeHelper::FmtBoolPadded) {
        out.push_str(
            "typedef void (*denim_rt_fmt_emit_fn)(denim_rt_fmt_writer *w, const void *ctx);\n\
             static inline void denim_rt_fmt_padded(\n\
             \x20\x20\x20\x20denim_rt_fmt_writer *w,\n\
             \x20\x20\x20\x20size_t width,\n\
             \x20\x20\x20\x20bool left_align,\n\
             \x20\x20\x20\x20denim_rt_fmt_emit_fn emit_fn,\n\
             \x20\x20\x20\x20const void *ctx\n\
             ) {\n\
             \x20\x20\x20\x20if (width == 0u) { emit_fn(w, ctx); return; }\n\
             \x20\x20\x20\x20if (left_align) {\n\
             \x20\x20\x20\x20\x20\x20\x20\x20bool prev_count = w->count_chars;\n\
             \x20\x20\x20\x20\x20\x20\x20\x20size_t prev_chars = w->char_count;\n\
             \x20\x20\x20\x20\x20\x20\x20\x20w->count_chars = true;\n\
             \x20\x20\x20\x20\x20\x20\x20\x20w->char_count = 0u;\n\
             \x20\x20\x20\x20\x20\x20\x20\x20emit_fn(w, ctx);\n\
             \x20\x20\x20\x20\x20\x20\x20\x20size_t written = w->char_count;\n\
             \x20\x20\x20\x20\x20\x20\x20\x20w->count_chars = prev_count;\n\
             \x20\x20\x20\x20\x20\x20\x20\x20w->char_count = prev_chars + (prev_count ? written : 0u);\n\
             \x20\x20\x20\x20\x20\x20\x20\x20if (width > written) { denim_rt_fmt_pad_spaces(w, width - written); }\n\
             \x20\x20\x20\x20} else {\n\
             \x20\x20\x20\x20\x20\x20\x20\x20denim_rt_fmt_writer mw = {0};\n\
             \x20\x20\x20\x20\x20\x20\x20\x20mw.measure_only = true;\n\
             \x20\x20\x20\x20\x20\x20\x20\x20mw.count_chars = true;\n\
             \x20\x20\x20\x20\x20\x20\x20\x20emit_fn(&mw, ctx);\n\
             \x20\x20\x20\x20\x20\x20\x20\x20if (width > mw.char_count) { denim_rt_fmt_pad_spaces(w, width - mw.char_count); }\n\
             \x20\x20\x20\x20\x20\x20\x20\x20emit_fn(w, ctx);\n\
             \x20\x20\x20\x20}\n\
             }\n",
        );
    }
    if has(StdRuntimeHelper::FmtStrPadded) {
        out.push_str(
            "static inline void denim_rt_fmt_emit_str(denim_rt_fmt_writer *w, const void *ctx) {\n\
             \x20\x20\x20\x20denim_rt_fmt_str(w, *(const denim_rt_str *)ctx);\n\
             }\n\
             static inline void denim_rt_fmt_str_padded(denim_rt_fmt_writer *w, denim_rt_str s, size_t width, bool left_align) {\n\
             \x20\x20\x20\x20denim_rt_fmt_padded(w, width, left_align, denim_rt_fmt_emit_str, &s);\n\
             }\n",
        );
    }
    if has(StdRuntimeHelper::FmtBoolPadded) {
        out.push_str(
            "static inline void denim_rt_fmt_emit_bool(denim_rt_fmt_writer *w, const void *ctx) {\n\
             \x20\x20\x20\x20denim_rt_fmt_bool(w, *(const bool *)ctx);\n\
             }\n\
             static inline void denim_rt_fmt_bool_padded(denim_rt_fmt_writer *w, bool v, size_t width, bool left_align) {\n\
             \x20\x20\x20\x20denim_rt_fmt_padded(w, width, left_align, denim_rt_fmt_emit_bool, &v);\n\
             }\n",
        );
    }
}

fn print_fmt_pad_zeros_helper(out: &mut String) {
    out.push_str(
        "static inline void denim_rt_fmt_pad_zeros(denim_rt_fmt_writer *w, size_t n) {\n\
         \x20\x20\x20\x20static const char zeros[] = \"0000000000000000\";\n\
         \x20\x20\x20\x20while (n > 0u) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20size_t chunk = n < 16u ? n : 16u;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20denim_rt_fmt_write_bytes(w, zeros, chunk);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20n -= chunk;\n\
         \x20\x20\x20\x20}\n\
         }\n",
    );
}

fn print_fmt_int_spec_helpers(out: &mut String, file: &CFile) {
    out.push_str(
        "static inline void denim_rt_fmt_int_spec(\n\
         \x20\x20\x20\x20denim_rt_fmt_writer *w,\n\
         \x20\x20\x20\x20bool neg,\n\
         \x20\x20\x20\x20uint64_t mag,\n\
         \x20\x20\x20\x20unsigned radix,\n\
         \x20\x20\x20\x20bool upper,\n\
         \x20\x20\x20\x20size_t width,\n\
         \x20\x20\x20\x20bool left_align,\n\
         \x20\x20\x20\x20bool zero_pad\n\
         ) {\n\
         \x20\x20\x20\x20static const char lower_hex[] = \"0123456789abcdef\";\n\
         \x20\x20\x20\x20static const char upper_hex[] = \"0123456789ABCDEF\";\n\
         \x20\x20\x20\x20const char *tbl = upper ? upper_hex : lower_hex;\n\
         \x20\x20\x20\x20char digits[64];\n\
         \x20\x20\x20\x20size_t dlen = 0u;\n\
         \x20\x20\x20\x20if (mag == 0u) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20digits[dlen++] = '0';\n\
         \x20\x20\x20\x20} else {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20uint64_t x = mag;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20while (x > 0u) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20digits[dlen++] = tbl[x % (uint64_t)radix];\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20x /= (uint64_t)radix;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20\x20\x20\x20\x20for (size_t i = 0u; i < dlen / 2u; i++) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20char tmp = digits[i];\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20digits[i] = digits[dlen - 1u - i];\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20digits[dlen - 1u - i] = tmp;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20size_t total = dlen + (neg ? 1u : 0u);\n\
         \x20\x20\x20\x20size_t pad = width > total ? width - total : 0u;\n\
         \x20\x20\x20\x20if (zero_pad) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (neg) { denim_rt_fmt_write_bytes(w, \"-\", 1u); }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (pad > 0u) { denim_rt_fmt_pad_zeros(w, pad); }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20denim_rt_fmt_write_bytes(w, digits, dlen);\n\
         \x20\x20\x20\x20} else {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (!left_align && pad > 0u) { denim_rt_fmt_pad_spaces(w, pad); }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (neg) { denim_rt_fmt_write_bytes(w, \"-\", 1u); }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20denim_rt_fmt_write_bytes(w, digits, dlen);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (left_align && pad > 0u) { denim_rt_fmt_pad_spaces(w, pad); }\n\
         \x20\x20\x20\x20}\n\
         }\n",
    );
    if file.std_helpers.contains(&StdRuntimeHelper::FmtI64Spec) {
        out.push_str(
            "static inline void denim_rt_fmt_i64_spec(\n\
             \x20\x20\x20\x20denim_rt_fmt_writer *w,\n\
             \x20\x20\x20\x20int64_t v,\n\
             \x20\x20\x20\x20unsigned radix,\n\
             \x20\x20\x20\x20bool upper,\n\
             \x20\x20\x20\x20size_t width,\n\
             \x20\x20\x20\x20bool left_align,\n\
             \x20\x20\x20\x20bool zero_pad\n\
             ) {\n\
             \x20\x20\x20\x20bool neg = v < 0;\n\
             \x20\x20\x20\x20uint64_t mag = neg ? ((uint64_t)0 - (uint64_t)v) : (uint64_t)v;\n\
             \x20\x20\x20\x20denim_rt_fmt_int_spec(w, neg, mag, radix, upper, width, left_align, zero_pad);\n\
             }\n",
        );
    }
    if file.std_helpers.contains(&StdRuntimeHelper::FmtU64Spec) {
        out.push_str(
            "static inline void denim_rt_fmt_u64_spec(\n\
             \x20\x20\x20\x20denim_rt_fmt_writer *w,\n\
             \x20\x20\x20\x20uint64_t v,\n\
             \x20\x20\x20\x20unsigned radix,\n\
             \x20\x20\x20\x20bool upper,\n\
             \x20\x20\x20\x20size_t width,\n\
             \x20\x20\x20\x20bool left_align,\n\
             \x20\x20\x20\x20bool zero_pad\n\
             ) {\n\
             \x20\x20\x20\x20denim_rt_fmt_int_spec(w, false, v, radix, upper, width, left_align, zero_pad);\n\
             }\n",
        );
    }
}

fn print_fmt_float_helpers(out: &mut String, file: &CFile) {
    out.push_str(
        "static inline void denim_rt_fmt_write_float_buf(\n\
         \x20\x20\x20\x20denim_rt_fmt_writer *w,\n\
         \x20\x20\x20\x20const char *buf,\n\
         \x20\x20\x20\x20size_t len,\n\
         \x20\x20\x20\x20bool is_special,\n\
         \x20\x20\x20\x20size_t width,\n\
         \x20\x20\x20\x20bool left_align,\n\
         \x20\x20\x20\x20bool zero_pad\n\
         ) {\n\
         \x20\x20\x20\x20size_t pad = width > len ? width - len : 0u;\n\
         \x20\x20\x20\x20if (zero_pad && !is_special && !left_align) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (len > 0u && buf[0] == '-') {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20denim_rt_fmt_write_bytes(w, \"-\", 1u);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (pad > 0u) { denim_rt_fmt_pad_zeros(w, pad); }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20denim_rt_fmt_write_bytes(w, buf + 1u, len - 1u);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20} else {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (pad > 0u) { denim_rt_fmt_pad_zeros(w, pad); }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20denim_rt_fmt_write_bytes(w, buf, len);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20} else {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (!left_align && pad > 0u) { denim_rt_fmt_pad_spaces(w, pad); }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20denim_rt_fmt_write_bytes(w, buf, len);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (left_align && pad > 0u) { denim_rt_fmt_pad_spaces(w, pad); }\n\
         \x20\x20\x20\x20}\n\
         }\n",
    );
    if file.std_helpers.contains(&StdRuntimeHelper::FloatPrintF64) {
        out.push_str(
            "static inline void denim_rt_fmt_f64(\n\
             \x20\x20\x20\x20denim_rt_fmt_writer *w,\n\
             \x20\x20\x20\x20double v,\n\
             \x20\x20\x20\x20size_t width,\n\
             \x20\x20\x20\x20bool left_align,\n\
             \x20\x20\x20\x20bool zero_pad\n\
             ) {\n\
             \x20\x20\x20\x20char buf[32];\n\
             \x20\x20\x20\x20bool is_special = false;\n\
             \x20\x20\x20\x20size_t len = denim_rt_ryu_f64_str(v, buf, &is_special);\n\
             \x20\x20\x20\x20denim_rt_fmt_write_float_buf(w, buf, len, is_special, width, left_align, zero_pad);\n\
             }\n",
        );
    }
    if file.std_helpers.contains(&StdRuntimeHelper::FloatPrintF32) {
        out.push_str(
            "static inline void denim_rt_fmt_f32(\n\
             \x20\x20\x20\x20denim_rt_fmt_writer *w,\n\
             \x20\x20\x20\x20float v,\n\
             \x20\x20\x20\x20size_t width,\n\
             \x20\x20\x20\x20bool left_align,\n\
             \x20\x20\x20\x20bool zero_pad\n\
             ) {\n\
             \x20\x20\x20\x20char buf[32];\n\
             \x20\x20\x20\x20bool is_special = false;\n\
             \x20\x20\x20\x20size_t len = denim_rt_ryu_f32_str(v, buf, &is_special);\n\
             \x20\x20\x20\x20denim_rt_fmt_write_float_buf(w, buf, len, is_special, width, left_align, zero_pad);\n\
             }\n",
        );
    }
    if file
        .std_helpers
        .contains(&StdRuntimeHelper::FloatPrintFixed)
    {
        out.push_str(
            "static inline void denim_rt_fmt_f64_fixed(\n\
             \x20\x20\x20\x20denim_rt_fmt_writer *w,\n\
             \x20\x20\x20\x20double v,\n\
             \x20\x20\x20\x20uint32_t prec,\n\
             \x20\x20\x20\x20size_t width,\n\
             \x20\x20\x20\x20bool left_align,\n\
             \x20\x20\x20\x20bool zero_pad\n\
             ) {\n\
             \x20\x20\x20\x20char buf[352];\n\
             \x20\x20\x20\x20bool is_special = false;\n\
             \x20\x20\x20\x20size_t len = denim_rt_f64_fixed_str(v, prec, buf, &is_special);\n\
             \x20\x20\x20\x20denim_rt_fmt_write_float_buf(w, buf, len, is_special, width, left_align, zero_pad);\n\
             }\n",
        );
    }
}

fn print_fmt_str_init_finish(out: &mut String) {
    out.push_str(
        "static inline denim_rt_fmt_writer denim_rt_fmt_writer_alloc(void *al, const char *file, int32_t line) {\n\
         \x20\x20\x20\x20denim_rt_fmt_writer w = {0};\n\
         \x20\x20\x20\x20w.alloc = al;\n\
         \x20\x20\x20\x20w.trap_file = file;\n\
         \x20\x20\x20\x20w.trap_line = line;\n\
         \x20\x20\x20\x20return w;\n\
         }\n\
         static inline denim_rt_str denim_rt_fmt_finish_str(denim_rt_fmt_writer *w) {\n\
         \x20\x20\x20\x20if (w->buf == NULL) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20return (denim_rt_str){ \"\", 0, NULL };\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20if (w->cap > w->len + 1) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20char *sb = (char *)denim_rt_a_realloc(w->alloc, w->buf, w->cap, w->len + 1);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (sb != NULL) { w->buf = sb; w->cap = w->len + 1; }\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20return (denim_rt_str){ w->buf, (intptr_t)w->len, w->alloc };\n\
         }\n",
    );
}
