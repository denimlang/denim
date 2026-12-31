/* The writer behind `{expr}` and `{expr=}`. */
#ifdef DENIM_USE_IO_BUF

typedef struct { char data[1024]; } denim_rt_io_buf;
#endif
#ifdef DENIM_USE_CB_TYPE

typedef bool (*denim_rt_fmt_cb_fn)(void *ctx, const char *s, size_t n);
#endif
#ifdef DENIM_USE_WRITER

typedef struct {
    bool to_fd;
#ifdef DENIM_USE_FIXED_FMT
    bool to_fixed;
#endif
#ifdef DENIM_USE_FMT_CB
    denim_rt_fmt_cb_fn cb;
    void *cb_ctx;
#endif
    bool is_print;
    int fd;
#ifdef DENIM_USE_SIM_STREAM
    intptr_t sim;
#endif
    char *sbuf;
    size_t slen;
    size_t scap;
    char *buf;
    size_t len;
    size_t cap;
    void *alloc;
    int err;
    intptr_t written;
    int col;
    bool measure_only;
#ifdef DENIM_USE_PADDED
    bool count_chars;
    size_t char_count;
#endif
    bool overflow;
    bool fallible;
    const char *trap_file;
    int32_t trap_line;
} denim_rt_fmt_writer;
#endif
#ifdef DENIM_USE_FMT_CB
static inline void denim_rt_fmt_cb_flush(denim_rt_fmt_writer *w) {
    if (w->cb == NULL || w->err != 0 || w->slen == 0) { return; }
    size_t len = w->slen;
    w->slen = 0;
    if (!w->cb(w->cb_ctx, w->sbuf, len)) { w->err = 1; }
}
static inline denim_rt_fmt_writer denim_rt_fmt_writer_cb(denim_rt_fmt_cb_fn cb, void *cb_ctx, char *sbuf, size_t scap) {
    denim_rt_fmt_writer w = {0};
    w.cb = cb;
    w.cb_ctx = cb_ctx;
    w.sbuf = sbuf;
    w.scap = scap;
    return w;
}
#endif
#ifdef DENIM_USE_FD_FMT
static inline _Noreturn void denim_rt_die_sigpipe(void) {
#if defined(DENIM_LINUX_SYSCALLS)
    denim_sys_sigpipe_raise();
#elif defined(_WIN32)
    extern _Noreturn void _exit(int);
    _exit(141);
#else
    extern void (*signal(int, void (*)(int)))(int);
    extern int raise(int);
    extern _Noreturn void _exit(int);
    (void)signal(13, (void (*)(int))0);
    (void)raise(13);
    _exit(141);
#endif
}
static inline void denim_rt_fmt_flush(denim_rt_fmt_writer *w) {
    if (!w->to_fd || w->err != 0 || w->slen == 0) { return; }
    intptr_t wrote = 0;
#ifdef DENIM_USE_SIM_STREAM
    int rc = w->sim != 0 ? denim_rt_sim_stream_write(w->sim, (const uint8_t *)w->sbuf, (intptr_t)w->slen, &wrote) : denim_rt_write_all(w->fd, w->sbuf, w->slen, &wrote);
#else
    int rc = denim_rt_write_all(w->fd, w->sbuf, w->slen, &wrote);
#endif
    if (rc != 0) {
        if (w->is_print && rc == 2) { denim_rt_die_sigpipe(); }
        w->err = rc;
    }
    w->written += wrote;
    w->slen = 0;
}
#endif
#ifdef DENIM_USE_STDOUT
static inline denim_rt_fmt_writer denim_rt_fmt_writer_stdout(char *sbuf, size_t scap) {
    denim_rt_fmt_writer w = {0};
    w.to_fd = true;
    w.is_print = true;
    w.fd = 1;
    w.sbuf = sbuf;
    w.scap = scap;
    return w;
}
#endif
#ifdef DENIM_USE_STDERR_WRITER
static inline denim_rt_fmt_writer denim_rt_fmt_writer_stderr(char *sbuf, size_t scap) {
    denim_rt_fmt_writer w = {0};
    w.to_fd = true;
    w.is_print = false;
    w.fd = 2;
    w.sbuf = sbuf;
    w.scap = scap;
    return w;
}
#endif
#ifdef DENIM_USE_MEASURE
static inline denim_rt_fmt_writer denim_rt_fmt_writer_measure(int start_col) {
    denim_rt_fmt_writer w = {0};
    w.col = start_col;
    w.measure_only = true;
    return w;
}
#endif
#ifdef DENIM_USE_FIXED_FMT
static inline denim_rt_fmt_writer denim_rt_fmt_writer_fixed(char *sbuf, size_t scap) {
    denim_rt_fmt_writer w = {0};
    w.to_fixed = true;
    w.sbuf = sbuf;
    w.scap = scap;
    if (sbuf != NULL && scap > 0u) { sbuf[0] = '\0'; }
    return w;
}
#endif
#ifdef DENIM_USE_PADDED
static inline size_t denim_rt_fmt_count_chars(const char *s, size_t n) {
    const unsigned char *p = (const unsigned char *)s;
    size_t i = 0u;
    size_t count = 0u;
    while (i < n) {
        unsigned char b0 = p[i];
        if (b0 < 0x80u) {
            i += 1u;
        } else if (b0 >= 0xC2u && b0 <= 0xDFu) {
            if (i + 1u < n && (p[i + 1u] & 0xC0u) == 0x80u) { i += 2u; } else { i += 1u; }
        } else if (b0 >= 0xE0u && b0 <= 0xEFu) {
            if (i + 2u < n && (p[i + 1u] & 0xC0u) == 0x80u && (p[i + 2u] & 0xC0u) == 0x80u
                && !(b0 == 0xE0u && p[i + 1u] < 0xA0u) && !(b0 == 0xEDu && p[i + 1u] > 0x9Fu)) {
                i += 3u;
            } else {
                i += 1u;
            }
        } else if (b0 >= 0xF0u && b0 <= 0xF4u) {
            if (i + 3u < n && (p[i + 1u] & 0xC0u) == 0x80u && (p[i + 2u] & 0xC0u) == 0x80u
                && (p[i + 3u] & 0xC0u) == 0x80u
                && !(b0 == 0xF0u && p[i + 1u] < 0x90u) && !(b0 == 0xF4u && p[i + 1u] > 0x8Fu)) {
                i += 4u;
            } else {
                i += 1u;
            }
        } else {
            i += 1u;
        }
        count += 1u;
    }
    return count;
}
#endif
#ifdef DENIM_USE_WRITE_BYTES
static inline void denim_rt_fmt_write_bytes(denim_rt_fmt_writer *w, const char *s, size_t n) {
    if (n == 0 || w->err != 0 || w->overflow) { return; }
#ifdef DENIM_USE_PADDED
    if (w->count_chars) {
        w->char_count += denim_rt_fmt_count_chars(s, n);
        if (w->measure_only) { return; }
    }
#endif
    for (size_t i = 0; i < n; i++) {
        if (s[i] == '\n') { w->col = 0; } else { w->col += 1; }
        if (w->measure_only && w->col > 80) { w->overflow = true; return; }
    }
    if (w->measure_only) { return; }
#ifdef DENIM_USE_FIXED_FMT
    if (w->to_fixed) {
        if (w->sbuf != NULL && w->scap > 1u && w->slen < w->scap - 1u) {
            size_t avail = (w->scap - 1u) - w->slen;
            size_t copy = n < avail ? n : avail;
            memcpy(w->sbuf + w->slen, s, copy);
            w->slen += copy;
            w->sbuf[w->slen] = '\0';
        }
        return;
    }
#endif
#ifdef DENIM_USE_FD_FMT
    if (w->to_fd) {
        if (w->sbuf != NULL && w->scap > 0) {
            if (n <= w->scap - w->slen) {
                memcpy(w->sbuf + w->slen, s, n);
                w->slen += n;
                return;
            }
            denim_rt_fmt_flush(w);
            if (w->err != 0) { return; }
            if (n < w->scap) {
                memcpy(w->sbuf, s, n);
                w->slen = n;
                return;
            }
        }
        intptr_t wrote = 0;
#ifdef DENIM_USE_SIM_STREAM
        int rc = w->sim != 0 ? denim_rt_sim_stream_write(w->sim, (const uint8_t *)s, (intptr_t)n, &wrote) : denim_rt_write_all(w->fd, s, n, &wrote);
#else
        int rc = denim_rt_write_all(w->fd, s, n, &wrote);
#endif
        if (rc != 0) {
            if (w->is_print && rc == 2) { denim_rt_die_sigpipe(); }
            w->err = rc;
        }
        w->written += wrote;
        return;
    }
#endif
#ifdef DENIM_USE_FMT_CB
    if (w->cb != NULL) {
        if (w->err != 0) { return; }
        if (w->sbuf != NULL && w->scap > 0) {
            if (n <= w->scap - w->slen) {
                memcpy(w->sbuf + w->slen, s, n);
                w->slen += n;
                return;
            }
            denim_rt_fmt_cb_flush(w);
            if (w->err != 0) { return; }
            if (n < w->scap) {
                memcpy(w->sbuf, s, n);
                w->slen = n;
                return;
            }
        }
        if (!w->cb(w->cb_ctx, s, n)) { w->err = 1; }
        return;
    }
#endif
#ifdef DENIM_USE_FMT_STR
    if (w->len + n + 1 > w->cap) {
        size_t need = w->len + n + 1;
        size_t new_cap = w->cap == 0 ? 32u : w->cap;
        while (new_cap < need) {
            if (new_cap > SIZE_MAX / 2u) { new_cap = need; break; }
            new_cap *= 2u;
        }
        char *nb = (char *)denim_rt_a_realloc(w->alloc, w->buf, w->cap, new_cap);
#ifdef DENIM_USE_OOM_TRAPS
        if (nb == NULL) {
            if (w->fallible) { w->err = 1; return; }
            denim_rt_trap(w->trap_file, w->trap_line, 0, "out of memory");
        }
#else
        if (nb == NULL) { w->err = 1; return; }
#endif
        w->buf = nb;
        w->cap = new_cap;
    }
    memcpy(w->buf + w->len, s, n);
    w->len += n;
    w->buf[w->len] = '\0';
#endif
}
#endif
#ifdef DENIM_USE_WRITE_BYTE
static inline void denim_rt_fmt_write_byte(denim_rt_fmt_writer *w, uint8_t b) {
    char c = (char)b;
    denim_rt_fmt_write_bytes(w, &c, 1u);
}
#endif
#ifdef DENIM_USE_CSTR
static inline void denim_rt_fmt_cstr(denim_rt_fmt_writer *w, const char *s) {
    denim_rt_fmt_write_bytes(w, s, denim_rt_strlen(s));
}
#endif
#ifdef DENIM_USE_STR
static inline void denim_rt_fmt_str(denim_rt_fmt_writer *w, denim_rt_str s) {
    if (s.len > 0 && s.data != NULL) {
        denim_rt_fmt_write_bytes(w, s.data, (size_t)s.len);
    }
}
#endif
#ifdef DENIM_USE_QUOTED
static inline void denim_rt_fmt_quoted(denim_rt_fmt_writer *w, denim_rt_str s) {
    denim_rt_fmt_write_bytes(w, "\"", 1);
    size_t n = (s.len > 0 && s.data != NULL) ? (size_t)s.len : 0;
    for (size_t i = 0; i < n; i++) {
        unsigned char c = (unsigned char)s.data[i];
        if (c == '\\') { denim_rt_fmt_write_bytes(w, "\\\\", 2); }
        else if (c == '"') { denim_rt_fmt_write_bytes(w, "\\\"", 2); }
        else if (c == '\n') { denim_rt_fmt_write_bytes(w, "\\n", 2); }
        else if (c == '\r') { denim_rt_fmt_write_bytes(w, "\\r", 2); }
        else if (c == '\t') { denim_rt_fmt_write_bytes(w, "\\t", 2); }
        else if (c == '\0') { denim_rt_fmt_write_bytes(w, "\\0", 2); }
        else if (c < 0x20 || c == 0x7f) {
            char esc[5];
            static const char hex[] = "0123456789abcdef";
            esc[0] = '\\'; esc[1] = 'x'; esc[2] = hex[c >> 4]; esc[3] = hex[c & 0xf]; esc[4] = '\0';
            denim_rt_fmt_write_bytes(w, esc, 4);
        } else {
            char ch = (char)c;
            denim_rt_fmt_write_bytes(w, &ch, 1);
        }
    }
    denim_rt_fmt_write_bytes(w, "\"", 1);
}
#endif
#ifdef DENIM_USE_I64
static inline void denim_rt_fmt_i64(denim_rt_fmt_writer *w, int64_t v) {
    char tmp[32];
    size_t n = denim_rt_fmt_i64_buf(tmp, v);
    denim_rt_fmt_write_bytes(w, tmp, n);
}
#endif
#ifdef DENIM_USE_U64
static inline void denim_rt_fmt_u64(denim_rt_fmt_writer *w, uint64_t v) {
    char tmp[32];
    size_t n = denim_rt_fmt_u64_buf(tmp, v);
    denim_rt_fmt_write_bytes(w, tmp, n);
}
#endif
#ifdef DENIM_USE_BOOL
static inline void denim_rt_fmt_bool(denim_rt_fmt_writer *w, bool v) {
    denim_rt_fmt_cstr(w, v ? "true" : "false");
}
#endif
#ifdef DENIM_USE_NL_INDENT
static inline void denim_rt_fmt_nl_indent(denim_rt_fmt_writer *w, int indent) {
    denim_rt_fmt_write_bytes(w, "\n", 1);
    for (int i = 0; i < indent; i++) {
        denim_rt_fmt_write_bytes(w, " ", 1);
    }
}
#endif
#ifdef DENIM_USE_PAD_SPACES
static inline void denim_rt_fmt_pad_spaces(denim_rt_fmt_writer *w, size_t n) {
    static const char spaces[] = "                ";
    while (n > 0u) {
        size_t chunk = n < 16u ? n : 16u;
        denim_rt_fmt_write_bytes(w, spaces, chunk);
        n -= chunk;
    }
}
#endif
#ifdef DENIM_USE_PADDED_EMIT
typedef void (*denim_rt_fmt_emit_fn)(denim_rt_fmt_writer *w, const void *ctx);
static inline void denim_rt_fmt_padded(
    denim_rt_fmt_writer *w,
    size_t width,
    bool left_align,
    denim_rt_fmt_emit_fn emit_fn,
    const void *ctx
) {
    if (width == 0u) { emit_fn(w, ctx); return; }
    if (left_align) {
        bool prev_count = w->count_chars;
        size_t prev_chars = w->char_count;
        w->count_chars = true;
        w->char_count = 0u;
        emit_fn(w, ctx);
        size_t written = w->char_count;
        w->count_chars = prev_count;
        w->char_count = prev_chars + (prev_count ? written : 0u);
        if (width > written) { denim_rt_fmt_pad_spaces(w, width - written); }
    } else {
        denim_rt_fmt_writer mw = {0};
        mw.measure_only = true;
        mw.count_chars = true;
        emit_fn(&mw, ctx);
        if (width > mw.char_count) { denim_rt_fmt_pad_spaces(w, width - mw.char_count); }
        emit_fn(w, ctx);
    }
}
#endif
#ifdef DENIM_USE_STR_PADDED
static inline void denim_rt_fmt_emit_str(denim_rt_fmt_writer *w, const void *ctx) {
    denim_rt_fmt_str(w, *(const denim_rt_str *)ctx);
}
static inline void denim_rt_fmt_str_padded(denim_rt_fmt_writer *w, denim_rt_str s, size_t width, bool left_align) {
    denim_rt_fmt_padded(w, width, left_align, denim_rt_fmt_emit_str, &s);
}
#endif
#ifdef DENIM_USE_BOOL_PADDED
static inline void denim_rt_fmt_emit_bool(denim_rt_fmt_writer *w, const void *ctx) {
    denim_rt_fmt_bool(w, *(const bool *)ctx);
}
static inline void denim_rt_fmt_bool_padded(denim_rt_fmt_writer *w, bool v, size_t width, bool left_align) {
    denim_rt_fmt_padded(w, width, left_align, denim_rt_fmt_emit_bool, &v);
}
#endif
#ifdef DENIM_USE_PAD_ZEROS
static inline void denim_rt_fmt_pad_zeros(denim_rt_fmt_writer *w, size_t n) {
    static const char zeros[] = "0000000000000000";
    while (n > 0u) {
        size_t chunk = n < 16u ? n : 16u;
        denim_rt_fmt_write_bytes(w, zeros, chunk);
        n -= chunk;
    }
}
#endif
#ifdef DENIM_USE_INT_SPEC
static inline void denim_rt_fmt_int_spec(
    denim_rt_fmt_writer *w,
    bool neg,
    uint64_t mag,
    unsigned radix,
    bool upper,
    size_t width,
    bool left_align,
    bool zero_pad
) {
    static const char lower_hex[] = "0123456789abcdef";
    static const char upper_hex[] = "0123456789ABCDEF";
    const char *tbl = upper ? upper_hex : lower_hex;
    char digits[64];
    size_t dlen = 0u;
    if (mag == 0u) {
        digits[dlen++] = '0';
    } else {
        uint64_t x = mag;
        while (x > 0u) {
            digits[dlen++] = tbl[x % (uint64_t)radix];
            x /= (uint64_t)radix;
        }
        for (size_t i = 0u; i < dlen / 2u; i++) {
            char tmp = digits[i];
            digits[i] = digits[dlen - 1u - i];
            digits[dlen - 1u - i] = tmp;
        }
    }
    size_t total = dlen + (neg ? 1u : 0u);
    size_t pad = width > total ? width - total : 0u;
    if (zero_pad) {
        if (neg) { denim_rt_fmt_write_bytes(w, "-", 1u); }
        if (pad > 0u) { denim_rt_fmt_pad_zeros(w, pad); }
        denim_rt_fmt_write_bytes(w, digits, dlen);
    } else {
        if (!left_align && pad > 0u) { denim_rt_fmt_pad_spaces(w, pad); }
        if (neg) { denim_rt_fmt_write_bytes(w, "-", 1u); }
        denim_rt_fmt_write_bytes(w, digits, dlen);
        if (left_align && pad > 0u) { denim_rt_fmt_pad_spaces(w, pad); }
    }
}
#endif
#ifdef DENIM_USE_I64_SPEC
static inline void denim_rt_fmt_i64_spec(
    denim_rt_fmt_writer *w,
    int64_t v,
    unsigned radix,
    bool upper,
    size_t width,
    bool left_align,
    bool zero_pad
) {
    bool neg = v < 0;
    uint64_t mag = neg ? ((uint64_t)0 - (uint64_t)v) : (uint64_t)v;
    denim_rt_fmt_int_spec(w, neg, mag, radix, upper, width, left_align, zero_pad);
}
#endif
#ifdef DENIM_USE_U64_SPEC
static inline void denim_rt_fmt_u64_spec(
    denim_rt_fmt_writer *w,
    uint64_t v,
    unsigned radix,
    bool upper,
    size_t width,
    bool left_align,
    bool zero_pad
) {
    denim_rt_fmt_int_spec(w, false, v, radix, upper, width, left_align, zero_pad);
}
#endif
#ifdef DENIM_USE_FLOAT_BUF
static inline void denim_rt_fmt_write_float_buf(
    denim_rt_fmt_writer *w,
    const char *buf,
    size_t len,
    bool is_special,
    size_t width,
    bool left_align,
    bool zero_pad
) {
    size_t pad = width > len ? width - len : 0u;
    if (zero_pad && !is_special && !left_align) {
        if (len > 0u && buf[0] == '-') {
            denim_rt_fmt_write_bytes(w, "-", 1u);
            if (pad > 0u) { denim_rt_fmt_pad_zeros(w, pad); }
            denim_rt_fmt_write_bytes(w, buf + 1u, len - 1u);
        } else {
            if (pad > 0u) { denim_rt_fmt_pad_zeros(w, pad); }
            denim_rt_fmt_write_bytes(w, buf, len);
        }
    } else {
        if (!left_align && pad > 0u) { denim_rt_fmt_pad_spaces(w, pad); }
        denim_rt_fmt_write_bytes(w, buf, len);
        if (left_align && pad > 0u) { denim_rt_fmt_pad_spaces(w, pad); }
    }
}
#endif
#ifdef DENIM_USE_F64
static inline void denim_rt_fmt_f64(
    denim_rt_fmt_writer *w,
    double v,
    size_t width,
    bool left_align,
    bool zero_pad
) {
    char buf[32];
    bool is_special = false;
    size_t len = denim_rt_ryu_f64_str(v, buf, &is_special);
    denim_rt_fmt_write_float_buf(w, buf, len, is_special, width, left_align, zero_pad);
}
#endif
#ifdef DENIM_USE_F32
static inline void denim_rt_fmt_f32(
    denim_rt_fmt_writer *w,
    float v,
    size_t width,
    bool left_align,
    bool zero_pad
) {
    char buf[32];
    bool is_special = false;
    size_t len = denim_rt_ryu_f32_str(v, buf, &is_special);
    denim_rt_fmt_write_float_buf(w, buf, len, is_special, width, left_align, zero_pad);
}
#endif
#ifdef DENIM_USE_F64_FIXED
static inline void denim_rt_fmt_f64_fixed(
    denim_rt_fmt_writer *w,
    double v,
    uint32_t prec,
    size_t width,
    bool left_align,
    bool zero_pad
) {
    char buf[352];
    bool is_special = false;
    size_t len = denim_rt_f64_fixed_str(v, prec, buf, &is_special);
    denim_rt_fmt_write_float_buf(w, buf, len, is_special, width, left_align, zero_pad);
}
#endif
#ifdef DENIM_USE_STR_INIT_FINISH
static inline denim_rt_fmt_writer denim_rt_fmt_writer_alloc(void *al, const char *file, int32_t line) {
    denim_rt_fmt_writer w = {0};
    w.alloc = al;
    w.trap_file = file;
    w.trap_line = line;
    return w;
}
static inline denim_rt_str denim_rt_fmt_finish_str(denim_rt_fmt_writer *w) {
    if (w->buf == NULL) {
        return (denim_rt_str){ "", 0, NULL };
    }
    if (w->cap > w->len + 1) {
        char *sb = (char *)denim_rt_a_realloc(w->alloc, w->buf, w->cap, w->len + 1);
        if (sb != NULL) { w->buf = sb; w->cap = w->len + 1; }
    }
    return (denim_rt_str){ w->buf, (intptr_t)w->len, w->alloc };
}
#endif
