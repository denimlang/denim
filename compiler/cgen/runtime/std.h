/* Capabilities and `std.{io,os,fs,sim}`, after `denim_rt_str` and the user types. */
#ifdef DENIM_USE_CAP_VTABLES

typedef struct {
    denim_rt_str name;
    bool is_dir;
} denim_rt_dir_entry;
struct denim_rt_fs_vtable {
    void (*drop)(void *ctx);
    bool (*exists)(void *ctx, denim_rt_str path);
    bool (*is_dir)(void *ctx, denim_rt_str path);
    int (*stat)(void *ctx, denim_rt_str path, uint8_t *out_kind, int64_t *out_size, uint32_t *out_mode, int64_t *out_mtime_ns);
    int (*read)(void *ctx, denim_rt_str path, denim_rt_str *out_data);
    int (*write)(void *ctx, denim_rt_str path, denim_rt_str data);
    int (*open_file)(void *ctx, denim_rt_str path, int mode, intptr_t *out_fd, intptr_t *out_sim);
    int (*open_dir)(void *ctx, denim_rt_str path, intptr_t *out_handle);
    int (*link)(void *ctx, denim_rt_str target, denim_rt_str at);
    int (*read_link)(void *ctx, denim_rt_str path, denim_rt_str *out_target);
    int (*set_mode)(void *ctx, denim_rt_str path, uint32_t mode);
    int (*set_len)(void *ctx, denim_rt_str path, int64_t len);
    denim_rt_str (*temp_dir)(void *ctx);
};
struct denim_rt_vars_vtable { void (*drop)(void *ctx); };
struct denim_rt_net_vtable { void (*drop)(void *ctx); };
struct denim_rt_proc_vtable { void (*drop)(void *ctx); };
struct denim_rt_clock_vtable { void (*drop)(void *ctx); };
struct denim_rt_random_vtable { void (*drop)(void *ctx); };
#endif
#ifdef DENIM_USE_FS_DIR_TYPE
typedef struct {
    denim_rt_dir_entry *items;
    size_t len;
    size_t idx;
} denim_rt_fs_dir;
#endif
#ifdef DENIM_USE_DIR_ENTRY_SORT
static int denim_rt_dir_entry_cmp(const denim_rt_dir_entry *ea, const denim_rt_dir_entry *eb) {
    const unsigned char *sa = (const unsigned char *)(ea->name.data != NULL ? ea->name.data : "");
    const unsigned char *sb = (const unsigned char *)(eb->name.data != NULL ? eb->name.data : "");
    while (*sa != 0 && *sa == *sb) { sa++; sb++; }
    return (int)*sa - (int)*sb;
}
static void denim_rt_dir_sift_down(denim_rt_dir_entry *a, size_t start, size_t end) {
    size_t root = start;
    while (root * 2 + 1 < end) {
        size_t child = root * 2 + 1;
        if (child + 1 < end && denim_rt_dir_entry_cmp(&a[child], &a[child + 1]) < 0) {
            child += 1;
        }
        if (denim_rt_dir_entry_cmp(&a[root], &a[child]) >= 0) { break; }
        denim_rt_dir_entry tmp = a[root];
        a[root] = a[child];
        a[child] = tmp;
        root = child;
    }
}
static void denim_rt_sort_dir_entries(denim_rt_dir_entry *a, size_t n) {
    if (n < 2) { return; }
    for (size_t i = n / 2; i > 0; i--) {
        denim_rt_dir_sift_down(a, i - 1, n);
    }
    for (size_t end = n - 1; end > 0; end--) {
        denim_rt_dir_entry tmp = a[0];
        a[0] = a[end];
        a[end] = tmp;
        denim_rt_dir_sift_down(a, 0, end);
    }
}
#endif
#ifdef DENIM_USE_CTX_INIT
static const denim_rt_fs_vtable denim_rt_os_fs_vt = { 0 };
static const denim_rt_vars_vtable denim_rt_os_vars_vt = { NULL };
static const denim_rt_net_vtable denim_rt_os_net_vt = { NULL };
static const denim_rt_proc_vtable denim_rt_os_proc_vt = { NULL };
static const denim_rt_clock_vtable denim_rt_os_clock_vt = { NULL };
static const denim_rt_random_vtable denim_rt_os_random_vt = { NULL };
static inline void denim_rt_ctx_init(void) {
    denim_rt_ctx.fs = (denim_rt_cap_Fs){ NULL, &denim_rt_os_fs_vt };
    denim_rt_ctx.net = (denim_rt_cap_Net){ NULL, &denim_rt_os_net_vt };
    denim_rt_ctx.proc = (denim_rt_cap_Proc){ NULL, &denim_rt_os_proc_vt };
    denim_rt_ctx.vars = (denim_rt_cap_Vars){ NULL, &denim_rt_os_vars_vt };
    denim_rt_ctx.clock = (denim_rt_cap_Clock){ NULL, &denim_rt_os_clock_vt };
    denim_rt_ctx.random = (denim_rt_cap_Random){ NULL, &denim_rt_os_random_vt };
    denim_rt_ctx.alloc = (denim_rt_cap_Alloc){ &denim_rt_heap_hdr, &denim_rt_heap_vt };
}
static inline void denim_rt_ctx_cleanup(void) {
}
#endif
#ifdef DENIM_USE_SIM_DISK

typedef struct {
    denim_rt_str *paths;
    denim_rt_str *vals;
    uint8_t *kinds;
    uint32_t *modes;
    int64_t *mtimes_ns;
    int64_t next_mtime_ns;
    size_t len;
    size_t cap;
} denim_rt_sim_fs_state;
#endif
#ifdef DENIM_USE_SIM_DISK_RW
static char *denim_rt_sim_dup(denim_rt_str s) {
    size_t n = s.len > 0 ? (size_t)s.len : 0;
    char *p = (char *)malloc(n + 1);
    if (p == NULL) { return NULL; }
    if (n > 0 && s.data != NULL) { memcpy(p, s.data, n); }
    p[n] = '\0';
    return p;
}
static bool denim_rt_sim_str_eq(denim_rt_str a, denim_rt_str b) {
    if (a.len != b.len) { return false; }
    if (a.len <= 0) { return true; }
    return memcmp(a.data, b.data, (size_t)a.len) == 0;
}
static int denim_rt_sim_find_raw(denim_rt_sim_fs_state *st, denim_rt_str path) {
    if (st == NULL) { return -1; }
    for (size_t i = 0; i < st->len; i++) {
        if (denim_rt_sim_str_eq(st->paths[i], path)) { return (int)i; }
    }
    const char *q = path.data != NULL ? path.data : "";
    size_t qlen = path.len > 0 ? (size_t)path.len : 0;
    if (qlen >= 2 && q[0] == '.' && q[1] == '/') { q += 2; qlen -= 2; }
    for (size_t i = 0; i < st->len; i++) {
        const char *p = st->paths[i].data != NULL ? st->paths[i].data : "";
        size_t plen = st->paths[i].len > 0 ? (size_t)st->paths[i].len : 0;
        if (plen >= 2 && p[0] == '.' && p[1] == '/') { p += 2; plen -= 2; }
        if (plen == qlen && (qlen == 0 || memcmp(p, q, qlen) == 0)) { return (int)i; }
    }
    return -1;
}
static int denim_rt_sim_resolve_idx(denim_rt_sim_fs_state *st, denim_rt_str path, bool follow) {
    int idx = denim_rt_sim_find_raw(st, path);
    if (!follow || idx < 0) { return idx; }
    for (int hop = 0; hop < 16 && idx >= 0 && st->kinds[idx] == 3; hop++) {
        denim_rt_str tgt = st->vals[idx];
        int next = denim_rt_sim_find_raw(st, tgt);
        if (next < 0 && tgt.len > 0 && tgt.data != NULL && tgt.data[0] != '/') {
            const char *lp = st->paths[idx].data;
            size_t lplen = st->paths[idx].len > 0 ? (size_t)st->paths[idx].len : 0;
            size_t slash = 0;
            for (size_t k = 0; k < lplen; k++) { if (lp[k] == '/') { slash = k + 1; } }
            if (slash > 0) {
                size_t jlen = slash + (size_t)tgt.len;
                char *jbuf = (char *)malloc(jlen + 1);
                if (jbuf != NULL) {
                    memcpy(jbuf, lp, slash);
                    memcpy(jbuf + slash, tgt.data, (size_t)tgt.len);
                    jbuf[jlen] = '\0';
                    next = denim_rt_sim_find_raw(st, (denim_rt_str){ jbuf, (intptr_t)jlen, NULL });
                    free(jbuf);
                }
            }
        }
        idx = next;
    }
    if (idx >= 0 && st->kinds[idx] == 3) { return -1; }
    return idx;
}
static int denim_rt_sim_append(denim_rt_sim_fs_state *st, denim_rt_str path, denim_rt_str val, uint8_t kind, uint32_t mode) {
    if (st->len == st->cap) {
        size_t ncap = st->cap == 0 ? 4 : st->cap * 2;
        denim_rt_str *np = (denim_rt_str *)realloc(st->paths, ncap * sizeof(denim_rt_str));
        if (np != NULL) { st->paths = np; }
        denim_rt_str *nv = (denim_rt_str *)realloc(st->vals, ncap * sizeof(denim_rt_str));
        if (nv != NULL) { st->vals = nv; }
        uint8_t *nk = (uint8_t *)realloc(st->kinds, ncap * sizeof(uint8_t));
        if (nk != NULL) { st->kinds = nk; }
        uint32_t *nm = (uint32_t *)realloc(st->modes, ncap * sizeof(uint32_t));
        if (nm != NULL) { st->modes = nm; }
        int64_t *nt = (int64_t *)realloc(st->mtimes_ns, ncap * sizeof(int64_t));
        if (nt != NULL) { st->mtimes_ns = nt; }
        if (np == NULL || nv == NULL || nk == NULL || nm == NULL || nt == NULL) { return 3; }
        st->cap = ncap;
    }
    char *kp = denim_rt_sim_dup(path);
    char *vp = denim_rt_sim_dup(val);
    if (kp == NULL || vp == NULL) { free(kp); free(vp); return 3; }
    st->paths[st->len] = (denim_rt_str){ kp, path.len, NULL };
    st->vals[st->len] = (denim_rt_str){ vp, val.len, NULL };
    st->kinds[st->len] = kind;
    st->modes[st->len] = mode & 07777u;
    st->next_mtime_ns += 1;
    st->mtimes_ns[st->len] = st->next_mtime_ns;
    st->len += 1;
    return 0;
}
static int denim_rt_sim_fs_write(void *ctx, denim_rt_str path, denim_rt_str data) {
    denim_rt_sim_fs_state *st = (denim_rt_sim_fs_state *)ctx;
    if (st == NULL) { return 3; }
    int idx = denim_rt_sim_resolve_idx(st, path, true);
    if (idx >= 0) {
        char *nv = denim_rt_sim_dup(data);
        if (nv == NULL) { return 3; }
        free((void *)(uintptr_t)st->vals[idx].data);
        st->vals[idx] = (denim_rt_str){ nv, data.len, NULL };
        st->next_mtime_ns += 1;
        st->mtimes_ns[idx] = st->next_mtime_ns;
        return 0;
    }
    return denim_rt_sim_append(st, path, data, 1, 0644u);
}
#endif
#ifdef DENIM_USE_SIM_DISK_NEW
static inline intptr_t denim_rt_sim_disk_new(void) {
    return (intptr_t)calloc(1, sizeof(denim_rt_sim_fs_state));
}
#endif
#ifdef DENIM_USE_SIM_DISK_ADD
static inline intptr_t denim_rt_sim_disk_add(intptr_t handle, denim_rt_str path, denim_rt_str content) {
    denim_rt_sim_fs_state *st = (denim_rt_sim_fs_state *)handle;
    if (st == NULL) { st = (denim_rt_sim_fs_state *)calloc(1, sizeof(denim_rt_sim_fs_state)); }
    if (st != NULL) { (void)denim_rt_sim_fs_write(st, path, content); }
    return (intptr_t)st;
}
#endif
#ifdef DENIM_USE_SIM_DISK_FS
#ifdef DENIM_USE_SIM_STAT
static int denim_rt_sim_fs_stat(void *ctx, denim_rt_str path, uint8_t *out_kind, int64_t *out_size, uint32_t *out_mode, int64_t *out_mtime_ns) {
    denim_rt_sim_fs_state *st = (denim_rt_sim_fs_state *)ctx;
    if (st == NULL || st->len == 0) { return 1; }
    int idx = denim_rt_sim_find_raw(st, path);
    if (idx >= 0) {
        size_t i = (size_t)idx;
        *out_kind = st->kinds[i];
        *out_size = st->vals[i].len > 0 ? (int64_t)st->vals[i].len : 0;
        *out_mode = st->modes[i];
        *out_mtime_ns = st->mtimes_ns[i];
        return 0;
    }
    const char *q = path.data != NULL ? path.data : "";
    size_t qlen = path.len > 0 ? (size_t)path.len : 0;
    while (qlen > 1 && q[qlen - 1] == '/') { qlen -= 1; }
    bool is_root = (qlen == 0 || (qlen == 1 && q[0] == '.'));
    bool is_slash = (qlen == 1 && q[0] == '/');
    if (!is_root && !is_slash && qlen >= 2 && q[0] == '.' && q[1] == '/') { q += 2; qlen -= 2; }
    for (size_t i = 0; i < st->len; i++) {
        const char *p = st->paths[i].data != NULL ? st->paths[i].data : "";
        size_t plen = st->paths[i].len > 0 ? (size_t)st->paths[i].len : 0;
        if (!is_slash && plen >= 2 && p[0] == '.' && p[1] == '/') { p += 2; plen -= 2; }
        if (is_root) {
            if (plen > 0 && p[0] != '/') { *out_kind = 2; *out_size = 0; *out_mode = 0755u; *out_mtime_ns = 0; return 0; }
        } else if (is_slash) {
            if (plen > 1 && p[0] == '/') { *out_kind = 2; *out_size = 0; *out_mode = 0755u; *out_mtime_ns = 0; return 0; }
        } else if (plen > qlen + 1 && memcmp(p, q, qlen) == 0 && p[qlen] == '/') {
            *out_kind = 2; *out_size = 0; *out_mode = 0755u; *out_mtime_ns = 0; return 0;
        }
    }
    return 1;
}
#ifdef DENIM_USE_FS_EXISTS
static bool denim_rt_sim_fs_exists(void *ctx, denim_rt_str path) {
    uint8_t kind = 0;
    int64_t sz = 0;
    uint32_t mode = 0;
    int64_t mtime_ns = 0;
    return denim_rt_sim_fs_stat(ctx, path, &kind, &sz, &mode, &mtime_ns) == 0;
}
#endif
#ifdef DENIM_USE_FS_IS_DIR
static bool denim_rt_sim_fs_is_dir(void *ctx, denim_rt_str path) {
    if (path.len <= 0) { return false; }
    uint8_t kind = 0;
    int64_t sz = 0;
    uint32_t mode = 0;
    int64_t mtime_ns = 0;
    return denim_rt_sim_fs_stat(ctx, path, &kind, &sz, &mode, &mtime_ns) == 0 && kind == 2;
}
#endif
#endif
#ifdef DENIM_USE_FS_DIR
static int denim_rt_sim_fs_collect_dir(denim_rt_sim_fs_state *st, denim_rt_str path, void *al, denim_rt_dir_entry **out_items, size_t *out_count) {
    if (st == NULL || st->len == 0) { return 1; }
    const char *q = path.data != NULL ? path.data : "";
    size_t qlen = path.len > 0 ? (size_t)path.len : 0;
    while (qlen > 1 && q[qlen - 1] == '/') { qlen -= 1; }
    bool is_root = (qlen == 0 || (qlen == 1 && q[0] == '.'));
    bool is_slash = (qlen == 1 && q[0] == '/');
    if (!is_root && !is_slash && qlen >= 2 && q[0] == '.' && q[1] == '/') { q += 2; qlen -= 2; }
    denim_rt_dir_entry *items = NULL;
    size_t count = 0, cap = 0;
    for (size_t i = 0; i < st->len; i++) {
        const char *p = st->paths[i].data != NULL ? st->paths[i].data : "";
        size_t plen = st->paths[i].len > 0 ? (size_t)st->paths[i].len : 0;
        if (!is_slash && plen >= 2 && p[0] == '.' && p[1] == '/') { p += 2; plen -= 2; }
        const char *rem = NULL;
        size_t rlen = 0;
        if (is_root) {
            if (plen > 0 && p[0] != '/') { rem = p; rlen = plen; }
        } else if (is_slash) {
            if (plen > 1 && p[0] == '/') { rem = p + 1; rlen = plen - 1; }
        } else if (plen > qlen + 1 && memcmp(p, q, qlen) == 0 && p[qlen] == '/') {
            rem = p + qlen + 1; rlen = plen - qlen - 1;
        }
        if (rem == NULL || rlen == 0) { continue; }
        size_t nlen = rlen;
        bool is_dir = false;
        for (size_t k = 0; k < rlen; k++) {
            if (rem[k] == '/') { nlen = k; is_dir = true; break; }
        }
        if (nlen == 0) { continue; }
        bool dup = false;
        for (size_t j = 0; j < count; j++) {
            if ((size_t)items[j].name.len == nlen && memcmp(items[j].name.data, rem, nlen) == 0) {
                items[j].is_dir = items[j].is_dir || is_dir; dup = true; break;
            }
        }
        if (dup) { continue; }
        if (count == cap) {
            size_t ncap = cap == 0 ? 8 : cap * 2;
            denim_rt_dir_entry *ni = (denim_rt_dir_entry *)realloc(items, ncap * sizeof(denim_rt_dir_entry));
            if (ni == NULL) {
                for (size_t j = 0; j < count; j++) {
                    if (al != NULL) { denim_rt_a_free(al, (void *)(uintptr_t)items[j].name.data, (size_t)items[j].name.len + 1); }
                    else { free((void *)(uintptr_t)items[j].name.data); }
                }
                free(items); return 3;
            }
            items = ni; cap = ncap;
        }
        char *nbuf = al != NULL ? (char *)denim_rt_a_alloc(al, nlen + 1) : (char *)malloc(nlen + 1);
        if (nbuf == NULL) {
            for (size_t j = 0; j < count; j++) {
                if (al != NULL) { denim_rt_a_free(al, (void *)(uintptr_t)items[j].name.data, (size_t)items[j].name.len + 1); }
                else { free((void *)(uintptr_t)items[j].name.data); }
            }
            free(items); return 3;
        }
        memcpy(nbuf, rem, nlen);
        nbuf[nlen] = '\0';
        items[count].name = (denim_rt_str){ nbuf, (intptr_t)nlen, al };
        items[count].is_dir = is_dir;
        count += 1;
    }
    if (count == 0) { free(items); return 1; }
    if (count > 1) { denim_rt_sort_dir_entries(items, count); }
    *out_items = items;
    *out_count = count;
    return 0;
}
#endif
#ifdef DENIM_USE_FS_OPEN
typedef struct {
    denim_rt_sim_fs_state *st;
    denim_rt_str path;
    size_t pos;
    int mode;
} denim_rt_sim_stream;
static int denim_rt_sim_find_idx(denim_rt_sim_fs_state *st, denim_rt_str path) {
    if (st == NULL) { return -1; }
    for (size_t i = 0; i < st->len; i++) {
        if (denim_rt_sim_str_eq(st->paths[i], path)) { return (int)i; }
    }
    return -1;
}
static int denim_rt_sim_fs_open(void *ctx, denim_rt_str path, int mode, intptr_t *out_fd, intptr_t *out_sim) {
    denim_rt_sim_fs_state *st = (denim_rt_sim_fs_state *)ctx;
    if (st == NULL) { return mode == 0 ? 1 : 3; }
    int idx = denim_rt_sim_find_idx(st, path);
    if (mode == 0) {
        if (idx < 0) { return 1; }
    } else if (mode == 1) {
        denim_rt_str empty = { "", 0, NULL };
        int rc = denim_rt_sim_fs_write(st, path, empty);
        if (rc != 0) { return rc; }
    } else if (idx < 0) {
        denim_rt_str empty = { "", 0, NULL };
        int rc = denim_rt_sim_fs_write(st, path, empty);
        if (rc != 0) { return rc; }
    }
    idx = denim_rt_sim_find_idx(st, path);
    if (idx < 0) { return 3; }
    denim_rt_sim_stream *sf = (denim_rt_sim_stream *)calloc(1, sizeof(denim_rt_sim_stream));
    if (sf == NULL) { return 3; }
    char *pdup = denim_rt_sim_dup(path);
    if (pdup == NULL) { free(sf); return 3; }
    sf->st = st;
    sf->path = (denim_rt_str){ pdup, path.len, NULL };
    sf->mode = mode;
    sf->pos = mode == 2 ? (size_t)st->vals[idx].len : 0;
    *out_fd = -1;
    *out_sim = (intptr_t)sf;
    return 0;
}
#ifdef DENIM_USE_STREAM_READ
static inline int denim_rt_sim_stream_read(intptr_t sim, uint8_t *buf, intptr_t len, intptr_t *out_n) {
    denim_rt_sim_stream *sf = (denim_rt_sim_stream *)sim;
    if (sf == NULL) { return 2; }
    if (sf->mode != 0) { return 3; }
    if (len <= 0 || buf == NULL) { *out_n = 0; return 0; }
    int idx = denim_rt_sim_find_idx(sf->st, sf->path);
    if (idx < 0) { return 1; }
    denim_rt_str v = sf->st->vals[idx];
    size_t vlen = v.len > 0 ? (size_t)v.len : 0;
    if (sf->pos >= vlen) { *out_n = 0; return 0; }
    size_t rem = vlen - sf->pos;
    size_t take = (size_t)len < rem ? (size_t)len : rem;
    memcpy(buf, v.data + sf->pos, take);
    sf->pos += take;
    *out_n = (intptr_t)take;
    return 0;
}
#endif
#ifdef DENIM_USE_STREAM_WRITE
static inline int denim_rt_sim_stream_write(intptr_t sim, const uint8_t *data, intptr_t len, intptr_t *out_n) {
    denim_rt_sim_stream *sf = (denim_rt_sim_stream *)sim;
    if (sf == NULL) { return 2; }
    if (sf->mode == 0) { return 3; }
    int idx = denim_rt_sim_find_idx(sf->st, sf->path);
    if (idx < 0) { return 1; }
    size_t n = (len > 0 && data != NULL) ? (size_t)len : 0;
    size_t cur_len = sf->st->vals[idx].len > 0 ? (size_t)sf->st->vals[idx].len : 0;
    if (sf->mode == 2) { sf->pos = cur_len; }
    size_t new_len = sf->pos + n > cur_len ? sf->pos + n : cur_len;
    char *nb = (char *)malloc(new_len + 1);
    if (nb == NULL) { return 1; }
    if (cur_len > 0 && sf->st->vals[idx].data != NULL) { memcpy(nb, sf->st->vals[idx].data, cur_len); }
    if (n > 0) { memcpy(nb + sf->pos, data, n); }
    nb[new_len] = '\0';
    free((void *)(uintptr_t)sf->st->vals[idx].data);
    sf->st->vals[idx] = (denim_rt_str){ nb, (intptr_t)new_len, NULL };
    sf->pos += n;
    if (out_n != NULL) { *out_n = (intptr_t)n; }
    return 0;
}
#endif
#ifdef DENIM_USE_STREAM_CLOSE_ANY
static inline int denim_rt_sim_stream_close(intptr_t sim) {
    denim_rt_sim_stream *sf = (denim_rt_sim_stream *)sim;
    if (sf == NULL) { return 2; }
    free((void *)(uintptr_t)sf->path.data);
    free(sf);
    return 0;
}
#endif
#endif
#ifdef DENIM_USE_FS_DIR
static int denim_rt_sim_fs_dir_open(void *ctx, denim_rt_str path, intptr_t *out_handle) {
    denim_rt_dir_entry *items = NULL;
    size_t count = 0;
    int rc = denim_rt_sim_fs_collect_dir((denim_rt_sim_fs_state *)ctx, path, NULL, &items, &count);
    if (rc != 0) { return rc; }
    denim_rt_fs_dir *d = (denim_rt_fs_dir *)calloc(1, sizeof(denim_rt_fs_dir));
    if (d == NULL) {
        for (size_t i = 0; i < count; i++) { free((void *)(uintptr_t)items[i].name.data); }
        free(items); return 3;
    }
    d->items = items;
    d->len = count;
    *out_handle = (intptr_t)d;
    return 0;
}
#endif
#ifdef DENIM_USE_FS_LINK
static int denim_rt_sim_fs_link(void *ctx, denim_rt_str target, denim_rt_str at) {
    denim_rt_sim_fs_state *st = (denim_rt_sim_fs_state *)ctx;
    if (st == NULL) { return 3; }
    if (denim_rt_sim_find_raw(st, at) >= 0) { return 4; }
    return denim_rt_sim_append(st, at, target, 3, 0777u);
}
#endif
#ifdef DENIM_USE_FS_READ_LINK
static int denim_rt_sim_fs_read_link(void *ctx, denim_rt_str path, denim_rt_str *out_target) {
    denim_rt_sim_fs_state *st = (denim_rt_sim_fs_state *)ctx;
    if (st == NULL) { return 1; }
    int idx = denim_rt_sim_find_raw(st, path);
    if (idx < 0) { return 1; }
    if (st->kinds[idx] != 3) { return 3; }
    denim_rt_str v = st->vals[idx];
    size_t n = v.len > 0 ? (size_t)v.len : 0;
    void *al = denim_rt_cur_alloc();
    char *buf = (char *)denim_rt_a_alloc(al, n + 1);
    if (buf == NULL) { return 3; }
    if (n > 0 && v.data != NULL) { memcpy(buf, v.data, n); }
    buf[n] = '\0';
    *out_target = (denim_rt_str){ buf, v.len, al };
    return 0;
}
#endif
#ifdef DENIM_USE_FS_SET_MODE
static int denim_rt_sim_fs_set_mode(void *ctx, denim_rt_str path, uint32_t mode) {
    denim_rt_sim_fs_state *st = (denim_rt_sim_fs_state *)ctx;
    if (st == NULL) { return 1; }
    int idx = denim_rt_sim_resolve_idx(st, path, true);
    if (idx < 0) { return 1; }
    st->modes[idx] = mode & 07777u;
    return 0;
}
#endif
#ifdef DENIM_USE_FS_SET_LEN
static int denim_rt_sim_fs_set_len(void *ctx, denim_rt_str path, int64_t len) {
    if (len < 0) { return 3; }
    denim_rt_sim_fs_state *st = (denim_rt_sim_fs_state *)ctx;
    if (st == NULL) { return 1; }
    int idx = denim_rt_sim_resolve_idx(st, path, true);
    if (idx < 0) { return 1; }
    if (st->kinds[idx] != 1) { return 3; }
    size_t n = (size_t)len;
    char *buf = (char *)calloc(n + 1, 1);
    if (buf == NULL) { return 3; }
    size_t old_n = st->vals[idx].len > 0 ? (size_t)st->vals[idx].len : 0;
    size_t copy_n = old_n < n ? old_n : n;
    if (copy_n > 0 && st->vals[idx].data != NULL) { memcpy(buf, st->vals[idx].data, copy_n); }
    free((void *)(uintptr_t)st->vals[idx].data);
    st->vals[idx] = (denim_rt_str){ buf, (intptr_t)n, NULL };
    st->next_mtime_ns += 1;
    st->mtimes_ns[idx] = st->next_mtime_ns;
    return 0;
}
#endif
#ifdef DENIM_USE_FS_TEMP_DIR
static denim_rt_str denim_rt_sim_fs_temp_dir(void *ctx) {
    (void)ctx;
    return (denim_rt_str){ "/tmp", 4, NULL };
}
#endif
static int denim_rt_sim_fs_read(void *ctx, denim_rt_str path, denim_rt_str *out_data) {
    denim_rt_sim_fs_state *st = (denim_rt_sim_fs_state *)ctx;
    if (st == NULL) { return 1; }
    int idx = denim_rt_sim_resolve_idx(st, path, true);
    if (idx < 0 || st->kinds[idx] != 1) { return 1; }
    denim_rt_str v = st->vals[idx];
    size_t n = v.len > 0 ? (size_t)v.len : 0;
    void *al = denim_rt_cur_alloc();
    char *buf = (char *)denim_rt_a_alloc(al, n + 1);
    if (buf == NULL) { return 3; }
    if (n > 0 && v.data != NULL) { memcpy(buf, v.data, n); }
    buf[n] = '\0';
    *out_data = (denim_rt_str){ buf, v.len, al };
    return 0;
}
static const denim_rt_fs_vtable denim_rt_sim_fs_vt = {
    NULL,
#ifdef DENIM_USE_FS_EXISTS
    denim_rt_sim_fs_exists,
#else
    NULL,
#endif
#ifdef DENIM_USE_FS_IS_DIR
    denim_rt_sim_fs_is_dir,
#else
    NULL,
#endif
#ifdef DENIM_USE_SIM_STAT
    denim_rt_sim_fs_stat,
#else
    NULL,
#endif
    denim_rt_sim_fs_read,
    denim_rt_sim_fs_write,
#ifdef DENIM_USE_FS_OPEN
    denim_rt_sim_fs_open,
#else
    NULL,
#endif
#ifdef DENIM_USE_FS_DIR
    denim_rt_sim_fs_dir_open,
#else
    NULL,
#endif
#ifdef DENIM_USE_FS_LINK
    denim_rt_sim_fs_link,
#else
    NULL,
#endif
#ifdef DENIM_USE_FS_READ_LINK
    denim_rt_sim_fs_read_link,
#else
    NULL,
#endif
#ifdef DENIM_USE_FS_SET_MODE
    denim_rt_sim_fs_set_mode,
#else
    NULL,
#endif
#ifdef DENIM_USE_FS_SET_LEN
    denim_rt_sim_fs_set_len,
#else
    NULL,
#endif
#ifdef DENIM_USE_FS_TEMP_DIR
    denim_rt_sim_fs_temp_dir,
#else
    NULL,
#endif
};
static inline denim_rt_cap_Fs denim_rt_sim_disk_fs(intptr_t handle) {
    return (denim_rt_cap_Fs){ (void *)handle, &denim_rt_sim_fs_vt };
}
#endif
#ifdef DENIM_USE_SIM_DISK_DROP
static inline void denim_rt_sim_disk_drop(intptr_t handle) {
    denim_rt_sim_fs_state *st = (denim_rt_sim_fs_state *)handle;
    if (st == NULL) { return; }
    for (size_t i = 0; i < st->len; i++) {
        free((void *)(uintptr_t)st->paths[i].data);
        free((void *)(uintptr_t)st->vals[i].data);
    }
    free(st->paths);
    free(st->vals);
    free(st->kinds);
    free(st->modes);
    free(st->mtimes_ns);
    free(st);
}
#endif
#ifdef DENIM_USE_IGNORE_SIGPIPE

static inline void denim_rt_ignore_sigpipe(void) {
#if defined(DENIM_LINUX_SYSCALLS)
    denim_sys_sigpipe_ignore();
#elif !defined(_WIN32)
    extern void (*signal(int, void (*)(int)))(int);
    (void)signal(13, (void (*)(int))1);
#endif
}
#endif
#ifdef DENIM_USE_WRITE_ALL
#if defined(_WIN32)
static inline int denim_rt_write_all(int fd, const void *buf, size_t n, intptr_t *out_n) {
    HANDLE file = GetStdHandle(fd == 2 ? STD_ERROR_HANDLE : STD_OUTPUT_HANDLE);
    const uint8_t *p = (const uint8_t *)buf;
    size_t total = 0;
    while (total < n) {
        size_t left = n - total;
        DWORD ask = left < 0x40000000u ? (DWORD)left : 0x40000000u;
        DWORD wrote = 0;
        int ok = dwin_write(file, p + total, ask, &wrote);
        if (!ok || wrote == 0) {
            DWORD why = ok ? 0 : GetLastError();
            if (out_n != NULL) { *out_n = (intptr_t)total; }
            return why == ERROR_BROKEN_PIPE || why == ERROR_NO_DATA ? 2 : 1;
        }
        total += wrote;
    }
    if (out_n != NULL) { *out_n = (intptr_t)total; }
    return 0;
}
#elif defined(DENIM_LINUX_SYSCALLS)
static inline int denim_rt_write_all(int fd, const void *buf, size_t n, intptr_t *out_n) {
    const uint8_t *p = (const uint8_t *)buf;
    size_t total = 0;
    while (total < n) {
        intptr_t w = denim_sys_write(fd, p + total, n - total);
        if (w > 0) {
            total += (size_t)w;
        } else if (w == -4) {
            continue;
        } else {
            if (out_n != NULL) { *out_n = (intptr_t)total; }
            return w == -32 ? 2 : 1;
        }
    }
    if (out_n != NULL) { *out_n = (intptr_t)total; }
    return 0;
}
#else
static inline int denim_rt_write_all(int fd, const void *buf, size_t n, intptr_t *out_n) {
    extern intptr_t write(int, const void *, size_t);
#if defined(__APPLE__)
    extern int *__error(void);
#define DENIM_RT_ERRNO (*__error())
#else
    extern int *__errno_location(void);
#define DENIM_RT_ERRNO (*__errno_location())
#endif
    const uint8_t *p = (const uint8_t *)buf;
    size_t total = 0;
    while (total < n) {
        intptr_t w = write(fd, p + total, n - total);
        if (w > 0) {
            total += (size_t)w;
        } else if (w < 0 && DENIM_RT_ERRNO == 4) {
            continue;
        } else {
            int err = DENIM_RT_ERRNO;
            if (out_n != NULL) { *out_n = (intptr_t)total; }
            return err == 32 ? 2 : 1;
        }
    }
#undef DENIM_RT_ERRNO
    if (out_n != NULL) { *out_n = (intptr_t)total; }
    return 0;
}
#endif
#endif
#ifdef DENIM_USE_STREAM_WRITE
static inline int denim_rt_stream_write_raw(intptr_t fd, intptr_t sim, const uint8_t *data, intptr_t len, intptr_t *out_n) {
#ifdef DENIM_USE_SIM_STREAM
    (void)fd;
    return denim_rt_sim_stream_write(sim, data, len, out_n);
#else
    (void)fd; (void)sim; (void)data; (void)len; (void)out_n;
    return 2;
#endif
}
#endif
#ifdef DENIM_USE_STREAM_READ
static inline int denim_rt_stream_read_raw(intptr_t fd, intptr_t sim, uint8_t *buf, intptr_t len, intptr_t *out_n) {
#ifdef DENIM_USE_SIM_STREAM
    (void)fd;
    return denim_rt_sim_stream_read(sim, buf, len, out_n);
#else
    (void)fd; (void)sim; (void)buf; (void)len; (void)out_n;
    return 2;
#endif
}
#endif
#ifdef DENIM_USE_STREAM_CLOSE_ANY
static inline int denim_rt_stream_close_raw(intptr_t fd, bool owned, intptr_t sim) {
#ifdef DENIM_USE_SIM_STREAM
    if (sim != 0) { return denim_rt_sim_stream_close(sim); }
#else
    (void)sim;
#endif
    if (fd < 0) { return 2; }
    if (owned) {
#if defined(_WIN32)
        extern int _close(int);
        return _close((int)fd) == 0 ? 0 : 1;
#elif defined(DENIM_LINUX_SYSCALLS)
        return denim_sys_close((int)fd) == 0 ? 0 : 1;
#else
        extern int close(int);
        return close((int)fd) == 0 ? 0 : 1;
#endif
    }
    return 0;
}
#endif
#ifdef DENIM_USE_STREAM_DROP
static inline void denim_rt_stream_drop_raw(intptr_t fd, bool owned, intptr_t sim) {
    (void)denim_rt_stream_close_raw(fd, owned, sim);
}
#endif
#ifdef DENIM_USE_ARGV

static denim_rt_str *denim_rt_argv_buf = NULL;
static intptr_t denim_rt_argv_len = 0;
static inline void denim_rt_argv_init(int argc, char **argv) {
    if (argc <= 0 || argv == NULL) { denim_rt_argv_buf = NULL; denim_rt_argv_len = 0; return; }
    denim_rt_argv_buf = (denim_rt_str *)malloc((size_t)argc * sizeof(denim_rt_str));
    if (denim_rt_argv_buf == NULL) { denim_rt_argv_len = 0; return; }
    denim_rt_argv_len = (intptr_t)argc;
    for (int i = 0; i < argc; i++) {
        const char *s = argv[i] != NULL ? argv[i] : "";
        denim_rt_argv_buf[i] = (denim_rt_str){ s, (intptr_t)denim_rt_strlen(s), NULL };
    }
    /* `denim run` starts the program from its cache; this is the name it would have after `denim build`. */
    const char *run_argv0 = denim_rt_getenv("DENIM_RUN_ARGV0");
    if (run_argv0 != NULL) { denim_rt_argv_buf[0] = (denim_rt_str){ run_argv0, (intptr_t)denim_rt_strlen(run_argv0), NULL }; }
}
static inline void denim_rt_argv_cleanup(void) {
    free(denim_rt_argv_buf);
    denim_rt_argv_buf = NULL;
    denim_rt_argv_len = 0;
}
#endif
#ifdef DENIM_USE_OS_EXIT

static _Noreturn void denim_rt_os_exit(intptr_t code) {
#if defined(DENIM_LINUX_SYSCALLS)
    denim_sys_exit((int)code);
#else
    extern _Noreturn void exit(int);
    exit((int)code);
#endif
}
#endif
#ifdef DENIM_USE_FS_EXISTS

static inline bool denim_rt_fs_exists_raw(denim_rt_str path) {
    if (denim_rt_ctx.fs.vt->exists == NULL) { return false; }
    return denim_rt_ctx.fs.vt->exists(denim_rt_ctx.fs.ctx, path);
}
#endif
#ifdef DENIM_USE_FS_IS_DIR

static inline bool denim_rt_fs_is_dir_raw(denim_rt_str path) {
    if (denim_rt_ctx.fs.vt->is_dir == NULL) { return false; }
    return denim_rt_ctx.fs.vt->is_dir(denim_rt_ctx.fs.ctx, path);
}
#endif
#ifdef DENIM_USE_FS_STAT

static inline int denim_rt_fs_stat_raw(denim_rt_str path, uint8_t *out_kind, int64_t *out_size, uint32_t *out_mode, int64_t *out_mtime_ns) {
    if (denim_rt_ctx.fs.vt->stat == NULL) { return 3; }
    return denim_rt_ctx.fs.vt->stat(denim_rt_ctx.fs.ctx, path, out_kind, out_size, out_mode, out_mtime_ns);
}
#endif
#ifdef DENIM_USE_FS_READ

static inline int denim_rt_fs_read_raw(denim_rt_str path, denim_rt_str *out_data) {
    return denim_rt_ctx.fs.vt->read(denim_rt_ctx.fs.ctx, path, out_data);
}
#endif
#ifdef DENIM_USE_FS_WRITE

static inline int denim_rt_fs_write_raw(denim_rt_str path, denim_rt_str data) {
    return denim_rt_ctx.fs.vt->write(denim_rt_ctx.fs.ctx, path, data);
}
#endif
#ifdef DENIM_USE_FS_OPEN

static inline int denim_rt_fs_open_raw(denim_rt_str path, int mode, intptr_t fd, intptr_t *out_fd, intptr_t *out_sim) {
    if (denim_rt_ctx.fs.vt->open_file == NULL) { *out_fd = fd; *out_sim = 0; return 0; }
    return denim_rt_ctx.fs.vt->open_file(denim_rt_ctx.fs.ctx, path, mode, out_fd, out_sim);
}
#endif
#ifdef DENIM_USE_FS_DIR

static inline int denim_rt_fs_dir_open_raw(denim_rt_str path, intptr_t *out_handle) {
    if (denim_rt_ctx.fs.vt->open_dir == NULL) { return 3; }
    return denim_rt_ctx.fs.vt->open_dir(denim_rt_ctx.fs.ctx, path, out_handle);
}
static inline bool denim_rt_fs_dir_next_raw(intptr_t handle, denim_rt_dir_entry *out_ent) {
    denim_rt_fs_dir *d = (denim_rt_fs_dir *)handle;
    if (d == NULL || d->idx >= d->len) { return false; }
    void *al = denim_rt_cur_alloc();
    denim_rt_dir_entry src = d->items[d->idx++];
    size_t nlen = src.name.len > 0 ? (size_t)src.name.len : 0;
    char *nbuf = (char *)denim_rt_a_alloc(al, nlen + 1);
    if (nbuf == NULL) { return false; }
    if (nlen > 0 && src.name.data != NULL) { memcpy(nbuf, src.name.data, nlen); }
    nbuf[nlen] = '\0';
    out_ent->name = (denim_rt_str){ nbuf, (intptr_t)nlen, al };
    out_ent->is_dir = src.is_dir;
    return true;
}
static inline void denim_rt_fs_dir_drop_raw(intptr_t handle) {
    denim_rt_fs_dir *d = (denim_rt_fs_dir *)handle;
    if (d == NULL) { return; }
    for (size_t i = 0; i < d->len; i++) {
        free((void *)(uintptr_t)d->items[i].name.data);
    }
    free(d->items);
    free(d);
}
#endif
#ifdef DENIM_USE_FS_LINK

static inline int denim_rt_fs_link_raw(denim_rt_str target, denim_rt_str at) {
    if (denim_rt_ctx.fs.vt->link == NULL) { return 3; }
    return denim_rt_ctx.fs.vt->link(denim_rt_ctx.fs.ctx, target, at);
}
#endif
#ifdef DENIM_USE_FS_READ_LINK

static inline int denim_rt_fs_read_link_raw(denim_rt_str path, denim_rt_str *out_target) {
    if (denim_rt_ctx.fs.vt->read_link == NULL) { return 3; }
    return denim_rt_ctx.fs.vt->read_link(denim_rt_ctx.fs.ctx, path, out_target);
}
#endif
#ifdef DENIM_USE_FS_SET_MODE

static inline int denim_rt_fs_set_mode_raw(denim_rt_str path, uint32_t mode) {
    if (denim_rt_ctx.fs.vt->set_mode == NULL) { return 3; }
    return denim_rt_ctx.fs.vt->set_mode(denim_rt_ctx.fs.ctx, path, mode);
}
#endif
#ifdef DENIM_USE_FS_SET_LEN

static inline int denim_rt_fs_set_len_raw(denim_rt_str path, int64_t len) {
    if (denim_rt_ctx.fs.vt->set_len == NULL) { return 3; }
    return denim_rt_ctx.fs.vt->set_len(denim_rt_ctx.fs.ctx, path, len);
}
#endif
#ifdef DENIM_USE_FS_TEMP_DIR

static inline denim_rt_str denim_rt_fs_temp_dir_raw(void) {
    if (denim_rt_ctx.fs.vt->temp_dir == NULL) { return (denim_rt_str){ "", 0, NULL }; }
    return denim_rt_ctx.fs.vt->temp_dir(denim_rt_ctx.fs.ctx);
}
#endif
