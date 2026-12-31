/* The allocator header every allocation goes through. */
#ifdef DENIM_USE_LEAK_COUNTERS

#ifdef DENIM_CHECK_LEAKS
static int64_t denim_rt_live_allocs = 0;
__attribute__((unused)) static void denim_rt_report_leaks(int64_t n) {
    char buf[24];
    denim_rt_stderr_write("leak: ", 6);
    denim_rt_stderr_write(buf, denim_rt_fmt_i64_buf(buf, n));
    denim_rt_stderr_write(" allocations still live\n", 24);
}
#endif

static inline void *denim_rt_alloc(size_t n) {
    void *p = malloc(n == 0 ? 1 : n);
#ifdef DENIM_CHECK_LEAKS
    if (p != NULL) { denim_rt_live_allocs += 1; }
#endif
    return p;
}

static inline void *denim_rt_realloc(void *p, size_t n) {
    void *q = realloc(p, n == 0 ? 1 : n);
#ifdef DENIM_CHECK_LEAKS
    if (p == NULL && q != NULL) { denim_rt_live_allocs += 1; }
#endif
    return q;
}

static inline void denim_rt_free(void *p) {
    if (p != NULL) {
#ifdef DENIM_CHECK_LEAKS
        denim_rt_live_allocs -= 1;
#endif
        free(p);
    }
}
#endif
#ifdef DENIM_USE_STATIC_STR_HDR_ONLY

static char denim_rt_static_str_hdr = 0;
#endif
#ifdef DENIM_USE_ALLOC_CORE

typedef struct denim_rt_alloc_hdr denim_rt_alloc_hdr;
typedef struct denim_rt_alloc_vtable denim_rt_alloc_vtable;
struct denim_rt_alloc_vtable {
    void (*drop)(void *ctx);
    void *(*alloc)(denim_rt_alloc_hdr *a, size_t size, size_t align);
    void *(*realloc)(denim_rt_alloc_hdr *a, void *ptr, size_t old_size, size_t new_size, size_t align);
    void (*free)(denim_rt_alloc_hdr *a, void *ptr, size_t old_size, size_t align);
};
struct denim_rt_alloc_hdr {
    const denim_rt_alloc_vtable *vt;
};
typedef union { long long i; double d; void *p; } denim_rt_widest;
#define DENIM_RT_ALIGN _Alignof(denim_rt_widest)
static void *denim_rt_heap_alloc(denim_rt_alloc_hdr *a, size_t size, size_t align) {
    (void)a;
    if (align <= DENIM_RT_ALIGN) { return denim_rt_alloc(size); }
    if ((align & (align - 1u)) != 0u || size > SIZE_MAX - align - sizeof(void *)) { return NULL; }
    unsigned char *raw = (unsigned char *)denim_rt_alloc(size + align + sizeof(void *));
    if (raw == NULL) { return NULL; }
    uintptr_t at = ((uintptr_t)raw + sizeof(void *) + align - 1u) & ~(uintptr_t)(align - 1u);
    unsigned char *p = raw + (at - (uintptr_t)raw);
    memcpy(p - sizeof(void *), &raw, sizeof(void *));
    return p;
}
static void denim_rt_heap_free(denim_rt_alloc_hdr *a, void *ptr, size_t old_size, size_t align) {
    (void)a; (void)old_size;
    if (align > DENIM_RT_ALIGN && ptr != NULL) { memcpy(&ptr, (unsigned char *)ptr - sizeof(void *), sizeof(void *)); }
    denim_rt_free(ptr);
}
static void *denim_rt_heap_realloc(denim_rt_alloc_hdr *a, void *ptr, size_t old_size, size_t new_size, size_t align) {
    if (align <= DENIM_RT_ALIGN) { return denim_rt_realloc(ptr, new_size); }
    void *np = denim_rt_heap_alloc(a, new_size, align);
    if (np != NULL && ptr != NULL) {
        size_t cp = old_size < new_size ? old_size : new_size;
        if (cp > 0) { memcpy(np, ptr, cp); }
        denim_rt_heap_free(a, ptr, old_size, align);
    }
    return np;
}
static const denim_rt_alloc_vtable denim_rt_heap_vt = {
    NULL, denim_rt_heap_alloc, denim_rt_heap_realloc, denim_rt_heap_free
};
static denim_rt_alloc_hdr denim_rt_heap_hdr = { &denim_rt_heap_vt };
#endif
#ifdef DENIM_USE_STATIC_STR
static void denim_rt_static_str_free(denim_rt_alloc_hdr *a, void *ptr, size_t old_size, size_t align) {
    (void)a; (void)ptr; (void)old_size; (void)align;
}
static const denim_rt_alloc_vtable denim_rt_static_str_vt = {
    NULL, NULL, NULL, denim_rt_static_str_free
};
static denim_rt_alloc_hdr denim_rt_static_str_hdr = { &denim_rt_static_str_vt };
#endif
#ifdef DENIM_USE_A_ALLOC
__attribute__((unused)) static inline void *denim_rt_a_alloc(void *alloc, size_t size) {
    denim_rt_alloc_hdr *a = alloc != NULL ? (denim_rt_alloc_hdr *)alloc : &denim_rt_heap_hdr;
    return a->vt->alloc(a, size, DENIM_RT_ALIGN);
}
#endif
#ifdef DENIM_USE_A_REALLOC
static inline void *denim_rt_a_realloc(void *alloc, void *ptr, size_t old_size, size_t new_size) {
    denim_rt_alloc_hdr *a = alloc != NULL ? (denim_rt_alloc_hdr *)alloc : &denim_rt_heap_hdr;
    return a->vt->realloc(a, ptr, old_size, new_size, DENIM_RT_ALIGN);
}
#endif
#ifdef DENIM_USE_A_FREE
__attribute__((unused)) static inline void denim_rt_a_free(void *alloc, void *ptr, size_t old_size) {
    if (ptr == NULL) { return; }
    denim_rt_alloc_hdr *a = alloc != NULL ? (denim_rt_alloc_hdr *)alloc : &denim_rt_heap_hdr;
    a->vt->free(a, ptr, old_size, DENIM_RT_ALIGN);
}
#endif
