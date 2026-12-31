/* `std.mem`, after the context. */
#ifdef DENIM_USE_CUR_ALLOC_CTX

__attribute__((unused)) static inline void *denim_rt_cur_alloc(void) {
    return denim_rt_ctx.alloc.ctx != NULL ? denim_rt_ctx.alloc.ctx : (void *)&denim_rt_heap_hdr;
}
#endif
#ifdef DENIM_USE_CUR_ALLOC_HEAP

__attribute__((unused)) static inline void *denim_rt_cur_alloc(void) {
    return (void *)&denim_rt_heap_hdr;
}
#endif
#ifdef DENIM_USE_MEM_HEAP
static inline denim_rt_cap_Alloc denim_rt_mem_heap(void) {
    return (denim_rt_cap_Alloc){ &denim_rt_heap_hdr, &denim_rt_heap_vt };
}
#endif
#ifdef DENIM_USE_ALLOC_NONE
static void *denim_rt_none_alloc(denim_rt_alloc_hdr *a, size_t size, size_t align) {
    (void)a; (void)size; (void)align; return NULL;
}
static void *denim_rt_none_realloc(denim_rt_alloc_hdr *a, void *ptr, size_t old_size, size_t new_size, size_t align) {
    (void)a; (void)ptr; (void)old_size; (void)new_size; (void)align; return NULL;
}
static void denim_rt_none_free(denim_rt_alloc_hdr *a, void *ptr, size_t old_size, size_t align) {
    (void)a; (void)ptr; (void)old_size; (void)align;
}
static const denim_rt_alloc_vtable denim_rt_none_vt = {
    NULL, denim_rt_none_alloc, denim_rt_none_realloc, denim_rt_none_free
};
static denim_rt_alloc_hdr denim_rt_none_hdr = { &denim_rt_none_vt };
static inline denim_rt_cap_Alloc denim_rt_alloc_none(void) {
    return (denim_rt_cap_Alloc){ &denim_rt_none_hdr, &denim_rt_none_vt };
}
#endif
#ifdef DENIM_USE_ALLOC_FROM_NOTHING
static inline denim_rt_cap_Alloc denim_rt_alloc_from(uint8_t *hdr) {
    (void)hdr; return denim_rt_alloc_none();
}
#endif
#ifdef DENIM_USE_ALLOC_FROM
_Static_assert(offsetof(denim_rt_user_alloc_header, f_vt) == 0, "AllocHeader.vt must be at offset 0");
_Static_assert(sizeof(((const denim_rt_user_alloc_header *)0)->f_vt) == sizeof(const denim_rt_alloc_vtable *), "AllocHeader.vt size");
static void *denim_rt_denim_alloc_fn(denim_rt_alloc_hdr *a, size_t size, size_t align) {
    if (a == NULL) { return NULL; }
    size_t n = size == 0 ? 1u : size;
    if (n > (size_t)INTPTR_MAX) { return NULL; }
    denim_rt_user_alloc_header *h = (denim_rt_user_alloc_header *)a;
    if (h->f_busy) { denim_rt_trap("std.mem", 0, 0, "allocator re-entered while busy"); }
    h->f_busy = true;
    void *res = (void *)h->f_alloc_fn.fn(h->f_alloc_fn.env, (uint8_t *)h, (intptr_t)n, (intptr_t)align);
    h->f_busy = false;
    return res;
}
static void *denim_rt_denim_realloc_fn(denim_rt_alloc_hdr *a, void *ptr, size_t old_size, size_t new_size, size_t align) {
    if (a == NULL) { return NULL; }
    if (ptr == NULL || old_size == 0) { return denim_rt_denim_alloc_fn(a, new_size, align); }
    size_t new_n = new_size == 0 ? 1u : new_size;
    if (old_size > (size_t)INTPTR_MAX || new_n > (size_t)INTPTR_MAX) { return NULL; }
    denim_rt_user_alloc_header *h = (denim_rt_user_alloc_header *)a;
    if (h->f_busy) { denim_rt_trap("std.mem", 0, 0, "allocator re-entered while busy"); }
    h->f_busy = true;
    void *res = (void *)h->f_resize_fn.fn(h->f_resize_fn.env, (uint8_t *)h, (uint8_t *)ptr, (intptr_t)old_size, (intptr_t)new_n, (intptr_t)align);
    h->f_busy = false;
    return res;
}
static void denim_rt_denim_free_fn(denim_rt_alloc_hdr *a, void *ptr, size_t old_size, size_t align) {
    if (a == NULL || ptr == NULL) { return; }
    size_t old_n = old_size == 0 ? 1u : old_size;
    if (old_n > (size_t)INTPTR_MAX) { return; }
    denim_rt_user_alloc_header *h = (denim_rt_user_alloc_header *)a;
    if (h->f_busy) { denim_rt_trap("std.mem", 0, 0, "allocator re-entered while busy"); }
    h->f_busy = true;
    h->f_free_fn.fn(h->f_free_fn.env, (uint8_t *)h, (uint8_t *)ptr, (intptr_t)old_n, (intptr_t)align);
    h->f_busy = false;
}
static const denim_rt_alloc_vtable denim_rt_denim_alloc_vt = {
    NULL, denim_rt_denim_alloc_fn, denim_rt_denim_realloc_fn, denim_rt_denim_free_fn
};
static inline denim_rt_cap_Alloc denim_rt_alloc_from(uint8_t *hdr) {
    if (hdr == NULL) { return denim_rt_alloc_none(); }
    denim_rt_alloc_hdr *h = (denim_rt_alloc_hdr *)hdr;
    h->vt = &denim_rt_denim_alloc_vt;
    return (denim_rt_cap_Alloc){ h, &denim_rt_denim_alloc_vt };
}
#endif
#ifdef DENIM_USE_ALLOC_THROUGH
static inline uint8_t *denim_rt_alloc_through(denim_rt_cap_Alloc alloc, intptr_t op, uint8_t *ptr, intptr_t old_len, intptr_t new_len, intptr_t align) {
    denim_rt_alloc_hdr *a = alloc.ctx != NULL ? (denim_rt_alloc_hdr *)alloc.ctx : &denim_rt_heap_hdr;
    size_t al = align > 0 ? (size_t)align : 1u;
    if (op == 0) {
        if (new_len < 0 || (al & (al - 1u)) != 0u) { return NULL; }
        return (uint8_t *)a->vt->alloc(a, (size_t)new_len, al);
    }
    if (op == 1) {
        if (old_len < 0 || new_len < 0 || (al & (al - 1u)) != 0u) { return NULL; }
        return (uint8_t *)a->vt->realloc(a, (void *)ptr, (size_t)old_len, (size_t)new_len, al);
    }
    if (op == 2) {
        if (old_len >= 0 && ptr != NULL) { a->vt->free(a, (void *)ptr, (size_t)old_len, al); }
        return NULL;
    }
    if (op == 3) {
        denim_rt_trap("std.mem", 0, 0, "allocator state accessed while busy");
    }
    if (op == 4) {
        denim_rt_trap("std.mem", 0, 0, "out of memory");
    }
    return NULL;
}
#endif
#ifdef DENIM_USE_ALLOC_CURRENT
static inline denim_rt_cap_Alloc denim_rt_alloc_current(void) {
    denim_rt_alloc_hdr *a = (denim_rt_alloc_hdr *)denim_rt_cur_alloc();
    return (denim_rt_cap_Alloc){ a, a->vt };
}
#endif
#ifdef DENIM_USE_STR_DROP
static inline void denim_rt_str_drop(denim_rt_str *s) {
    if (s->alloc != NULL && s->data != NULL) {
        denim_rt_a_free(s->alloc, (void *)(uintptr_t)s->data, (size_t)s->len + 1u);
        s->data = NULL; s->len = 0; s->alloc = NULL;
    }
}
#endif
#ifdef DENIM_USE_STR_CLONE
static inline bool denim_rt_str_try_clone_in(denim_rt_str src, void *alloc, denim_rt_str *out) {
    void *a = alloc != NULL ? alloc : denim_rt_cur_alloc();
    size_t n = src.len > 0 ? (size_t)src.len : 0u;
    char *buf = (char *)denim_rt_a_alloc(a, n + 1u);
    if (buf == NULL) { return false; }
    if (n > 0 && src.data != NULL) { memcpy(buf, src.data, n); }
    buf[n] = '\0';
    *out = (denim_rt_str){ buf, src.len, a };
    return true;
}
#endif
