//! ISO C11 allocator runtime helpers for `std.mem` (`heap`, `Arena`, `FixedBuf`, `Limit`, `Alloc.none`).

use crate::c_ast::{CFile, StdRuntimeHelper};

/// Returns whether this C file needs the allocator header/dispatch helpers (`denim_rt_a_*`).
pub(super) fn needs_alloc_runtime(file: &CFile) -> bool {
    file.needs_alloc_fn || file.needs_realloc_fn || file.needs_free_fn || file.needs_cap_context
}

/// Prints `denim_rt_alloc_hdr` and `denim_rt_alloc_vtable` forward declarations before cap structs.
pub(super) fn print_alloc_core_decls(out: &mut String, file: &CFile) {
    if !needs_alloc_runtime(file) {
        if file.needs_static_str_alloc {
            out.push_str("\nstatic char denim_rt_static_str_hdr = 0;\n");
        }
        return;
    }
    out.push_str(
        "\ntypedef struct denim_rt_alloc_hdr denim_rt_alloc_hdr;\n\
         typedef struct denim_rt_alloc_vtable denim_rt_alloc_vtable;\n\
         struct denim_rt_alloc_vtable {\n\
         \x20\x20\x20\x20void (*drop)(void *ctx);\n\
         \x20\x20\x20\x20void *(*alloc)(denim_rt_alloc_hdr *a, size_t size);\n\
         \x20\x20\x20\x20void *(*realloc)(denim_rt_alloc_hdr *a, void *ptr, size_t old_size, size_t new_size);\n\
         \x20\x20\x20\x20void (*free)(denim_rt_alloc_hdr *a, void *ptr, size_t old_size);\n\
         };\n\
         struct denim_rt_alloc_hdr {\n\
         \x20\x20\x20\x20const denim_rt_alloc_vtable *vt;\n\
         };\n\
         static void *denim_rt_heap_alloc(denim_rt_alloc_hdr *a, size_t size) {\n\
         \x20\x20\x20\x20(void)a;\n\
         \x20\x20\x20\x20return denim_rt_alloc(size);\n\
         }\n\
         static void *denim_rt_heap_realloc(denim_rt_alloc_hdr *a, void *ptr, size_t old_size, size_t new_size) {\n\
         \x20\x20\x20\x20(void)a; (void)old_size;\n\
         \x20\x20\x20\x20return denim_rt_realloc(ptr, new_size);\n\
         }\n\
         static void denim_rt_heap_free(denim_rt_alloc_hdr *a, void *ptr, size_t old_size) {\n\
         \x20\x20\x20\x20(void)a; (void)old_size;\n\
         \x20\x20\x20\x20denim_rt_free(ptr);\n\
         }\n\
         static const denim_rt_alloc_vtable denim_rt_heap_vt = {\n\
         \x20\x20\x20\x20NULL, denim_rt_heap_alloc, denim_rt_heap_realloc, denim_rt_heap_free\n\
         };\n\
         static denim_rt_alloc_hdr denim_rt_heap_hdr = { &denim_rt_heap_vt };\n",
    );
    if file.needs_static_str_alloc {
        out.push_str(
            "static void denim_rt_static_str_free(denim_rt_alloc_hdr *a, void *ptr, size_t old_size) {\n\
             \x20\x20\x20\x20(void)a; (void)ptr; (void)old_size;\n\
             }\n\
             static const denim_rt_alloc_vtable denim_rt_static_str_vt = {\n\
             \x20\x20\x20\x20NULL, NULL, NULL, denim_rt_static_str_free\n\
             };\n\
             static denim_rt_alloc_hdr denim_rt_static_str_hdr = { &denim_rt_static_str_vt };\n",
        );
    }
    if file.needs_alloc_fn || file.needs_cap_context {
        out.push_str(
            "static inline void *denim_rt_a_alloc(void *alloc, size_t size) {\n\
             \x20\x20\x20\x20denim_rt_alloc_hdr *a = alloc != NULL ? (denim_rt_alloc_hdr *)alloc : &denim_rt_heap_hdr;\n\
             \x20\x20\x20\x20return a->vt->alloc(a, size);\n\
             }\n",
        );
    }
    if file.needs_realloc_fn {
        out.push_str(
            "static inline void *denim_rt_a_realloc(void *alloc, void *ptr, size_t old_size, size_t new_size) {\n\
             \x20\x20\x20\x20denim_rt_alloc_hdr *a = alloc != NULL ? (denim_rt_alloc_hdr *)alloc : &denim_rt_heap_hdr;\n\
             \x20\x20\x20\x20return a->vt->realloc(a, ptr, old_size, new_size);\n\
             }\n",
        );
    }
    if file.needs_free_fn || file.needs_cap_context {
        out.push_str(
            "static inline void denim_rt_a_free(void *alloc, void *ptr, size_t old_size) {\n\
             \x20\x20\x20\x20if (ptr == NULL) { return; }\n\
             \x20\x20\x20\x20denim_rt_alloc_hdr *a = alloc != NULL ? (denim_rt_alloc_hdr *)alloc : &denim_rt_heap_hdr;\n\
             \x20\x20\x20\x20a->vt->free(a, ptr, old_size);\n\
             }\n",
        );
    }
}

/// Prints `denim_rt_cur_alloc` and on-demand `std.mem` allocator implementations after `denim_rt_ctx`.
pub(super) fn print_mem_helpers(out: &mut String, file: &CFile) {
    if !needs_alloc_runtime(file) {
        return;
    }
    let needs_cur = file.needs_cap_context
        || file.needs_alloc_fn
        || file.needs_realloc_fn
        || file.needs_fmt_str
        || file.std_helpers.contains(&StdRuntimeHelper::CurAlloc)
        || file.std_helpers.contains(&StdRuntimeHelper::StrClone)
        || file.std_helpers.contains(&StdRuntimeHelper::MemLimit);
    if needs_cur {
        if file.needs_cap_context {
            out.push_str(
                "\nstatic inline void *denim_rt_cur_alloc(void) {\n\
                 \x20\x20\x20\x20return denim_rt_ctx.alloc.ctx != NULL ? denim_rt_ctx.alloc.ctx : (void *)&denim_rt_heap_hdr;\n\
                 }\n",
            );
        } else {
            out.push_str(
                "\nstatic inline void *denim_rt_cur_alloc(void) {\n\
                 \x20\x20\x20\x20return (void *)&denim_rt_heap_hdr;\n\
                 }\n",
            );
        }
    }
    if file.std_helpers.contains(&StdRuntimeHelper::MemHeap) {
        out.push_str(
            "static inline denim_rt_cap_Alloc denim_rt_mem_heap(void) {\n\
             \x20\x20\x20\x20return (denim_rt_cap_Alloc){ &denim_rt_heap_hdr, &denim_rt_heap_vt };\n\
             }\n",
        );
    }
    if file.std_helpers.contains(&StdRuntimeHelper::AllocNone) {
        print_alloc_none_helpers(out);
    }
    if file.std_helpers.contains(&StdRuntimeHelper::AllocFrom) {
        print_alloc_from_helpers(out, file);
    }
    if file.std_helpers.contains(&StdRuntimeHelper::AllocThrough) {
        print_alloc_through_helpers(out);
    }
    if file.std_helpers.contains(&StdRuntimeHelper::MemArena) {
        print_arena_helpers(out, file);
    }
    if file.std_helpers.contains(&StdRuntimeHelper::MemFixed) {
        print_fixed_helpers(out, file);
    }
    if file.std_helpers.contains(&StdRuntimeHelper::MemLimit) {
        print_limit_helpers(out, file);
    }
    if file.std_helpers.contains(&StdRuntimeHelper::StrDrop) {
        out.push_str(
            "static inline void denim_rt_str_drop(denim_rt_str *s) {\n\
             \x20\x20\x20\x20if (s->alloc != NULL && s->data != NULL) {\n\
             \x20\x20\x20\x20\x20\x20\x20\x20denim_rt_a_free(s->alloc, (void *)(uintptr_t)s->data, (size_t)s->len + 1u);\n\
             \x20\x20\x20\x20\x20\x20\x20\x20s->data = NULL; s->len = 0; s->alloc = NULL;\n\
             \x20\x20\x20\x20}\n\
             }\n",
        );
    }
    if file.std_helpers.contains(&StdRuntimeHelper::StrClone) {
        out.push_str(
            "static inline bool denim_rt_str_try_clone_in(denim_rt_str src, void *alloc, denim_rt_str *out) {\n\
             \x20\x20\x20\x20void *a = alloc != NULL ? alloc : denim_rt_cur_alloc();\n\
             \x20\x20\x20\x20size_t n = src.len > 0 ? (size_t)src.len : 0u;\n\
             \x20\x20\x20\x20char *buf = (char *)denim_rt_a_alloc(a, n + 1u);\n\
             \x20\x20\x20\x20if (buf == NULL) { return false; }\n\
             \x20\x20\x20\x20if (n > 0 && src.data != NULL) { memcpy(buf, src.data, n); }\n\
             \x20\x20\x20\x20buf[n] = '\\0';\n\
             \x20\x20\x20\x20*out = (denim_rt_str){ buf, src.len, a };\n\
             \x20\x20\x20\x20return true;\n\
             }\n",
        );
    }
}

fn print_alloc_none_helpers(out: &mut String) {
    out.push_str(
        "static void *denim_rt_none_alloc(denim_rt_alloc_hdr *a, size_t size) {\n\
         \x20\x20\x20\x20(void)a; (void)size; return NULL;\n\
         }\n\
         static void *denim_rt_none_realloc(denim_rt_alloc_hdr *a, void *ptr, size_t old_size, size_t new_size) {\n\
         \x20\x20\x20\x20(void)a; (void)ptr; (void)old_size; (void)new_size; return NULL;\n\
         }\n\
         static void denim_rt_none_free(denim_rt_alloc_hdr *a, void *ptr, size_t old_size) {\n\
         \x20\x20\x20\x20(void)a; (void)ptr; (void)old_size;\n\
         }\n\
         static const denim_rt_alloc_vtable denim_rt_none_vt = {\n\
         \x20\x20\x20\x20NULL, denim_rt_none_alloc, denim_rt_none_realloc, denim_rt_none_free\n\
         };\n\
         static denim_rt_alloc_hdr denim_rt_none_hdr = { &denim_rt_none_vt };\n\
         static inline denim_rt_cap_Alloc denim_rt_alloc_none(void) {\n\
         \x20\x20\x20\x20return (denim_rt_cap_Alloc){ &denim_rt_none_hdr, &denim_rt_none_vt };\n\
         }\n",
    );
}

fn print_alloc_from_helpers(out: &mut String, file: &CFile) {
    let Some(hdr_ty) = file.alloc_hdr_c_name.as_deref() else {
        out.push_str(
            "static inline denim_rt_cap_Alloc denim_rt_alloc_from(uint8_t *hdr) {\n\
             \x20\x20\x20\x20(void)hdr; return denim_rt_alloc_none();\n\
             }\n",
        );
        return;
    };
    out.push_str(&format!(
        "_Static_assert(offsetof({hdr_ty}, f_vt) == 0, \"AllocHeader.vt must be at offset 0\");\n\
         _Static_assert(sizeof(((const {hdr_ty} *)0)->f_vt) == sizeof(const denim_rt_alloc_vtable *), \"AllocHeader.vt size\");\n\
         static void *denim_rt_denim_alloc_fn(denim_rt_alloc_hdr *a, size_t size) {{\n\
         \x20\x20\x20\x20if (a == NULL) {{ return NULL; }}\n\
         \x20\x20\x20\x20size_t n = size == 0 ? 1u : size;\n\
         \x20\x20\x20\x20if (n > (size_t)INTPTR_MAX) {{ return NULL; }}\n\
         \x20\x20\x20\x20{hdr_ty} *h = ({hdr_ty} *)a;\n\
         \x20\x20\x20\x20if (h->f_busy) {{ denim_rt_trap(\"std.mem\", 0, 0, \"allocator re-entered while busy\"); }}\n\
         \x20\x20\x20\x20h->f_busy = true;\n\
         \x20\x20\x20\x20void *res = (void *)h->f_alloc_fn.fn(h->f_alloc_fn.env, (uint8_t *)h, (intptr_t)n, (intptr_t)16);\n\
         \x20\x20\x20\x20h->f_busy = false;\n\
         \x20\x20\x20\x20return res;\n\
         }}\n\
         static void *denim_rt_denim_realloc_fn(denim_rt_alloc_hdr *a, void *ptr, size_t old_size, size_t new_size) {{\n\
         \x20\x20\x20\x20if (a == NULL) {{ return NULL; }}\n\
         \x20\x20\x20\x20if (ptr == NULL || old_size == 0) {{ return denim_rt_denim_alloc_fn(a, new_size); }}\n\
         \x20\x20\x20\x20size_t new_n = new_size == 0 ? 1u : new_size;\n\
         \x20\x20\x20\x20if (old_size > (size_t)INTPTR_MAX || new_n > (size_t)INTPTR_MAX) {{ return NULL; }}\n\
         \x20\x20\x20\x20{hdr_ty} *h = ({hdr_ty} *)a;\n\
         \x20\x20\x20\x20if (h->f_busy) {{ denim_rt_trap(\"std.mem\", 0, 0, \"allocator re-entered while busy\"); }}\n\
         \x20\x20\x20\x20h->f_busy = true;\n\
         \x20\x20\x20\x20void *res = (void *)h->f_resize_fn.fn(h->f_resize_fn.env, (uint8_t *)h, (uint8_t *)ptr, (intptr_t)old_size, (intptr_t)new_n, (intptr_t)16);\n\
         \x20\x20\x20\x20h->f_busy = false;\n\
         \x20\x20\x20\x20return res;\n\
         }}\n\
         static void denim_rt_denim_free_fn(denim_rt_alloc_hdr *a, void *ptr, size_t old_size) {{\n\
         \x20\x20\x20\x20if (a == NULL || ptr == NULL) {{ return; }}\n\
         \x20\x20\x20\x20size_t old_n = old_size == 0 ? 1u : old_size;\n\
         \x20\x20\x20\x20if (old_n > (size_t)INTPTR_MAX) {{ return; }}\n\
         \x20\x20\x20\x20{hdr_ty} *h = ({hdr_ty} *)a;\n\
         \x20\x20\x20\x20if (h->f_busy) {{ denim_rt_trap(\"std.mem\", 0, 0, \"allocator re-entered while busy\"); }}\n\
         \x20\x20\x20\x20h->f_busy = true;\n\
         \x20\x20\x20\x20h->f_free_fn.fn(h->f_free_fn.env, (uint8_t *)h, (uint8_t *)ptr, (intptr_t)old_n, (intptr_t)16);\n\
         \x20\x20\x20\x20h->f_busy = false;\n\
         }}\n\
         static const denim_rt_alloc_vtable denim_rt_denim_alloc_vt = {{\n\
         \x20\x20\x20\x20NULL, denim_rt_denim_alloc_fn, denim_rt_denim_realloc_fn, denim_rt_denim_free_fn\n\
         }};\n\
         static inline denim_rt_cap_Alloc denim_rt_alloc_from(uint8_t *hdr) {{\n\
         \x20\x20\x20\x20if (hdr == NULL) {{ return denim_rt_alloc_none(); }}\n\
         \x20\x20\x20\x20denim_rt_alloc_hdr *h = (denim_rt_alloc_hdr *)hdr;\n\
         \x20\x20\x20\x20h->vt = &denim_rt_denim_alloc_vt;\n\
         \x20\x20\x20\x20return (denim_rt_cap_Alloc){{ h, &denim_rt_denim_alloc_vt }};\n\
         }}\n"
    ));
}

fn print_alloc_through_helpers(out: &mut String) {
    out.push_str(
        "static inline uint8_t *denim_rt_alloc_through(denim_rt_cap_Alloc alloc, intptr_t op, uint8_t *ptr, intptr_t old_len, intptr_t new_len, intptr_t align) {\n\
         \x20\x20\x20\x20(void)align;\n\
         \x20\x20\x20\x20if (op == 0) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (new_len < 0) { return NULL; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20return (uint8_t *)denim_rt_a_alloc(alloc.ctx, (size_t)new_len);\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20if (op == 1) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (old_len < 0 || new_len < 0) { return NULL; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20return (uint8_t *)denim_rt_a_realloc(alloc.ctx, (void *)ptr, (size_t)old_len, (size_t)new_len);\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20if (op == 2) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (old_len >= 0) { denim_rt_a_free(alloc.ctx, (void *)ptr, (size_t)old_len); }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20return NULL;\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20if (op == 3) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20denim_rt_trap(\"std.mem\", 0, 0, \"allocator state accessed while busy\");\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20return NULL;\n\
         }\n",
    );
}

fn print_arena_helpers(out: &mut String, file: &CFile) {
    out.push_str(
        "typedef struct denim_rt_arena_chunk {\n\
         \x20\x20\x20\x20struct denim_rt_arena_chunk *next;\n\
         \x20\x20\x20\x20size_t cap;\n\
         \x20\x20\x20\x20size_t used;\n\
         \x20\x20\x20\x20unsigned char data[1];\n\
         } denim_rt_arena_chunk;\n\
         typedef struct {\n\
         \x20\x20\x20\x20denim_rt_alloc_hdr hdr;\n\
         \x20\x20\x20\x20denim_rt_arena_chunk *first;\n\
         \x20\x20\x20\x20denim_rt_arena_chunk *cur;\n\
         } denim_rt_arena_state;\n\
         static denim_rt_arena_chunk *denim_rt_arena_mk_chunk(size_t cap) {\n\
         \x20\x20\x20\x20size_t c = cap < 64u ? 64u : cap;\n\
         \x20\x20\x20\x20size_t total = offsetof(denim_rt_arena_chunk, data) + c + 16u;\n\
         \x20\x20\x20\x20denim_rt_arena_chunk *ch = (denim_rt_arena_chunk *)denim_rt_alloc(total);\n\
         \x20\x20\x20\x20if (ch == NULL) { return NULL; }\n\
         \x20\x20\x20\x20ch->next = NULL; ch->cap = c; ch->used = 0;\n\
         \x20\x20\x20\x20return ch;\n\
         }\n\
         static void *denim_rt_arena_alloc_fn(denim_rt_alloc_hdr *a, size_t size) {\n\
         \x20\x20\x20\x20denim_rt_arena_state *st = (denim_rt_arena_state *)a;\n\
         \x20\x20\x20\x20if (st == NULL || st->cur == NULL) { return NULL; }\n\
         \x20\x20\x20\x20size_t n = size == 0 ? 1u : size;\n\
         \x20\x20\x20\x20size_t off = (st->cur->used + 15u) & ~(size_t)15u;\n\
         \x20\x20\x20\x20if (off > st->cur->cap || n > st->cur->cap - off) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20size_t next_cap = st->cur->cap * 2u;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (next_cap < n) { next_cap = n; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20denim_rt_arena_chunk *ch = denim_rt_arena_mk_chunk(next_cap);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (ch == NULL) { return NULL; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20st->cur->next = ch; st->cur = ch; off = 0;\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20uintptr_t base = ((uintptr_t)st->cur->data + 15u) & ~(uintptr_t)15u;\n\
         \x20\x20\x20\x20void *p = (void *)(base + off);\n\
         \x20\x20\x20\x20st->cur->used = off + n;\n\
         \x20\x20\x20\x20return p;\n\
         }\n\
         static void *denim_rt_arena_realloc_fn(denim_rt_alloc_hdr *a, void *ptr, size_t old_size, size_t new_size) {\n\
         \x20\x20\x20\x20if (ptr != NULL && new_size <= old_size) { return ptr; }\n\
         \x20\x20\x20\x20void *np = denim_rt_arena_alloc_fn(a, new_size);\n\
         \x20\x20\x20\x20if (np != NULL && ptr != NULL) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20size_t cp = old_size < new_size ? old_size : new_size;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (cp > 0) { memcpy(np, ptr, cp); }\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20return np;\n\
         }\n\
         static void denim_rt_arena_free_fn(denim_rt_alloc_hdr *a, void *ptr, size_t old_size) {\n\
         \x20\x20\x20\x20(void)a; (void)ptr; (void)old_size;\n\
         }\n\
         static const denim_rt_alloc_vtable denim_rt_arena_vt = {\n\
         \x20\x20\x20\x20NULL, denim_rt_arena_alloc_fn, denim_rt_arena_realloc_fn, denim_rt_arena_free_fn\n\
         };\n\
         static inline intptr_t denim_rt_mem_arena_new(intptr_t cap) {\n\
         \x20\x20\x20\x20size_t c = cap > 0 ? (size_t)cap : 64u;\n\
         \x20\x20\x20\x20denim_rt_arena_state *st = (denim_rt_arena_state *)denim_rt_alloc(sizeof(denim_rt_arena_state));\n\
         \x20\x20\x20\x20if (st == NULL) { return 0; }\n\
         \x20\x20\x20\x20st->hdr.vt = &denim_rt_arena_vt;\n\
         \x20\x20\x20\x20st->first = denim_rt_arena_mk_chunk(c);\n\
         \x20\x20\x20\x20st->cur = st->first;\n\
         \x20\x20\x20\x20return (intptr_t)st;\n\
         }\n\
         static inline void denim_rt_mem_arena_drop(intptr_t handle) {\n\
         \x20\x20\x20\x20denim_rt_arena_state *st = (denim_rt_arena_state *)handle;\n\
         \x20\x20\x20\x20if (st == NULL) { return; }\n\
         \x20\x20\x20\x20denim_rt_arena_chunk *ch = st->first;\n\
         \x20\x20\x20\x20while (ch != NULL) { denim_rt_arena_chunk *nx = ch->next; denim_rt_free(ch); ch = nx; }\n\
         \x20\x20\x20\x20denim_rt_free(st);\n\
         }\n",
    );
    if file.std_helpers.contains(&StdRuntimeHelper::MemArenaAlloc) {
        out.push_str(
            "static inline denim_rt_cap_Alloc denim_rt_mem_arena_alloc(intptr_t handle) {\n\
             \x20\x20\x20\x20return (denim_rt_cap_Alloc){ (void *)handle, &denim_rt_arena_vt };\n\
             }\n",
        );
    }
    if file.std_helpers.contains(&StdRuntimeHelper::MemArenaReset) {
        out.push_str(
            "static inline void denim_rt_mem_arena_reset(intptr_t handle) {\n\
             \x20\x20\x20\x20denim_rt_arena_state *st = (denim_rt_arena_state *)handle;\n\
             \x20\x20\x20\x20if (st == NULL || st->first == NULL) { return; }\n\
             \x20\x20\x20\x20denim_rt_arena_chunk *ch = st->first->next;\n\
             \x20\x20\x20\x20while (ch != NULL) { denim_rt_arena_chunk *nx = ch->next; denim_rt_free(ch); ch = nx; }\n\
             \x20\x20\x20\x20st->first->next = NULL; st->first->used = 0; st->cur = st->first;\n\
             }\n",
        );
    }
}

fn print_fixed_helpers(out: &mut String, file: &CFile) {
    out.push_str(
        "typedef struct {\n\
         \x20\x20\x20\x20denim_rt_alloc_hdr hdr;\n\
         \x20\x20\x20\x20unsigned char *buf;\n\
         \x20\x20\x20\x20size_t cap;\n\
         \x20\x20\x20\x20size_t used;\n\
         } denim_rt_fixed_state;\n\
         static void *denim_rt_fixed_alloc_fn(denim_rt_alloc_hdr *a, size_t size) {\n\
         \x20\x20\x20\x20denim_rt_fixed_state *st = (denim_rt_fixed_state *)a;\n\
         \x20\x20\x20\x20if (st == NULL || st->buf == NULL) { return NULL; }\n\
         \x20\x20\x20\x20size_t n = size == 0 ? 1u : size;\n\
         \x20\x20\x20\x20size_t off = (st->used + 15u) & ~(size_t)15u;\n\
         \x20\x20\x20\x20if (off > st->cap || n > st->cap - off) { return NULL; }\n\
         \x20\x20\x20\x20uintptr_t base = ((uintptr_t)st->buf + 15u) & ~(uintptr_t)15u;\n\
         \x20\x20\x20\x20st->used = off + n;\n\
         \x20\x20\x20\x20return (void *)(base + off);\n\
         }\n\
         static void *denim_rt_fixed_realloc_fn(denim_rt_alloc_hdr *a, void *ptr, size_t old_size, size_t new_size) {\n\
         \x20\x20\x20\x20if (ptr != NULL && new_size <= old_size) { return ptr; }\n\
         \x20\x20\x20\x20void *np = denim_rt_fixed_alloc_fn(a, new_size);\n\
         \x20\x20\x20\x20if (np != NULL && ptr != NULL) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20size_t cp = old_size < new_size ? old_size : new_size;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (cp > 0) { memcpy(np, ptr, cp); }\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20return np;\n\
         }\n\
         static void denim_rt_fixed_free_fn(denim_rt_alloc_hdr *a, void *ptr, size_t old_size) {\n\
         \x20\x20\x20\x20(void)a; (void)ptr; (void)old_size;\n\
         }\n\
         static const denim_rt_alloc_vtable denim_rt_fixed_vt = {\n\
         \x20\x20\x20\x20NULL, denim_rt_fixed_alloc_fn, denim_rt_fixed_realloc_fn, denim_rt_fixed_free_fn\n\
         };\n\
         static inline intptr_t denim_rt_mem_fixed_new(intptr_t cap) {\n\
         \x20\x20\x20\x20size_t c = cap > 0 ? (size_t)cap : 0u;\n\
         \x20\x20\x20\x20denim_rt_fixed_state *st = (denim_rt_fixed_state *)denim_rt_alloc(sizeof(denim_rt_fixed_state));\n\
         \x20\x20\x20\x20if (st == NULL) { return 0; }\n\
         \x20\x20\x20\x20st->hdr.vt = &denim_rt_fixed_vt;\n\
         \x20\x20\x20\x20st->buf = c > 0 ? (unsigned char *)denim_rt_alloc(c + 16u) : NULL;\n\
         \x20\x20\x20\x20st->cap = st->buf != NULL ? c : 0u;\n\
         \x20\x20\x20\x20st->used = 0;\n\
         \x20\x20\x20\x20return (intptr_t)st;\n\
         }\n\
         static inline void denim_rt_mem_fixed_drop(intptr_t handle) {\n\
         \x20\x20\x20\x20denim_rt_fixed_state *st = (denim_rt_fixed_state *)handle;\n\
         \x20\x20\x20\x20if (st == NULL) { return; }\n\
         \x20\x20\x20\x20denim_rt_free(st->buf);\n\
         \x20\x20\x20\x20denim_rt_free(st);\n\
         }\n",
    );
    if file.std_helpers.contains(&StdRuntimeHelper::MemFixedAlloc) {
        out.push_str(
            "static inline denim_rt_cap_Alloc denim_rt_mem_fixed_alloc(intptr_t handle) {\n\
             \x20\x20\x20\x20return (denim_rt_cap_Alloc){ (void *)handle, &denim_rt_fixed_vt };\n\
             }\n",
        );
    }
    if file.std_helpers.contains(&StdRuntimeHelper::MemFixedReset) {
        out.push_str(
            "static inline void denim_rt_mem_fixed_reset(intptr_t handle) {\n\
             \x20\x20\x20\x20denim_rt_fixed_state *st = (denim_rt_fixed_state *)handle;\n\
             \x20\x20\x20\x20if (st != NULL) { st->used = 0; }\n\
             }\n",
        );
    }
}

fn print_limit_helpers(out: &mut String, file: &CFile) {
    out.push_str(
        "typedef struct {\n\
         \x20\x20\x20\x20denim_rt_alloc_hdr hdr;\n\
         \x20\x20\x20\x20denim_rt_alloc_hdr *parent;\n\
         \x20\x20\x20\x20size_t max_bytes;\n\
         \x20\x20\x20\x20size_t used;\n\
         } denim_rt_limit_state;\n\
         static void *denim_rt_limit_alloc_fn(denim_rt_alloc_hdr *a, size_t size) {\n\
         \x20\x20\x20\x20denim_rt_limit_state *st = (denim_rt_limit_state *)a;\n\
         \x20\x20\x20\x20if (st == NULL || size > st->max_bytes || st->used > st->max_bytes - size) { return NULL; }\n\
         \x20\x20\x20\x20void *p = st->parent->vt->alloc(st->parent, size);\n\
         \x20\x20\x20\x20if (p != NULL) { st->used += size; }\n\
         \x20\x20\x20\x20return p;\n\
         }\n\
         static void *denim_rt_limit_realloc_fn(denim_rt_alloc_hdr *a, void *ptr, size_t old_size, size_t new_size) {\n\
         \x20\x20\x20\x20denim_rt_limit_state *st = (denim_rt_limit_state *)a;\n\
         \x20\x20\x20\x20if (st == NULL) { return NULL; }\n\
         \x20\x20\x20\x20if (new_size > old_size) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20size_t delta = new_size - old_size;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (delta > st->max_bytes || st->used > st->max_bytes - delta) { return NULL; }\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20void *p = st->parent->vt->realloc(st->parent, ptr, old_size, new_size);\n\
         \x20\x20\x20\x20if (p != NULL) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (new_size >= old_size) { st->used += (new_size - old_size); }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20else { size_t dec = old_size - new_size; st->used = st->used >= dec ? st->used - dec : 0; }\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20return p;\n\
         }\n\
         static void denim_rt_limit_free_fn(denim_rt_alloc_hdr *a, void *ptr, size_t old_size) {\n\
         \x20\x20\x20\x20denim_rt_limit_state *st = (denim_rt_limit_state *)a;\n\
         \x20\x20\x20\x20if (st == NULL) { return; }\n\
         \x20\x20\x20\x20st->parent->vt->free(st->parent, ptr, old_size);\n\
         \x20\x20\x20\x20st->used = st->used >= old_size ? st->used - old_size : 0;\n\
         }\n\
         static const denim_rt_alloc_vtable denim_rt_limit_vt = {\n\
         \x20\x20\x20\x20NULL, denim_rt_limit_alloc_fn, denim_rt_limit_realloc_fn, denim_rt_limit_free_fn\n\
         };\n\
         static inline intptr_t denim_rt_mem_limit_new(intptr_t max_bytes) {\n\
         \x20\x20\x20\x20denim_rt_limit_state *st = (denim_rt_limit_state *)denim_rt_alloc(sizeof(denim_rt_limit_state));\n\
         \x20\x20\x20\x20if (st == NULL) { return 0; }\n\
         \x20\x20\x20\x20st->hdr.vt = &denim_rt_limit_vt;\n\
         \x20\x20\x20\x20st->parent = (denim_rt_alloc_hdr *)denim_rt_cur_alloc();\n\
         \x20\x20\x20\x20st->max_bytes = max_bytes > 0 ? (size_t)max_bytes : 0u;\n\
         \x20\x20\x20\x20st->used = 0;\n\
         \x20\x20\x20\x20return (intptr_t)st;\n\
         }\n\
         static inline void denim_rt_mem_limit_drop(intptr_t handle) {\n\
         \x20\x20\x20\x20denim_rt_free((void *)handle);\n\
         }\n",
    );
    if file.std_helpers.contains(&StdRuntimeHelper::MemLimitAlloc) {
        out.push_str(
            "static inline denim_rt_cap_Alloc denim_rt_mem_limit_alloc(intptr_t handle) {\n\
             \x20\x20\x20\x20return (denim_rt_cap_Alloc){ (void *)handle, &denim_rt_limit_vt };\n\
             }\n",
        );
    }
    if file.std_helpers.contains(&StdRuntimeHelper::MemLimitUsed) {
        out.push_str(
            "static inline intptr_t denim_rt_mem_limit_used(intptr_t handle) {\n\
             \x20\x20\x20\x20denim_rt_limit_state *st = (denim_rt_limit_state *)handle;\n\
             \x20\x20\x20\x20return st != NULL ? (intptr_t)st->used : 0;\n\
             }\n",
        );
    }
}
