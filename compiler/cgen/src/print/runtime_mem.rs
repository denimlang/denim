//! ISO C11 allocator runtime helpers for `std.mem` (`heap`, `Alloc.none` and allocators written in Denim).

use crate::c_ast::{CFile, StdRuntimeHelper};

/// Returns whether this C file needs the allocator header/dispatch helpers (`denim_rt_a_*`).
pub(super) fn needs_alloc_runtime(file: &CFile) -> bool {
    file.needs_alloc_fn
        || file.needs_realloc_fn
        || file.needs_free_fn
        || file.needs_cap_context
        || file.std_helpers.contains(&StdRuntimeHelper::AllocCurrent)
        || file.std_helpers.contains(&StdRuntimeHelper::AllocThrough)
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
         \x20\x20\x20\x20void *(*alloc)(denim_rt_alloc_hdr *a, size_t size, size_t align);\n\
         \x20\x20\x20\x20void *(*realloc)(denim_rt_alloc_hdr *a, void *ptr, size_t old_size, size_t new_size, size_t align);\n\
         \x20\x20\x20\x20void (*free)(denim_rt_alloc_hdr *a, void *ptr, size_t old_size, size_t align);\n\
         };\n\
         struct denim_rt_alloc_hdr {\n\
         \x20\x20\x20\x20const denim_rt_alloc_vtable *vt;\n\
         };\n\
         typedef union { long long i; double d; void *p; } denim_rt_widest;\n\
         #define DENIM_RT_ALIGN _Alignof(denim_rt_widest)\n\
         static void *denim_rt_heap_alloc(denim_rt_alloc_hdr *a, size_t size, size_t align) {\n\
         \x20\x20\x20\x20(void)a;\n\
         \x20\x20\x20\x20if (align <= DENIM_RT_ALIGN) { return denim_rt_alloc(size); }\n\
         \x20\x20\x20\x20if ((align & (align - 1u)) != 0u || size > SIZE_MAX - align - sizeof(void *)) { return NULL; }\n\
         \x20\x20\x20\x20unsigned char *raw = (unsigned char *)denim_rt_alloc(size + align + sizeof(void *));\n\
         \x20\x20\x20\x20if (raw == NULL) { return NULL; }\n\
         \x20\x20\x20\x20uintptr_t at = ((uintptr_t)raw + sizeof(void *) + align - 1u) & ~(uintptr_t)(align - 1u);\n\
         \x20\x20\x20\x20unsigned char *p = raw + (at - (uintptr_t)raw);\n\
         \x20\x20\x20\x20memcpy(p - sizeof(void *), &raw, sizeof(void *));\n\
         \x20\x20\x20\x20return p;\n\
         }\n\
         static void denim_rt_heap_free(denim_rt_alloc_hdr *a, void *ptr, size_t old_size, size_t align) {\n\
         \x20\x20\x20\x20(void)a; (void)old_size;\n\
         \x20\x20\x20\x20if (align > DENIM_RT_ALIGN && ptr != NULL) { memcpy(&ptr, (unsigned char *)ptr - sizeof(void *), sizeof(void *)); }\n\
         \x20\x20\x20\x20denim_rt_free(ptr);\n\
         }\n\
         static void *denim_rt_heap_realloc(denim_rt_alloc_hdr *a, void *ptr, size_t old_size, size_t new_size, size_t align) {\n\
         \x20\x20\x20\x20if (align <= DENIM_RT_ALIGN) { return denim_rt_realloc(ptr, new_size); }\n\
         \x20\x20\x20\x20void *np = denim_rt_heap_alloc(a, new_size, align);\n\
         \x20\x20\x20\x20if (np != NULL && ptr != NULL) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20size_t cp = old_size < new_size ? old_size : new_size;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (cp > 0) { memcpy(np, ptr, cp); }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20denim_rt_heap_free(a, ptr, old_size, align);\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20return np;\n\
         }\n\
         static const denim_rt_alloc_vtable denim_rt_heap_vt = {\n\
         \x20\x20\x20\x20NULL, denim_rt_heap_alloc, denim_rt_heap_realloc, denim_rt_heap_free\n\
         };\n\
         static denim_rt_alloc_hdr denim_rt_heap_hdr = { &denim_rt_heap_vt };\n",
    );
    if file.needs_static_str_alloc {
        out.push_str(
            "static void denim_rt_static_str_free(denim_rt_alloc_hdr *a, void *ptr, size_t old_size, size_t align) {\n\
             \x20\x20\x20\x20(void)a; (void)ptr; (void)old_size; (void)align;\n\
             }\n\
             static const denim_rt_alloc_vtable denim_rt_static_str_vt = {\n\
             \x20\x20\x20\x20NULL, NULL, NULL, denim_rt_static_str_free\n\
             };\n\
             static denim_rt_alloc_hdr denim_rt_static_str_hdr = { &denim_rt_static_str_vt };\n",
        );
    }
    if file.needs_alloc_fn || file.needs_cap_context {
        out.push_str(
            "__attribute__((unused)) static inline void *denim_rt_a_alloc(void *alloc, size_t size) {\n\
             \x20\x20\x20\x20denim_rt_alloc_hdr *a = alloc != NULL ? (denim_rt_alloc_hdr *)alloc : &denim_rt_heap_hdr;\n\
             \x20\x20\x20\x20return a->vt->alloc(a, size, DENIM_RT_ALIGN);\n\
             }\n",
        );
    }
    if file.needs_realloc_fn {
        out.push_str(
            "static inline void *denim_rt_a_realloc(void *alloc, void *ptr, size_t old_size, size_t new_size) {\n\
             \x20\x20\x20\x20denim_rt_alloc_hdr *a = alloc != NULL ? (denim_rt_alloc_hdr *)alloc : &denim_rt_heap_hdr;\n\
             \x20\x20\x20\x20return a->vt->realloc(a, ptr, old_size, new_size, DENIM_RT_ALIGN);\n\
             }\n",
        );
    }
    if file.needs_free_fn || file.needs_cap_context {
        out.push_str(
            "__attribute__((unused)) static inline void denim_rt_a_free(void *alloc, void *ptr, size_t old_size) {\n\
             \x20\x20\x20\x20if (ptr == NULL) { return; }\n\
             \x20\x20\x20\x20denim_rt_alloc_hdr *a = alloc != NULL ? (denim_rt_alloc_hdr *)alloc : &denim_rt_heap_hdr;\n\
             \x20\x20\x20\x20a->vt->free(a, ptr, old_size, DENIM_RT_ALIGN);\n\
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
        || file.std_helpers.contains(&StdRuntimeHelper::StrClone);
    if needs_cur {
        if file.needs_cap_context {
            out.push_str(
                "\n__attribute__((unused)) static inline void *denim_rt_cur_alloc(void) {\n\
                 \x20\x20\x20\x20return denim_rt_ctx.alloc.ctx != NULL ? denim_rt_ctx.alloc.ctx : (void *)&denim_rt_heap_hdr;\n\
                 }\n",
            );
        } else {
            out.push_str(
                "\n__attribute__((unused)) static inline void *denim_rt_cur_alloc(void) {\n\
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
    if file.std_helpers.contains(&StdRuntimeHelper::AllocCurrent) {
        print_alloc_current_helpers(out);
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
        "static void *denim_rt_none_alloc(denim_rt_alloc_hdr *a, size_t size, size_t align) {\n\
         \x20\x20\x20\x20(void)a; (void)size; (void)align; return NULL;\n\
         }\n\
         static void *denim_rt_none_realloc(denim_rt_alloc_hdr *a, void *ptr, size_t old_size, size_t new_size, size_t align) {\n\
         \x20\x20\x20\x20(void)a; (void)ptr; (void)old_size; (void)new_size; (void)align; return NULL;\n\
         }\n\
         static void denim_rt_none_free(denim_rt_alloc_hdr *a, void *ptr, size_t old_size, size_t align) {\n\
         \x20\x20\x20\x20(void)a; (void)ptr; (void)old_size; (void)align;\n\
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
         static void *denim_rt_denim_alloc_fn(denim_rt_alloc_hdr *a, size_t size, size_t align) {{\n\
         \x20\x20\x20\x20if (a == NULL) {{ return NULL; }}\n\
         \x20\x20\x20\x20size_t n = size == 0 ? 1u : size;\n\
         \x20\x20\x20\x20if (n > (size_t)INTPTR_MAX) {{ return NULL; }}\n\
         \x20\x20\x20\x20{hdr_ty} *h = ({hdr_ty} *)a;\n\
         \x20\x20\x20\x20if (h->f_busy) {{ denim_rt_trap(\"std.mem\", 0, 0, \"allocator re-entered while busy\"); }}\n\
         \x20\x20\x20\x20h->f_busy = true;\n\
         \x20\x20\x20\x20void *res = (void *)h->f_alloc_fn.fn(h->f_alloc_fn.env, (uint8_t *)h, (intptr_t)n, (intptr_t)align);\n\
         \x20\x20\x20\x20h->f_busy = false;\n\
         \x20\x20\x20\x20return res;\n\
         }}\n\
         static void *denim_rt_denim_realloc_fn(denim_rt_alloc_hdr *a, void *ptr, size_t old_size, size_t new_size, size_t align) {{\n\
         \x20\x20\x20\x20if (a == NULL) {{ return NULL; }}\n\
         \x20\x20\x20\x20if (ptr == NULL || old_size == 0) {{ return denim_rt_denim_alloc_fn(a, new_size, align); }}\n\
         \x20\x20\x20\x20size_t new_n = new_size == 0 ? 1u : new_size;\n\
         \x20\x20\x20\x20if (old_size > (size_t)INTPTR_MAX || new_n > (size_t)INTPTR_MAX) {{ return NULL; }}\n\
         \x20\x20\x20\x20{hdr_ty} *h = ({hdr_ty} *)a;\n\
         \x20\x20\x20\x20if (h->f_busy) {{ denim_rt_trap(\"std.mem\", 0, 0, \"allocator re-entered while busy\"); }}\n\
         \x20\x20\x20\x20h->f_busy = true;\n\
         \x20\x20\x20\x20void *res = (void *)h->f_resize_fn.fn(h->f_resize_fn.env, (uint8_t *)h, (uint8_t *)ptr, (intptr_t)old_size, (intptr_t)new_n, (intptr_t)align);\n\
         \x20\x20\x20\x20h->f_busy = false;\n\
         \x20\x20\x20\x20return res;\n\
         }}\n\
         static void denim_rt_denim_free_fn(denim_rt_alloc_hdr *a, void *ptr, size_t old_size, size_t align) {{\n\
         \x20\x20\x20\x20if (a == NULL || ptr == NULL) {{ return; }}\n\
         \x20\x20\x20\x20size_t old_n = old_size == 0 ? 1u : old_size;\n\
         \x20\x20\x20\x20if (old_n > (size_t)INTPTR_MAX) {{ return; }}\n\
         \x20\x20\x20\x20{hdr_ty} *h = ({hdr_ty} *)a;\n\
         \x20\x20\x20\x20if (h->f_busy) {{ denim_rt_trap(\"std.mem\", 0, 0, \"allocator re-entered while busy\"); }}\n\
         \x20\x20\x20\x20h->f_busy = true;\n\
         \x20\x20\x20\x20h->f_free_fn.fn(h->f_free_fn.env, (uint8_t *)h, (uint8_t *)ptr, (intptr_t)old_n, (intptr_t)align);\n\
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
         \x20\x20\x20\x20denim_rt_alloc_hdr *a = alloc.ctx != NULL ? (denim_rt_alloc_hdr *)alloc.ctx : &denim_rt_heap_hdr;\n\
         \x20\x20\x20\x20size_t al = align > 0 ? (size_t)align : 1u;\n\
         \x20\x20\x20\x20if (op == 0) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (new_len < 0 || (al & (al - 1u)) != 0u) { return NULL; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20return (uint8_t *)a->vt->alloc(a, (size_t)new_len, al);\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20if (op == 1) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (old_len < 0 || new_len < 0 || (al & (al - 1u)) != 0u) { return NULL; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20return (uint8_t *)a->vt->realloc(a, (void *)ptr, (size_t)old_len, (size_t)new_len, al);\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20if (op == 2) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (old_len >= 0 && ptr != NULL) { a->vt->free(a, (void *)ptr, (size_t)old_len, al); }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20return NULL;\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20if (op == 3) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20denim_rt_trap(\"std.mem\", 0, 0, \"allocator state accessed while busy\");\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20if (op == 4) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20denim_rt_trap(\"std.mem\", 0, 0, \"out of memory\");\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20return NULL;\n\
         }\n",
    );
}

fn print_alloc_current_helpers(out: &mut String) {
    out.push_str(
        "static inline denim_rt_cap_Alloc denim_rt_alloc_current(void) {\n\
         \x20\x20\x20\x20denim_rt_alloc_hdr *a = (denim_rt_alloc_hdr *)denim_rt_cur_alloc();\n\
         \x20\x20\x20\x20return (denim_rt_cap_Alloc){ a, a->vt };\n\
         }\n",
    );
}
