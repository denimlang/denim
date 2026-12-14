//! On-demand ISO C11 runtime helpers for sorting and binary searching.
//!
//! Emits only the pieces a program actually calls:
//! - `SortStable`: iterative bottom-up merge sort with insertion sort on runs of 16 and a
//!   half-size scratch buffer (`n / 2` elements) from the active allocator.
//! - `SortUnstable`: in-place pattern-defeating quicksort (pdqsort) with heapsort fallback
//!   and zero heap allocation.
//! - `SeqSearch`: `lower_bound` and `binary_search`.
//!
//! Every loop checks array bounds explicitly so an inconsistent `less` comparator can never
//! read or write out of bounds, lose an element, or loop forever.

use crate::c_ast::{CFile, StdRuntimeHelper};

/// Prints on-demand sorting and searching runtime helpers.
pub(super) fn print_sort_runtime(out: &mut String, file: &CFile) {
    let need_stable = file.std_helpers.contains(&StdRuntimeHelper::SortStable);
    let need_unstable = file.std_helpers.contains(&StdRuntimeHelper::SortUnstable);
    let need_search = file.std_helpers.contains(&StdRuntimeHelper::SeqSearch);
    if !need_stable && !need_unstable && !need_search {
        return;
    }

    out.push_str("\ntypedef bool (*denim_rt_less_fn)(void *ctx, const void *a, const void *b);\n");

    if need_stable || need_unstable {
        print_swap_and_insertion(out);
    }
    if need_stable {
        print_stable_sort(out);
    }
    if need_unstable {
        print_unstable_sort(out);
    }
    if need_search {
        print_seq_search(out);
    }
}

fn print_swap_and_insertion(out: &mut String) {
    out.push_str(
        "static void denim_rt_swap_bytes(uint8_t *a, uint8_t *b, size_t sz) {\n\
         \x20\x20\x20\x20if (a == b) { return; }\n\
         \x20\x20\x20\x20unsigned char tmp[64];\n\
         \x20\x20\x20\x20while (sz > 0) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20size_t chunk = sz < sizeof(tmp) ? sz : sizeof(tmp);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20memcpy(tmp, a, chunk);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20memcpy(a, b, chunk);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20memcpy(b, tmp, chunk);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20a += chunk;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20b += chunk;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20sz -= chunk;\n\
         \x20\x20\x20\x20}\n\
         }\n\
         static void denim_rt_insertion_sort(uint8_t *base, size_t lo, size_t hi, size_t sz, denim_rt_less_fn less, void *ctx) {\n\
         \x20\x20\x20\x20if (hi <= lo + 1) { return; }\n\
         \x20\x20\x20\x20unsigned char tmp[256];\n\
         \x20\x20\x20\x20for (size_t i = lo + 1; i < hi; i++) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (sz <= sizeof(tmp)) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (less(ctx, base + i * sz, base + (i - 1) * sz)) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20size_t j = i;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20memcpy(tmp, base + i * sz, sz);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20do {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20memcpy(base + j * sz, base + (j - 1) * sz, sz);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20j--;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20} while (j > lo && less(ctx, tmp, base + (j - 1) * sz));\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20memcpy(base + j * sz, tmp, sz);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20\x20\x20\x20\x20} else {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20size_t j = i;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20while (j > lo && less(ctx, base + j * sz, base + (j - 1) * sz)) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20denim_rt_swap_bytes(base + (j - 1) * sz, base + j * sz, sz);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20j--;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20}\n\
         }\n",
    );
}

fn print_stable_sort(out: &mut String) {
    out.push_str(
        "static void denim_rt_merge(uint8_t *base, uint8_t *buf, size_t lo, size_t mid, size_t hi, size_t sz, denim_rt_less_fn less, void *ctx) {\n\
         \x20\x20\x20\x20size_t len1 = mid - lo;\n\
         \x20\x20\x20\x20size_t len2 = hi - mid;\n\
         \x20\x20\x20\x20if (len1 == 0 || len2 == 0) { return; }\n\
         \x20\x20\x20\x20if (!less(ctx, base + mid * sz, base + (mid - 1) * sz)) { return; }\n\
         \x20\x20\x20\x20if (len1 <= len2) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20memcpy(buf, base + lo * sz, len1 * sz);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20size_t i = 0, j = mid, k = lo;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20while (i < len1 && j < hi) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (less(ctx, base + j * sz, buf + i * sz)) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20memcpy(base + k * sz, base + j * sz, sz);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20j++;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20} else {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20memcpy(base + k * sz, buf + i * sz, sz);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20i++;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20k++;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (i < len1) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20memcpy(base + k * sz, buf + i * sz, (len1 - i) * sz);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20} else {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20memcpy(buf, base + mid * sz, len2 * sz);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20size_t i = mid, j = len2, k = hi;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20while (i > lo && j > 0) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20k--;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (less(ctx, buf + (j - 1) * sz, base + (i - 1) * sz)) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20i--;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20memcpy(base + k * sz, base + i * sz, sz);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20} else {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20j--;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20memcpy(base + k * sz, buf + j * sz, sz);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (j > 0) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20memcpy(base + lo * sz, buf, j * sz);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20}\n\
         }\n\
         static bool denim_rt_sort_stable(void *base, intptr_t len, size_t sz, denim_rt_less_fn less, void *ctx) {\n\
         \x20\x20\x20\x20if (len <= 1 || base == NULL || sz == 0) { return true; }\n\
         \x20\x20\x20\x20size_t n = (size_t)len;\n\
         \x20\x20\x20\x20uint8_t *p = (uint8_t *)base;\n\
         \x20\x20\x20\x20const size_t run = 16;\n\
         \x20\x20\x20\x20if (n <= run) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20denim_rt_insertion_sort(p, 0, n, sz, less, ctx);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20return true;\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20size_t half = n / 2;\n\
         \x20\x20\x20\x20if (half > SIZE_MAX / sz) { return false; }\n\
         \x20\x20\x20\x20size_t buf_bytes = half * sz;\n\
         \x20\x20\x20\x20void *al = denim_rt_cur_alloc();\n\
         \x20\x20\x20\x20uint8_t *buf = (uint8_t *)denim_rt_a_alloc(al, buf_bytes);\n\
         \x20\x20\x20\x20if (buf == NULL) { return false; }\n\
         \x20\x20\x20\x20for (size_t lo = 0; lo < n; lo += run) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20size_t hi = (n - lo < run) ? n : (lo + run);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20denim_rt_insertion_sort(p, lo, hi, sz, less, ctx);\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20for (size_t width = run; width < n; width *= 2) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20for (size_t lo = 0; n - lo > width; ) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20size_t mid = lo + width;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20size_t hi = (n - mid < width) ? n : (mid + width);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20denim_rt_merge(p, buf, lo, mid, hi, sz, less, ctx);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (n - lo <= 2 * width) { break; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20lo += 2 * width;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (width > SIZE_MAX / 2) { break; }\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20denim_rt_a_free(al, buf, buf_bytes);\n\
         \x20\x20\x20\x20return true;\n\
         }\n",
    );
}

fn print_unstable_sort(out: &mut String) {
    out.push_str(
        "static void denim_rt_sift_down(uint8_t *p, size_t start, size_t end, size_t sz, denim_rt_less_fn less, void *ctx) {\n\
         \x20\x20\x20\x20size_t root = start;\n\
         \x20\x20\x20\x20while (root < end && (end - root - 1) > root) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20size_t child = 2 * root + 1;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (child + 1 < end && less(ctx, p + child * sz, p + (child + 1) * sz)) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20child++;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (!less(ctx, p + root * sz, p + child * sz)) { return; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20denim_rt_swap_bytes(p + root * sz, p + child * sz, sz);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20root = child;\n\
         \x20\x20\x20\x20}\n\
         }\n\
         static void denim_rt_heapsort(uint8_t *base, size_t lo, size_t hi, size_t sz, denim_rt_less_fn less, void *ctx) {\n\
         \x20\x20\x20\x20if (hi <= lo + 1) { return; }\n\
         \x20\x20\x20\x20size_t n = hi - lo;\n\
         \x20\x20\x20\x20uint8_t *p = base + lo * sz;\n\
         \x20\x20\x20\x20for (size_t i = n / 2; i > 0; i--) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20denim_rt_sift_down(p, i - 1, n, sz, less, ctx);\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20for (size_t end = n - 1; end > 0; end--) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20denim_rt_swap_bytes(p, p + end * sz, sz);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20denim_rt_sift_down(p, 0, end, sz, less, ctx);\n\
         \x20\x20\x20\x20}\n\
         }\n\
         static void denim_rt_sort3(uint8_t *p, size_t a, size_t b, size_t c, size_t sz, denim_rt_less_fn less, void *ctx) {\n\
         \x20\x20\x20\x20if (less(ctx, p + b * sz, p + a * sz)) { denim_rt_swap_bytes(p + a * sz, p + b * sz, sz); }\n\
         \x20\x20\x20\x20if (less(ctx, p + c * sz, p + b * sz)) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20denim_rt_swap_bytes(p + b * sz, p + c * sz, sz);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (less(ctx, p + b * sz, p + a * sz)) { denim_rt_swap_bytes(p + a * sz, p + b * sz, sz); }\n\
         \x20\x20\x20\x20}\n\
         }\n\
         static bool denim_rt_partial_insertion_sort(uint8_t *p, size_t lo, size_t hi, size_t sz, denim_rt_less_fn less, void *ctx) {\n\
         \x20\x20\x20\x20if (hi <= lo + 1) { return true; }\n\
         \x20\x20\x20\x20size_t moved = 0;\n\
         \x20\x20\x20\x20for (size_t i = lo + 1; i < hi; i++) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (less(ctx, p + i * sz, p + (i - 1) * sz)) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (moved >= 8) { return false; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20size_t j = i;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20while (j > lo && less(ctx, p + j * sz, p + (j - 1) * sz)) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20denim_rt_swap_bytes(p + (j - 1) * sz, p + j * sz, sz);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20j--;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20moved++;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20return true;\n\
         }\n\
         static size_t denim_rt_partition_left(uint8_t *p, size_t lo, size_t hi, size_t sz, denim_rt_less_fn less, void *ctx) {\n\
         \x20\x20\x20\x20size_t first = lo;\n\
         \x20\x20\x20\x20size_t last = hi;\n\
         \x20\x20\x20\x20for (;;) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20while (last > first + 1 && less(ctx, p + lo * sz, p + (last - 1) * sz)) { last--; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20while (first + 1 < last && !less(ctx, p + lo * sz, p + (first + 1) * sz)) { first++; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (first + 1 >= last) { break; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20first++;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20last--;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20denim_rt_swap_bytes(p + first * sz, p + last * sz, sz);\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20denim_rt_swap_bytes(p + lo * sz, p + first * sz, sz);\n\
         \x20\x20\x20\x20return first;\n\
         }\n\
         static size_t denim_rt_partition_right(uint8_t *p, size_t lo, size_t hi, size_t sz, denim_rt_less_fn less, void *ctx, bool *already_part) {\n\
         \x20\x20\x20\x20size_t first = lo + 1;\n\
         \x20\x20\x20\x20size_t last = hi;\n\
         \x20\x20\x20\x20while (first < last && less(ctx, p + first * sz, p + lo * sz)) { first++; }\n\
         \x20\x20\x20\x20while (last > first && !less(ctx, p + (last - 1) * sz, p + lo * sz)) { last--; }\n\
         \x20\x20\x20\x20*already_part = (first >= last);\n\
         \x20\x20\x20\x20while (first < last) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20last--;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20denim_rt_swap_bytes(p + first * sz, p + last * sz, sz);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20first++;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20while (first < last && less(ctx, p + first * sz, p + lo * sz)) { first++; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20while (last > first && !less(ctx, p + (last - 1) * sz, p + lo * sz)) { last--; }\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20size_t pivot_pos = first - 1;\n\
         \x20\x20\x20\x20denim_rt_swap_bytes(p + lo * sz, p + pivot_pos * sz, sz);\n\
         \x20\x20\x20\x20return pivot_pos;\n\
         }\n\
         static void denim_rt_sort_unstable(void *base, intptr_t len, size_t sz, denim_rt_less_fn less, void *ctx) {\n\
         \x20\x20\x20\x20if (len <= 1 || base == NULL || sz == 0) { return; }\n\
         \x20\x20\x20\x20size_t total = (size_t)len;\n\
         \x20\x20\x20\x20uint8_t *p = (uint8_t *)base;\n\
         \x20\x20\x20\x20int init_bad = 0;\n\
         \x20\x20\x20\x20for (size_t k = total; k > 1; k >>= 1) { init_bad++; }\n\
         \x20\x20\x20\x20struct { size_t lo; size_t hi; int bad; bool leftmost; } stk[128];\n\
         \x20\x20\x20\x20size_t sp = 0;\n\
         \x20\x20\x20\x20size_t lo = 0, hi = total;\n\
         \x20\x20\x20\x20int bad = init_bad;\n\
         \x20\x20\x20\x20bool leftmost = true;\n\
         \x20\x20\x20\x20for (;;) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20size_t n = hi - lo;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (n <= 24) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20denim_rt_insertion_sort(p, lo, hi, sz, less, ctx);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (sp == 0) { break; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20sp--;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20lo = stk[sp].lo; hi = stk[sp].hi; bad = stk[sp].bad; leftmost = stk[sp].leftmost;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20continue;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20\x20\x20\x20\x20size_t mid = lo + n / 2;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (n > 128) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20denim_rt_sort3(p, lo, mid, hi - 1, sz, less, ctx);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20denim_rt_sort3(p, lo + 1, mid - 1, hi - 2, sz, less, ctx);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20denim_rt_sort3(p, lo + 2, mid + 1, hi - 3, sz, less, ctx);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20denim_rt_sort3(p, mid - 1, mid, mid + 1, sz, less, ctx);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20} else {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20denim_rt_sort3(p, lo, mid, hi - 1, sz, less, ctx);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20\x20\x20\x20\x20denim_rt_swap_bytes(p + lo * sz, p + mid * sz, sz);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (!leftmost && !less(ctx, p + (lo - 1) * sz, p + lo * sz)) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20size_t pivot_pos = denim_rt_partition_left(p, lo, hi, sz, less, ctx);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20lo = pivot_pos + 1;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20leftmost = false;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20continue;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20\x20\x20\x20\x20bool already_part = false;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20size_t pivot_pos = denim_rt_partition_right(p, lo, hi, sz, less, ctx, &already_part);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20size_t l_size = pivot_pos - lo;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20size_t r_size = hi - (pivot_pos + 1);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20bool unbalanced = (l_size < n / 8) || (r_size < n / 8);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (unbalanced) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (bad == 0) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20denim_rt_heapsort(p, lo, hi, sz, less, ctx);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (sp == 0) { break; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20sp--;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20lo = stk[sp].lo; hi = stk[sp].hi; bad = stk[sp].bad; leftmost = stk[sp].leftmost;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20continue;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20bad--;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (l_size >= 24) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20denim_rt_swap_bytes(p + lo * sz, p + (lo + l_size / 4) * sz, sz);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20denim_rt_swap_bytes(p + (pivot_pos - 1) * sz, p + (pivot_pos - l_size / 4) * sz, sz);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (r_size >= 24) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20denim_rt_swap_bytes(p + (pivot_pos + 1) * sz, p + (pivot_pos + 1 + r_size / 4) * sz, sz);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20denim_rt_swap_bytes(p + (hi - 1) * sz, p + (hi - 1 - r_size / 4) * sz, sz);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20\x20\x20\x20\x20} else if (already_part) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (denim_rt_partial_insertion_sort(p, lo, pivot_pos, sz, less, ctx)\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20&& denim_rt_partial_insertion_sort(p, pivot_pos + 1, hi, sz, less, ctx)) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (sp == 0) { break; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20sp--;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20lo = stk[sp].lo; hi = stk[sp].hi; bad = stk[sp].bad; leftmost = stk[sp].leftmost;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20continue;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (sp >= 128) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20denim_rt_heapsort(p, lo, hi, sz, less, ctx);\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20if (sp == 0) { break; }\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20sp--;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20lo = stk[sp].lo; hi = stk[sp].hi; bad = stk[sp].bad; leftmost = stk[sp].leftmost;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20continue;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (l_size < r_size) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20stk[sp].lo = pivot_pos + 1; stk[sp].hi = hi; stk[sp].bad = bad; stk[sp].leftmost = false;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20sp++;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20hi = pivot_pos;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20} else {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20stk[sp].lo = lo; stk[sp].hi = pivot_pos; stk[sp].bad = bad; stk[sp].leftmost = leftmost;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20sp++;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20lo = pivot_pos + 1;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20leftmost = false;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20}\n\
         }\n",
    );
}

fn print_seq_search(out: &mut String) {
    out.push_str(
        "static intptr_t denim_rt_lower_bound(const void *base, intptr_t len, size_t sz, const void *target, denim_rt_less_fn less, void *ctx) {\n\
         \x20\x20\x20\x20if (len <= 0 || base == NULL || sz == 0) { return 0; }\n\
         \x20\x20\x20\x20const uint8_t *p = (const uint8_t *)base;\n\
         \x20\x20\x20\x20size_t lo = 0;\n\
         \x20\x20\x20\x20size_t hi = (size_t)len;\n\
         \x20\x20\x20\x20while (lo < hi) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20size_t mid = lo + (hi - lo) / 2;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (less(ctx, p + mid * sz, target)) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20lo = mid + 1;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20} else {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20hi = mid;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20return (intptr_t)lo;\n\
         }\n\
         static bool denim_rt_binary_search(const void *base, intptr_t len, size_t sz, const void *target, denim_rt_less_fn less, void *ctx, intptr_t *out_idx) {\n\
         \x20\x20\x20\x20intptr_t idx = denim_rt_lower_bound(base, len, sz, target, less, ctx);\n\
         \x20\x20\x20\x20if (idx < len && base != NULL) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20const uint8_t *p = (const uint8_t *)base;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20if (!less(ctx, target, p + (size_t)idx * sz)) {\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20*out_idx = idx;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20\x20return true;\n\
         \x20\x20\x20\x20\x20\x20\x20\x20}\n\
         \x20\x20\x20\x20}\n\
         \x20\x20\x20\x20return false;\n\
         }\n",
    );
}
