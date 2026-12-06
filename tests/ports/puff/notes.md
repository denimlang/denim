# puff Port Notes

Original C: [`puff.c`](./puff.c) and [`puff.h`](./puff.h) (zlib license, Copyright (C) 2002-2013 Mark Adler, version 2.3).
Proto port: [`puff.pk`](./puff.pk).

## C Idioms -> Proto Features

- **`setjmp`/`longjmp` + 13 integer return codes (`2, 1, 0, -1..-11`) -> `Result[int in 0..=out.len, PuffError]` + `?`:** every error path propagates cleanly with `?` and zero `setjmp` state, while `Ok` promises the written length is in `0..=out.len` (`CNT-03`).
- **`struct state` raw pointers (`in`, `inlen`, `incnt`) -> view struct `BitReader` (`TYP-09`):** borrows `input: []u8` inside `with mut r := BitReader{...}` and carries `pos >= 0`, `count in 0..=23`, and `assert(pos <= input.len)`, eliminating manual pointer/length threading and proving 100% of `BitReader.bits` in Layer 1 (`prove/`).
- **Unchecked C comment "assumes `0 <= length[i] <= MAXBITS`" -> `type CodeLen = u8 in 0..=15` (`CNT-02`):** `build_huffman` takes `lengths: []CodeLen`, proving `count[lengths[s]]` in bounds with zero manual checks. `ExtraBits` (`0..=16`) and `ClIndex` (`0..=18`) similarly document the constant lookup tables.
- **`struct huffman` + `offs[]` -> `struct Huffman` with `assert(fits(count, offs, n))` (`CNT-06`):** enforces the table bounds invariant at construction; `fits` itself is 100% proved once `offs[len]` is bound to a local `o`.
- **Non-thread-safe `static int virgin = 1` in C `fixed()` -> pure stack-allocated `fixed_tables()`:** zero mutable globals and zero heap allocation.
- **`switch`/`case` ranges (`case 0..=255:`, `case 256:`), `for i in 0..n`, and loop-top `assert` invariants (`CNT-09`):** replaced C's nested ternary block dispatch, `do..while`, and manual pointer arithmetic.

## What the Language Made Awkward

- **Paused `certify/` draft rejects view-struct functions:** `prove/` proves 194 of 249 checks in `puff.pk` (including all 19 in `BitReader.bits`), but the old uncommitted `certify/` draft rejects edges in all 6 functions taking `BitReader` (149 checks), demoting them to `"unreachable"` runtime checks until the M5c certifier rewrite (items 15–18).
- **No `T(x)` constructor for subset types, and element rules on writes/consts:** writing `CodeLen(x)` fails (`u8(x)` must be used instead), writing a constant like `lengths[s] = 8` into `[N]CodeLen` still emits an unproved `elem in 0..=15` check, and reading from `const` arrays (`LEN_EXTRA`, `DIST_EXTRA`, `CL_ORDER`) does not yet assume their element-type rules (`ExtraBits`, `ClIndex`).
- **No dynamic bit-width return rule (`0..(1 << need)`):** `BitReader.bits(need)` can only promise `0..=65535`, so callers like `r.bits(4)` and `r.bits(3)` in `dynamic_tables` lose their tighter upper bounds (`< 16`, `< 8`).
- **3-variable linear inequalities and loop counters:** writing the overflow-safe C check `n > r.input.len - from` cannot prove `from + i < r.input.len` in 2-variable difference logic, and `for _ in 0..len { out[at] = ...; at += 1 }` needs counter inference (M5d).
- **Slice vs fixed-array `==`:** `out[0..5] == [u8('H'), ...]` is rejected (`cannot compare []u8 and [5]u8`), requiring `exp := [...]; assert(out[0..5] == exp[..])`.
