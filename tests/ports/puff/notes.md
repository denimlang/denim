# puff Port Notes

Original C: [`puff.c`](./puff.c) and [`puff.h`](./puff.h) (zlib license, Copyright (C) 2002-2013 Mark Adler, version 2.3).
Proto ports: [`puff.pk`](./puff.pk) (honest baseline, no proof-only bitmasks) and [`puff_masked.pk`](./puff_masked.pk) (kept as a record of what the proof-only bitmasks and `test assert` buy today).

## C Idioms -> Proto Features

- **`setjmp`/`longjmp` + 13 integer return codes (`2, 1, 0, -1..-11`) -> `Result[int in 0..=out.len, PuffError]` + `?`:** every error path propagates cleanly with `?` and zero `setjmp` state, while `Ok` promises the written length is in `0..=out.len` (`CNT-03`).
- **`struct state` raw pointers (`in`, `inlen`, `incnt`, `bitbuf`, `bitcnt`) -> first-class read-only view struct `BitReader` (`TYP-09`, `TYP-03`):** borrows `input: []u8`, uses `hold: w32` for wrapping bit-buffer shifts, and carries `pos: int >= 0`, `count: int in 0..=7`, and `assert(pos <= input.len)`. Both `self.count = count - need` in `BitReader.bits` and `r.count = left` in `decode` prove `0..=7` directly with no masks.
- **Unchecked C comment "assumes `0 <= length[i] <= MAXBITS`" -> `type CodeLen = u8 in 0..=15` (`CNT-02`):** `build_huffman` takes `lengths: []CodeLen`, proving `count[len]` and `offs[len]` in bounds with zero manual checks or masks. `ExtraBits` (`0..=16`) and `ClIndex` (`0..=18`) similarly document the constant lookup tables.
- **`struct huffman` -> `struct Huffman` with `assert(valid_counts(count, n))` (`CNT-06`):** enforces that the per-length symbol counts sum to at most `n` at construction in every build.
- **Non-thread-safe `static int virgin = 1` in C `fixed()` -> precomputed `const FIXED_LIT` / `const FIXED_DIST` (`STM-11`):** zero mutable globals, zero runtime table rebuild, and zero heap allocation (all tests run under `with Alloc.none`).
- **`switch`/`case` ranges (`case 0..=255:`, `case 256:`), `for i in 0..n`, and byte-slice views (`r.input[r.pos..]`, `lengths[0..nlen]`, `lengths[nlen..total]`):** replace C's nested ternary block dispatch, `do..while`, and manual pointer arithmetic.

## What the Language Made Awkward

All 19 remaining runtime checks in `puff.pk` (7 of which had been hidden by proof-only bitmasks in `puff_masked.pk`) point to concrete prover or language gaps:

- **Bit-masking upper bounds on `w32` (`BitReader.bits` line 84):** `mask := (w32(1) << need) - 1` with `need in 0..=16` bounds `val & mask` to `0..=65535`, but the prover does not infer `(1 << need) - 1` bit-width ranges across `w32 -> u32 -> int`. Previously hidden by `& 0xFFFF`, removing the mask leaves both `int(u32(val & mask))` (fits in `int`) and `return Ok(...)` (`result in 0..=65535`) at runtime.
- **Element rules on `const` lookup tables (`codes` lines 338, 345):** `LEN_EXTRA: [29]ExtraBits`, `DIST_EXTRA: [30]ExtraBits`, and `CL_ORDER: [19]ClIndex` carry subset element types, but reading from a `const` array does not yet assume its element rule. Previously hidden by `& 15` on `LEN_EXTRA[li]` and `DIST_EXTRA[di]`, removing the masks leaves `need in 0..=16` at runtime (and `dynamic_tables` line 380 still carries an explicit `if ord >= 19` guard after reading `CL_ORDER[i]`).
- **No dynamic bit-width return rule (`0..(1 << need)`) on `BitReader.bits` (`dynamic_tables` lines 372, 379, 383):** `bits(need)` can only promise `int in 0..=65535`, so callers lose the tighter `0..=(1 << need) - 1` bound for small constant `need`. Removing `& 15` on `ncode := r.bits(4)? + 4` leaves `CL_ORDER[i]` bounds (`i < 19`) at runtime; removing `& 7` on `r.bits(3)?` leaves both `u8(...)` range and `CodeLen(...)` (`0..=15`) at runtime.
- **Subset element-type rules on array writes (`dynamic_tables` lines 383, 399, 421):** writing a `CodeLen` value into `[19]CodeLen` or `[MAX_CODES]CodeLen` (`cl[ord] = CodeLen(...)`, `lengths[i] = CodeLen(u8(sym))`, `lengths[cur] = rep_len`) still emits an unproved `elem in 0..=15` check because the prover does not preserve subset-type facts across `CodeLen(...)` and array element writes.
- **Loop-accumulated struct invariant (`build_huffman` lines 183, 225):** `assert(valid_counts(count, n))` walks `count[1..=15]`; the prover cannot yet prove loop-sum invariants in pure helper functions, so both `Huffman{...}` constructions run `valid_counts` at runtime (`2 walk a list`).
- **Multi-variable linear relations and call-return bounds (`stored` line 308, `dynamic_tables` lines 421, 436, `puff` lines 458, 460, 463):** `out.len - (tail.len - n)` in `start..=out.len`, `nlen <= total` and `ndist <= lengths[nlen..total].len` from `total := nlen + ndist`, `cur < 316` through `end := i + run`, and keeping `at in 0..=out.len` across calls returning `int in start..=out.len` in `puff` remain at runtime.
- **Slice vs string literal `==` in tests:** tests use a tiny `eq_bytes(got: []u8, want: []u8)` helper so slices like `out[0..5]` can be compared against string literals (which coerce to `[]u8` at a typed parameter).
