# jsmn Port Notes

Original C: [`jsmn.h`](./jsmn.h) (MIT License, Copyright (c) 2010 Serge Zaitsev, with `JSMN_PARENT_LINKS` enabled and runtime `strict: bool`).
Proto port: [`jsmn.pk`](./jsmn.pk).

## C Idioms -> Proto Features

- **Negative error codes (`JSMN_ERROR_NOMEM`, `INVAL`, `PART`) -> `Result[int in 0..=tokens.len, ParseError]`:** callers match `ParseError` exhaustively and learn `0 <= n <= tokens.len` on `Ok` via `CNT-03`, with no negative-return ambiguity.
- **Overloaded `tokens == NULL` count-only mode -> separate `parse` and `count` methods:** avoids a dummy buffer or `count_only` flag and lets `parse` promise `0..=tokens.len` while `count` promises `>= 0`.
- **In-place `parser->pos` mutation + error rollback + `goto found` -> pure `scan_string` / `scan_primitive` functions:** taking `start: int in 0..js.len` and returning `Result[int in start..js.len, ParseError]` / `Result[int in start..=js.len, ParseError]` removed 8 error-path `parser->pos = start` rollbacks and proved 100% of checks in both scanners.
- **`JSMN_UNDEFINED = 0` sentinel -> `Option[TokenKind]`:** `Option` zero-initializes to `None` (`TYP-20`), so callers can allocate `[N]Token{}` directly while matching `TokenKind` exhaustively.
- **Struct invariants (`Parser` + `Token`) and `Token` methods (`open`, `close`, `fill`, `add_child`):** `Parser` carries `pos >= 0`, `toknext >= 0`, `toksuper >= -1`, and `assert(toksuper < toknext)`. Encapsulating token writes in `Token` methods avoids re-checking slice-element rules at every field assignment (`CNT-06`).
- **`switch`/`case` with char ranges and multi-patterns, `if ... then ... else ...`, and loop-top `assert` invariants (`CNT-09`):** replaced C's fallthrough `switch`, ternary `?:`, and 3-part `for` loops.

## What the Language Made Awkward

- **No `string.bytes()` or `b"..."` byte-string literals:** `string` cannot be indexed or viewed as `[]u8` yet (`TYP-24`), and `['{', '}']` defaults to `[2]int`, so test inputs had to be written as `[u8('{'), '}', ...]`.
- **Slice-element method calls forget unrelated facts:** calling `tokens[i].add_child()` or `tokens[i].fill(...)` invalidates Layer 1's facts about `self.*` and `tokens.len` inside `Parser.parse`, forcing 5 loop-top `assert`s and leaving several checks unproved until call summaries track disjoint write effects.
- **Every-element parent-link invariant cannot be expressed:** `Token.parent` is only `int >= -1`, not `< token_index < toknext`, so following `tokens[idx].parent` and restoring `self.toksuper = tokens[idx].parent` leaves bounds and `toksuper < toknext` checks at runtime.
- **Merged `&&` in `for` conditions:** writing `for self.pos < js.len && js[self.pos] != 0` hid `self.pos < js.len` from the loop body; splitting `if c == 0 { break }` inside `for self.pos < js.len` fixed both the double index read and the proof.
