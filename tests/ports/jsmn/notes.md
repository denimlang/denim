# jsmn Port Notes

Original C: [`jsmn.h`](./jsmn.h) (MIT License, Copyright (c) 2010 Serge Zaitsev, with `JSMN_PARENT_LINKS` enabled and runtime `strict: bool`).
Denim port: [`jsmn.den`](./jsmn.den).

## C Idioms -> Denim Features

- **Negative error codes (`JSMN_ERROR_NOMEM`, `INVAL`, `PART`) -> `Result[int in 0..=tokens.len, ParseError]` + `?`:** callers match `ParseError` exhaustively and learn `0 <= n <= tokens.len` on `Ok`, with no negative-return ambiguity.
- **Overloaded `tokens == NULL` count-only mode -> separate `parse` and `count` methods:** avoids a dummy buffer or `count_only` flag and lets `parse` promise `0..=tokens.len` while `count` promises `>= 0`.
- **In-place `parser->pos` mutation + error rollback + `goto found` -> pure `scan_string` / `scan_primitive` functions:** taking `start: int in 0..js.len` and returning `Result[int in start..js.len, ParseError]` / `Result[int in start..=js.len, ParseError]` removes 8 error-path `parser->pos = start` rollbacks and proves 100% of checks in both scanners.
- **`JSMN_UNDEFINED = 0` sentinel -> `Option[TokenKind]`:** `Option` zero-initializes to `None`, so callers can allocate `[N]Token{}` directly while matching `TokenKind` exhaustively.
- **Zero-copy token text views:** `Token.text(self, src: string) -> Option[string]` returns `Some(src[self.start..self.end])` with zero allocation, and all tests run under `with Alloc.none`.
- **Struct invariants (`Parser` + `Token`), constructors (`Token.opened`, `Token.filled`), and `defer`:** `Parser` carries `pos >= 0`, `toknext >= 0`, `toksuper >= -1`, and `assert(toksuper < toknext)`. `Parser.parse` caches `pos`, `toknext`, and `toksuper` in locals and restores them in a `defer` block on every exit path.
- **`switch`/`case` with char ranges and multi-patterns, `if ... then ... else ...`, and `for tok in tokens[0..toknext]`:** replace C's fallthrough `switch`, ternary `?:`, and manual pointer loops.

## Why it trails C (1.26x at -O2, 2026-12-08)
- `Token` is 40 bytes against C's 20: its four fields are 64-bit `int`, C's are 32-bit, so each pass writes twice the memory.
- `scan_string` returns a 24-byte `Result`, which does not fit in two registers when clang leaves it out of line (the M7 `Result` layout idea in plan.md).

## What the Language Made Awkward

5 checks remain at runtime in `jsmn.den` (189 of 194 proved):

- **Slice-element field writes drop RHS range facts (`Parser.parse` lines 119, 146, 181; `close_container` line 275):** writing `tokens[toksuper].size = sz + 1` (with `0 <= sz < tokens.len` guarded immediately above) and `tokens[idx].end = end_pos` (with `end_pos: int >= 0`) still emits runtime `size >= 0` and `end >= -1` checks, accounting for 4 of the 5 remaining runtime checks.
- **Compound `||` guard upper bound lost at call site (`Parser.parse` line 132):** after `if toknext < 1 || toknext > tokens.len || toksuper < -1 || toksuper >= toknext { return Err(...) }` on line 129, the prover retains `toknext >= 1` but loses `toknext <= tokens.len` at `close_container(mut tokens, toknext, ...)` (`toknext in 1..=tokens.len`), accounting for the 5th runtime check.
- **Facts dropped across `mut` field/element writes (K2):** `Parser.parse` copies `self.pos`, `self.toknext`, and `self.toksuper` into locals (restoring via `defer`) and keeps explicit `toknext` / `sz` checks in the loop so writes to `tokens[i]` do not invalidate facts about `self.*`.
- **Every-element parent-link invariant cannot be expressed:** `Token.parent` is only `int >= -1`, not `< token_index < toknext`, so `Parser.parse` and `close_container` explicitly guard `parent >= -1 && parent < toknext` (and `tokens[parent].size < tokens.len`) before indexing `tokens` or restoring `toksuper`.
- **Escaping `{` and `}` in JSON string literals:** string literals now coerce directly to `[]u8` parameters in tests, but because double-quoted strings support `{expr}` interpolation and raw strings (`` `...` ``) are not built yet, JSON test fixtures must write `\{` and `\}`.
