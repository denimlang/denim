//! Lexer unit tests for keywords, literals, string interpolation, comments, and Go-style newlines.

use crate::{TokenKind, lex};

use super::{lex_kinds, parse_single_error_rendered};

#[test]
fn lexes_all_keywords_including_reserved() {
    let src = "fn struct impl const pub mut if then else for in return break continue true false self switch case default or own use with defer unsafe enum type";
    assert_eq!(
        lex_kinds(src),
        vec![
            TokenKind::Fn,
            TokenKind::Struct,
            TokenKind::Ident("impl".to_string()),
            TokenKind::Const,
            TokenKind::Pub,
            TokenKind::Mut,
            TokenKind::If,
            TokenKind::Then,
            TokenKind::Else,
            TokenKind::For,
            TokenKind::In,
            TokenKind::Return,
            TokenKind::Break,
            TokenKind::Continue,
            TokenKind::True,
            TokenKind::False,
            TokenKind::SelfKw,
            TokenKind::Switch,
            TokenKind::Case,
            TokenKind::Default,
            TokenKind::Or,
            TokenKind::Own,
            TokenKind::Use,
            TokenKind::With,
            TokenKind::Defer,
            TokenKind::Unsafe,
            TokenKind::Enum,
            TokenKind::Type,
            TokenKind::Eof,
        ]
    );
}

#[test]
fn lexes_identifiers_case_sensitive() {
    let src = "foo Foo FOO _bar int i8 u64 w32 bool string Env a1_2";
    assert_eq!(
        lex_kinds(src),
        vec![
            TokenKind::Ident("foo".into()),
            TokenKind::Ident("Foo".into()),
            TokenKind::Ident("FOO".into()),
            TokenKind::Ident("_bar".into()),
            TokenKind::Ident("int".into()),
            TokenKind::Ident("i8".into()),
            TokenKind::Ident("u64".into()),
            TokenKind::Ident("w32".into()),
            TokenKind::Ident("bool".into()),
            TokenKind::Ident("string".into()),
            TokenKind::Ident("Env".into()),
            TokenKind::Ident("a1_2".into()),
            TokenKind::Eof,
        ]
    );
}

#[test]
fn lexes_integer_literals() {
    let src = "0 42 1_000_000 0xFF 0X1a_2B 0b1010_0101 0B11 0o755 0O10 18446744073709551615";
    assert_eq!(
        lex_kinds(src),
        vec![
            TokenKind::IntLit(0),
            TokenKind::IntLit(42),
            TokenKind::IntLit(1_000_000),
            TokenKind::IntLit(0xFF),
            TokenKind::IntLit(0x1a2b),
            TokenKind::IntLit(0b1010_0101),
            TokenKind::IntLit(0b11),
            TokenKind::IntLit(0o755),
            TokenKind::IntLit(0o10),
            TokenKind::IntLit(u128::from(u64::MAX)),
            TokenKind::Eof,
        ]
    );
}

#[test]
fn lexes_strings_and_escapes() {
    let src = r#""hello" "" "a\nb\rc\td\\e\"f\0g" "\{literal\}""#;
    assert_eq!(
        lex_kinds(src),
        vec![
            TokenKind::StringLit("hello".into()),
            TokenKind::StringLit(String::new()),
            TokenKind::StringLit("a\nb\rc\td\\e\"f\0g".into()),
            TokenKind::StringLit("{literal}".into()),
            TokenKind::Eof,
        ]
    );
}

#[test]
fn lexes_interpolated_string_tokens() {
    let src = r#""sum is {total}" "{a} + {b} = {a + b}""#;
    assert_eq!(
        lex_kinds(src),
        vec![
            TokenKind::InterpStart("sum is ".into()),
            TokenKind::Ident("total".into()),
            TokenKind::InterpEnd(String::new()),
            TokenKind::InterpStart(String::new()),
            TokenKind::Ident("a".into()),
            TokenKind::InterpMid(" + ".into()),
            TokenKind::Ident("b".into()),
            TokenKind::InterpMid(" = ".into()),
            TokenKind::Ident("a".into()),
            TokenKind::Plus,
            TokenKind::Ident("b".into()),
            TokenKind::InterpEnd(String::new()),
            TokenKind::Eof,
        ]
    );
}

#[test]
fn lexes_all_operators_and_delimiters() {
    let src = "+ - * / % ++ & | ^ ~ << >> && || ! == != < <= > >= := = += -= *= /= %= &= |= ^= <<= >>= .. ..= -> . , : ? ( ) [ ] { }";
    assert_eq!(
        lex_kinds(src),
        vec![
            TokenKind::Plus,
            TokenKind::Minus,
            TokenKind::Star,
            TokenKind::Slash,
            TokenKind::Percent,
            TokenKind::PlusPlus,
            TokenKind::Amp,
            TokenKind::Pipe,
            TokenKind::Caret,
            TokenKind::Tilde,
            TokenKind::Shl,
            TokenKind::Shr,
            TokenKind::AmpAmp,
            TokenKind::PipePipe,
            TokenKind::Bang,
            TokenKind::EqEq,
            TokenKind::BangEq,
            TokenKind::Lt,
            TokenKind::LtEq,
            TokenKind::Gt,
            TokenKind::GtEq,
            TokenKind::ColonEq,
            TokenKind::Eq,
            TokenKind::PlusEq,
            TokenKind::MinusEq,
            TokenKind::StarEq,
            TokenKind::SlashEq,
            TokenKind::PercentEq,
            TokenKind::AmpEq,
            TokenKind::PipeEq,
            TokenKind::CaretEq,
            TokenKind::ShlEq,
            TokenKind::ShrEq,
            TokenKind::DotDot,
            TokenKind::DotDotEq,
            TokenKind::Arrow,
            TokenKind::Dot,
            TokenKind::Comma,
            TokenKind::Colon,
            TokenKind::Question,
            TokenKind::LParen,
            TokenKind::RParen,
            TokenKind::LBracket,
            TokenKind::RBracket,
            TokenKind::LBrace,
            TokenKind::RBrace,
            TokenKind::Eof,
        ]
    );
}

#[test]
fn lexes_comments_and_go_newline_rule() {
    let src = "\
// leading comment
a +
b /* inline */
return // ends statement
/* nested /* block */
   with newline */
x
";
    assert_eq!(
        lex_kinds(src),
        vec![
            TokenKind::Ident("a".into()),
            TokenKind::Plus,
            TokenKind::Ident("b".into()),
            TokenKind::Newline,
            TokenKind::Return,
            TokenKind::Newline,
            TokenKind::Ident("x".into()),
            TokenKind::Newline,
            TokenKind::Eof,
        ]
    );
}

#[test]
fn lexes_block_comment_newline_as_statement_terminator() {
    let src = "a /*\n*/ b";
    assert_eq!(
        lex_kinds(src),
        vec![
            TokenKind::Ident("a".into()),
            TokenKind::Newline,
            TokenKind::Ident("b".into()),
            TokenKind::Eof,
        ]
    );
}

#[test]
fn lex_reports_invalid_literals_and_escapes() {
    assert!(!lex("0x").errors.is_empty());
    assert!(!lex("0b102").errors.is_empty());
    assert!(!lex("0o89").errors.is_empty());
    assert!(!lex("123abc").errors.is_empty());
    assert!(
        !lex("9999999999999999999999999999999999999999")
            .errors
            .is_empty()
    );
    assert!(!lex(r#""unterminated"#).errors.is_empty());
    assert!(!lex("\"line\nbreak\"").errors.is_empty());
    assert!(!lex(r#""bad \q escape""#).errors.is_empty());
    assert!(!lex(r#""unescaped }""#).errors.is_empty());
    assert!(!lex("/* unterminated").errors.is_empty());
    assert!(!lex("@").errors.is_empty());
    // Leading zeros rejected, plain `0` accepted.
    assert!(lex("0").errors.is_empty());
    assert_eq!(lex("0755").errors.len(), 1);
    assert_eq!(lex("089").errors.len(), 1);
    assert_eq!(lex("00").errors.len(), 1);
}

#[test]
fn lexes_character_literals_and_rejects_non_ascii_utf8() {
    let src = "fn f() {\n    a := 'a'\n    nl := '\\n'\n    t := '\\t'\n    cr := '\\r'\n    z := '\\0'\n    bs := '\\\\'\n    sq := '\\''\n    hx := '\\x7F'\n}\n";
    let lexed = lex(src);
    assert!(lexed.errors.is_empty(), "errors: {:?}", lexed.errors);
    let chars: Vec<u8> = lexed
        .tokens
        .iter()
        .filter_map(|t| match t.kind {
            TokenKind::CharLit(b) => Some(b),
            _ => None,
        })
        .collect();
    assert_eq!(
        chars,
        vec![b'a', b'\n', b'\t', b'\r', 0, b'\\', b'\'', 0x7F]
    );

    let non_ascii =
        parse_single_error_rendered("fn f(c: u8) {\n    if c == 'é' {\n        return\n    }\n}\n");
    assert!(
        non_ascii.contains("test.den:2:13: `'é'` is not one byte"),
        "{non_ascii}"
    );
    assert!(
        non_ascii.contains("in UTF-8, é is two bytes (0xC3 0xA9)"),
        "{non_ascii}"
    );
    assert!(
        non_ascii.contains("  hint: compare text instead:  if s.starts_with(\"é\") {"),
        "{non_ascii}"
    );

    let empty = parse_single_error_rendered("fn f() {\n    x := ''\n}\n");
    assert!(empty.contains("empty character literal"), "{empty}");

    let multi = parse_single_error_rendered("fn f() {\n    x := 'ab'\n}\n");
    assert!(multi.contains("`'ab'` is not one byte"), "{multi}");
}

#[test]
fn lexes_raw_strings_multiline_crlf_and_unterminated() {
    let src = "fn f() {\n    a := ``\n    b := `{\"id\": 1, \"p\": \"a\\nb\"}`\n    c := `line1\n        line2`\n    d := `x\r\ny`\n}\n";
    let lexed = lex(src);
    assert!(lexed.errors.is_empty(), "errors: {:?}", lexed.errors);
    let strings: Vec<&str> = lexed
        .tokens
        .iter()
        .filter_map(|t| match &t.kind {
            TokenKind::StringLit(s) => Some(s.as_str()),
            _ => None,
        })
        .collect();
    assert_eq!(
        strings,
        vec![
            "",
            "{\"id\": 1, \"p\": \"a\\nb\"}",
            "line1\n        line2",
            "x\ny",
        ]
    );

    let nl_count = lexed
        .tokens
        .iter()
        .filter(|t| matches!(t.kind, TokenKind::Newline))
        .count();
    assert_eq!(nl_count, 5, "raw string closes end statements");

    let unclosed = lex("fn f() {\n    s := `hello\nworld");
    assert_eq!(unclosed.errors.len(), 1);
    assert!(
        unclosed.errors[0].message.contains("unclosed raw string"),
        "{:?}",
        unclosed.errors
    );
}
