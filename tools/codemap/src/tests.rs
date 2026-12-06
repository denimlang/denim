//! Unit tests for `codemap` extraction, formatting, finding, and checking.

use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicUsize, Ordering};

use crate::extract::parse_file;
use crate::format::{check_workspace, format_find, format_items, format_overview};
use crate::workspace::{discover_crates, resolve_target};

static TMP_SEQ: AtomicUsize = AtomicUsize::new(0);

fn make_temp_workspace() -> PathBuf {
    let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!("codemap_test_{}_{}", std::process::id(), id));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("create temp workspace");
    dir
}

#[test]
fn extracts_module_doc_and_all_item_kinds() {
    let src = "\
//! Sample module summary
//! spanning two lines.
//!
//! Second paragraph ignored.

/// A helper struct
/// with wrapped docs.
///
/// Extra details ignored.
pub(crate) struct StmtCx<'a> {
    pub x: &'a str,
}

pub enum Mode { A, B }

pub trait Runner {
    /// Run once.
    fn run(&self);
    type Out;
    const LIMIT: usize = 4;
}

impl Runner for StmtCx<'_> {
    type Out = usize;
    const LIMIT: usize = 8;

    /// Multi-line signature.
    fn run(
        &self,
    ) {
        let _ = self.x;
    }
}

pub const ONE: usize = 1;
pub static COUNT: usize = 0;
pub type Alias = u32;
pub mod child;

mod inline_mod {
    pub fn inner() {}
}
";
    let parsed = parse_file(src).expect("parse sample");
    assert_eq!(
        parsed.module_doc.as_deref(),
        Some("Sample module summary spanning two lines.")
    );

    let sigs: Vec<_> = parsed
        .items
        .iter()
        .map(|i| {
            (
                i.line,
                i.end_line,
                i.depth,
                i.name.as_deref(),
                i.signature.as_str(),
                i.doc.as_deref(),
            )
        })
        .collect();

    assert_eq!(
        sigs,
        vec![
            (
                10,
                12,
                0,
                Some("StmtCx"),
                "pub(crate) struct StmtCx<'a>",
                Some("A helper struct with wrapped docs."),
            ),
            (14, 14, 0, Some("Mode"), "pub enum Mode", None),
            (16, 21, 0, Some("Runner"), "pub trait Runner", None),
            (18, 18, 1, Some("run"), "fn run(&self)", Some("Run once.")),
            (19, 19, 1, Some("Out"), "type Out", None),
            (20, 20, 1, Some("LIMIT"), "const LIMIT: usize = 4", None),
            (23, 33, 0, None, "impl Runner for StmtCx<'_>", None),
            (24, 24, 1, Some("Out"), "type Out = usize", None),
            (25, 25, 1, Some("LIMIT"), "const LIMIT: usize = 8", None),
            (
                28,
                32,
                1,
                Some("run"),
                "fn run(&self)",
                Some("Multi-line signature.")
            ),
            (35, 35, 0, Some("ONE"), "pub const ONE: usize = 1", None),
            (
                36,
                36,
                0,
                Some("COUNT"),
                "pub static COUNT: usize = 0",
                None
            ),
            (37, 37, 0, Some("Alias"), "pub type Alias = u32", None),
            (38, 38, 0, Some("child"), "pub mod child", None),
            (40, 42, 0, Some("inline_mod"), "mod inline_mod", None),
            (41, 41, 1, Some("inner"), "pub fn inner()", None),
        ]
    );
}

#[test]
fn truncates_multiline_const_at_equals() {
    let src = "\
//! Constants test.

const LONG: &[&str] = &[
    \"a\",
    \"b\",
];
";
    let parsed = parse_file(src).expect("parse");
    assert_eq!(parsed.items.len(), 1);
    assert_eq!(parsed.items[0].line, 3);
    assert_eq!(parsed.items[0].end_line, 6);
    assert_eq!(parsed.items[0].signature, "const LONG: &[&str]");
}

#[test]
fn workspace_modes_and_check_end_to_end() {
    let root = make_temp_workspace();
    fs::write(
        root.join("Cargo.toml"),
        "[workspace]\nmembers = [\"compiler/*\"]\n",
    )
    .unwrap();
    let krate = root.join("compiler/demo");
    fs::create_dir_all(krate.join("src")).unwrap();
    fs::create_dir_all(krate.join("target")).unwrap();
    fs::write(
        krate.join("Cargo.toml"),
        "[package]\nname = \"proto-demo\"\nversion = \"0.0.0\"\n",
    )
    .unwrap();
    fs::write(
        krate.join("src/lib.rs"),
        "//! Demo crate\n//! overview.\n//!\n//! Ignored second paragraph.\n\npub mod sub;\n",
    )
    .unwrap();
    fs::write(
        krate.join("src/sub.rs"),
        "/// Do work.\npub fn do_work() {\n    let _ = 1;\n}\n",
    )
    .unwrap();
    // Should be ignored because it is under target/.
    fs::write(krate.join("target/generated.rs"), "pub fn ignored() {}\n").unwrap();

    let crates = discover_crates(&root).expect("discover");
    assert_eq!(crates.len(), 1);
    assert_eq!(crates[0].name, "demo");
    assert_eq!(crates[0].files.len(), 2);

    let check = check_workspace(&crates, &root).expect("check");
    assert_eq!(check.checked, 2);
    assert_eq!(check.missing, vec!["compiler/demo/src/sub.rs"]);

    let overview = format_overview(&crates).expect("overview");
    assert!(overview.contains("demo: Demo crate overview."));
    assert!(!overview.contains("Ignored second paragraph"));
    assert!(overview.contains("src/sub.rs"));

    let files = resolve_target("demo", &root, &root, &crates).expect("resolve crate");
    let items = format_items(&files, &root).expect("items");
    assert!(items.contains("compiler/demo/src/sub.rs"));
    assert!(items.contains("L2-4"));
    assert!(items.contains("pub fn do_work()"));
    assert!(items.contains("Do work."));

    let found = format_find("do_work", &crates, &root).expect("find");
    assert_eq!(found, "compiler/demo/src/sub.rs:2-4  pub fn do_work()\n");

    let _ = fs::remove_dir_all(&root);
}
