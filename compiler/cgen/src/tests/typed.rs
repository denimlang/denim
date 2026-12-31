//! Every expression in the C tree carries its type. These tests check that the types agree with
//! each other, over every program in `tests/run`.

mod runtime_sigs;
mod walk;

use std::collections::BTreeMap;
use std::fs;

use denim_mir::MirModule;

/// Each kind of disagreement, with how often it was seen and where first.
type Found = BTreeMap<String, (usize, String)>;

/// Checks the C tree of `mir`, as a program and, when it has `test` blocks, as their harness.
fn check_mir(mir: &MirModule, runtime: &runtime_sigs::Signatures, name: &str, found: &mut Found) {
    walk::check_file(&crate::emit::build_c_file(mir), runtime, name, found);
    if !mir.tests.is_empty() {
        let mut harness = mir.clone();
        harness.test_harness = true;
        walk::check_file(&crate::emit::build_c_file(&harness), runtime, name, found);
    }
}

fn assert_none(found: &Found) {
    let report: Vec<String> = found
        .iter()
        .map(|(what, (count, place))| format!("{count:6} {what}   [{place}]"))
        .collect();
    assert!(report.is_empty(), "{}", report.join("\n"));
}

/// For the other tests of this crate, which build their own programs.
pub(super) fn assert_types(mir: &MirModule, name: &str) {
    let mut found = Found::new();
    check_mir(mir, &runtime_sigs::runtime_signatures(), name, &mut found);
    assert_none(&found);
}

#[test]
fn types_agree_in_every_run_program() {
    let run = concat!(env!("CARGO_MANIFEST_DIR"), "/../../tests/run");
    let mut paths: Vec<_> = fs::read_dir(run)
        .expect("tests/run")
        .map(|e| e.expect("entry").path())
        .collect();
    paths.sort();
    let runtime = runtime_sigs::runtime_signatures();
    let mut found = Found::new();
    for path in paths {
        let name = path
            .file_name()
            .expect("file")
            .to_string_lossy()
            .into_owned();
        let source = fs::read_to_string(&path).expect("read");
        let checked = denim_sema::check(&source);
        if !checked.errors.is_empty() {
            continue;
        }
        let mut mir = denim_mir::lower(&name, &source, &checked.module);
        denim_lower::insert_drops(&mut mir);
        if !denim_check::check_module(&source, &mut mir).is_empty() {
            continue;
        }
        denim_lower::lower_module(&mut mir, denim_lower::LowerOptions::default());
        check_mir(&mir, &runtime, &name, &mut found);
    }
    assert_none(&found);
}

/// A recursive type's helpers call themselves while their bodies are still being built.
const RECURSIVE_TYPES: &str = r#"
struct Tree { name: string, kids: [..]Tree }
enum Expr { Num(value: int), Add(args: [..]Expr) }
struct Link { value: int, next: Option[ref Link] }

fn main() {
    a := Tree{ name: "a".clone(), kids: [..]Tree{} }
    b := a.clone()
    c := a.try_clone() or _ {
        panic("no")
    }
    print("{a == b} {b == c} {a=} {a=}")
    e := Expr.Add([..]Expr{Expr.Num(1)})
    f := e.clone()
    g := e.try_clone() or _ {
        panic("no")
    }
    print("{e == f} {g}")
    l := Link{ value: 1, next: None }
    m := Link{ value: 2, next: Some(ref(own l)) }
    print("{m == m} {m=}")
}
"#;

#[test]
fn types_agree_in_the_helpers_of_recursive_types() {
    let checked = denim_sema::check(RECURSIVE_TYPES);
    assert!(checked.errors.is_empty(), "{:?}", checked.errors);
    let mut mir = denim_mir::lower("recursive.den", RECURSIVE_TYPES, &checked.module);
    denim_lower::insert_drops(&mut mir);
    let errors = denim_check::check_module(RECURSIVE_TYPES, &mut mir);
    assert!(errors.is_empty(), "{errors:?}");
    denim_lower::lower_module(&mut mir, denim_lower::LowerOptions::default());
    assert_types(&mir, "recursive.den");
}
