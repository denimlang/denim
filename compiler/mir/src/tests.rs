//! Unit tests for HIR-to-MIR CFG lowering and explicit runtime `Check` statement emission.

use denim_sema::check;

use crate::{CheckFact, CheckKind, MirStmt, Terminator, lower};

#[test]
fn lowers_m1_sum_program_to_cfg_mir() {
    let src = "\
fn main() {
    mut total := 0
    for i in 0..10 {
        total += i
    }
    print(\"sum is {total}\")
}
";
    let sema = check(src);
    assert!(sema.errors.is_empty(), "sema errors: {:?}", sema.errors);
    let mir = lower("sum.den", src, &sema.module);

    assert_eq!(mir.file_name, "sum.den");
    assert_eq!(mir.functions.len(), 1);
    assert_eq!(mir.entry_fn, Some(mir.functions[0].id));

    let main_fn = &mir.functions[0];
    assert_eq!(main_fn.name, "main");
    // Entry + header + body + step + exit = 5 basic blocks
    assert_eq!(main_fn.blocks.len(), 5);
    assert!(matches!(
        main_fn.blocks[1].terminator,
        Terminator::Branch { .. }
    ));
    // Body has an explicit unproved Overflow check before `total += i`.
    assert!(matches!(
        &main_fn.blocks[2].stmts[0],
        MirStmt::Check {
            kind: CheckKind::Overflow,
            line: 4,
            fact,
            proved: false,
            ..
        } if matches!(fact.as_ref(), CheckFact::ArithNoOverflow { .. })
    ));
    assert!(matches!(main_fn.blocks[2].stmts[1], MirStmt::Assign { .. }));
    assert!(
        main_fn.blocks[4]
            .stmts
            .iter()
            .any(|s| matches!(s, MirStmt::Print { parts, .. } if parts.len() == 2))
    );
    assert!(matches!(
        main_fn.blocks[4].terminator,
        Terminator::Return(None)
    ));
}

#[test]
fn emits_explicit_check_statements_for_all_five_check_kinds() {
    let src = "\
fn all_checks(xs: []int, i: int, d: int, sh: int, big: i64) -> u8 {
    x := xs[i]
    q := x / d
    s := q << sh
    return u8(big) + u8(s)
}
";
    let sema = check(src);
    assert!(sema.errors.is_empty(), "sema errors: {:?}", sema.errors);
    let mir = lower("checks.den", src, &sema.module);
    let f = &mir.functions[0];

    let checks: Vec<(CheckKind, String)> = f.blocks[0]
        .stmts
        .iter()
        .filter_map(|s| match s {
            MirStmt::Check { kind, fact, .. } => Some((*kind, fact.describe(f))),
            _ => None,
        })
        .collect();

    assert!(
        checks
            .iter()
            .any(|(k, desc)| *k == CheckKind::Bounds && desc.contains("i <"))
    );
    assert!(
        checks
            .iter()
            .any(|(k, desc)| *k == CheckKind::DivZero && desc == "d != 0")
    );
    assert!(
        checks
            .iter()
            .any(|(k, desc)| *k == CheckKind::ShiftRange && desc == "0 <= sh < 32")
    );
    assert!(
        checks
            .iter()
            .any(|(k, desc)| *k == CheckKind::ConvRange && desc == "big in u8")
    );
    assert!(
        checks
            .iter()
            .any(|(k, desc)| *k == CheckKind::Overflow && desc.contains("<<"))
    );
}

#[test]
fn lowers_panic_as_check_of_kind_panic() {
    let src = "\
fn boom(x: int) -> int {
    if x < 0 {
        panic(\"negative: {x}\")
    }
    return x
}
";
    let sema = check(src);
    assert!(sema.errors.is_empty(), "sema errors: {:?}", sema.errors);
    let mir = lower("panic.den", src, &sema.module);
    let f = &mir.functions[0];
    let has_panic_check = f.blocks.iter().any(|bb| {
        bb.stmts.iter().any(|s| {
            matches!(
                s,
                MirStmt::Check {
                    kind: CheckKind::Panic,
                    line: 3,
                    fact,
                    ..
                } if matches!(fact.as_ref(), CheckFact::Panic { parts } if parts.len() == 2)
            )
        })
    });
    assert!(has_panic_check, "expected CheckKind::Panic in MIR");
}

const COND_JUMPS_SRC: &str = "\
fn jump_if(xs: []int, i: int) -> int {
    if i >= 0 && i < xs.len {
        return xs[i]
    }
    return 0
}

fn jump_for(xs: []int) -> int {
    mut i := 0
    mut s := 0
    for i >= 0 && i < xs.len {
        s += xs[i]
        i += 1
    }
    return s
}

fn split_assert(xs: []int, i: int) -> int {
    assert(i >= 0 && i < xs.len)
    return xs[i]
}

fn value_and(a: int, b: int) -> bool {
    ok := a >= 0 && b < 10
    return ok
}
";

fn has_const_bool_assign(f: &crate::MirFn, val: bool) -> bool {
    f.blocks.iter().any(|bb| {
        bb.stmts.iter().any(|s| {
            matches!(
                s,
                MirStmt::Assign { rvalue, .. }
                    if matches!(
                        rvalue.as_ref(),
                        crate::Rvalue::Use(crate::Operand::ConstBool(v)) if *v == val
                    )
            )
        })
    })
}

#[test]
fn conditions_lower_as_jumps_and_value_and_keeps_merged_bool() {
    let sema = check(COND_JUMPS_SRC);
    assert!(sema.errors.is_empty(), "sema errors: {:?}", sema.errors);
    let mir = lower("conds.den", COND_JUMPS_SRC, &sema.module);

    for fname in ["jump_if", "jump_for"] {
        let f = mir.functions.iter().find(|f| f.name == fname).unwrap();
        assert!(!has_const_bool_assign(f, false), "{fname} merged bool");
        let branches = f
            .blocks
            .iter()
            .filter(|bb| matches!(bb.terminator, Terminator::Branch { .. }))
            .count();
        assert!(branches >= 2, "{fname} needs >= 2 branches, got {branches}");
    }

    let f_assert = mir
        .functions
        .iter()
        .find(|f| f.name == "split_assert")
        .unwrap();
    let assert_checks = f_assert
        .blocks
        .iter()
        .flat_map(|bb| bb.stmts.iter())
        .filter(|s| {
            matches!(
                s,
                MirStmt::Check {
                    kind: CheckKind::Assert,
                    ..
                }
            )
        })
        .count();
    assert_eq!(assert_checks, 2, "expected 2 per-part Assert checks");

    let f_val = mir
        .functions
        .iter()
        .find(|f| f.name == "value_and")
        .unwrap();
    assert!(
        has_const_bool_assign(f_val, false),
        "value-position `&&` must keep merged-bool lowering"
    );
}

const ASSUMPTION_SOURCES_MIR_SRC: &str = r#"
struct Node {
    parent: int >= -1
}

struct Bag {
    xs: [2]int >= 0
}

fn ok_good(nodes: []Node) -> bool {
    for i in 0..nodes.len {
        if nodes[i].parent >= i {
            return false
        }
    }
    return true
}

fn ok_and(nodes: []Node) -> bool {
    for i in 0..nodes.len {
        if nodes[i].parent >= i && i > 0 {
            return false
        }
    }
    return true
}

fn ok_short(nodes: []Node) -> bool {
    if nodes.len == 0 {
        return false
    }
    for i in 0..nodes.len - 1 {
        if nodes[i].parent >= i {
            return false
        }
    }
    return true
}

fn use_good(nodes: []Node, i: int in 0..nodes.len) -> int {
    assert(ok_good(nodes))
    return nodes[i].parent
}

fn use_and(nodes: []Node, i: int in 0..nodes.len) -> int {
    assert(ok_and(nodes))
    return nodes[i].parent
}

fn use_short(nodes: []Node, i: int in 0..nodes.len) -> int {
    assert(ok_short(nodes))
    return nodes[i].parent
}

fn use_mut(mut nodes: [..]Node, i: int in 0..nodes.len) -> int {
    assert(ok_good(nodes))
    return nodes[i].parent
}

fn dirty_bag_read() -> int {
    mut b := Bag{ xs: [1, 2] }
    b.xs = [-5, 2]
    return b.xs[0]
}
"#;

#[test]
fn assumption_sources_narrow_forall_shape_and_dirty_elem_guard() {
    let sema = check(ASSUMPTION_SOURCES_MIR_SRC);
    assert!(sema.errors.is_empty(), "sema errors: {:?}", sema.errors);
    let mir = lower("assumes.den", ASSUMPTION_SOURCES_MIR_SRC, &sema.module);

    let regions = |name: &str| {
        mir.functions
            .iter()
            .find(|f| f.name == name)
            .unwrap()
            .entry_assume_regions
            .len()
    };
    assert!(
        regions("use_good") > 0,
        "valid 0..xs.len immutable forall must emit an entry_assume_region"
    );
    for rejected in ["use_and", "use_short", "use_mut"] {
        assert_eq!(
            regions(rejected),
            0,
            "{rejected} must emit zero forall entry_assume_regions"
        );
    }

    let f_dirty = mir
        .functions
        .iter()
        .find(|f| f.name == "dirty_bag_read")
        .unwrap();
    let dirty_entry_assumes = f_dirty
        .blocks
        .iter()
        .flat_map(|bb| bb.stmts.iter())
        .filter(|s| {
            matches!(
                s,
                MirStmt::Check { fact, .. }
                    if matches!(
                        fact.as_ref(),
                        crate::CheckFact::Assert {
                            origin: crate::AssertOrigin::EntryAssume,
                            ..
                        }
                    )
            )
        })
        .count();
    assert_eq!(
        dirty_entry_assumes, 0,
        "dirty struct field read must not emit elem-rule EntryAssume"
    );
}

#[test]
fn clears_only_the_std_bodies_that_nothing_outside_std_reaches() {
    let src = "\
fn std_used() -> int {
    return std_helper()
}
fn std_helper() -> int {
    return 1
}
fn std_unused() -> int {
    double := (n: int) => n * 2
    return double(2)
}
fn user_unused() -> int {
    return std_used()
}
fn main() {
}
";
    let sema = check(src);
    assert!(sema.errors.is_empty(), "sema errors: {:?}", sema.errors);
    let mut mir = lower("unused.den", src, &sema.module);
    for func in &mut mir.functions {
        if func.name.starts_with("std_") {
            func.pkg = Some("std_demo".to_string());
            func.is_std = true;
        }
    }

    mir.clear_unused_std_bodies();

    for func in &mir.functions {
        // The closure is made by `std_unused`, so it goes with it.
        let cleared = func.name == "std_unused" || func.is_closure;
        assert_eq!(func.blocks.is_empty(), cleared, "{}", func.name);
    }
    assert!(mir.functions.iter().any(|f| f.is_closure));
}
