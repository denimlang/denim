use proto_check::check_module;
use proto_mir::{CheckKind, MirModule, MirStmt, PlaceBase, lower};
use proto_prove::prove_module;
use proto_sema::{check, render_errors};

use crate::{LowerOptions, lower_module};

fn compile_and_lower(src: &str, run_prove: bool, opts: LowerOptions) -> MirModule {
    let checked = check(src);
    assert!(
        checked.errors.is_empty(),
        "unexpected sema errors:\n{}",
        render_errors("test.pk", src, &checked.errors)
    );
    let mut mir = lower("test.pk", src, &checked.module);
    let check_errs = check_module(src, &mut mir);
    assert!(
        check_errs.is_empty(),
        "unexpected check errors: {check_errs:?}"
    );
    if run_prove {
        let _ = prove_module(&mut mir);
    }
    lower_module(&mut mir, opts);
    mir
}

fn has_assign_to_local(mir: &MirModule, name: &str) -> bool {
    let f = &mir.functions[0];
    let local_id = f
        .locals
        .iter()
        .find(|l| l.name == name)
        .expect("expected local")
        .id;
    f.blocks.iter().any(|bb| {
        bb.stmts.iter().any(|s| {
            matches!(
                s,
                MirStmt::Assign { place, .. } if place.base == PlaceBase::Local(local_id)
            )
        })
    })
}

#[test]
fn lifo_drop_insertion_and_loan_stripping() {
    let src = "\
fn main() {
    a := [..]int{}
    b := [..]int{}
    with s := a {
        _ := s.len
    }
    _ := b.len
}
";
    let mir = compile_and_lower(
        src,
        false,
        LowerOptions {
            is_test_build: false,
        },
    );
    let f = &mir.functions[0];
    let mut dropped_names = Vec::new();
    for bb in &f.blocks {
        for stmt in &bb.stmts {
            assert!(
                !matches!(
                    stmt,
                    MirStmt::LiveEnd { .. } | MirStmt::LoanStart { .. } | MirStmt::LoanEnd(_)
                ),
                "unexpected marker after lowering: {stmt:?}"
            );
            if let MirStmt::Drop { place, .. } = stmt
                && let PlaceBase::Local(id) = place.base
            {
                dropped_names.push(f.locals[id.0].name.clone());
            }
        }
    }
    // `b` was declared after `a`, so `b` drops before `a` (LIFO), and borrowing `with s` is NOT dropped.
    assert_eq!(dropped_names, vec!["b", "a"]);
}

#[test]
fn overwrite_drop_uses_temp_for_self_referential_clone() {
    let src = "\
fn main() {
    mut xs := [..]int{}
    xs.push(1)
    xs = xs.clone()
}
";
    let mir = compile_and_lower(
        src,
        false,
        LowerOptions {
            is_test_build: false,
        },
    );
    let f = &mir.functions[0];
    let mut found_clone_then_drop = false;
    for bb in &f.blocks {
        for win in bb.stmts.windows(3) {
            if let [
                MirStmt::Assign {
                    place: p1, rvalue, ..
                },
                MirStmt::Drop { place: p2, .. },
                MirStmt::Assign { place: p3, .. },
            ] = win
                && matches!(**rvalue, proto_mir::Rvalue::ListClone { .. })
                && p1.base != p2.base
                && p2.base == p3.base
            {
                found_clone_then_drop = true;
            }
        }
    }
    assert!(
        found_clone_then_drop,
        "expected `tmp = xs.clone(); Drop(xs); xs = Move(tmp)` sequence"
    );
}

#[test]
fn test_assert_erased_in_non_test_build_and_kept_in_test_build() {
    let src = "\
fn check_val(x: int) -> int {
    test assert(x > 0)
    return x
}

fn main() {
    _ := check_val(1)
}
";
    let non_test = compile_and_lower(
        src,
        false,
        LowerOptions {
            is_test_build: false,
        },
    );
    let has_test_assert_non_test = non_test.functions[0].blocks.iter().any(|bb| {
        bb.stmts.iter().any(|s| {
            matches!(
                s,
                MirStmt::Check {
                    kind: CheckKind::TestAssert,
                    ..
                }
            )
        })
    });
    assert!(
        !has_test_assert_non_test,
        "test assert should be erased in non-test build"
    );

    let test_build = compile_and_lower(
        src,
        false,
        LowerOptions {
            is_test_build: true,
        },
    );
    let has_test_assert_in_test = test_build.functions[0].blocks.iter().any(|bb| {
        bb.stmts.iter().any(|s| {
            matches!(
                s,
                MirStmt::Check {
                    kind: CheckKind::TestAssert,
                    ..
                }
            )
        })
    });
    assert!(
        has_test_assert_in_test,
        "test assert should remain in test build"
    );
}

#[test]
fn ghost_local_erased_when_assert_proved_or_test_erased_and_kept_when_unproved() {
    let src_proved = "\
fn inc(x: int) -> int {
    old := x
    if x < 100 {
        y := x + 1
        assert(y > old)
        return y
    }
    return x
}

fn main() {
    _ := inc(5)
}
";
    // Without proving: `assert` is unproved, so ghost `old` MUST be kept.
    let unproved = compile_and_lower(
        src_proved,
        false,
        LowerOptions {
            is_test_build: false,
        },
    );
    let old_local = unproved.functions[0]
        .locals
        .iter()
        .find(|l| l.name == "old")
        .expect("old local");
    assert!(old_local.is_ghost);
    assert!(
        has_assign_to_local(&unproved, "old"),
        "ghost local must stay when assert is unproved"
    );

    // With proving: `assert(y > old)` is proved, so ghost `old` MUST be erased.
    let proved = compile_and_lower(
        src_proved,
        true,
        LowerOptions {
            is_test_build: false,
        },
    );
    assert!(
        !has_assign_to_local(&proved, "old"),
        "ghost local should be erased once assert is proved"
    );

    // Ghost used only by `test assert`: erased in non-test build, kept in test build.
    let src_test_ghost = "\
fn f(x: int) -> int {
    snap := x
    test assert(snap >= 0)
    return x
}

fn main() {
    _ := f(1)
}
";
    let non_test = compile_and_lower(
        src_test_ghost,
        false,
        LowerOptions {
            is_test_build: false,
        },
    );
    assert!(
        !has_assign_to_local(&non_test, "snap"),
        "ghost feeding only erased test assert should be erased"
    );

    let test_b = compile_and_lower(
        src_test_ghost,
        false,
        LowerOptions {
            is_test_build: true,
        },
    );
    assert!(
        has_assign_to_local(&test_b, "snap"),
        "ghost feeding unproved test assert in test build must stay"
    );
}
