//! Unit tests for LIFO drop insertion, overwrite-drop temporaries, and ghost / `test assert` erasure.

use proto_check::check_module;
use proto_mir::{CheckKind, MirModule, MirStmt, PlaceBase, lower};
use proto_prove::prove_module_with_cert;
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
        let (_, cert) = prove_module_with_cert(&mut mir);
        let report = proto_certify::certify_module(&mut mir, &cert);
        assert_eq!(
            report.rejected_checks, 0,
            "certify rejected checks: {:?}",
            report.rejections
        );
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

// spec: TYP-18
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

// spec: CNT-07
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

// spec: CNT-05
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

// spec: TYP-22, TYP-18
#[test]
fn struct_holding_option_array_of_list_struct_is_move_and_needs_drop_everywhere() {
    let src = "\
struct S {
    xs: [..]int
}

struct Outer {
    items: Option[[2]S]
}

fn main() {
    mut a := [..]int{}
    a.push(1)
    mut b := [..]int{}
    b.push(2)
    o := Outer{ items: Some([S{ xs: a }, S{ xs: b }]) }
    _ := o
}
";
    // 1. Sema: both `S` and `Outer` are non-copy (move) and `needs_drop`.
    let checked = check(src);
    assert!(
        checked.errors.is_empty(),
        "unexpected sema errors:\n{}",
        render_errors("nested.pk", src, &checked.errors)
    );
    let hir_s = checked
        .module
        .structs
        .iter()
        .find(|s| s.name == "S")
        .expect("HirStruct S");
    let hir_outer = checked
        .module
        .structs
        .iter()
        .find(|s| s.name == "Outer")
        .expect("HirStruct Outer");
    assert!(!hir_s.is_copy && hir_s.needs_drop);
    assert!(!hir_outer.is_copy && hir_outer.needs_drop);
    assert!(!proto_sema::is_copy_type(
        &proto_sema::Type::Struct(hir_outer.id),
        &checked.module.structs,
        &checked.module.enums,
        &checked.module.distincts,
    ));
    assert!(proto_sema::type_needs_drop(
        &proto_sema::Type::Struct(hir_outer.id),
        &checked.module.structs,
        &checked.module.enums,
        &checked.module.distincts,
    ));

    // 2. MIR: flags come straight from sema; `LiveEnd` is emitted for `o`.
    let mut mir = lower("nested.pk", src, &checked.module);
    let mir_s = mir
        .structs
        .iter()
        .find(|s| s.name == "S")
        .expect("MirStruct S");
    let mir_outer = mir
        .structs
        .iter()
        .find(|s| s.name == "Outer")
        .expect("MirStruct Outer");
    assert!(!mir_s.is_copy && mir_s.needs_drop);
    assert!(!mir_outer.is_copy && mir_outer.needs_drop);
    let outer_mir_ty = proto_mir::MirType::Struct(mir_outer.id);
    assert!(!mir.is_copy_type(&outer_mir_ty));
    assert!(mir.needs_drop(&outer_mir_ty));

    let main_fn = &mir.functions[0];
    let o_local = main_fn
        .locals
        .iter()
        .find(|l| l.name == "o")
        .expect("local o")
        .id;
    let has_live_end = main_fn.blocks.iter().any(|bb| {
        bb.stmts
            .iter()
            .any(|s| matches!(s, MirStmt::LiveEnd { local } if *local == o_local))
    });
    assert!(has_live_end, "MIR must emit LiveEnd for Outer local `o`");

    // 3. Lowering: `MirStmt::Drop` is inserted for `o`.
    let check_errs = check_module(src, &mut mir);
    assert!(check_errs.is_empty(), "check errors: {check_errs:?}");
    lower_module(
        &mut mir,
        LowerOptions {
            is_test_build: false,
        },
    );
    let has_drop = mir.functions[0].blocks.iter().any(|bb| {
        bb.stmts.iter().any(|s| {
            matches!(
                s,
                MirStmt::Drop { place, .. } if place.base == PlaceBase::Local(o_local)
            )
        })
    });
    assert!(has_drop, "lowering must insert Drop for Outer local `o`");
}

// spec: CHK-12
#[test]
fn delete_checks_keeps_proved_uncertified_and_deletes_certified() {
    let src = "\
fn at(xs: [4]int, i: int) -> int {
    if i >= 0 && i < 4 {
        return xs[i]
    }
    return 0
}
";
    let checked = check(src);
    assert!(
        checked.errors.is_empty(),
        "unexpected sema errors:\n{}",
        render_errors("test.pk", src, &checked.errors)
    );
    let mut mir = lower("test.pk", src, &checked.module);
    let check_errs = check_module(src, &mut mir);
    assert!(check_errs.is_empty(), "check errors: {check_errs:?}");

    let (_, cert) = prove_module_with_cert(&mut mir);
    let count_bounds = |m: &MirModule| -> usize {
        m.functions[0]
            .blocks
            .iter()
            .flat_map(|bb| &bb.stmts)
            .filter(|s| {
                matches!(
                    s,
                    MirStmt::Check {
                        kind: CheckKind::Bounds,
                        ..
                    }
                )
            })
            .count()
    };

    // Prover marked the bounds check `proved: true`, while `certified` is still `false`.
    let has_proved_uncertified = mir.functions[0].blocks.iter().any(|bb| {
        bb.stmts.iter().any(|s| {
            matches!(
                s,
                MirStmt::Check {
                    kind: CheckKind::Bounds,
                    proved: true,
                    certified: false,
                    ..
                }
            )
        })
    });
    assert!(
        has_proved_uncertified,
        "prover should mark xs[i] bounds check proved=true, certified=false"
    );

    // Lowering without certification MUST keep `proved: true, certified: false` checks.
    let mut uncertified_mir = mir.clone();
    lower_module(
        &mut uncertified_mir,
        LowerOptions {
            is_test_build: false,
        },
    );
    assert_eq!(
        count_bounds(&uncertified_mir),
        1,
        "lowering must never delete a check that is only proved, not certified"
    );

    // After `proto-certify` certifies the check, lowering deletes it.
    let report = proto_certify::certify_module(&mut mir, &cert);
    assert_eq!(report.rejected_checks, 0);
    assert!(report.certified_checks >= 1);
    lower_module(
        &mut mir,
        LowerOptions {
            is_test_build: false,
        },
    );
    assert_eq!(
        count_bounds(&mir),
        0,
        "lowering must delete certified checks"
    );
}
