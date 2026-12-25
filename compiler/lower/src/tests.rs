//! Unit tests for LIFO drop insertion, overwrite-drop temporaries, and ghost / `test assert` erasure.

use denim_check::check_module;
use denim_mir::{AssertOrigin, CheckFact, CheckKind, MirModule, MirStmt, PlaceBase, lower};
use denim_prove::prove_module_with_cert;
use denim_sema::{check, render_errors};

use crate::{LowerOptions, insert_drops, lower_module, lower_module_safety_net};

fn compile_and_lower(src: &str, run_prove: bool, opts: LowerOptions) -> MirModule {
    let checked = check(src);
    assert!(
        checked.errors.is_empty(),
        "unexpected sema errors:\n{}",
        render_errors("test.den", src, &checked.errors)
    );
    let mut mir = lower("test.den", src, &checked.module);
    insert_drops(&mut mir);
    let check_errs = check_module(src, &mut mir);
    assert!(
        check_errs.is_empty(),
        "unexpected check errors: {check_errs:?}"
    );
    if run_prove {
        let (_, cert) = prove_module_with_cert(&mut mir);
        let report = denim_certify::certify_module(&mut mir, &cert);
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
    has_assign_to_local_in(&mir.functions[0], name)
}

fn has_assign_to_local_in(f: &denim_mir::MirFn, name: &str) -> bool {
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
            ..LowerOptions::default()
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
            ..LowerOptions::default()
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
                && matches!(**rvalue, denim_mir::Rvalue::ListClone { .. })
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
            ..LowerOptions::default()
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
            ..LowerOptions::default()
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
            ..LowerOptions::default()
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
            ..LowerOptions::default()
        },
    );
    assert!(
        !has_assign_to_local(&proved, "old"),
        "ghost local should be erased once assert is proved"
    );

    // Local read by `test assert` is not a ghost: outside `denim test` only the `test assert`
    // is left out, and the local itself stays.
    let src_test_local = "\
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
        src_test_local,
        false,
        LowerOptions {
            is_test_build: false,
            ..LowerOptions::default()
        },
    );
    let snap_local = non_test.functions[0]
        .locals
        .iter()
        .find(|l| l.name == "snap")
        .expect("snap local");
    assert!(
        !snap_local.is_ghost,
        "local read by test assert must not be classified as a ghost"
    );
    assert!(
        has_assign_to_local(&non_test, "snap"),
        "non-ghost local read by test assert must not be erased"
    );

    let test_b = compile_and_lower(
        src_test_local,
        false,
        LowerOptions {
            is_test_build: true,
            ..LowerOptions::default()
        },
    );
    assert!(
        has_assign_to_local(&test_b, "snap"),
        "local read by test assert in test build must stay"
    );
}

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
    o := Outer{ items: Some([S{ xs: own a }, S{ xs: own b }]) }
    _ := o
}
";
    // 1. Sema: both `S` and `Outer` are non-copy (move) and `needs_drop`.
    let checked = check(src);
    assert!(
        checked.errors.is_empty(),
        "unexpected sema errors:\n{}",
        render_errors("nested.den", src, &checked.errors)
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
    assert!(!denim_sema::is_copy_type(
        &denim_sema::Type::Struct(hir_outer.id),
        &checked.module.structs,
        &checked.module.enums,
        &checked.module.distincts,
    ));
    assert!(denim_sema::type_needs_drop(
        &denim_sema::Type::Struct(hir_outer.id),
        &checked.module.structs,
        &checked.module.enums,
        &checked.module.distincts,
    ));

    // 2. MIR: flags come straight from sema; `LiveEnd` is emitted for `o`.
    let mut mir = lower("nested.den", src, &checked.module);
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
    let outer_mir_ty = denim_mir::MirType::Struct(mir_outer.id);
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

    // 3. Drop insertion before `check_module`: `MirStmt::Drop` is inserted for `o`.
    insert_drops(&mut mir);
    let check_errs = check_module(src, &mut mir);
    assert!(check_errs.is_empty(), "check errors: {check_errs:?}");
    lower_module(
        &mut mir,
        LowerOptions {
            is_test_build: false,
            ..LowerOptions::default()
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
        render_errors("test.den", src, &checked.errors)
    );
    let mut mir = lower("test.den", src, &checked.module);
    insert_drops(&mut mir);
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
            ..LowerOptions::default()
        },
    );
    assert_eq!(
        count_bounds(&uncertified_mir),
        1,
        "lowering must never delete a check that is only proved, not certified"
    );

    // After `denim-certify` certifies the check, lowering deletes it.
    let report = denim_certify::certify_module(&mut mir, &cert);
    assert_eq!(report.rejected_checks, 0);
    assert!(report.certified_checks >= 1);
    lower_module(
        &mut mir,
        LowerOptions {
            is_test_build: false,
            ..LowerOptions::default()
        },
    );
    assert_eq!(
        count_bounds(&mir),
        0,
        "lowering must delete certified checks"
    );
}

const SAFETY_NET_TEST_SRC: &str = "\
const WEIGHTS: [3]u8 = [1, 2, 3]

struct Node {
    parent: int >= -1
}

fn parents_before(nodes: []Node) -> bool {
    for i in 0..nodes.len {
        if nodes[i].parent >= i {
            return false
        }
    }
    return true
}

fn read_all(nodes: []Node, i: int in 0..nodes.len, j: int in 0..3) -> int {
    assert(parents_before(nodes))
    old_j := j
    defer assert(old_j >= 0)
    test assert(1 == 2)
    p := nodes[i].parent
    assert(p < i)
    w := int(WEIGHTS[j])
    assert(w <= 3)
    return w
}
";

#[test]
fn safety_net_keeps_certified_checks_ghosts_and_entry_assumes_as_runtime_asserts() {
    let src = SAFETY_NET_TEST_SRC;
    let checked = check(src);
    assert!(
        checked.errors.is_empty(),
        "unexpected sema errors:\n{}",
        render_errors("test.den", src, &checked.errors)
    );
    let mut mir = lower("test.den", src, &checked.module);
    insert_drops(&mut mir);
    let check_errs = check_module(src, &mut mir);
    assert!(check_errs.is_empty(), "check errors: {check_errs:?}");

    let (_, cert) = prove_module_with_cert(&mut mir);
    let report = denim_certify::certify_module(&mut mir, &cert);
    assert_eq!(
        report.rejected_checks, 0,
        "rejections: {:?}",
        report.rejections
    );

    let read_fn = mir
        .functions
        .iter()
        .find(|f| f.name == "read_all")
        .expect("read_all");
    assert!(
        !read_fn.entry_assume_regions.is_empty(),
        "expected forall.rs entry_assume_regions in read_all"
    );
    let pre_entry_assumes = read_fn
        .blocks
        .iter()
        .flat_map(|bb| &bb.stmts)
        .filter(|s| {
            matches!(
                s,
                MirStmt::Check { fact, .. }
                    if matches!(fact.as_ref(), CheckFact::Assert { origin: AssertOrigin::EntryAssume, .. })
            )
        })
        .count();
    assert!(
        pre_entry_assumes >= 2,
        "expected elems.rs + forall.rs EntryAssume checks before lowering, got {pre_entry_assumes}"
    );

    let mut normal = mir.clone();
    lower_module(
        &mut normal,
        LowerOptions {
            is_test_build: false,
            ..LowerOptions::default()
        },
    );
    let normal_fn = normal
        .functions
        .iter()
        .find(|f| f.name == "read_all")
        .unwrap();
    let normal_checks = normal_fn
        .blocks
        .iter()
        .flat_map(|bb| &bb.stmts)
        .filter(|s| matches!(s, MirStmt::Check { .. }))
        .count();
    assert_eq!(
        normal_checks, 0,
        "normal lowering deletes certified checks and entry assumes"
    );
    assert!(
        !has_assign_to_local_in(normal_fn, "old_j"),
        "normal lowering erases proved ghost `old_j`"
    );

    let mut net = mir.clone();
    lower_module_safety_net(
        &mut net,
        LowerOptions {
            is_test_build: false,
            ..LowerOptions::default()
        },
    );
    assert_safety_net_checks(&net, pre_entry_assumes, false);
    let net_fn = net.functions.iter().find(|f| f.name == "read_all").unwrap();
    assert!(
        has_assign_to_local_in(net_fn, "old_j"),
        "safety net must keep ghost `old_j` alive for its kept proved assert"
    );

    let mut net_test = mir;
    lower_module_safety_net(
        &mut net_test,
        LowerOptions {
            is_test_build: true,
            ..LowerOptions::default()
        },
    );
    assert_safety_net_checks(&net_test, pre_entry_assumes, true);
}

fn assert_safety_net_checks(mir: &MirModule, pre_entry_assumes: usize, expect_test_assert: bool) {
    let f = mir.functions.iter().find(|f| f.name == "read_all").unwrap();
    let checks: Vec<&MirStmt> = f
        .blocks
        .iter()
        .flat_map(|bb| &bb.stmts)
        .filter(|s| matches!(s, MirStmt::Check { .. }))
        .collect();
    assert!(
        checks.len() >= pre_entry_assumes + 2,
        "safety net must keep certified checks and EntryAssume asserts, got {}",
        checks.len()
    );
    assert!(
        checks.iter().all(|s| matches!(
            s,
            MirStmt::Check {
                certified: false,
                ..
            }
        )),
        "safety net must mark all kept checks uncertified"
    );
    let has_test_assert = checks.iter().any(|s| {
        matches!(
            s,
            MirStmt::Check {
                kind: CheckKind::TestAssert,
                ..
            }
        )
    });
    assert_eq!(has_test_assert, expect_test_assert);
    assert!(
        checks.iter().all(|s| !matches!(
            s,
            MirStmt::Check { fact, .. }
                if matches!(fact.as_ref(), CheckFact::Assert { origin: AssertOrigin::EntryAssume, .. })
        )),
        "safety net must promote EntryAssume checks to runtime Body asserts"
    );
}
