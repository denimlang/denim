use proto_sema::check;

use crate::{CheckFact, CheckKind, MirStmt, Terminator, lower};

#[test]
fn lowers_m1_sum_program_to_cfg_mir() {
    let src = "\
fn main(env: Env) {
    mut total := 0
    for i in 0..10 {
        total += i
    }
    env.out.print(\"sum is {total}\")
}
";
    let sema = check(src);
    assert!(sema.errors.is_empty(), "sema errors: {:?}", sema.errors);
    let mir = lower("sum.pk", src, &sema.module);

    assert_eq!(mir.file_name, "sum.pk");
    assert_eq!(mir.functions.len(), 1);
    assert_eq!(mir.entry_fn, Some(mir.functions[0].id));

    let main_fn = &mir.functions[0];
    assert_eq!(main_fn.name, "main");
    // Entry + header + body + step + exit = 5 basic blocks
    assert_eq!(main_fn.blocks.len(), 5);
    assert!(matches!(main_fn.blocks[1].terminator, Terminator::Branch { .. }));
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
            .any(|s| matches!(s, MirStmt::Print { parts } if parts.len() == 2))
    );
    assert!(matches!(main_fn.blocks[4].terminator, Terminator::Return(None)));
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
    let mir = lower("checks.pk", src, &sema.module);
    let f = &mir.functions[0];

    let checks: Vec<(CheckKind, String)> = f.blocks[0]
        .stmts
        .iter()
        .filter_map(|s| match s {
            MirStmt::Check { kind, fact, .. } => Some((*kind, fact.describe(f))),
            _ => None,
        })
        .collect();

    assert!(checks.iter().any(|(k, desc)| *k == CheckKind::Bounds && desc.contains("i <")));
    assert!(checks.iter().any(|(k, desc)| *k == CheckKind::DivZero && desc == "d != 0"));
    assert!(checks.iter().any(|(k, desc)| *k == CheckKind::ShiftRange && desc == "0 <= sh < 32"));
    assert!(checks.iter().any(|(k, desc)| *k == CheckKind::ConvRange && desc == "big in u8"));
    assert!(checks.iter().any(|(k, desc)| *k == CheckKind::Overflow && desc.contains("<<")));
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
    let mir = lower("panic.pk", src, &sema.module);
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
