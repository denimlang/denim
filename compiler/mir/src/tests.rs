use proto_sema::check;

use crate::{MirStmt, Terminator, lower};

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
    assert!(
        main_fn.blocks[4]
            .stmts
            .iter()
            .any(|s| matches!(s, MirStmt::Print { parts } if parts.len() == 2))
    );
    assert!(matches!(main_fn.blocks[4].terminator, Terminator::Return(None)));
}
