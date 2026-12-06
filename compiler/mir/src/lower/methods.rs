//! Lowering built-in methods on lists, ARC refs/weaks, atomics, and locks.

use proto_sema::hir::{HirCallArg, HirExpr, HirFn, HirMethod};
use proto_sema::{EnumId, Span};

use crate::ir::{MirStmt, MirType, Place, Rvalue};

use super::FnBuilder;

impl FnBuilder<'_, '_> {
    /// Lowers a void-returning built-in method (`push`, `clear`, `truncate`, `reserve`, `store`, `set`).
    /// Returns `true` if handled.
    pub(super) fn lower_builtin_void_method(
        &mut self,
        receiver: &HirExpr,
        method: HirMethod,
        args: &[HirCallArg],
        span: Span,
        hir_fn: &HirFn,
    ) -> bool {
        match method {
            HirMethod::ListPush => {
                let place = self.lower_place(receiver, hir_fn);
                self.emit_ref_cow_if_needed(&place);
                let elem_ty = list_elem_ty(&place.ty);
                let val = self.lower_expr_move(&args[0].value, hir_fn);
                if !self.terminated
                    && let Some(erule) = self.expr_elem_rule(receiver, hir_fn)
                {
                    self.emit_elem_rule_check_single(&val, &elem_ty, &erule, span, hir_fn);
                }
                if !self.terminated {
                    self.emit(MirStmt::ListPush {
                        place: place.clone(),
                        elem_ty,
                        value: val,
                        span,
                        line: self.current_line,
                    });
                    self.mark_place_write_for_structs(&place, span, hir_fn);
                }
                true
            }
            HirMethod::ListClear => {
                let place = self.lower_place(receiver, hir_fn);
                self.emit_ref_cow_if_needed(&place);
                let elem_ty = list_elem_ty(&place.ty);
                self.emit(MirStmt::ListClear {
                    place: place.clone(),
                    elem_ty,
                    span,
                    line: self.current_line,
                });
                self.mark_place_write_for_structs(&place, span, hir_fn);
                true
            }
            HirMethod::ListTruncate => {
                let place = self.lower_place(receiver, hir_fn);
                self.emit_ref_cow_if_needed(&place);
                let elem_ty = list_elem_ty(&place.ty);
                let new_len = self.lower_expr_operand(&args[0].value, hir_fn);
                if !self.terminated {
                    self.emit(MirStmt::ListTruncate {
                        place: place.clone(),
                        elem_ty,
                        new_len,
                        span,
                        line: self.current_line,
                    });
                    self.mark_place_write_for_structs(&place, span, hir_fn);
                }
                true
            }
            HirMethod::ListReserve => {
                let place = self.lower_place(receiver, hir_fn);
                self.emit_ref_cow_if_needed(&place);
                let elem_ty = list_elem_ty(&place.ty);
                let cap = self.lower_expr_operand(&args[0].value, hir_fn);
                if !self.terminated {
                    self.emit(MirStmt::ListReserve {
                        place,
                        elem_ty,
                        cap,
                        span,
                        line: self.current_line,
                    });
                }
                true
            }
            HirMethod::AtomicStore => {
                let place = self.lower_place(receiver, hir_fn);
                let inner_ty = atomic_inner_ty(&place.ty);
                let value = self.lower_expr_operand(&args[0].value, hir_fn);
                if !self.terminated {
                    self.emit(MirStmt::AtomicStore {
                        place,
                        inner_ty,
                        value,
                        span,
                        line: self.current_line,
                    });
                }
                true
            }
            HirMethod::LockSet => {
                self.lower_lock_set(receiver, args, span, hir_fn);
                true
            }
            _ => false,
        }
    }

    fn lower_lock_set(
        &mut self,
        receiver: &HirExpr,
        args: &[HirCallArg],
        span: Span,
        hir_fn: &HirFn,
    ) {
        let place = self.lower_place(receiver, hir_fn);
        let inner_ty = lock_inner_ty(&place.ty);
        let value = self.lower_expr_move(&args[0].value, hir_fn);
        if !self.terminated
            && let MirType::Struct(sid) = inner_ty
            && self.hir_mod.structs.get(sid.0).is_some_and(|s| s.has_rules)
            && let crate::ir::Operand::Copy(ref vp) | crate::ir::Operand::Move(ref vp) = value
        {
            self.emit_struct_checks_for_place(sid, vp, None, None, span, hir_fn);
        }
        if !self.terminated {
            self.emit(MirStmt::LockSet {
                place,
                inner_ty,
                value,
                span,
                line: self.current_line,
            });
        }
    }

    pub(super) fn lower_method_call_into(
        &mut self,
        dest: Place,
        receiver: &HirExpr,
        method: HirMethod,
        args: &[HirCallArg],
        span: Span,
        hir_fn: &HirFn,
    ) {
        match method {
            HirMethod::ListTryPush
            | HirMethod::ListPop
            | HirMethod::ListTryReserve
            | HirMethod::ListClone
            | HirMethod::ListTryClone => {
                self.lower_list_value_method(dest, receiver, method, args, hir_fn);
            }
            HirMethod::ValueClone
            | HirMethod::ValueTryClone
            | HirMethod::CloneIn
            | HirMethod::TryCloneIn => {
                self.lower_clone_value_method(dest, receiver, method, args, hir_fn);
            }
            HirMethod::RefClone
            | HirMethod::RefGet
            | HirMethod::WeakUpgrade
            | HirMethod::WeakClone
            | HirMethod::AtomicLoad
            | HirMethod::AtomicAdd
            | HirMethod::LockGet
            | HirMethod::LockReplace => {
                self.lower_handle_value_method(dest, receiver, method, args, hir_fn);
            }
            HirMethod::ListPush
            | HirMethod::ListClear
            | HirMethod::ListTruncate
            | HirMethod::ListReserve
            | HirMethod::AtomicStore
            | HirMethod::LockSet => {
                let _ = self.lower_builtin_void_method(receiver, method, args, span, hir_fn);
            }
            HirMethod::User(fid) => {
                self.lower_user_method_expr(dest, receiver, fid, args, span, hir_fn);
            }
        }
    }

    fn lower_list_value_method(
        &mut self,
        dest: Place,
        receiver: &HirExpr,
        method: HirMethod,
        args: &[HirCallArg],
        hir_fn: &HirFn,
    ) {
        match method {
            HirMethod::ListTryPush => {
                let place = self.lower_place(receiver, hir_fn);
                self.emit_ref_cow_if_needed(&place);
                let elem_ty = list_elem_ty(&place.ty);
                let err_enum = result_err_enum(&dest.ty);
                let value = self.lower_expr_move(&args[0].value, hir_fn);
                if !self.terminated
                    && let Some(erule) = self.expr_elem_rule(receiver, hir_fn)
                {
                    self.emit_elem_rule_check_single(
                        &value,
                        &elem_ty,
                        &erule,
                        self.current_span,
                        hir_fn,
                    );
                }
                if !self.terminated {
                    self.emit_assign(
                        dest,
                        Rvalue::ListTryPush {
                            place: place.clone(),
                            elem_ty,
                            value,
                            err_enum,
                        },
                    );
                    self.mark_place_write_for_structs(&place, self.current_span, hir_fn);
                }
            }
            HirMethod::ListPop => {
                let place = self.lower_place(receiver, hir_fn);
                self.emit_ref_cow_if_needed(&place);
                let elem_ty = list_elem_ty(&place.ty);
                self.emit_assign(
                    dest,
                    Rvalue::ListPop {
                        place: place.clone(),
                        elem_ty,
                    },
                );
                self.mark_place_write_for_structs(&place, self.current_span, hir_fn);
            }
            HirMethod::ListTryReserve => {
                let place = self.lower_place(receiver, hir_fn);
                self.emit_ref_cow_if_needed(&place);
                let elem_ty = list_elem_ty(&place.ty);
                let err_enum = result_err_enum(&dest.ty);
                let cap = self.lower_expr_operand(&args[0].value, hir_fn);
                if !self.terminated {
                    self.emit_assign(
                        dest,
                        Rvalue::ListTryReserve {
                            place,
                            elem_ty,
                            cap,
                            err_enum,
                        },
                    );
                }
            }
            HirMethod::ListClone => {
                let place = self.lower_as_addressable_place(receiver, hir_fn);
                let elem_ty = list_elem_ty(&place.ty);
                self.emit_assign(dest, Rvalue::ListClone { place, elem_ty });
            }
            HirMethod::ListTryClone => {
                let place = self.lower_as_addressable_place(receiver, hir_fn);
                let elem_ty = list_elem_ty(&place.ty);
                let err_enum = result_err_enum(&dest.ty);
                self.emit_assign(
                    dest,
                    Rvalue::ListTryClone {
                        place,
                        elem_ty,
                        err_enum,
                    },
                );
            }
            _ => unreachable!("non-list method passed to lower_list_value_method"),
        }
    }

    fn lower_clone_value_method(
        &mut self,
        dest: Place,
        receiver: &HirExpr,
        method: HirMethod,
        args: &[HirCallArg],
        hir_fn: &HirFn,
    ) {
        let place = self.lower_as_addressable_place(receiver, hir_fn);
        self.emit_dirty_struct_checks_for_place(&place, self.current_span, hir_fn);
        let ty = place.ty.clone();
        match method {
            HirMethod::ValueClone => {
                self.emit_assign(dest, Rvalue::ValueClone { place, ty });
            }
            HirMethod::ValueTryClone => {
                let err_enum = result_err_enum(&dest.ty);
                self.emit_assign(
                    dest,
                    Rvalue::ValueTryClone {
                        place,
                        ty,
                        err_enum,
                    },
                );
            }
            HirMethod::CloneIn => {
                let alloc = self.lower_expr_operand(&args[0].value, hir_fn);
                if !self.terminated {
                    self.emit_assign(dest, Rvalue::CloneIn { place, ty, alloc });
                }
            }
            HirMethod::TryCloneIn => {
                let err_enum = result_err_enum(&dest.ty);
                let alloc = self.lower_expr_operand(&args[0].value, hir_fn);
                if !self.terminated {
                    self.emit_assign(
                        dest,
                        Rvalue::TryCloneIn {
                            place,
                            ty,
                            alloc,
                            err_enum,
                        },
                    );
                }
            }
            _ => unreachable!("non-clone method passed to lower_clone_value_method"),
        }
    }

    fn lower_handle_value_method(
        &mut self,
        dest: Place,
        receiver: &HirExpr,
        method: HirMethod,
        args: &[HirCallArg],
        hir_fn: &HirFn,
    ) {
        match method {
            HirMethod::ValueClone
            | HirMethod::ValueTryClone
            | HirMethod::CloneIn
            | HirMethod::TryCloneIn => {
                self.lower_clone_value_method(dest, receiver, method, args, hir_fn);
            }
            HirMethod::RefClone => {
                let place = self.lower_as_addressable_place(receiver, hir_fn);
                let inner_ty = ref_inner_ty(&place.ty);
                self.emit_assign(dest, Rvalue::RefClone { place, inner_ty });
            }
            HirMethod::RefGet => {
                let place = self.lower_as_addressable_place(receiver, hir_fn);
                let inner_ty = ref_inner_ty(&place.ty);
                self.emit_assign(dest, Rvalue::RefGet { place, inner_ty });
            }
            HirMethod::WeakUpgrade => {
                let place = self.lower_as_addressable_place(receiver, hir_fn);
                let inner_ty = weak_inner_ty(&place.ty);
                self.emit_assign(dest, Rvalue::WeakUpgrade { place, inner_ty });
            }
            HirMethod::WeakClone => {
                let place = self.lower_as_addressable_place(receiver, hir_fn);
                let inner_ty = weak_inner_ty(&place.ty);
                self.emit_assign(dest, Rvalue::WeakClone { place, inner_ty });
            }
            HirMethod::AtomicLoad => {
                let place = self.lower_as_addressable_place(receiver, hir_fn);
                let inner_ty = atomic_inner_ty(&place.ty);
                self.emit_assign(dest, Rvalue::AtomicLoad { place, inner_ty });
            }
            HirMethod::AtomicAdd => {
                let place = self.lower_place(receiver, hir_fn);
                let inner_ty = atomic_inner_ty(&place.ty);
                let delta = self.lower_expr_operand(&args[0].value, hir_fn);
                if !self.terminated {
                    self.emit_assign(
                        dest,
                        Rvalue::AtomicAdd {
                            place,
                            inner_ty,
                            delta,
                        },
                    );
                }
            }
            HirMethod::LockGet => {
                let place = self.lower_as_addressable_place(receiver, hir_fn);
                let inner_ty = lock_inner_ty(&place.ty);
                self.emit_assign(dest, Rvalue::LockGet { place, inner_ty });
            }
            HirMethod::LockReplace => {
                let place = self.lower_place(receiver, hir_fn);
                let inner_ty = lock_inner_ty(&place.ty);
                let value = self.lower_expr_move(&args[0].value, hir_fn);
                if !self.terminated
                    && let MirType::Struct(sid) = inner_ty
                    && self.hir_mod.structs.get(sid.0).is_some_and(|s| s.has_rules)
                    && let crate::ir::Operand::Copy(ref vp) | crate::ir::Operand::Move(ref vp) =
                        value
                {
                    self.emit_struct_checks_for_place(
                        sid,
                        vp,
                        None,
                        None,
                        self.current_span,
                        hir_fn,
                    );
                }
                if !self.terminated {
                    self.emit_assign(
                        dest,
                        Rvalue::LockReplace {
                            place,
                            inner_ty,
                            value,
                        },
                    );
                }
            }
            _ => unreachable!("non-handle method passed to lower_handle_value_method"),
        }
    }
}

fn list_elem_ty(ty: &MirType) -> MirType {
    match ty {
        MirType::List { elem } => (**elem).clone(),
        _ => MirType::Void,
    }
}

fn ref_inner_ty(ty: &MirType) -> MirType {
    match ty {
        MirType::Ref { inner } => (**inner).clone(),
        _ => MirType::Void,
    }
}

fn weak_inner_ty(ty: &MirType) -> MirType {
    match ty {
        MirType::Weak { inner } => (**inner).clone(),
        _ => MirType::Void,
    }
}

fn atomic_inner_ty(ty: &MirType) -> MirType {
    match ty {
        MirType::Atomic { inner } => (**inner).clone(),
        _ => MirType::Void,
    }
}

fn lock_inner_ty(ty: &MirType) -> MirType {
    match ty {
        MirType::Lock { inner } => (**inner).clone(),
        _ => MirType::Void,
    }
}

fn result_err_enum(ty: &MirType) -> EnumId {
    match ty {
        MirType::Result { err, .. } => match err.as_ref() {
            MirType::Enum(eid) => *eid,
            _ => EnumId(0),
        },
        _ => EnumId(0),
    }
}
