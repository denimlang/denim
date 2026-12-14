//! Lowering built-in methods on lists, ARC refs/weaks, atomics, and locks.

use proto_sema::hir::{HirCallArg, HirExpr, HirFn, HirMethod};
use proto_sema::{BinaryOp, EnumId, IntKind, Span};

use crate::ir::{
    CheckFact, CheckKind, IndexContainer, LenContainer, MirStmt, MirType, Operand, PayloadKind,
    Place, Projection, Rvalue, Terminator,
};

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
                let elem_ty = list_elem_ty(&place.ty);
                let val = self.lower_expr_move_explicit(&args[0].value, hir_fn);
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
            HirMethod::ListInsert => {
                self.lower_list_insert(None, receiver, args, span, hir_fn);
                true
            }
            HirMethod::ListAppend => {
                self.lower_list_append(receiver, &args[0].value, span, hir_fn);
                true
            }
            HirMethod::ListClear => {
                let place = self.lower_place(receiver, hir_fn);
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
            HirMethod::ListSwap => {
                self.lower_swap(receiver, args, span, hir_fn);
                true
            }
            HirMethod::Sort => {
                self.lower_sort_void(receiver, true, None, span, hir_fn);
                true
            }
            HirMethod::SortBy => {
                self.lower_sort_void(receiver, true, Some(&args[0].value), span, hir_fn);
                true
            }
            HirMethod::SortUnstable => {
                self.lower_sort_void(receiver, false, None, span, hir_fn);
                true
            }
            HirMethod::SortUnstableBy => {
                self.lower_sort_void(receiver, false, Some(&args[0].value), span, hir_fn);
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

    /// `xs.swap(i, j)`: both indices are bounds-checked before the elements trade places.
    /// `i == j` is allowed and leaves the container unchanged.
    fn lower_swap(&mut self, receiver: &HirExpr, args: &[HirCallArg], span: Span, hir_fn: &HirFn) {
        let base = self.lower_place(receiver, hir_fn);
        let raw_i = self.lower_expr_operand(&args[0].value, hir_fn);
        let i = self.snapshot_operand_if_mutable_place(raw_i);
        let raw_j = self.lower_expr_operand(&args[1].value, hir_fn);
        let j = self.snapshot_operand_if_mutable_place(raw_j);
        if self.terminated {
            return;
        }
        let (container, elem_ty) = match &base.ty {
            MirType::List { elem } => (IndexContainer::List, (**elem).clone()),
            MirType::View { elem } => (IndexContainer::View, (**elem).clone()),
            other => unreachable!("swap on non-sequence type {other:?}"),
        };
        let mut indexed = Vec::with_capacity(2);
        for index in [i, j] {
            let len = self.container_len_operand(&base, container);
            self.emit_check(
                CheckKind::Bounds,
                span,
                CheckFact::InBounds {
                    index: index.clone(),
                    len,
                },
            );
            let mut place = base.clone();
            place.projections.push(Projection::Index {
                index,
                elem_ty: elem_ty.clone(),
                container,
            });
            place.ty = elem_ty.clone();
            indexed.push(place);
        }
        let b = indexed.pop().expect("two indexed places");
        let a = indexed.pop().expect("two indexed places");
        self.emit(MirStmt::Swap {
            a,
            b,
            ty: elem_ty,
            span,
            line: self.current_line,
        });
        self.mark_place_write_for_structs(&base, span, hir_fn);
    }

    fn lower_sort_void(
        &mut self,
        receiver: &HirExpr,
        stable: bool,
        less_expr: Option<&HirExpr>,
        span: Span,
        hir_fn: &HirFn,
    ) {
        let place = self.lower_place(receiver, hir_fn);
        let less = less_expr.map(|e| self.lower_expr_operand(e, hir_fn));
        if self.terminated {
            return;
        }
        let (container, elem_ty) = seq_container_and_elem(&place.ty);
        self.emit(MirStmt::Sort {
            place: place.clone(),
            container,
            elem_ty,
            stable,
            less,
            span,
            line: self.current_line,
        });
        self.mark_place_write_for_structs(&place, span, hir_fn);
    }

    fn lower_try_sort(
        &mut self,
        dest: Place,
        receiver: &HirExpr,
        less_expr: Option<&HirExpr>,
        span: Span,
        hir_fn: &HirFn,
    ) {
        let place = self.lower_place(receiver, hir_fn);
        let less = less_expr.map(|e| self.lower_expr_operand(e, hir_fn));
        if self.terminated {
            return;
        }
        let (container, elem_ty) = seq_container_and_elem(&place.ty);
        let err_enum = result_err_enum(&dest.ty);
        self.emit_assign(
            dest,
            Rvalue::TrySort {
                place: place.clone(),
                container,
                elem_ty,
                less,
                err_enum,
            },
        );
        self.mark_place_write_for_structs(&place, span, hir_fn);
    }

    fn lower_seq_search(
        &mut self,
        dest: Place,
        receiver: &HirExpr,
        arg: &HirExpr,
        is_binary_search: bool,
        hir_fn: &HirFn,
    ) {
        let place = self.lower_as_addressable_place(receiver, hir_fn);
        let target = self.lower_expr_operand(arg, hir_fn);
        if self.terminated {
            return;
        }
        let (container, elem_ty) = seq_container_and_elem(&place.ty);
        let rvalue = if is_binary_search {
            Rvalue::BinarySearch {
                place,
                container,
                elem_ty,
                target,
            }
        } else {
            Rvalue::LowerBound {
                place,
                container,
                elem_ty,
                target,
            }
        };
        self.emit_assign(dest, rvalue);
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
        let value = self.lower_expr_move_explicit(&args[0].value, hir_fn);
        if !self.terminated
            && let MirType::Struct(sid) = inner_ty
            && self.hir_mod.structs.get(sid.0).is_some_and(|s| s.has_rules)
            && let crate::ir::Operand::Copy(ref vp) | crate::ir::Operand::Move(ref vp) = value
        {
            self.emit_struct_rule_check_call(sid, vp, span, hir_fn);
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
            HirMethod::Take => {
                self.lower_take_method(dest, receiver, span, hir_fn);
            }
            HirMethod::MemReplace => {
                self.lower_mem_replace_method(dest, receiver, args, span, hir_fn);
            }
            HirMethod::TrySort => {
                self.lower_try_sort(dest, receiver, None, span, hir_fn);
            }
            HirMethod::TrySortBy => {
                self.lower_try_sort(dest, receiver, Some(&args[0].value), span, hir_fn);
            }
            HirMethod::BinarySearch => {
                self.lower_seq_search(dest, receiver, &args[0].value, true, hir_fn);
            }
            HirMethod::LowerBound => {
                self.lower_seq_search(dest, receiver, &args[0].value, false, hir_fn);
            }
            HirMethod::ListTryPush
            | HirMethod::ListTryInsert
            | HirMethod::ListTryAppend
            | HirMethod::ListPop
            | HirMethod::ListTryReserve
            | HirMethod::ListClone
            | HirMethod::ListTryClone => {
                self.lower_list_value_method(dest, receiver, method, args, hir_fn);
            }
            HirMethod::ResultIsOk | HirMethod::ResultIsErr => {
                self.lower_tag_predicate_method(dest, receiver, method, hir_fn);
            }
            HirMethod::ValueClone
            | HirMethod::ValueTryClone
            | HirMethod::CloneIn
            | HirMethod::TryCloneIn => {
                self.lower_clone_value_method(dest, receiver, method, hir_fn);
            }
            HirMethod::RefClone
            | HirMethod::RefGet
            | HirMethod::RefMakeMut
            | HirMethod::RefTryMakeMut
            | HirMethod::WeakUpgrade
            | HirMethod::WeakClone
            | HirMethod::AtomicLoad
            | HirMethod::AtomicAdd
            | HirMethod::LockGet
            | HirMethod::LockReplace => {
                self.lower_handle_value_method(dest, receiver, method, args, hir_fn);
            }
            HirMethod::ListPush
            | HirMethod::ListInsert
            | HirMethod::ListAppend
            | HirMethod::ListClear
            | HirMethod::ListTruncate
            | HirMethod::ListReserve
            | HirMethod::ListSwap
            | HirMethod::Sort
            | HirMethod::SortBy
            | HirMethod::SortUnstable
            | HirMethod::SortUnstableBy
            | HirMethod::AtomicStore
            | HirMethod::LockSet => {
                let _ = self.lower_builtin_void_method(receiver, method, args, span, hir_fn);
            }
            HirMethod::User(fid) | HirMethod::UserGeneric { fn_id: fid, .. } => {
                self.lower_user_method_expr(dest, receiver, fid, args, span, hir_fn, false);
            }
            HirMethod::ConceptDispatched(fid) => {
                self.lower_user_method_expr(dest, receiver, fid, args, span, hir_fn, true);
            }
        }
    }

    fn lower_take_method(
        &mut self,
        dest: Place,
        receiver: &HirExpr,
        span: Span,
        hir_fn: &HirFn,
    ) {
        let place = self.lower_place(receiver, hir_fn);
        if self.terminated {
            return;
        }
        let ty = place.ty.clone();
        let empty_op = match &ty {
            MirType::Option(_) => {
                let tid = self.alloc_temp(ty.clone());
                let tp = Place::local(tid, ty.clone());
                self.emit_assign(tp.clone(), Rvalue::OptionNone);
                Operand::Move(tp)
            }
            MirType::List { elem } => {
                let tid = self.alloc_temp(ty.clone());
                let tp = Place::local(tid, ty.clone());
                self.emit_assign(
                    tp.clone(),
                    Rvalue::ListZero {
                        elem_ty: (**elem).clone(),
                    },
                );
                Operand::Move(tp)
            }
            MirType::String => Operand::ConstString(String::new()),
            other => unreachable!("take on unsupported type {other:?}"),
        };
        self.emit_assign(
            dest,
            Rvalue::Replace {
                place: place.clone(),
                value: empty_op,
                ty,
            },
        );
        self.mark_place_write_for_structs(&place, span, hir_fn);
    }

    fn lower_mem_replace_method(
        &mut self,
        dest: Place,
        receiver: &HirExpr,
        args: &[HirCallArg],
        span: Span,
        hir_fn: &HirFn,
    ) {
        let place = self.lower_place(receiver, hir_fn);
        if self.terminated {
            return;
        }
        let value = self.lower_expr_move_explicit(&args[0].value, hir_fn);
        if self.terminated {
            return;
        }
        let ty = place.ty.clone();
        self.emit_assign(
            dest,
            Rvalue::Replace {
                place: place.clone(),
                value,
                ty,
            },
        );
        self.mark_place_write_for_structs(&place, span, hir_fn);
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
                let elem_ty = list_elem_ty(&place.ty);
                let err_enum = result_err_enum(&dest.ty);
                let value = self.lower_expr_move_explicit(&args[0].value, hir_fn);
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
            HirMethod::ListTryInsert => {
                self.lower_list_insert(Some(dest), receiver, args, self.current_span, hir_fn);
            }
            HirMethod::ListTryAppend => {
                self.lower_list_try_append(
                    dest,
                    receiver,
                    &args[0].value,
                    self.current_span,
                    hir_fn,
                );
            }
            HirMethod::ListPop => {
                let place = self.lower_place(receiver, hir_fn);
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
                self.emit_assign(dest, Rvalue::CloneIn { place, ty });
            }
            HirMethod::TryCloneIn => {
                let err_enum = result_err_enum(&dest.ty);
                self.emit_assign(
                    dest,
                    Rvalue::TryCloneIn {
                        place,
                        ty,
                        err_enum,
                    },
                );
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
                self.lower_clone_value_method(dest, receiver, method, hir_fn);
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
            HirMethod::RefMakeMut | HirMethod::RefTryMakeMut => {
                unreachable!("make_mut / try_make_mut are only lowered as `with mut` targets");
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
                let value = self.lower_expr_move_explicit(&args[0].value, hir_fn);
                if !self.terminated
                    && let MirType::Struct(sid) = inner_ty
                    && self.hir_mod.structs.get(sid.0).is_some_and(|s| s.has_rules)
                    && let crate::ir::Operand::Copy(ref vp) | crate::ir::Operand::Move(ref vp) =
                        value
                {
                    self.emit_struct_rule_check_call(sid, vp, self.current_span, hir_fn);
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

    fn lower_tag_predicate_method(
        &mut self,
        dest: Place,
        receiver: &HirExpr,
        method: HirMethod,
        hir_fn: &HirFn,
    ) {
        let place = self.lower_place(receiver, hir_fn);
        if self.terminated {
            return;
        }
        let i32_ty = MirType::Int(IntKind::I32);
        let tag_id = self.alloc_temp(i32_ty.clone());
        let tag_place = Place::local(tag_id, i32_ty.clone());
        self.emit_assign(tag_place.clone(), Rvalue::ReadTag(place));
        let expected = match method {
            HirMethod::ResultIsErr => 1,
            HirMethod::ResultIsOk => 0,
            _ => unreachable!("non-tag-predicate method"),
        };
        self.emit_assign(
            dest,
            Rvalue::Binary {
                op: BinaryOp::Eq,
                lhs: Operand::Copy(tag_place),
                rhs: Operand::ConstInt(expected, IntKind::I32),
                operand_ty: i32_ty,
                result_ty: MirType::Bool,
            },
        );
    }

    fn setup_list_append_loop(
        &mut self,
        elem_ty: &MirType,
        items_op: Operand,
        body_bb: crate::ir::BlockId,
        done_bb: crate::ir::BlockId,
    ) -> (Place, Place, crate::ir::BlockId) {
        let view_ty = MirType::View {
            elem: Box::new(elem_ty.clone()),
        };
        let items_id = self.alloc_temp(view_ty.clone());
        let items_place = Place::local(items_id, view_ty);
        self.emit_assign(items_place.clone(), Rvalue::Use(items_op));

        let int_ty = MirType::Int(IntKind::Int);
        let len_id = self.alloc_temp(int_ty.clone());
        let len_place = Place::local(len_id, int_ty.clone());
        self.emit_assign(
            len_place.clone(),
            Rvalue::Len {
                place: items_place.clone(),
                container: LenContainer::View,
            },
        );
        let idx_id = self.alloc_temp(int_ty.clone());
        let idx_place = Place::local(idx_id, int_ty.clone());
        self.emit_assign(
            idx_place.clone(),
            Rvalue::Use(Operand::ConstInt(0, IntKind::Int)),
        );

        let header_bb = self.new_block();
        self.terminate(Terminator::Goto(header_bb));
        self.switch_to(header_bb);
        let cond_id = self.alloc_temp(MirType::Bool);
        let cond_place = Place::local(cond_id, MirType::Bool);
        self.emit_assign(
            cond_place.clone(),
            Rvalue::Binary {
                op: BinaryOp::Lt,
                lhs: Operand::Copy(idx_place.clone()),
                rhs: Operand::Copy(len_place),
                operand_ty: int_ty,
                result_ty: MirType::Bool,
            },
        );
        self.terminate(Terminator::Branch {
            cond: Operand::Copy(cond_place),
            then_bb: body_bb,
            else_bb: done_bb,
            line: self.current_line,
        });
        (items_place, idx_place, header_bb)
    }

    fn lower_list_insert(
        &mut self,
        dest: Option<Place>,
        receiver: &HirExpr,
        args: &[HirCallArg],
        span: Span,
        hir_fn: &HirFn,
    ) {
        let place = self.lower_place(receiver, hir_fn);
        let elem_ty = list_elem_ty(&place.ty);
        let index = self.lower_expr_operand(&args[0].value, hir_fn);
        if self.terminated {
            return;
        }
        let val = self.lower_expr_move_explicit(&args[1].value, hir_fn);
        if self.terminated {
            return;
        }
        let int_ty = MirType::Int(IntKind::Int);
        let len_id = self.alloc_temp(int_ty.clone());
        let len_place = Place::local(len_id, int_ty);
        self.emit_assign(
            len_place.clone(),
            Rvalue::Len {
                place: place.clone(),
                container: LenContainer::List,
            },
        );
        self.emit_check(
            CheckKind::Bounds,
            span,
            CheckFact::SliceInBounds {
                start: index.clone(),
                end: index.clone(),
                len: Operand::Copy(len_place),
                inclusive: false,
            },
        );
        if !self.terminated
            && let Some(erule) = self.expr_elem_rule(receiver, hir_fn)
        {
            self.emit_elem_rule_check_single(&val, &elem_ty, &erule, span, hir_fn);
        }
        if self.terminated {
            return;
        }
        if let Some(dest) = dest {
            let err_enum = result_err_enum(&dest.ty);
            self.emit_assign(
                dest,
                Rvalue::ListTryInsert {
                    place: place.clone(),
                    elem_ty,
                    index,
                    value: val,
                    err_enum,
                },
            );
        } else {
            self.emit(MirStmt::ListInsert {
                place: place.clone(),
                elem_ty,
                index,
                value: val,
                span,
                line: self.current_line,
            });
        }
        self.mark_place_write_for_structs(&place, span, hir_fn);
    }

    fn lower_list_append(&mut self, receiver: &HirExpr, arg: &HirExpr, span: Span, hir_fn: &HirFn) {
        let place = self.lower_place(receiver, hir_fn);
        let elem_ty = list_elem_ty(&place.ty);
        let items_op = self.lower_expr_operand(arg, hir_fn);
        if self.terminated {
            return;
        }
        let body_bb = self.new_block();
        let exit_bb = self.new_block();
        let (items_place, idx_place, header_bb) =
            self.setup_list_append_loop(&elem_ty, items_op, body_bb, exit_bb);

        self.switch_to(body_bb);
        let elem_place = Place {
            base: items_place.base,
            projections: vec![Projection::Index {
                index: Operand::Copy(idx_place.clone()),
                elem_ty: elem_ty.clone(),
                container: IndexContainer::View,
            }],
            ty: elem_ty.clone(),
        };
        let val_id = self.alloc_temp(elem_ty.clone());
        let val_place = Place::local(val_id, elem_ty.clone());
        let is_copy = elem_ty.is_copy(self.structs, self.enums);
        let val_rv = if is_copy {
            Rvalue::Use(Operand::Copy(elem_place))
        } else {
            Rvalue::ValueClone {
                place: elem_place,
                ty: elem_ty.clone(),
            }
        };
        self.emit_assign(val_place.clone(), val_rv);
        let val_op = if is_copy {
            Operand::Copy(val_place)
        } else {
            Operand::Move(val_place)
        };
        if let Some(erule) = self.expr_elem_rule(receiver, hir_fn) {
            self.emit_elem_rule_check_single(&val_op, &elem_ty, &erule, span, hir_fn);
        }
        if !self.terminated {
            self.emit(MirStmt::ListPush {
                place: place.clone(),
                elem_ty,
                value: val_op,
                span,
                line: self.current_line,
            });
            let int_ty = MirType::Int(IntKind::Int);
            self.emit_assign(
                idx_place.clone(),
                Rvalue::Binary {
                    op: BinaryOp::Add,
                    lhs: Operand::Copy(idx_place),
                    rhs: Operand::ConstInt(1, IntKind::Int),
                    operand_ty: int_ty.clone(),
                    result_ty: int_ty,
                },
            );
            self.terminate(Terminator::Goto(header_bb));
        }

        self.switch_to(exit_bb);
        self.mark_place_write_for_structs(&place, span, hir_fn);
    }

    fn lower_list_try_append(
        &mut self,
        dest: Place,
        receiver: &HirExpr,
        arg: &HirExpr,
        span: Span,
        hir_fn: &HirFn,
    ) {
        let place = self.lower_place(receiver, hir_fn);
        let elem_ty = list_elem_ty(&place.ty);
        let err_enum = result_err_enum(&dest.ty);
        let items_op = self.lower_expr_operand(arg, hir_fn);
        if self.terminated {
            return;
        }
        let int_ty = MirType::Int(IntKind::Int);
        let old_len_id = self.alloc_temp(int_ty.clone());
        let old_len_place = Place::local(old_len_id, int_ty);
        self.emit_assign(
            old_len_place.clone(),
            Rvalue::Len {
                place: place.clone(),
                container: LenContainer::List,
            },
        );
        let body_bb = self.new_block();
        let oom_bb = self.new_block();
        let ok_bb = self.new_block();
        let join_bb = self.new_block();
        let (items_place, idx_place, header_bb) =
            self.setup_list_append_loop(&elem_ty, items_op, body_bb, ok_bb);

        self.switch_to(body_bb);
        self.lower_list_try_append_body(
            &place,
            &elem_ty,
            err_enum,
            &items_place,
            &idx_place,
            receiver,
            header_bb,
            oom_bb,
            span,
            hir_fn,
        );

        self.switch_to(oom_bb);
        self.emit(MirStmt::ListTruncate {
            place: place.clone(),
            elem_ty,
            new_len: Operand::Copy(old_len_place),
            span,
            line: self.current_line,
        });
        let err_val_ty = MirType::Enum(err_enum);
        let err_id = self.alloc_temp(err_val_ty.clone());
        let err_place = Place::local(err_id, err_val_ty);
        self.emit_assign(
            err_place.clone(),
            Rvalue::EnumLit {
                enum_id: err_enum,
                variant_idx: 0,
                args: Vec::new(),
            },
        );
        self.emit_assign(dest.clone(), Rvalue::ResultErr(Operand::Copy(err_place)));
        self.terminate(Terminator::Goto(join_bb));

        self.switch_to(ok_bb);
        self.mark_place_write_for_structs(&place, span, hir_fn);
        self.emit_assign(dest, Rvalue::ResultOk(None));
        self.terminate(Terminator::Goto(join_bb));

        self.switch_to(join_bb);
    }

    fn lower_try_clone_view_elem(
        &mut self,
        elem_place: Place,
        elem_ty: &MirType,
        err_enum: EnumId,
        oom_bb: crate::ir::BlockId,
    ) -> Operand {
        let is_copy = elem_ty.is_copy(self.structs, self.enums);
        let val_id = self.alloc_temp(elem_ty.clone());
        let val_place = Place::local(val_id, elem_ty.clone());
        if is_copy {
            self.emit_assign(val_place.clone(), Rvalue::Use(Operand::Copy(elem_place)));
            return Operand::Copy(val_place);
        }
        let i32_ty = MirType::Int(IntKind::I32);
        let clone_res_ty = MirType::Result {
            ok: Box::new(elem_ty.clone()),
            err: Box::new(MirType::Enum(err_enum)),
        };
        let clone_res_id = self.alloc_temp(clone_res_ty.clone());
        let clone_res_place = Place::local(clone_res_id, clone_res_ty);
        self.emit_assign(
            clone_res_place.clone(),
            Rvalue::ValueTryClone {
                place: elem_place,
                ty: elem_ty.clone(),
                err_enum,
            },
        );
        let ctag_id = self.alloc_temp(i32_ty.clone());
        let ctag_place = Place::local(ctag_id, i32_ty.clone());
        self.emit_assign(ctag_place.clone(), Rvalue::ReadTag(clone_res_place.clone()));
        let cerr_id = self.alloc_temp(MirType::Bool);
        let cerr_place = Place::local(cerr_id, MirType::Bool);
        self.emit_assign(
            cerr_place.clone(),
            Rvalue::Binary {
                op: BinaryOp::NotEq,
                lhs: Operand::Copy(ctag_place),
                rhs: Operand::ConstInt(0, IntKind::I32),
                operand_ty: i32_ty,
                result_ty: MirType::Bool,
            },
        );
        let clone_ok_bb = self.new_block();
        self.terminate(Terminator::Branch {
            cond: Operand::Copy(cerr_place),
            then_bb: oom_bb,
            else_bb: clone_ok_bb,
            line: self.current_line,
        });
        self.switch_to(clone_ok_bb);
        self.emit_assign(
            val_place.clone(),
            Rvalue::ReadPayload {
                place: clone_res_place,
                kind: PayloadKind::ResultOk,
                field_idx: 0,
                move_out: true,
            },
        );
        Operand::Move(val_place)
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_list_try_append_body(
        &mut self,
        place: &Place,
        elem_ty: &MirType,
        err_enum: EnumId,
        items_place: &Place,
        idx_place: &Place,
        receiver: &HirExpr,
        header_bb: crate::ir::BlockId,
        oom_bb: crate::ir::BlockId,
        span: Span,
        hir_fn: &HirFn,
    ) {
        let elem_place = Place {
            base: items_place.base,
            projections: vec![Projection::Index {
                index: Operand::Copy(idx_place.clone()),
                elem_ty: elem_ty.clone(),
                container: IndexContainer::View,
            }],
            ty: elem_ty.clone(),
        };
        let val_op = self.lower_try_clone_view_elem(elem_place, elem_ty, err_enum, oom_bb);
        if let Some(erule) = self.expr_elem_rule(receiver, hir_fn) {
            self.emit_elem_rule_check_single(&val_op, elem_ty, &erule, span, hir_fn);
        }
        if !self.terminated {
            let i32_ty = MirType::Int(IntKind::I32);
            let int_ty = MirType::Int(IntKind::Int);
            let push_res_ty = MirType::Result {
                ok: Box::new(MirType::Void),
                err: Box::new(MirType::Enum(err_enum)),
            };
            let push_res_id = self.alloc_temp(push_res_ty.clone());
            let push_res_place = Place::local(push_res_id, push_res_ty);
            self.emit_assign(
                push_res_place.clone(),
                Rvalue::ListTryPush {
                    place: place.clone(),
                    elem_ty: elem_ty.clone(),
                    value: val_op,
                    err_enum,
                },
            );
            let ptag_id = self.alloc_temp(i32_ty.clone());
            let ptag_place = Place::local(ptag_id, i32_ty.clone());
            self.emit_assign(ptag_place.clone(), Rvalue::ReadTag(push_res_place));
            let perr_id = self.alloc_temp(MirType::Bool);
            let perr_place = Place::local(perr_id, MirType::Bool);
            self.emit_assign(
                perr_place.clone(),
                Rvalue::Binary {
                    op: BinaryOp::NotEq,
                    lhs: Operand::Copy(ptag_place),
                    rhs: Operand::ConstInt(0, IntKind::I32),
                    operand_ty: i32_ty,
                    result_ty: MirType::Bool,
                },
            );
            let next_bb = self.new_block();
            self.terminate(Terminator::Branch {
                cond: Operand::Copy(perr_place),
                then_bb: oom_bb,
                else_bb: next_bb,
                line: self.current_line,
            });
            self.switch_to(next_bb);
            self.emit_assign(
                idx_place.clone(),
                Rvalue::Binary {
                    op: BinaryOp::Add,
                    lhs: Operand::Copy(idx_place.clone()),
                    rhs: Operand::ConstInt(1, IntKind::Int),
                    operand_ty: int_ty.clone(),
                    result_ty: int_ty,
                },
            );
            self.terminate(Terminator::Goto(header_bb));
        }
    }
}

fn seq_container_and_elem(ty: &MirType) -> (IndexContainer, MirType) {
    match ty {
        MirType::List { elem } => (IndexContainer::List, (**elem).clone()),
        MirType::View { elem } => (IndexContainer::View, (**elem).clone()),
        MirType::Array { len, elem } => (IndexContainer::FixedArray(*len), (**elem).clone()),
        other => unreachable!("expected sequence type, got {other:?}"),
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
