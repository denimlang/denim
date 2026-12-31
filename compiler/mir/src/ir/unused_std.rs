//! Empties the std functions that a program never reaches, so later stages skip them.

use std::collections::HashSet;

use super::types::MirModule;
use denim_sema::FnId;

impl MirModule {
    /// Removes the bodies of std functions that no function outside std can reach.
    ///
    /// `use std.fs` brings in hundreds of functions, and verifying and proving them takes
    /// seconds. Every function outside std keeps its body, called or not, so its errors are
    /// still found. The functions themselves stay, because a `FnId` is an index.
    ///
    /// Call this after drops are inserted, since a drop can be the only use of a function.
    pub fn clear_unused_std_bodies(&mut self) {
        let kept = self.fns_used_outside_std();
        for func in &mut self.functions {
            if !kept.contains(&func.id) {
                func.blocks.clear();
                func.test_assert_regions.clear();
                func.entry_assume_regions.clear();
            }
        }
    }

    /// Every function outside std, and all that they reach.
    fn fns_used_outside_std(&self) -> HashSet<FnId> {
        // A closure has no package of its own: the function that makes it reaches it.
        let mut roots: Vec<FnId> = self
            .functions
            .iter()
            .filter(|f| !f.is_closure && !f.pkg.as_deref().is_some_and(|p| p.starts_with("std_")))
            .map(|f| f.id)
            .collect();
        roots.extend(self.entry_fn);
        roots.extend(self.tests.iter().map(|t| t.fn_id));
        self.fns_reached_from(roots)
    }

    /// `roots` and all that they reach, generic templates included: an instance is verified
    /// through its template, which nothing calls.
    fn fns_reached_from(&self, mut roots: Vec<FnId>) -> HashSet<FnId> {
        loop {
            let reached = self.collect_reachable_fns(&roots);
            let templates: Vec<FnId> = reached
                .iter()
                .filter_map(|id| self.functions.get(id.0)?.instantiated_from.as_ref())
                .map(|inst| inst.template_fn)
                .filter(|id| !reached.contains(id))
                .collect();
            if templates.is_empty() {
                return reached;
            }
            roots.extend(templates);
        }
    }

    /// How many `unsafe` sites of std the program can come to run: from `main`, or from every
    /// function outside std when there is no `main`.
    #[must_use]
    pub fn reached_std_unsafe_count(&self) -> usize {
        let reached = match self.entry_fn {
            Some(entry) => self.fns_reached_from(vec![entry]),
            None => self.fns_used_outside_std(),
        };
        self.unsafe_sites
            .iter()
            .filter(|site| site.is_std)
            .filter(|site| {
                self.functions.iter().any(|f| {
                    f.is_std
                        && reached.contains(&f.id)
                        && f.span.start <= site.span.start
                        && site.span.end <= f.span.end
                })
            })
            .count()
    }
}
