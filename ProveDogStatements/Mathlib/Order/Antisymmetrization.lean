/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.Mathlib.Order.Antisymmetrization
public import Mathlib.Order.Antisymmetrization
public import Mathlib.Logic.Relation
public import Mathlib.Order.Defs.Unbundled

/-!
# Strongly connected components and the condensation: the statements (the Statements layer)

Map home: ProveDog.Mathlib.Order.Antisymmetrization. This is the
`ProveDogStatements` layer: every theorem of the proof module, with the SAME name and statement and
a `sorry` body. It imports only the Defs layer and Mathlib, never the proof module, and it is never
imported together with the proof module. It is its own Lake target, outside `lake check` (`sorryAx`
is not a standard axiom): comparator's challenge side, the proof module its solution side.

The slice rewrite (delta 5) merges here the Statements layers of
`ProveDog.Mathlib.Logic.Relation.Condensation` and `ProveDog.Mathlib.Logic.Relation.ControlledUnichain`,
each in its own section with its own `variable` line. Their twelve statements are moved byte for byte
and stay `legacy` (split after their proofs). The names the proof layer
deprecates keep their plain statements here. The new statements (N3's general forms under
`∀ x, ReflTransGen r x c`, the upper-set bridge and the two quotient statements) are written before
their proofs: they are `pre-registered` only if `ias-claim freeze` and the daily anchor are live when
their proofs are written (the slice rewrite's sec 3); otherwise `legacy`.
-/

public section

namespace Relation

section Condensation

variable {α : Type*} {r : α → α → Prop} {a b : α}

theorem CondensedEdge.reflTransGen (h : CondensedEdge r a b) : ReflTransGen r a b := by
  sorry

/-- A nonempty path of condensed edges only moves forward: the target is reachable and the
source is not reachable back. -/
theorem transGen_condensedEdge_forward (h : TransGen (CondensedEdge r) a b) :
    ReflTransGen r a b ∧ ¬ ReflTransGen r b a := by
  sorry

/-- The condensation is acyclic: no nonempty path of condensed edges returns to its start. -/
theorem not_transGen_condensedEdge_self (a : α) : ¬ TransGen (CondensedEdge r) a a := by
  sorry

/-- Every cycle lies inside one strongly connected component. -/
theorem antisymmRel_reflTransGen_of_transGen (hab : TransGen r a b) (hba : TransGen r b a) :
    AntisymmRel (ReflTransGen r) a b := by
  sorry

/-- Lying in one strongly connected component is an equivalence relation, so the components
partition the points. -/
theorem equivalence_antisymmRel_reflTransGen : Equivalence (AntisymmRel (ReflTransGen r)) := by
  sorry

end Condensation

section ControlledUnichain

variable {α : Type*} {r : α → α → Prop} {s : Set α} {c x y : α}

/-- If every point steps to `c`, every point reaches `c`. -/
theorem reflTransGen_of_forall_rel (h : ∀ x, r x c) (x : α) : ReflTransGen r x c := by
  sorry

theorem IsForwardClosed.mem_of_reflTransGen (hs : IsForwardClosed r s) (hx : x ∈ s)
    (hxy : ReflTransGen r x y) : y ∈ s := by
  sorry

theorem IsForwardClosed.mem_of_forall_rel (hs : IsForwardClosed r s) (h : ∀ x, r x c)
    (hne : s.Nonempty) : c ∈ s := by
  sorry

theorem isForwardClosed_setOf_reflTransGen (c : α) :
    IsForwardClosed r {y | ReflTransGen r c y} := by
  sorry

/-- The points reachable from `c` lie in every nonempty forward-closed set; with
`isForwardClosed_setOf_reflTransGen`, they form the least nonempty forward-closed set. -/
theorem setOf_reflTransGen_subset (h : ∀ x, r x c) (hs : IsForwardClosed r s)
    (hne : s.Nonempty) : {y | ReflTransGen r c y} ⊆ s := by
  sorry

/-- Every point reachable from `c` and `c` reach each other. -/
theorem antisymmRel_reflTransGen_of_forall_rel (h : ∀ x, r x c) (hy : ReflTransGen r c y) :
    AntisymmRel (ReflTransGen r) c y := by
  sorry

/-- Every two points reach each other exactly when every point is reachable from `c`. -/
theorem forall_reflTransGen_iff_of_forall_rel (h : ∀ x, r x c) :
    (∀ x y, ReflTransGen r x y) ↔ ∀ y, ReflTransGen r c y := by
  sorry

/-! ### Under `∀ x, ReflTransGen r x c` (N3)

Each `…_of_forall_rel` statement above is the case of its general form below through
`reflTransGen_of_forall_rel`. -/

/-- If every point reaches `c`, every nonempty forward-closed set contains `c`. Its case
`h := reflTransGen_of_forall_rel h'` is `IsForwardClosed.mem_of_forall_rel`. -/
theorem IsForwardClosed.mem_of_forall_reflTransGen (hs : IsForwardClosed r s)
    (h : ∀ x, ReflTransGen r x c) (hne : s.Nonempty) : c ∈ s := by
  sorry

/-- If every point reaches `c`, the points reachable from `c` lie in every nonempty forward-closed
set. Its case `h := reflTransGen_of_forall_rel h'` is `setOf_reflTransGen_subset`. -/
theorem setOf_reflTransGen_subset_of_forall_reflTransGen (h : ∀ x, ReflTransGen r x c)
    (hs : IsForwardClosed r s) (hne : s.Nonempty) : {y | ReflTransGen r c y} ⊆ s := by
  sorry

/-- If every point reaches `c`, every point reachable from `c` and `c` reach each other. Its case
`h := reflTransGen_of_forall_rel h'` is `antisymmRel_reflTransGen_of_forall_rel`. -/
theorem antisymmRel_reflTransGen_of_forall_reflTransGen (h : ∀ x, ReflTransGen r x c)
    (hy : ReflTransGen r c y) : AntisymmRel (ReflTransGen r) c y := by
  sorry

/-- If every point reaches `c`, every two points reach each other exactly when every point is
reachable from `c`. Its case `h := reflTransGen_of_forall_rel h'` is
`forall_reflTransGen_iff_of_forall_rel`. -/
theorem forall_reflTransGen_iff_of_forall_reflTransGen (h : ∀ x, ReflTransGen r x c) :
    (∀ x y, ReflTransGen r x y) ↔ ∀ y, ReflTransGen r c y := by
  sorry

/-- A set is forward closed under `r` exactly when it is an upper set of the preorder
`ReflTransGen r`. `IsForwardClosed` closes under single `r`-steps, so the bridge is an induction
on `ReflTransGen`. -/
theorem isForwardClosed_iff : IsForwardClosed r s ↔ @IsUpperSet α ⟨ReflTransGen r⟩ s := by
  sorry

end ControlledUnichain

end Relation

open Relation (ReflTransGen)

namespace Antisymmetrization

variable {α : Type*} {r : α → α → Prop}

/-- The condensation is well defined on components: the classes of `a` and `b` have a condensed
edge exactly when `a` and `b` do. -/
theorem condensedEdge_toAntisymmetrization_iff (a b : α) :
    CondensedEdge r (toAntisymmetrization (ReflTransGen r) a)
      (toAntisymmetrization (ReflTransGen r) b) ↔ Relation.CondensedEdge r a b := by
  sorry

/-- The condensation of the strongly connected components is acyclic: no nonempty path of its
edges returns to its start. -/
theorem not_transGen_condensedEdge_self (A : Antisymmetrization α (ReflTransGen r)) :
    ¬ Relation.TransGen (CondensedEdge r) A A := by
  sorry

end Antisymmetrization
