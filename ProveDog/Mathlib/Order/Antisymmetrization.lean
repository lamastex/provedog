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
# Strongly connected components, the condensation, and forward-closed sets

For a relation `r` on any type (no finiteness needed), two points lie in the same strongly
connected component when each reaches the other: `AntisymmRel (ReflTransGen r) a b`. A
*condensed edge* from `a` to `b` (`Relation.CondensedEdge`) is an `r`-edge `x → y` with `x`
in the component of `a` and `y` in the component of `b`, between different components.

* `Relation.transGen_condensedEdge_forward`: a nonempty path of condensed edges from `a` to
  `b` gives `ReflTransGen r a b` and `¬ ReflTransGen r b a`;
* `Relation.not_transGen_condensedEdge_self`: no nonempty path of condensed edges returns to
  its start, so the condensation is acyclic;
* `Relation.antisymmRel_reflTransGen_of_transGen`: two points on a common cycle lie in one
  component;
* `Relation.equivalence_antisymmRel_reflTransGen`: lying in one component is an equivalence
  relation (deprecated: it is `(AntisymmRel.setoid α (ReflTransGen r)).iseqv`).

The components themselves are the points of the quotient `Antisymmetrization α (ReflTransGen r)`,
and `Antisymmetrization.CondensedEdge r` is the condensation on them:

* `Antisymmetrization.condensedEdge_toAntisymmetrization_iff`: the classes of `a` and `b` have a
  condensed edge exactly when `a` and `b` do, so the condensation is well defined on components;
* `Antisymmetrization.not_transGen_condensedEdge_self`: the condensation of the strongly
  connected components is acyclic.

Tarjan's algorithm (Tarjan 1972) computes these components; its correctness as an algorithm
is cited, not proved here.

A set is *forward closed* (`Relation.IsForwardClosed`) when no `r`-step leaves it. Let `c` be a
point that every point reaches (`h : ∀ x, ReflTransGen r x c`).

* `Relation.IsForwardClosed.mem_of_reflTransGen`: a forward-closed set contains everything
  its points reach;
* `Relation.IsForwardClosed.mem_of_forall_reflTransGen`: every nonempty forward-closed set
  contains `c`;
* `Relation.isForwardClosed_setOf_reflTransGen`: the points reachable from `c` form a
  forward-closed set;
* `Relation.setOf_reflTransGen_subset_of_forall_reflTransGen`: that set is contained in every
  nonempty forward-closed set, so it is the least nonempty forward-closed set;
* `Relation.antisymmRel_reflTransGen_of_forall_reflTransGen`: each point reachable from `c` and
  `c` reach each other;
* `Relation.forall_reflTransGen_iff_of_forall_reflTransGen`: every two points reach each other
  exactly when every point is reachable from `c`;
* `Relation.isForwardClosed_iff`: the forward-closed sets are exactly the upper sets of the
  preorder `ReflTransGen r`.

If every point steps to `c` (`h : ∀ x, r x c`), every point reaches `c`
(`Relation.reflTransGen_of_forall_rel`). The four results first stated under that one-step
hypothesis, `Relation.IsForwardClosed.mem_of_forall_rel`, `Relation.setOf_reflTransGen_subset`,
`Relation.antisymmRel_reflTransGen_of_forall_rel` and
`Relation.forall_reflTransGen_iff_of_forall_rel`, are the cases `h := reflTransGen_of_forall_rel h'`
of the general forms above, and are deprecated in their favour.

These statements are about the relation only. One reading: if `r` is the one-step support
of a Markov chain on a *finite* state space (`r x y` exactly when the chain moves from `x`
to `y` with positive probability) and every state steps to `c` with positive probability,
then the chain has exactly one closed communicating class, the one containing `c` (it is a
unichain), and it is irreducible exactly when every state is reachable from `c`. Without
finiteness the closed class containing `c` is still the only closed class; what fails is
"closed implies recurrent": `c` can be transient.

The declarations sit in Mathlib's `Relation` and `Antisymmetrization` namespaces and follow
Mathlib's naming conventions. An upstream version would also take Mathlib's file header, and
drop the `#print axioms` lines.

Map home: ProveDog.Mathlib.Order.Antisymmetrization. This is the proof layer. `Relation.CondensedEdge`,
`Relation.IsForwardClosed` and `Antisymmetrization.CondensedEdge` live in the Defs layer,
`ProveDogDefs.Mathlib.Order.Antisymmetrization`, and the theorems below are stated, with the same
names and `sorry` bodies, in the Statements layer, `ProveDogStatements.Mathlib.Order.Antisymmetrization`,
which this module never imports. The slice rewrite (delta 5) merged here
the proof layers of `ProveDog.Mathlib.Logic.Relation.Condensation` and
`ProveDog.Mathlib.Logic.Relation.ControlledUnichain`: their twelve proofs are carried over, and five
of their names are deprecated wrappers of the forms that replace them. This file's order departs
from the Statements module's in one place: the block under `∀ x, ReflTransGen r x c` comes before
the deprecated statements under `∀ x, r x c`, because `@[deprecated]` names its replacement, which
must already be declared. The helpers `antisymmRel_of_toAntisymmetrization_eq`,
`condensedEdge_of_antisymmRel`, `condensedEdge_ofAntisymmetrization` and
`transGen_condensedEdge_ofAntisymmetrization` are private to this file.
-/

public section

namespace Relation

section Condensation

variable {α : Type*} {r : α → α → Prop} {a b : α}

theorem CondensedEdge.reflTransGen (h : CondensedEdge r a b) : ReflTransGen r a b := by
  obtain ⟨x, y, hax, hxy, hyb, -⟩ := h
  exact ReflTransGen.trans hax.1 (ReflTransGen.head hxy hyb.1)

/-- A nonempty path of condensed edges only moves forward: the target is reachable and the
source is not reachable back. -/
theorem transGen_condensedEdge_forward (h : TransGen (CondensedEdge r) a b) :
    ReflTransGen r a b ∧ ¬ ReflTransGen r b a := by
  induction h with
  | single hc =>
    have hr := CondensedEdge.reflTransGen hc
    refine ⟨hr, fun hback => ?_⟩
    obtain ⟨-, -, -, -, -, hne⟩ := hc
    exact hne ⟨hr, hback⟩
  | @tail c d _ hc ih =>
    obtain ⟨hac, -⟩ := ih
    have hcd := CondensedEdge.reflTransGen hc
    refine ⟨ReflTransGen.trans hac hcd, fun hda => ?_⟩
    obtain ⟨-, -, -, -, -, hne⟩ := hc
    exact hne ⟨hcd, ReflTransGen.trans hda hac⟩

/-- The condensation is acyclic: no nonempty path of condensed edges returns to its start. -/
theorem not_transGen_condensedEdge_self (a : α) : ¬ TransGen (CondensedEdge r) a a := fun h =>
  (transGen_condensedEdge_forward h).2 ReflTransGen.refl

/-- Every cycle lies inside one strongly connected component. -/
theorem antisymmRel_reflTransGen_of_transGen (hab : TransGen r a b) (hba : TransGen r b a) :
    AntisymmRel (ReflTransGen r) a b :=
  ⟨hab.to_reflTransGen, hba.to_reflTransGen⟩

/-- Lying in one strongly connected component is an equivalence relation, so the components
partition the points. -/
@[deprecated AntisymmRel.setoid (since := "2026-11-29")]
theorem equivalence_antisymmRel_reflTransGen : Equivalence (AntisymmRel (ReflTransGen r)) := by
  exact (AntisymmRel.setoid α (ReflTransGen r)).iseqv

end Condensation

section ControlledUnichain

variable {α : Type*} {r : α → α → Prop} {s : Set α} {c x y : α}

/-- If every point steps to `c`, every point reaches `c`. -/
theorem reflTransGen_of_forall_rel (h : ∀ x, r x c) (x : α) : ReflTransGen r x c :=
  ReflTransGen.single (h x)

theorem IsForwardClosed.mem_of_reflTransGen (hs : IsForwardClosed r s) (hx : x ∈ s)
    (hxy : ReflTransGen r x y) : y ∈ s := by
  induction hxy with
  | refl => exact hx
  | tail _ hst ih => exact hs hst ih

/-! ### Under `∀ x, ReflTransGen r x c` (N3)

Each `…_of_forall_rel` statement in the next block is the case of its general form here through
`reflTransGen_of_forall_rel`, and is deprecated in its favour. This block comes before that one
(the Statements module has it after), because `@[deprecated]` names its replacement, which must
already be declared. -/

/-- If every point reaches `c`, every nonempty forward-closed set contains `c`. Its case
`h := reflTransGen_of_forall_rel h'` is `IsForwardClosed.mem_of_forall_rel`. -/
theorem IsForwardClosed.mem_of_forall_reflTransGen (hs : IsForwardClosed r s)
    (h : ∀ x, ReflTransGen r x c) (hne : s.Nonempty) : c ∈ s := by
  obtain ⟨x, hx⟩ := hne
  exact hs.mem_of_reflTransGen hx (h x)

/-- If every point reaches `c`, the points reachable from `c` lie in every nonempty forward-closed
set. Its case `h := reflTransGen_of_forall_rel h'` is `setOf_reflTransGen_subset`. -/
theorem setOf_reflTransGen_subset_of_forall_reflTransGen (h : ∀ x, ReflTransGen r x c)
    (hs : IsForwardClosed r s) (hne : s.Nonempty) : {y | ReflTransGen r c y} ⊆ s := by
  intro z hz
  exact hs.mem_of_reflTransGen (hs.mem_of_forall_reflTransGen h hne) hz

/-- If every point reaches `c`, every point reachable from `c` and `c` reach each other. Its case
`h := reflTransGen_of_forall_rel h'` is `antisymmRel_reflTransGen_of_forall_rel`. -/
theorem antisymmRel_reflTransGen_of_forall_reflTransGen (h : ∀ x, ReflTransGen r x c)
    (hy : ReflTransGen r c y) : AntisymmRel (ReflTransGen r) c y := by
  exact ⟨hy, h y⟩

/-- If every point reaches `c`, every two points reach each other exactly when every point is
reachable from `c`. Its case `h := reflTransGen_of_forall_rel h'` is
`forall_reflTransGen_iff_of_forall_rel`. -/
theorem forall_reflTransGen_iff_of_forall_reflTransGen (h : ∀ x, ReflTransGen r x c) :
    (∀ x y, ReflTransGen r x y) ↔ ∀ y, ReflTransGen r c y := by
  constructor
  · intro H y
    exact H c y
  · intro H x y
    exact ReflTransGen.trans (h x) (H y)

/-- A set is forward closed under `r` exactly when it is an upper set of the preorder
`ReflTransGen r`. `IsForwardClosed` closes under single `r`-steps, so the bridge is an induction
on `ReflTransGen`. -/
theorem isForwardClosed_iff : IsForwardClosed r s ↔ @IsUpperSet α ⟨ReflTransGen r⟩ s := by
  constructor
  · intro hs a b hab ha
    exact hs.mem_of_reflTransGen ha hab
  · intro hs x y hxy hx
    exact hs (ReflTransGen.single hxy) hx

/-! ### Under `∀ x, r x c`

The statements first proved under the one-step hypothesis, each now the case
`h := reflTransGen_of_forall_rel h'` of its general form above and deprecated in its favour, with
`isForwardClosed_setOf_reflTransGen` between them as in the Statements module. -/

@[deprecated IsForwardClosed.mem_of_forall_reflTransGen (since := "2026-11-29")]
theorem IsForwardClosed.mem_of_forall_rel (hs : IsForwardClosed r s) (h : ∀ x, r x c)
    (hne : s.Nonempty) : c ∈ s := by
  exact hs.mem_of_forall_reflTransGen (reflTransGen_of_forall_rel h) hne

theorem isForwardClosed_setOf_reflTransGen (c : α) :
    IsForwardClosed r {y | ReflTransGen r c y} :=
  fun _ _ hxy hx => ReflTransGen.tail hx hxy

/-- The points reachable from `c` lie in every nonempty forward-closed set; with
`isForwardClosed_setOf_reflTransGen`, they form the least nonempty forward-closed set. -/
@[deprecated setOf_reflTransGen_subset_of_forall_reflTransGen (since := "2026-11-29")]
theorem setOf_reflTransGen_subset (h : ∀ x, r x c) (hs : IsForwardClosed r s)
    (hne : s.Nonempty) : {y | ReflTransGen r c y} ⊆ s := by
  exact setOf_reflTransGen_subset_of_forall_reflTransGen (reflTransGen_of_forall_rel h) hs hne

/-- Every point reachable from `c` and `c` reach each other. -/
@[deprecated antisymmRel_reflTransGen_of_forall_reflTransGen (since := "2026-11-29")]
theorem antisymmRel_reflTransGen_of_forall_rel (h : ∀ x, r x c) (hy : ReflTransGen r c y) :
    AntisymmRel (ReflTransGen r) c y := by
  exact antisymmRel_reflTransGen_of_forall_reflTransGen (reflTransGen_of_forall_rel h) hy

/-- Every two points reach each other exactly when every point is reachable from `c`. -/
@[deprecated forall_reflTransGen_iff_of_forall_reflTransGen (since := "2026-11-29")]
theorem forall_reflTransGen_iff_of_forall_rel (h : ∀ x, r x c) :
    (∀ x y, ReflTransGen r x y) ↔ ∀ y, ReflTransGen r c y := by
  exact forall_reflTransGen_iff_of_forall_reflTransGen (reflTransGen_of_forall_rel h)

end ControlledUnichain

#print axioms CondensedEdge.reflTransGen
#print axioms transGen_condensedEdge_forward
#print axioms not_transGen_condensedEdge_self
#print axioms antisymmRel_reflTransGen_of_transGen
#print axioms equivalence_antisymmRel_reflTransGen

#print axioms reflTransGen_of_forall_rel
#print axioms IsForwardClosed.mem_of_reflTransGen
#print axioms IsForwardClosed.mem_of_forall_rel
#print axioms isForwardClosed_setOf_reflTransGen
#print axioms setOf_reflTransGen_subset
#print axioms antisymmRel_reflTransGen_of_forall_rel
#print axioms forall_reflTransGen_iff_of_forall_rel
#print axioms IsForwardClosed.mem_of_forall_reflTransGen
#print axioms setOf_reflTransGen_subset_of_forall_reflTransGen
#print axioms antisymmRel_reflTransGen_of_forall_reflTransGen
#print axioms forall_reflTransGen_iff_of_forall_reflTransGen
#print axioms isForwardClosed_iff

end Relation

open Relation (ReflTransGen)

namespace Antisymmetrization

variable {α : Type*} {r : α → α → Prop}

/-- Two points with the same class reach each other. -/
private theorem antisymmRel_of_toAntisymmetrization_eq {a b : α}
    (h : toAntisymmetrization (ReflTransGen r) a = toAntisymmetrization (ReflTransGen r) b) :
    AntisymmRel (ReflTransGen r) a b := by
  exact (toAntisymmetrization_eq (ReflTransGen r) a b).1 h

/-- A condensed edge moves along mutual reachability at both ends: if `a` and `a'` reach each
other, and `b` and `b'` do, a condensed edge from `a` to `b` is one from `a'` to `b'`. -/
private theorem condensedEdge_of_antisymmRel {a a' b b' : α}
    (ha : AntisymmRel (ReflTransGen r) a a') (hb : AntisymmRel (ReflTransGen r) b b')
    (h : Relation.CondensedEdge r a b) : Relation.CondensedEdge r a' b' := by
  obtain ⟨x, y, hax, hxy, hyb, hne⟩ := h
  refine ⟨x, y, ⟨Relation.ReflTransGen.trans ha.2 hax.1, Relation.ReflTransGen.trans hax.2 ha.1⟩,
    hxy, ⟨Relation.ReflTransGen.trans hyb.1 hb.1, Relation.ReflTransGen.trans hb.2 hyb.2⟩,
    fun h' => hne ?_⟩
  exact ⟨Relation.ReflTransGen.trans ha.1 (Relation.ReflTransGen.trans h'.1 hb.2),
    Relation.ReflTransGen.trans (Relation.ReflTransGen.trans hb.1 h'.2) ha.2⟩

/-- The condensation is well defined on components: the classes of `a` and `b` have a condensed
edge exactly when `a` and `b` do. -/
theorem condensedEdge_toAntisymmetrization_iff (a b : α) :
    CondensedEdge r (toAntisymmetrization (ReflTransGen r) a)
      (toAntisymmetrization (ReflTransGen r) b) ↔ Relation.CondensedEdge r a b := by
  constructor
  · intro h
    obtain ⟨a', b', ha', hb', h'⟩ := h
    exact condensedEdge_of_antisymmRel (antisymmRel_of_toAntisymmetrization_eq ha')
      (antisymmRel_of_toAntisymmetrization_eq hb') h'
  · intro h
    exact ⟨a, b, rfl, rfl, h⟩

/-- A condensed edge between two classes is a condensed edge between their chosen
representatives. -/
private theorem condensedEdge_ofAntisymmetrization {A B : Antisymmetrization α (ReflTransGen r)}
    (h : CondensedEdge r A B) :
    Relation.CondensedEdge r (ofAntisymmetrization (ReflTransGen r) A)
      (ofAntisymmetrization (ReflTransGen r) B) := by
  obtain ⟨a, b, rfl, rfl, hab⟩ := h
  have ha : AntisymmRel (ReflTransGen r) a
      (ofAntisymmetrization (ReflTransGen r) (toAntisymmetrization (ReflTransGen r) a)) :=
    antisymmRel_of_toAntisymmetrization_eq (Eq.symm (toAntisymmetrization_ofAntisymmetrization ..))
  have hb : AntisymmRel (ReflTransGen r) b
      (ofAntisymmetrization (ReflTransGen r) (toAntisymmetrization (ReflTransGen r) b)) :=
    antisymmRel_of_toAntisymmetrization_eq (Eq.symm (toAntisymmetrization_ofAntisymmetrization ..))
  exact condensedEdge_of_antisymmRel ha hb hab

/-- A nonempty path of condensed edges between classes is one between their chosen
representatives. -/
private theorem transGen_condensedEdge_ofAntisymmetrization
    {A B : Antisymmetrization α (ReflTransGen r)} (h : Relation.TransGen (CondensedEdge r) A B) :
    Relation.TransGen (Relation.CondensedEdge r) (ofAntisymmetrization (ReflTransGen r) A)
      (ofAntisymmetrization (ReflTransGen r) B) := by
  induction h with
  | single hAB => exact Relation.TransGen.single (condensedEdge_ofAntisymmetrization hAB)
  | tail _ hBC ih => exact Relation.TransGen.tail ih (condensedEdge_ofAntisymmetrization hBC)

/-- The condensation of the strongly connected components is acyclic: no nonempty path of its
edges returns to its start. -/
theorem not_transGen_condensedEdge_self (A : Antisymmetrization α (ReflTransGen r)) :
    ¬ Relation.TransGen (CondensedEdge r) A A := by
  intro h
  exact Relation.not_transGen_condensedEdge_self _ (transGen_condensedEdge_ofAntisymmetrization h)

#print axioms Antisymmetrization.condensedEdge_toAntisymmetrization_iff
#print axioms Antisymmetrization.not_transGen_condensedEdge_self

end Antisymmetrization
