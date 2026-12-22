/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.MergeNoG
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.MergeWalk
public import ProveDogDefs.ProveDog.RegularPaving.ThresholdPaving
public import ProveDogDefs.ProveDog.RegularPaving.CountMap
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Finset.Card

/-!
# Lem-MergeNoG, the merge walk without condition (G): the statements (the Statements layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.MergeNoG (the three layers: definitions, statements, proofs). This
is the `ProveDogStatements` layer: every theorem of the proof module, with the SAME name and statement and a `sorry`
body. It imports only the Defs layers (this module's, and those of MergeWalk, ThresholdPaving,
CountMap and Labels) and Mathlib, never a proof module, and it is never imported together with the proof module. It is
its own Lake target, outside `lake check` (`sorryAx` is not a standard axiom): comparator's challenge side, the proof
module its solution side. It imports the same Mathlib files as the proof module, less the tactic files, so that each
statement elaborates to the same term on both sides.

Split from ProveDog's v4.32 development module `L1MDE.MergeNoG`, after the proofs. The declarations move from the
namespace `L1MDE.MergeNoG` to `ProveDog.DecisionTheory.L1MDE.MergeNoG`; the statements are unchanged. The namespaces
opened move from `L1MDE.Labels`, `L1MDE.CountMap`, `L1MDE.ThresholdPaving` and `L1MDE.MergeWalk` to
`ProveDog.RegularPaving.Labels`, `ProveDog.RegularPaving.CountMap`, `ProveDog.RegularPaving.ThresholdPaving` and
`ProveDog.DecisionTheory.L1MDE.MergeWalk`.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.MergeNoG

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.CountMap ProveDog.RegularPaving.ThresholdPaving
  ProveDog.DecisionTheory.L1MDE.MergeWalk

variable {D cap : ℕ} {c : CountMap}

/-! ### The walk without (G) -/

/-- **The walk's properties without (G).** From an invariant state: every emitted subtree holds a point, and at most
`cap` points or is the current subtree or one of the remaining atoms; the emitted list, preceded by the last emitted
subtree, is strictly left-right sorted with heavy consecutive pairs; every remaining atom lies below an emitted
subtree. -/
theorem walk_spec_noG (hc : AtDepth D c) (rest : List Label) :
    ∀ (e : Option Label) (w : Label), WalkInvN cap c e w rest →
      (∀ o ∈ walk cap c e w rest, 0 < mass c o ∧ (mass c o ≤ cap ∨ o ∈ w :: rest)) ∧
      (e.toList ++ walk cap c e w rest).Pairwise IsStrictLeftOf ∧
      ConsecHeavy cap c (e.toList ++ walk cap c e w rest) ∧
      (∀ y ∈ w :: rest, ∃ o ∈ walk cap c e w rest, AncOrSelf o y) := by
  sorry

/-! ### Raising without (G) -/

/-- **Raising keeps the points**, from non-nestedness and coverage alone (no cap): the raised node holds exactly the
points of its emitted subtree. -/
theorem mass_raise {E : Set Label} (hE : ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → ¬ AncOrSelf e e')
    (hcover : ∀ l ∈ c.support, ∃ e ∈ E, AncOrSelf e l) {e : Label} (he : e ∈ E) :
    mass c (raise E e) = mass c e := by
  sorry

/-- The parent of a raised node overlaps another emitted subtree, so it is heavy (the proof of `raised_spec` (c),
which does not use the cap). -/
theorem raise_parent_heavy {E : Set Label} (hE : ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → ¬ AncOrSelf e e')
    (hheavy : ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → ∀ u, AncOrSelf u e → AncOrSelf u e' → cap < mass c u)
    {e : Label} (he : e ∈ E) : raise E e = [] ∨ cap < mass c (parent (raise E e)) := by
  sorry

/-- Raised nodes are not nested: a raised node overlaps no emitted subtree but its own. -/
theorem raise_not_nested {E : Set Label} (hE : ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → ¬ AncOrSelf e e')
    {e e' : Label} (he : e ∈ E) (he' : e' ∈ E) (hne : e ≠ e') : ¬ AncOrSelf (raise E e) (raise E e') := by
  sorry

/-! ### The paving returned by the walk -/

theorem mem_outFinset {x0 : Label} {rest : List Label} {r : Label} :
    r ∈ outFinset cap c x0 rest ↔ ∃ o ∈ walk cap c none x0 rest, r = raise (emitted cap c x0 rest) o := by
  sorry

theorem mem_internalOf {out : Finset Label} {u : Label} :
    u ∈ internalOf out ↔ ∃ r ∈ out, ∃ k < r.length, truncate k r = u := by
  sorry

/-- The internal nodes form a tree: they are closed under taking ancestors. -/
theorem ancClosed_internalOf (out : Finset Label) : AncClosed (· ∈ internalOf out) := by
  sorry

/-- **Lem-MergeNoG.** Run the walk `W(0)` with no condition (G) over atoms listed in strictly left-right order, each
holding a point and together covering every stored label (the stored depth-`D` labels themselves, possibly
over-full). Then, writing `out` for the raised outputs and `I` for their proper ancestors:
(o) the outputs are pairwise non-nested and cover every stored label, so with `I` they form a regular paving;
(i) every internal node has depth `< D` and holds more than `cap` points, and the paving has at most
`1 + D floor(n/(cap+1))` leaves;
(ii) every output holds at most `cap` points, or holds exactly the points of an atom (a depth-`D` cell) below it. -/
theorem lem_mergeNoG (hc : AtDepth D c) (x0 : Label) (rest : List Label)
    (hsort : (x0 :: rest).Pairwise IsStrictLeftOf) (hposA : ∀ x ∈ x0 :: rest, 0 < mass c x)
    (hcovA : ∀ l ∈ c.support, ∃ x ∈ x0 :: rest, AncOrSelf x l) :
    (∀ r ∈ outFinset cap c x0 rest, ∀ r' ∈ outFinset cap c x0 rest, r ≠ r' → ¬ AncOrSelf r r') ∧
    (∀ l ∈ c.support, ∃ r ∈ outFinset cap c x0 rest, AncOrSelf r l) ∧
    (∀ u ∈ internalOf (outFinset cap c x0 rest), InternalD D cap c u) ∧
    (leavesOf (internalOf (outFinset cap c x0 rest))).card ≤ 1 + D * (total c / (cap + 1)) ∧
    (∀ r ∈ outFinset cap c x0 rest,
      mass c r ≤ cap ∨ ∃ x ∈ x0 :: rest, AncOrSelf r x ∧ mass c r = mass c x) := by
  sorry

/-! ### The empty leaves (Lem-MergeNoG (i), completed) -/

/-- Raising keeps the stored labels: a stored label below the raised node lies below its emitted subtree. -/
theorem sub_raise {E : Set Label} (hE : ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → ¬ AncOrSelf e e')
    (hcover : ∀ l ∈ c.support, ∃ e ∈ E, AncOrSelf e l) {e : Label} (he : e ∈ E) {l : Label}
    (hl : l ∈ c.support) (hrl : AncOrSelf (raise E e) l) : AncOrSelf e l := by
  sorry

/-- In a family of non-nested outputs, no output is an internal node (a proper ancestor of an output). -/
theorem out_not_internal {out : Finset Label} (hnn : ∀ r ∈ out, ∀ r' ∈ out, r ≠ r' → ¬ AncOrSelf r r')
    {r : Label} (hr : r ∈ out) : r ∉ internalOf out := by
  sorry

/-- **Every output is a leaf of the paving.** -/
theorem out_leafOf {out : Finset Label} (hnn : ∀ r ∈ out, ∀ r' ∈ out, r ≠ r' → ¬ AncOrSelf r r')
    {r : Label} (hr : r ∈ out) : LeafOf (· ∈ internalOf out) r := by
  sorry

/-- **A leaf holding a point is an output.** If the outputs are non-nested and cover every stored label, every leaf
of the paving that holds a point is an output: it and the output above that point are leaves of one tree. -/
theorem leaf_out_of_mass_pos {out : Finset Label} (hnn : ∀ r ∈ out, ∀ r' ∈ out, r ≠ r' → ¬ AncOrSelf r r')
    (hcov : ∀ l ∈ c.support, ∃ r ∈ out, AncOrSelf r l) {v : Label}
    (hv : LeafOf (· ∈ internalOf out) v) (hpos : 0 < mass c v) : v ∈ out := by
  sorry

/-- **Lem-MergeNoG (i), the empty leaves.** The outputs are leaves of the paving `π` whose internal nodes are their
proper ancestors, and every other leaf of `π` holds no point. -/
theorem lem_mergeNoG_empty_leaves (hc : AtDepth D c) (x0 : Label) (rest : List Label)
    (hsort : (x0 :: rest).Pairwise IsStrictLeftOf) (hposA : ∀ x ∈ x0 :: rest, 0 < mass c x)
    (hcovA : ∀ l ∈ c.support, ∃ x ∈ x0 :: rest, AncOrSelf x l) :
    (∀ r ∈ outFinset cap c x0 rest, r ∈ leavesOf (internalOf (outFinset cap c x0 rest))) ∧
    (∀ v ∈ leavesOf (internalOf (outFinset cap c x0 rest)), v ∉ outFinset cap c x0 rest → mass c v = 0) := by
  sorry

/-! ### The paving `π*_D` (Lem-MergeNoG (iii)) -/

theorem mem_starSet (hc : AtDepth D c) {u : Label} : u ∈ starSet D cap c ↔ InternalStar D cap c u := by
  sorry

/-- A proper ancestor of a raised node contains two distinct emitted subtrees: the raising stopped below it. -/
theorem two_emitted_below {E : Set Label} (hE : ∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → ¬ AncOrSelf e e')
    {e : Label} (he : e ∈ E) {j : ℕ} (hj : j < (raise E e).length) :
    ∃ e' ∈ E, e' ≠ e ∧ AncOrSelf (truncate j (raise E e)) e' ∧ AncOrSelf (truncate j (raise E e)) e := by
  sorry

/-- The walk's emitted subtrees without (G): non-nested; each holds a point and at most `cap` points or is an atom;
together they cover every stored label. -/
theorem emitted_spec_noG (hc : AtDepth D c) (x0 : Label) (rest : List Label)
    (hsort : (x0 :: rest).Pairwise IsStrictLeftOf) (hposA : ∀ x ∈ x0 :: rest, 0 < mass c x)
    (hcovA : ∀ l ∈ c.support, ∃ x ∈ x0 :: rest, AncOrSelf x l) :
    (∀ e ∈ emitted cap c x0 rest, ∀ e' ∈ emitted cap c x0 rest, e ≠ e' → ¬ AncOrSelf e e') ∧
    (∀ e ∈ emitted cap c x0 rest, 0 < mass c e ∧ (mass c e ≤ cap ∨ e ∈ x0 :: rest)) ∧
    (∀ l ∈ c.support, ∃ e ∈ emitted cap c x0 rest, AncOrSelf e l) := by
  sorry

/-- **Lem-MergeNoG (iii).** If every atom holds at most `cap` points or all its points lie in one depth-`D` cell, the
internal nodes of the paving returned by `W(0)` are exactly `I*`: `π = π*_D`. -/
theorem lem_mergeNoG_iii (hc : AtDepth D c) (x0 : Label) (rest : List Label)
    (hsort : (x0 :: rest).Pairwise IsStrictLeftOf) (hposA : ∀ x ∈ x0 :: rest, 0 < mass c x)
    (hcovA : ∀ l ∈ c.support, ∃ x ∈ x0 :: rest, AncOrSelf x l)
    (hatom : ∀ x ∈ x0 :: rest, mass c x ≤ cap ∨ OneCell c x) :
    internalOf (outFinset cap c x0 rest) = starSet D cap c := by
  sorry

/-- **So `π` depends on the counts alone**: two atom lists meeting (iii)'s hypotheses give the same paving. -/
theorem lem_mergeNoG_iii_indep (hc : AtDepth D c) (x0 : Label) (rest : List Label)
    (hsort : (x0 :: rest).Pairwise IsStrictLeftOf) (hposA : ∀ x ∈ x0 :: rest, 0 < mass c x)
    (hcovA : ∀ l ∈ c.support, ∃ x ∈ x0 :: rest, AncOrSelf x l)
    (hatom : ∀ x ∈ x0 :: rest, mass c x ≤ cap ∨ OneCell c x)
    (y0 : Label) (ys : List Label)
    (hsort' : (y0 :: ys).Pairwise IsStrictLeftOf) (hposA' : ∀ y ∈ y0 :: ys, 0 < mass c y)
    (hcovA' : ∀ l ∈ c.support, ∃ y ∈ y0 :: ys, AncOrSelf y l)
    (hatom' : ∀ y ∈ y0 :: ys, mass c y ≤ cap ∨ OneCell c y) :
    internalOf (outFinset cap c x0 rest) = internalOf (outFinset cap c y0 ys) := by
  sorry

/-- **Under (G), `I* = S_#`**: a node holding more than `cap` points cannot have them all in one depth-`D` cell. -/
theorem internalStar_iff_of_condG (hc : AtDepth D c) (hG : CondG D cap c) {u : Label} :
    InternalStar D cap c u ↔ Internal cap c u := by
  sorry

/-- **Under (G), `π*_D = s*`**: `I*` is the internal-node set of the threshold paving. -/
theorem starSet_eq_of_condG (hc : AtDepth D c) (hG : CondG D cap c) : starSet D cap c = internalSet cap c D := by
  sorry

end ProveDog.DecisionTheory.L1MDE.MergeNoG
