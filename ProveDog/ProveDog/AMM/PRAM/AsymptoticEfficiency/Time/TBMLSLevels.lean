/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
import ProveDogDefs.ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.TBMLSLevels
import Mathlib.Order.Lattice.Nat

/-!
# The ASAP levels of a finite DAG

Three layers: this is the
proof layer, split after the fact, so `legacy`. `TopoDAG`, `level` and `Chain` live in the Defs layer,
`ProveDogDefs.ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.TBMLSLevels`, and each theorem below is stated, with the
same name and a `sorry` body, in the Statements layer,
`ProveDogStatements.ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.TBMLSLevels`, which this module never imports.

The levels step of a level-by-level (Tarjan-Brent-Mirsky) scheduler: the ASAP levels of a
finite DAG are antichains, and the level of a node is the length of a longest chain ending
there.

`BMLSPar` proves the arithmetic over any list of per-level counts. That the levels are
Mirsky's canonical antichains (Mirsky 1971) is proved here for the ASAP level function, per
node (`level_eq_longest`); that the *number* of levels of a nonempty DAG is its depth is
`BrentOnLevels.depth_eq`, with `BrentOnLevels.level_inhabited`.

The object (the levels must be the ASAP, longest-path-from-sources layering, not an arbitrary
antichain partition, since another valid partition can have more levels):
* a finite DAG given with a topological numbering, `TopoDAG n` (every edge goes forward,
  `u → v ⇒ u < v`), for instance the condensation of a directed graph, which is acyclic
  (`ProveDog.Mathlib.Order.Antisymmetrization`). Nothing yet turns that module's
  `Relation.CondensedEdge` (on points, with no quotient) into a `TopoDAG n`: a named gap. The
  existence of a topological numbering of a finite DAG, and Tarjan's algorithm (Tarjan 1972),
  are cited, not proved here;
* `level v` is 0 if `v` has no predecessor, else one more than the largest level of a
  predecessor (the longest predecessor chain).

Theorems:
* `level_lt_of_edge`: `u → v` implies `level u < level v`;
* `level_antichain`: `level u = level v` implies `¬ (u → v)` (each level is an antichain);
* `level_zero_iff`: `level v = 0` exactly when `v` has no predecessor;
* `level_witness`: `level v ≠ 0` gives a predecessor `u` with `level v = level u + 1`;
* `chain_le_level`: a chain of `k` edges from `s` to `v` has `k + level s ≤ level v`;
* `level_eq_longest`: `level v` is the length of a longest chain ending at `v`.

Scope: unweighted (unit work per node). The composition with `BMLSPar` (per-level counts
from these levels) is `BrentOnLevels`.
-/

namespace ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.TBMLSLevels

variable {n : ℕ} (G : TopoDAG n)

theorem level_def (v : Fin n) :
    level G v = Finset.univ.sup (fun u : Fin n => if h : G.E u v then level G u + 1 else 0) := by
  rw [level]

/-- An edge strictly raises the level. -/
theorem level_lt_of_edge {u v : Fin n} (h : G.E u v) : level G u < level G v := by
  have key : level G u + 1 ≤ level G v := by
    rw [level_def G v]
    exact Finset.le_sup_of_le (Finset.mem_univ u) (by simp [h])
  omega

/-- Each level is an antichain: two nodes on the same level are not joined by an edge. -/
theorem level_antichain {u v : Fin n} (hl : level G u = level G v) : ¬ G.E u v := by
  intro h
  have := level_lt_of_edge G h
  omega

/-- A node is on level 0 exactly when it has no predecessor. -/
theorem level_zero_iff (v : Fin n) : level G v = 0 ↔ ∀ u, ¬ G.E u v := by
  constructor
  · intro h0 u hu
    have := level_lt_of_edge G hu
    omega
  · intro h
    rw [level_def G v]
    apply Nat.eq_zero_of_le_zero
    apply Finset.sup_le
    intro u _
    simp [h u]

/-- A node off level 0 has a tight predecessor, one exactly one level below. -/
theorem level_witness {v : Fin n} (hne : level G v ≠ 0) :
    ∃ u, G.E u v ∧ level G v = level G u + 1 := by
  obtain ⟨u, -, hu⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin n)) ⟨v, Finset.mem_univ v⟩
    (fun u : Fin n => if h : G.E u v then level G u + 1 else 0)
  have hv : level G v = (if h : G.E u v then level G u + 1 else 0) := by
    rw [level_def G v]; exact hu
  by_cases h : G.E u v
  · exact ⟨u, h, by simpa [h] using hv⟩
  · exact absurd (by simpa [h] using hv) hne

/-- Every chain is bounded by the level: `k + level s ≤ level v`. -/
theorem chain_le_level {s v : Fin n} {k : ℕ} (hc : Chain G s v k) : k + level G s ≤ level G v := by
  induction hc with
  | refl => simp
  | step _ he ih =>
    have := level_lt_of_edge G he
    omega

/-- Some chain ending at `v` has exactly `level v` edges. -/
theorem exists_chain (v : Fin n) : ∃ s, Chain G s v (level G v) := by
  suffices H : ∀ m, ∀ v : Fin n, v.val = m → ∃ s, Chain G s v (level G v) from H _ v rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro v hv
    by_cases h0 : level G v = 0
    · exact ⟨v, by rw [h0]; exact Chain.refl v⟩
    · obtain ⟨u, hu, hl⟩ := level_witness G h0
      have hlt : u.val < m := by rw [← hv]; exact G.forward u v hu
      obtain ⟨s, hs⟩ := ih u.val hlt u rfl
      exact ⟨s, by rw [hl]; exact Chain.step hs hu⟩

/-- `level v` is the length of a longest chain ending at `v` (the ASAP layering = depth). -/
theorem level_eq_longest (v : Fin n) :
    (∀ s k, Chain G s v k → k ≤ level G v) ∧ ∃ s, Chain G s v (level G v) := by
  refine ⟨fun s k hc => ?_, exists_chain G v⟩
  have := chain_le_level G hc
  omega

#print axioms level_lt_of_edge
#print axioms level_antichain
#print axioms level_zero_iff
#print axioms level_witness
#print axioms chain_le_level
#print axioms level_eq_longest
#print axioms level_def
#print axioms exists_chain

end ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.TBMLSLevels
