/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.ArcPath
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.CertifiedSearch
public import ProveDogDefs.ProveDog.RegularPaving.ThresholdPaving
public import ProveDogDefs.ProveDog.RegularPaving.CountMap
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Finsupp.Single
public import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-!
# Thm-ArcPath, the deterministic half: the statements (the Statements layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.ArcPath. This is the `ProveDogStatements` layer: every theorem of the
proof module, with the SAME name and statement and a `sorry` body. It imports only Defs layers (this module's;
CertifiedSearch's, for `arc`; ThresholdPaving's, CountMap's and Labels') and Mathlib, never a proof module, and it is
never imported together with the proof module. It is its own Lake target, outside `lake check` (`sorryAx` is not a
standard axiom): comparator's challenge side, the proof module its solution side. It imports the same Mathlib files as
the proof module, less the tactic files, so that each statement elaborates to the same term on both sides.
`arcRun_exists_aux`, proved by recursion on `n` in the proof module, keeps its statement here with a `sorry` body.

Split from ProveDog's v4.32 development module `L1MDE.ArcPath` (namespace `ProveDog.L1MDE.ArcPath`). The
declarations move from the namespace `ProveDog.L1MDE.ArcPath` to `ProveDog.DecisionTheory.L1MDE.ArcPath`; the
statements are unchanged. The namespaces opened move from ProveDog's v4.32 development modules `L1MDE.Labels`,
`L1MDE.CountMap` and `L1MDE.ThresholdPaving` to `ProveDog.RegularPaving.Labels`,
`ProveDog.RegularPaving.CountMap` and `ProveDog.RegularPaving.ThresholdPaving`; no statement names a declaration of
Exact (`IsCherry` now sits in ThresholdPaving), so this layer neither imports Exact nor opens its namespace.
CertifiedSearch's `arc`, which `thm_arcPath_certified` names in full, is now
`ProveDog.DecisionTheory.L1MDE.CertifiedSearch.arc`.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.ArcPath

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.CountMap ProveDog.RegularPaving.ThresholdPaving

/-! ### The arc-length rule and the event -/

/-- A node lies inside a leaf of `pi_f`, the leaf included, exactly when it is not a split node of `pi_f`: the second
clause of `ArcEvent` is about the nodes of `s*` inside the leaves of `pi_f`. -/
theorem notMem_iff_below_leaf {P : Finset Label} (hP : AncClosed (· ∈ P)) (u : Label) :
    u ∉ P ↔ ∃ l ∈ leavesOf P, AncOrSelf l u := by
  sorry

/-- A child of a split node of `pi_f` is a leaf of `pi_f` exactly when it is not split: the third clause of `ArcEvent`
is about the nodes of `pi_f` whose two children are leaves of `pi_f`. -/
theorem child_mem_leavesOf_iff {P : Finset Label} (hP : AncClosed (· ∈ P)) {u : Label} (hu : u ∈ P) (b : Bool) :
    (b :: u) ∈ leavesOf P ↔ (b :: u) ∉ P := by
  sorry

/-! ### The order -/

/-- A step merges one node: the next state lies inside the current one. -/
theorem arcStep_subset {c : CountMap} {S S' : Finset Label} (h : ArcStep c S S') : S' ⊆ S := by
  sorry

/-- **The order, one step.** On the event, from a state `S` inside `s*` that contains `pi_f` and is not `pi_f`, every
step merges a node inside a leaf of `pi_f`: some split node of `S` lies outside `P`, so a cherry at or below it does
(`P` is ancestor-closed) and has `|a - b| <= t`, while a cherry in `P` has both children leaves of `pi_f` and
`|a - b| > t`. -/
theorem arcStep_internal {c : CountMap} {t : ℝ} {P T S S' : Finset Label} (hP : AncClosed (· ∈ P))
    (hE : ArcEvent c P T t) (hST : S ⊆ T) (hPS : P ⊆ S) (hne : S ≠ P) (hstep : ArcStep c S S') :
    ∃ u ∈ S, u ∉ P ∧ S' = S.erase u := by
  sorry

/-- **Thm-ArcPath (i), the deterministic half.** On the event, every run of the arc-length backtrack from `s*` to the
root (`θ 0 = T`, `θ L = ∅`, each step an `ArcStep`, under any tie-break) passes through `pi_f`: `θ k = P` for some
`k <= L`. Every state up to it refines `pi_f` and `pi_f` refines every state after it: when the last cherry inside a
leaf of `pi_f` is merged, every leaf of `pi_f` has been assembled and nothing else has. -/
theorem thm_arcPath {c : CountMap} {t : ℝ} {P T : Finset Label} (hP : AncClosed (· ∈ P))
    (hE : ArcEvent c P T t) (θ : ℕ → Finset Label) (L : ℕ) (h0 : θ 0 = T)
    (hstep : ∀ i < L, ArcStep c (θ i) (θ (i + 1))) (hL : θ L = ∅) :
    ∃ k, k ≤ L ∧ θ k = P ∧ (∀ i, i ≤ k → P ⊆ θ i) ∧ ∀ i, k ≤ i → i ≤ L → θ i ⊆ P := by
  sorry

/-- **Thm-ArcPath (i), the order.** On the event, along every run, step `i` merges a node inside a leaf of `pi_f`
exactly when it comes before the state `k` that is `pi_f`: every merge of a cherry inside a leaf of `pi_f` precedes
every merge of a node of `pi_f`, in particular of every cherry whose children are two leaves of `pi_f`. -/
theorem thm_arcPath_order {c : CountMap} {t : ℝ} {P T : Finset Label} (hP : AncClosed (· ∈ P))
    (hE : ArcEvent c P T t) (θ : ℕ → Finset Label) (L : ℕ) (h0 : θ 0 = T)
    (hstep : ∀ i < L, ArcStep c (θ i) (θ (i + 1))) (hL : θ L = ∅) :
    ∃ k, k ≤ L ∧ θ k = P ∧ ∀ i < L, ∀ u ∈ θ i, θ (i + 1) = (θ i).erase u → (u ∉ P ↔ i < k) := by
  sorry

/-! ### Thm-ArcPath (ii): the composition with Thm-Certified -/

/-- **Thm-ArcPath (ii), the composition.** Let `err i` be the `L1` error of the state `θ i` and `d i` the length of
step `i`, as in CertifiedSearch. On the event, and under the hypotheses of Thm-Certified on its event `E` (as
`CertifiedSearch.thm_certified` takes them: the steps' triangle inequality, the scores' lower bounds, the settled gaps
and the oracle inequality over the scored states `U`), the estimate's error is at most
`3 (1 + ξ) err k + 3 ε0 + 4 Δbar` at the state `k` of the path that is `pi_f`. -/
theorem thm_arcPath_certified {c : CountMap} {t : ℝ} {P T : Finset Label} (hP : AncClosed (· ∈ P))
    (hE : ArcEvent c P T t) (θ : ℕ → Finset Label) (L : ℕ) (h0 : θ 0 = T)
    (hstep : ∀ i < L, ArcStep c (θ i) (θ (i + 1))) (hL : θ L = ∅)
    (err d score : ℕ → ℝ) (hd : ∀ i, |err i - err (i + 1)| ≤ d i) (herr : ∀ i, 0 ≤ err i)
    (ξ ε0 Δbar errHat : ℝ) (hξ : 0 ≤ ξ) (hε : 0 ≤ ε0) (U : Finset ℕ) (hU0 : 0 ∈ U) (hUL : L ∈ U)
    (hscore : ∀ s ∈ U, 2 * (score s - Δbar) ≤ err s)
    (hsettled : ∀ s ∈ U, ∀ s' ∈ U, s < s' → (∀ u ∈ U, ¬ (s < u ∧ u < s')) → (∃ r, s < r ∧ r < s') →
        ProveDog.DecisionTheory.L1MDE.CertifiedSearch.arc d s s' / 2 ≤
          max (ξ * (score s + score s' - 2 * Δbar - ProveDog.DecisionTheory.L1MDE.CertifiedSearch.arc d s s' / 2)) ε0)
    (horacle : ∀ u ∈ U, errHat ≤ 3 * err u + 4 * Δbar) :
    ∃ k, k ≤ L ∧ θ k = P ∧ errHat ≤ 3 * (1 + ξ) * err k + 3 * ε0 + 4 * Δbar := by
  sorry

/-! ### The run from the algorithm's own `s*`

`T` above is any finite set of split nodes refining `pi_f`. Here `T` is the split set of the merged histogram as
ThresholdPaving builds it, `internalSet cap c D` (the nodes of depth `< D` holding more than `cap` points, `s*` under
(G)), and the refinement `P ⊆ T` is derived from the hypotheses of the proof's step "s* refines pi_f". -/

/-- **`s*` refines `pi_f`, the deterministic part.** Let the count map `c` be at the finest depth `D`. Let `pos l` say
that the leaf `l` of `pi_f` has positive mass (any predicate: masses are not modelled). If every split node of `pi_f`
lies above a leaf of `pi_f` of positive mass (a property of `f`), and every leaf of `pi_f` of positive mass holds more
than `cap` points (the strong-law event), then every split node of `pi_f` is a split node of `s*`: it holds at least
the points of that leaf (`mass_le_mass_truncate`), and it is shallower than the leaf, which holds a point and so has
depth at most `D` (`mass_eq_zero_of_deep`): the proof's depth proviso needs no separate hypothesis. -/
theorem subset_internalSet {D cap : ℕ} {c : CountMap} (hc : AtDepth D c) {P : Finset Label}
    (hP : AncClosed (· ∈ P)) (pos : Label → Prop)
    (hpos : ∀ u ∈ P, ∃ l ∈ leavesOf P, pos l ∧ AncOrSelf u l)
    (hcount : ∀ l ∈ leavesOf P, pos l → cap < mass c l) :
    P ⊆ internalSet cap c D := by
  sorry

/-- **`ArcEvent` at the algorithm's own `s*`.** Under the hypotheses of `subset_internalSet` and the event's two
clauses on the cherries, the event of Thm-ArcPath (i) holds with `T := internalSet cap c D`. -/
theorem arcEvent_internalSet {D cap : ℕ} {c : CountMap} {t : ℝ} (hc : AtDepth D c) {P : Finset Label}
    (hP : AncClosed (· ∈ P)) (pos : Label → Prop)
    (hpos : ∀ u ∈ P, ∃ l ∈ leavesOf P, pos l ∧ AncOrSelf u l)
    (hcount : ∀ l ∈ leavesOf P, pos l → cap < mass c l)
    (hint : ∀ u ∈ internalSet cap c D, u ∉ P → arcLen c u ≤ t)
    (hcross : ∀ u ∈ P, (false :: u) ∉ P → (true :: u) ∉ P → t < arcLen c u) :
    ArcEvent c P (internalSet cap c D) t := by
  sorry

/-- **Thm-ArcPath (i) from the algorithm's own `s*`.** Under the hypotheses of `arcEvent_internalSet`, every run of the
arc-length backtrack from `internalSet cap c D` to the root passes through `pi_f`, with the refinements of
`thm_arcPath`. -/
theorem thm_arcPath_internalSet {D cap : ℕ} {c : CountMap} {t : ℝ} (hc : AtDepth D c) {P : Finset Label}
    (hP : AncClosed (· ∈ P)) (pos : Label → Prop)
    (hpos : ∀ u ∈ P, ∃ l ∈ leavesOf P, pos l ∧ AncOrSelf u l)
    (hcount : ∀ l ∈ leavesOf P, pos l → cap < mass c l)
    (hint : ∀ u ∈ internalSet cap c D, u ∉ P → arcLen c u ≤ t)
    (hcross : ∀ u ∈ P, (false :: u) ∉ P → (true :: u) ∉ P → t < arcLen c u)
    (θ : ℕ → Finset Label) (L : ℕ) (h0 : θ 0 = internalSet cap c D)
    (hstep : ∀ i < L, ArcStep c (θ i) (θ (i + 1))) (hL : θ L = ∅) :
    ∃ k, k ≤ L ∧ θ k = P ∧ (∀ i, i ≤ k → P ⊆ θ i) ∧ ∀ i, k ≤ i → i ≤ L → θ i ⊆ P := by
  sorry

/-! ### A run exists, and the event is satisfiable -/

/-- From every finite `S` with `n` nodes, a run of `n` arc-length steps reaches the root. -/
theorem arcRun_exists_aux (c : CountMap) :
    ∀ (n : ℕ) (S : Finset Label), S.card = n →
      ∃ θ : ℕ → Finset Label, θ 0 = S ∧ (∀ i < n, ArcStep c (θ i) (θ (i + 1))) ∧ θ n = ∅ := by
  sorry

/-- **A run exists.** From every finite set `T` of split nodes, a run of the arc-length backtrack reaches the root in
`|T|` steps: a nonempty finite set has a cherry (a deepest node, `ThresholdPaving.exists_cherry_below`), so a cherry of
least `|a - b|` (`Finset.exists_min_image`), and merging it removes one node (as `Exact.reach_of_back` builds its run).
No ancestor-closedness is needed. -/
theorem arcRun_exists (c : CountMap) (T : Finset Label) :
    ∃ θ : ℕ → Finset Label, θ 0 = T ∧ (∀ i < T.card, ArcStep c (θ i) (θ (i + 1))) ∧ θ T.card = ∅ := by
  sorry

/-- **Thm-ArcPath (i) is not vacuous.** On the event, some run of the arc-length backtrack from `T` reaches the root in
`|T|` steps and passes through `pi_f`. -/
theorem thm_arcPath_exists {c : CountMap} {t : ℝ} {P T : Finset Label} (hP : AncClosed (· ∈ P))
    (hE : ArcEvent c P T t) :
    ∃ θ : ℕ → Finset Label, θ 0 = T ∧ (∀ i < T.card, ArcStep c (θ i) (θ (i + 1))) ∧ θ T.card = ∅ ∧
      ∃ k, k ≤ T.card ∧ θ k = P := by
  sorry

/-- `#(u)` of a count map holding `n` points at the one label `l`: `n` if `l` lies at or below `u`, else `0`. -/
theorem mass_single_eq (l : Label) (n : ℕ) (u : Label) :
    mass (Finsupp.single l n) u = if truncate u.length l = u then n else 0 := by
  sorry

/-- **The event is satisfiable**, with `pi_f` not the root and `s*` strictly finer: `P = {[]}` (two leaves `[false]`,
`[true]`), `T = {[], [false]}`, the counts `5, 5` on the children of `[false]` and `2` below `[true]`, and `t = 1`. The
internal cherry `[false]` has `|a - b| = |5 - 5| = 0 <= 1`, the cross cherry `[]` has `|a - b| = |10 - 2| = 8 > 1`;
the run is `T, P, ∅`, passing through `pi_f` at `k = 1`. -/
theorem arcEvent_satisfiable :
    ∃ (c : CountMap) (P T : Finset Label) (t : ℝ),
      AncClosed (· ∈ P) ∧ P.Nonempty ∧ P ≠ T ∧ ArcEvent c P T t := by
  sorry

end ProveDog.DecisionTheory.L1MDE.ArcPath
