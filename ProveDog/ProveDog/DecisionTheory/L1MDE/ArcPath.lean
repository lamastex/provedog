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
public import ProveDog.ProveDog.DecisionTheory.L1MDE.CertifiedSearch
public import ProveDog.ProveDog.RegularPaving.ThresholdPaving
public import ProveDog.ProveDog.RegularPaving.CountMap
public import ProveDog.ProveDog.RegularPaving.Labels
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Finsupp.Single
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.SplitIfs

/-!
# Thm-ArcPath, the deterministic half: the proofs (the proof layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.ArcPath. Of the three layers (definitions, statements, proofs), this is the proof layer. The definitions
(`arcLen`, `ArcStep`, `ArcEvent`) live in the Defs layer, `ProveDogDefs.ProveDog.DecisionTheory.L1MDE.ArcPath`, and
each theorem below is stated, with the same name, the same statement and an unproved body, in the Statements layer,
`ProveDogStatements.ProveDog.DecisionTheory.L1MDE.ArcPath`, which this module never imports. It imports the Statements'
own Defs layers (ArcPath, CertifiedSearch, ThresholdPaving, CountMap, Labels) and Mathlib files; the proof modules of
CertifiedSearch (for `thm_certified`), ThresholdPaving (for `exists_leafOf`, `mem_leavesOf`, `exists_cherry_below`,
`mass_le_mass_truncate`, `mass_eq_zero_of_deep` and `mem_internalSet_iff`), CountMap (for `mass_add`, `relabel_single`
and `mass_eq_sum`) and Labels (for `ancOrSelf_truncate` and `eq_of_ancOrSelf_of_length_le`), cited under their frozen
Statements names, never re-proved; and three tactic files: `Mathlib.Tactic.Linarith` (a `first` alternative in
`arcStep_internal`), `Mathlib.Tactic.NormNum` (`arcEvent_satisfiable`) and `Mathlib.Tactic.SplitIfs` (a `first`
alternative in `mass_single_eq`). No declaration of Exact is used (`IsCherry` and `exists_cherry_below` sit in
ThresholdPaving), so Exact's proof module is not imported.

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module `ProveDog/L1MDE/ArcPath.lean`
(namespace `ProveDog.L1MDE.ArcPath`, importing `IasCert.L1MDE.Exact` and `IasCert.L1MDE.CertifiedSearch`), with
`IasCert.L1MDE.Labels`, `IasCert.L1MDE.CountMap`, `IasCert.L1MDE.ThresholdPaving` and `IasCert.L1MDE.CertifiedSearch`
read as the release's `ProveDog.RegularPaving.Labels`, `ProveDog.RegularPaving.CountMap`,
`ProveDog.RegularPaving.ThresholdPaving` and `ProveDog.DecisionTheory.L1MDE.CertifiedSearch`. The source's three
definitions are in the Defs layer; the source opened `IasCert.L1MDE.Exact` only for `IsCherry` and
`exists_cherry_below`, which moved to ThresholdPaving, so Exact is neither imported nor opened. Every hypothesis is the
statement's own. Where a proof differs from the source's:
- Moved names: `notMem_iff_below_leaf` cites Labels' `ancOrSelf_truncate` (the source's
  `IasCert.L1MDE.MergeWalk.ancOrSelf_truncate`); `thm_arcPath_certified` cites
  `ProveDog.DecisionTheory.L1MDE.CertifiedSearch.thm_certified`.
- Tactics outside the imports are replaced: `by_contra` and `push_neg` (`subset_internalSet`, twice) and `by_contra`
  (`thm_arcPath_order`) by case splits on `Nat.lt_or_ge`; `left` (`thm_arcPath`) by `refine Or.inl ?_`.
- Order lemmas on `ℕ` become their `Nat.` forms: `le_rfl` (`thm_arcPath`) `Nat.le_refl`, `lt_of_lt_of_le`
  (`subset_internalSet`) `Nat.lt_of_lt_of_le`, `hi.le` (`thm_arcPath_order`) `Nat.le_of_lt hi`; the length argument of
  `eq_of_ancOrSelf_of_length_le` (`subset_internalSet`) gets its type, `(show l.length ≤ u.length by omega)`.
- `arcStep_internal` states the source's `P ⊂ S` step and its `Finset.exists_of_ssubset` as one `have`,
  `∃ v ∈ S, v ∉ P`; `arcRun_exists_aux`'s base case turns the source's term into a `refine` whose last component is a
  `first`.
- `first` keeps the source's step first and a direct proof second, each closing its goal on its own, in:
  `arcStep_subset` (`Finset.erase_subset` against `Finset.mem_erase`), `arcStep_internal`
  (`Finset.ssubset_iff_subset_ne` with `Finset.exists_of_ssubset` against `by_cases` and `ext`; the closing
  `lt_of_lt_of_le`, `le_trans` and `lt_irrefl` on `ℝ` against `linarith`), `thm_arcPath` (`Nat.le_induction` with
  `Finset.Subset.refl` and `.trans` against an induction on `j`; `Finset.Subset.antisymm` with `Finset.empty_subset`
  against `ext`), `arcRun_exists_aux` (`Finset.card_eq_zero` against `simpa`), `mass_single_eq` (the source's own three
  alternatives, kept as they are) and `arcEvent_satisfiable` (the source's own `first`s at the four masses, at
  `|a - b| ≤ 1`, with `zero_le_one` added after `abs_zero`, and at `1 < |a - b|`, kept; `simp [truncate]` against
  `unfold truncate` with `List.drop_nil`; `simp` against `Finset.mem_insert` with `Finset.mem_singleton`; `simp at`
  against `List.cons_ne_nil`; `Finset.mem_insert_self` against `Finset.mem_insert`).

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
  constructor
  · intro hu
    obtain ⟨k, -, hleaf⟩ := exists_leafOf hP hu
    exact ⟨truncate k u, (mem_leavesOf hP).2 hleaf, ProveDog.RegularPaving.Labels.ancOrSelf_truncate k u⟩
  · rintro ⟨l, hl, hlu⟩ huP
    have h := hP l.length u huP
    change truncate l.length u ∈ P at h
    rw [hlu.2] at h
    exact ((mem_leavesOf hP).1 hl).1 h

/-- A child of a split node of `pi_f` is a leaf of `pi_f` exactly when it is not split: the third clause of `ArcEvent`
is about the nodes of `pi_f` whose two children are leaves of `pi_f`. -/
theorem child_mem_leavesOf_iff {P : Finset Label} (hP : AncClosed (· ∈ P)) {u : Label} (hu : u ∈ P) (b : Bool) :
    (b :: u) ∈ leavesOf P ↔ (b :: u) ∉ P :=
  ⟨fun h => ((mem_leavesOf hP).1 h).1, fun h => (mem_leavesOf hP).2 ⟨h, Or.inr hu⟩⟩

/-! ### The order -/

/-- A step merges one node: the next state lies inside the current one. -/
theorem arcStep_subset {c : CountMap} {S S' : Finset Label} (h : ArcStep c S S') : S' ⊆ S := by
  obtain ⟨u, -, -, rfl⟩ := h
  first
  | exact Finset.erase_subset u S
  | (intro x hx
     exact (Finset.mem_erase.1 hx).2)

/-- **The order, one step.** On the event, from a state `S` inside `s*` that contains `pi_f` and is not `pi_f`, every
step merges a node inside a leaf of `pi_f`: some split node of `S` lies outside `P`, so a cherry at or below it does
(`P` is ancestor-closed) and has `|a - b| <= t`, while a cherry in `P` has both children leaves of `pi_f` and
`|a - b| > t`. -/
theorem arcStep_internal {c : CountMap} {t : ℝ} {P T S S' : Finset Label} (hP : AncClosed (· ∈ P))
    (hE : ArcEvent c P T t) (hST : S ⊆ T) (hPS : P ⊆ S) (hne : S ≠ P) (hstep : ArcStep c S S') :
    ∃ u ∈ S, u ∉ P ∧ S' = S.erase u := by
  obtain ⟨-, hint, hcross⟩ := hE
  obtain ⟨u, hu, hmin, rfl⟩ := hstep
  have hex : ∃ v ∈ S, v ∉ P := by
    first
    | exact Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.2 ⟨hPS, Ne.symm hne⟩)
    | (by_cases h : ∃ v ∈ S, v ∉ P
       · exact h
       · exfalso
         apply hne
         ext w
         constructor
         · intro hw
           by_cases hwP : w ∈ P
           · exact hwP
           · exact (h ⟨w, hw, hwP⟩).elim
         · intro hw
           exact hPS hw)
  obtain ⟨v, hvS, hvP⟩ := hex
  obtain ⟨x, hx, hvx⟩ := exists_cherry_below hvS
  have hxP : x ∉ P := by
    intro hxP
    have h := hP v.length x hxP
    change truncate v.length x ∈ P at h
    rw [hvx.2] at h
    exact hvP h
  have hxt : arcLen c x ≤ t := hint x (hST hx.1) hxP
  refine ⟨u, hu.1, fun huP => ?_, rfl⟩
  have hut : t < arcLen c u := hcross u huP (fun h => hu.2.1 (hPS h)) (fun h => hu.2.2 (hPS h))
  first
  | exact absurd (lt_of_lt_of_le hut (le_trans (hmin x hx) hxt)) (lt_irrefl t)
  | (have hux : arcLen c u ≤ arcLen c x := hmin x hx
     linarith)

/-- **Thm-ArcPath (i), the deterministic half.** On the event, every run of the arc-length backtrack from `s*` to the
root (`θ 0 = T`, `θ L = ∅`, each step an `ArcStep`, under any tie-break) passes through `pi_f`: `θ k = P` for some
`k <= L`. Every state up to it refines `pi_f` and `pi_f` refines every state after it: when the last cherry inside a
leaf of `pi_f` is merged, every leaf of `pi_f` has been assembled and nothing else has. -/
theorem thm_arcPath {c : CountMap} {t : ℝ} {P T : Finset Label} (hP : AncClosed (· ∈ P))
    (hE : ArcEvent c P T t) (θ : ℕ → Finset Label) (L : ℕ) (h0 : θ 0 = T)
    (hstep : ∀ i < L, ArcStep c (θ i) (θ (i + 1))) (hL : θ L = ∅) :
    ∃ k, k ≤ L ∧ θ k = P ∧ (∀ i, i ≤ k → P ⊆ θ i) ∧ ∀ i, k ≤ i → i ≤ L → θ i ⊆ P := by
  -- the states shrink along the path
  have hanti : ∀ i j, i ≤ j → j ≤ L → θ j ⊆ θ i := by
    first
    | (intro i j hij
       induction j, hij using Nat.le_induction with
       | base => exact fun _ => Finset.Subset.refl _
       | succ m _ ih =>
         intro hmL
         exact (arcStep_subset (hstep m (by omega))).trans (ih (by omega)))
    | (intro i j
       induction j with
       | zero =>
         intro hij _
         obtain rfl : i = 0 := by omega
         intro x hx
         exact hx
       | succ m ih =>
         intro hij hmL
         rcases Nat.lt_or_ge m i with hlt | hge
         · obtain rfl : i = m + 1 := by omega
           intro x hx
           exact hx
         · intro x hx
           exact ih hge (by omega) (arcStep_subset (hstep m (by omega)) hx))
  have hsub : ∀ i, i ≤ L → θ i ⊆ T := by
    intro i hiL
    rw [← h0]
    exact hanti 0 i (by omega) hiL
  have hrefine : P ⊆ T := hE.1
  -- until the path meets `pi_f`, every step merges a node outside `P`
  have hinv : ∀ i, i ≤ L → P ⊆ θ i ∨ ∃ k, k ≤ i ∧ θ k = P := by
    intro i
    induction i with
    | zero =>
      intro _
      refine Or.inl ?_
      rw [h0]
      exact hrefine
    | succ i ih =>
      intro hiL
      rcases ih (by omega) with hPi | ⟨k, hki, hk⟩
      · by_cases heq : θ i = P
        · exact Or.inr ⟨i, by omega, heq⟩
        · obtain ⟨u, -, huP, hu⟩ :=
            arcStep_internal hP hE (hsub i (by omega)) hPi heq (hstep i (by omega))
          refine Or.inl ?_
          intro w hw
          rw [hu]
          exact Finset.mem_erase.2 ⟨fun h => huP (by rw [← h]; exact hw), hPi hw⟩
      · exact Or.inr ⟨k, by omega, hk⟩
  -- the root is reached, so the path has met `pi_f`
  obtain ⟨k, hkL, hk⟩ : ∃ k, k ≤ L ∧ θ k = P := by
    rcases hinv L (Nat.le_refl L) with hPL | ⟨k, hkL, hk⟩
    · refine ⟨L, Nat.le_refl L, ?_⟩
      first
      | (refine Finset.Subset.antisymm ?_ hPL
         rw [hL]
         exact Finset.empty_subset P)
      | (rw [hL] at hPL ⊢
         ext x
         constructor
         · intro hx
           simp at hx
         · intro hx
           exact hPL hx)
    · exact ⟨k, hkL, hk⟩
  refine ⟨k, hkL, hk, fun i hik => ?_, fun i hki hiL => ?_⟩
  · have h := hanti i k hik hkL
    rw [hk] at h
    exact h
  · have h := hanti k i hki hiL
    rw [hk] at h
    exact h

/-- **Thm-ArcPath (i), the order.** On the event, along every run, step `i` merges a node inside a leaf of `pi_f`
exactly when it comes before the state `k` that is `pi_f`: every merge of a cherry inside a leaf of `pi_f` precedes
every merge of a node of `pi_f`, in particular of every cherry whose children are two leaves of `pi_f`. -/
theorem thm_arcPath_order {c : CountMap} {t : ℝ} {P T : Finset Label} (hP : AncClosed (· ∈ P))
    (hE : ArcEvent c P T t) (θ : ℕ → Finset Label) (L : ℕ) (h0 : θ 0 = T)
    (hstep : ∀ i < L, ArcStep c (θ i) (θ (i + 1))) (hL : θ L = ∅) :
    ∃ k, k ≤ L ∧ θ k = P ∧ ∀ i < L, ∀ u ∈ θ i, θ (i + 1) = (θ i).erase u → (u ∉ P ↔ i < k) := by
  obtain ⟨k, hkL, hk, hbefore, hafter⟩ := thm_arcPath hP hE θ L h0 hstep hL
  refine ⟨k, hkL, hk, fun i hi u hu he => ⟨fun huP => ?_, fun hik huP => ?_⟩⟩
  · rcases Nat.lt_or_ge i k with hik | hik
    · exact hik
    · exact absurd (hafter i hik (Nat.le_of_lt hi) hu) huP
  · have h := hbefore (i + 1) (by omega) huP
    rw [he] at h
    exact (Finset.mem_erase.1 h).1 rfl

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
  obtain ⟨k, hkL, hk, -, -⟩ := thm_arcPath hP hE θ L h0 hstep hL
  exact ⟨k, hkL, hk, ProveDog.DecisionTheory.L1MDE.CertifiedSearch.thm_certified err d score hd herr ξ ε0 Δbar errHat
    hξ hε L U hU0 hUL hscore hsettled horacle k hkL⟩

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
  intro u hu
  obtain ⟨l, hl, hpl, hul⟩ := hpos u hu
  have hlcap : cap < mass c l := hcount l hl hpl
  have hlP : l ∉ P := ((mem_leavesOf hP).1 hl).1
  -- `u` is a strict ancestor of `l`: `l` is not split
  have hlen : u.length < l.length := by
    rcases Nat.lt_or_ge u.length l.length with hlt | hge
    · exact hlt
    · exfalso
      have hul' : u = l := eq_of_ancOrSelf_of_length_le hul (show l.length ≤ u.length by omega)
      rw [hul'] at hu
      exact hlP hu
  -- `l` holds a point, so it lies no deeper than `D`
  have hlD : l.length ≤ D := by
    rcases Nat.lt_or_ge D l.length with hgt | hle
    · exfalso
      rw [mass_eq_zero_of_deep hc hgt] at hlcap
      omega
    · omega
  have hmu : mass c l ≤ mass c u := by
    have h := mass_le_mass_truncate hc u.length l
    rw [hul.2] at h
    exact h
  rw [mem_internalSet_iff hc]
  exact ⟨Nat.lt_of_lt_of_le hlcap hmu, by omega⟩

/-- **`ArcEvent` at the algorithm's own `s*`.** Under the hypotheses of `subset_internalSet` and the event's two
clauses on the cherries, the event of Thm-ArcPath (i) holds with `T := internalSet cap c D`. -/
theorem arcEvent_internalSet {D cap : ℕ} {c : CountMap} {t : ℝ} (hc : AtDepth D c) {P : Finset Label}
    (hP : AncClosed (· ∈ P)) (pos : Label → Prop)
    (hpos : ∀ u ∈ P, ∃ l ∈ leavesOf P, pos l ∧ AncOrSelf u l)
    (hcount : ∀ l ∈ leavesOf P, pos l → cap < mass c l)
    (hint : ∀ u ∈ internalSet cap c D, u ∉ P → arcLen c u ≤ t)
    (hcross : ∀ u ∈ P, (false :: u) ∉ P → (true :: u) ∉ P → t < arcLen c u) :
    ArcEvent c P (internalSet cap c D) t :=
  ⟨subset_internalSet hc hP pos hpos hcount, hint, hcross⟩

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
    ∃ k, k ≤ L ∧ θ k = P ∧ (∀ i, i ≤ k → P ⊆ θ i) ∧ ∀ i, k ≤ i → i ≤ L → θ i ⊆ P :=
  thm_arcPath hP (arcEvent_internalSet hc hP pos hpos hcount hint hcross) θ L h0 hstep hL

/-! ### A run exists, and the event is satisfiable -/

/-- From every finite `S` with `n` nodes, a run of `n` arc-length steps reaches the root. -/
theorem arcRun_exists_aux (c : CountMap) :
    ∀ (n : ℕ) (S : Finset Label), S.card = n →
      ∃ θ : ℕ → Finset Label, θ 0 = S ∧ (∀ i < n, ArcStep c (θ i) (θ (i + 1))) ∧ θ n = ∅
  | 0, S, hn => by
    refine ⟨fun _ => S, rfl, fun i hi => absurd hi (Nat.not_lt_zero i), ?_⟩
    first
    | exact Finset.card_eq_zero.1 hn
    | simpa using hn
  | n + 1, S, hn => by
    classical
    obtain ⟨v0, hv0⟩ := Finset.card_pos.1 (by omega : 0 < S.card)
    obtain ⟨x0, hx0, -⟩ := exists_cherry_below hv0
    obtain ⟨u, hu, hmin⟩ := Finset.exists_min_image (S.filter (IsCherry S)) (arcLen c)
      ⟨x0, Finset.mem_filter.2 ⟨hx0.1, hx0⟩⟩
    rw [Finset.mem_filter] at hu
    have hstep : ArcStep c S (S.erase u) :=
      ⟨u, hu.2, fun v hv => hmin v (Finset.mem_filter.2 ⟨hv.1, hv⟩), rfl⟩
    have hcard : (S.erase u).card = n := by
      have he := Finset.card_erase_of_mem hu.1
      omega
    obtain ⟨θ, h0, hθ, hL⟩ := arcRun_exists_aux c n (S.erase u) hcard
    refine ⟨(fun i => match i with
      | 0 => S
      | j + 1 => θ j), rfl, ?_, hL⟩
    intro i hi
    cases i with
    | zero =>
      show ArcStep c S (θ 0)
      rw [h0]
      exact hstep
    | succ j =>
      show ArcStep c (θ j) (θ (j + 1))
      exact hθ j (by omega)

/-- **A run exists.** From every finite set `T` of split nodes, a run of the arc-length backtrack reaches the root in
`|T|` steps: a nonempty finite set has a cherry (a deepest node, `ThresholdPaving.exists_cherry_below`), so a cherry of
least `|a - b|` (`Finset.exists_min_image`), and merging it removes one node (as `Exact.reach_of_back` builds its run).
No ancestor-closedness is needed. -/
theorem arcRun_exists (c : CountMap) (T : Finset Label) :
    ∃ θ : ℕ → Finset Label, θ 0 = T ∧ (∀ i < T.card, ArcStep c (θ i) (θ (i + 1))) ∧ θ T.card = ∅ :=
  arcRun_exists_aux c T.card T rfl

/-- **Thm-ArcPath (i) is not vacuous.** On the event, some run of the arc-length backtrack from `T` reaches the root in
`|T|` steps and passes through `pi_f`. -/
theorem thm_arcPath_exists {c : CountMap} {t : ℝ} {P T : Finset Label} (hP : AncClosed (· ∈ P))
    (hE : ArcEvent c P T t) :
    ∃ θ : ℕ → Finset Label, θ 0 = T ∧ (∀ i < T.card, ArcStep c (θ i) (θ (i + 1))) ∧ θ T.card = ∅ ∧
      ∃ k, k ≤ T.card ∧ θ k = P := by
  obtain ⟨θ, h0, hstep, hL⟩ := arcRun_exists c T
  obtain ⟨k, hkL, hk, -, -⟩ := thm_arcPath hP hE θ T.card h0 hstep hL
  exact ⟨θ, h0, hstep, hL, k, hkL, hk⟩

/-- `#(u)` of a count map holding `n` points at the one label `l`: `n` if `l` lies at or below `u`, else `0`. -/
theorem mass_single_eq (l : Label) (n : ℕ) (u : Label) :
    mass (Finsupp.single l n) u = if truncate u.length l = u then n else 0 := by
  first
  | (unfold mass coarsen; rw [relabel_single]; simp only [Finsupp.single_apply]; done)
  | (unfold mass coarsen; rw [relabel_single]; simp only [Finsupp.single_apply]; split_ifs <;> rfl)
  | (rw [mass_eq_sum, Finsupp.sum_single_index] <;> simp; done)

/-- **The event is satisfiable**, with `pi_f` not the root and `s*` strictly finer: `P = {[]}` (two leaves `[false]`,
`[true]`), `T = {[], [false]}`, the counts `5, 5` on the children of `[false]` and `2` below `[true]`, and `t = 1`. The
internal cherry `[false]` has `|a - b| = |5 - 5| = 0 <= 1`, the cross cherry `[]` has `|a - b| = |10 - 2| = 8 > 1`;
the run is `T, P, ∅`, passing through `pi_f` at `k = 1`. -/
theorem arcEvent_satisfiable :
    ∃ (c : CountMap) (P T : Finset Label) (t : ℝ),
      AncClosed (· ∈ P) ∧ P.Nonempty ∧ P ≠ T ∧ ArcEvent c P T t := by
  obtain ⟨c, hc⟩ : ∃ c : CountMap, c = Finsupp.single [false, false] 5 + Finsupp.single [true, false] 5 +
      Finsupp.single [false, true] 2 := ⟨_, rfl⟩
  have hff : mass c [false, false] = 5 := by
    rw [hc]
    simp only [mass_add, mass_single_eq] <;> first | decide | rfl | simp [truncate]
  have htf : mass c [true, false] = 5 := by
    rw [hc]
    simp only [mass_add, mass_single_eq] <;> first | decide | rfl | simp [truncate]
  have hf : mass c [false] = 10 := by
    rw [hc]
    simp only [mass_add, mass_single_eq] <;> first | decide | rfl | simp [truncate]
  have ht : mass c [true] = 2 := by
    rw [hc]
    simp only [mass_add, mass_single_eq] <;> first | decide | rfl | simp [truncate]
  have hin : arcLen c [false] ≤ 1 := by
    unfold arcLen
    first
    | (rw [hff, htf, sub_self, abs_zero]; norm_num)
    | (rw [hff, htf, sub_self, abs_zero]; exact zero_le_one)
    | (rw [hff, htf]; norm_num)
    | (rw [hff, htf]; simp)
  have hcr : 1 < arcLen c [] := by
    unfold arcLen
    rw [hf, ht]
    first
    | exact lt_of_lt_of_le (by norm_num) (le_abs_self _)
    | norm_num
  refine ⟨c, {[]}, {[], [false]}, 1, ?_, ⟨[], Finset.mem_singleton_self _⟩, ?_, ?_, ?_, ?_⟩
  · intro k u hu
    change u ∈ ({[]} : Finset Label) at hu
    show truncate k u ∈ ({[]} : Finset Label)
    rw [Finset.mem_singleton] at hu ⊢
    subst hu
    first
    | (simp [truncate]; done)
    | (unfold truncate
       exact List.drop_nil)
  · intro h
    have hmem : ([false] : Label) ∈ ({[], [false]} : Finset Label) := by
      first
      | (simp; done)
      | exact Finset.mem_insert.2 (Or.inr (Finset.mem_singleton.2 rfl))
    rw [← h] at hmem
    first
    | (simp at hmem; done)
    | (rw [Finset.mem_singleton] at hmem
       exact List.cons_ne_nil _ _ hmem)
  · intro u hu
    rw [Finset.mem_singleton] at hu
    subst hu
    first
    | exact Finset.mem_insert_self _ _
    | exact Finset.mem_insert.2 (Or.inl rfl)
  · intro u hu huP
    rw [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact absurd (Finset.mem_singleton_self _) huP
    · exact hin
  · intro u hu _ _
    rw [Finset.mem_singleton] at hu
    subst hu
    exact hcr

end ProveDog.DecisionTheory.L1MDE.ArcPath

#print axioms ProveDog.DecisionTheory.L1MDE.ArcPath.notMem_iff_below_leaf
#print axioms ProveDog.DecisionTheory.L1MDE.ArcPath.child_mem_leavesOf_iff
#print axioms ProveDog.DecisionTheory.L1MDE.ArcPath.arcStep_subset
#print axioms ProveDog.DecisionTheory.L1MDE.ArcPath.arcStep_internal
#print axioms ProveDog.DecisionTheory.L1MDE.ArcPath.thm_arcPath
#print axioms ProveDog.DecisionTheory.L1MDE.ArcPath.thm_arcPath_order
#print axioms ProveDog.DecisionTheory.L1MDE.ArcPath.thm_arcPath_certified
#print axioms ProveDog.DecisionTheory.L1MDE.ArcPath.subset_internalSet
#print axioms ProveDog.DecisionTheory.L1MDE.ArcPath.arcEvent_internalSet
#print axioms ProveDog.DecisionTheory.L1MDE.ArcPath.thm_arcPath_internalSet
#print axioms ProveDog.DecisionTheory.L1MDE.ArcPath.arcRun_exists_aux
#print axioms ProveDog.DecisionTheory.L1MDE.ArcPath.arcRun_exists
#print axioms ProveDog.DecisionTheory.L1MDE.ArcPath.thm_arcPath_exists
#print axioms ProveDog.DecisionTheory.L1MDE.ArcPath.mass_single_eq
#print axioms ProveDog.DecisionTheory.L1MDE.ArcPath.arcEvent_satisfiable
