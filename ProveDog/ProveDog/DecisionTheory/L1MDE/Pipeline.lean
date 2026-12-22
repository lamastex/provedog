/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Pipeline
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Exact
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.MergeWalk
public import ProveDogDefs.ProveDog.RegularPaving.ThresholdPaving
public import ProveDogDefs.ProveDog.RegularPaving.CountMap
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import ProveDog.ProveDog.DecisionTheory.L1MDE.Exact
public import ProveDog.ProveDog.DecisionTheory.L1MDE.MergeWalk
public import Mathlib.Data.Set.Basic

/-!
# Thm-Exact's merge half, end to end: the proofs (the proof layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.Pipeline. Of the three layers (definitions, statements, proofs), this is the proof layer. The one
definition, `localEmitted`, lives in the Defs layer, `ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Pipeline`, and each
theorem below is stated, with the same name, the same statement and an unproved body, in the Statements layer,
`ProveDogStatements.ProveDog.DecisionTheory.L1MDE.Pipeline`, which this module never imports. It imports the Defs layers
of Pipeline, Exact, MergeWalk, ThresholdPaving, CountMap and Labels; the proof modules of Exact (for its frozen
`thm_exact_distributed`) and MergeWalk (for its frozen `local_walk_props`), cited, never re-proved; and the Mathlib file
of the Statements layer (no tactic file: every tactic used here is Lean core's).

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module `IasCert/L1MDE/Pipeline.lean`
(namespace `IasCert.L1MDE.Pipeline`), with `IasCert.L1MDE.Labels`, `IasCert.L1MDE.CountMap`,
`IasCert.L1MDE.ThresholdPaving`, `IasCert.L1MDE.MergeWalk` and `IasCert.L1MDE.Exact` read as the release's
`ProveDog.RegularPaving.Labels`, `ProveDog.RegularPaving.CountMap`, `ProveDog.RegularPaving.ThresholdPaving`,
`ProveDog.DecisionTheory.L1MDE.MergeWalk` and `ProveDog.DecisionTheory.L1MDE.Exact`. The source's definition
`localEmitted` is the Defs layer's. Every hypothesis is the statement's own. Where a proof differs from the source's:
- Order lemmas: `h1.trans (h2.trans h3)` (`mbar_bound`) becomes `Nat.le_trans h1 (Nat.le_trans h2 h3)`.
- `mbar_bound` states `0 < cap + 1` and `0 < cap` as `have`s first, for its direct proofs.
- `localEmitted_props`: the empty partition's `refine ⟨by simp, by simp, ?_⟩` becomes `refine ⟨?_, ?_, ?_⟩`, each
  empty-set case closed under `first` (below).
- `thm_exact_pipeline`, a term proof in the source, is a tactic proof that `exact`s the source's term (under `first`).
- `first` keeps the source's step first and a direct proof second, each closing its goal on its own, in:
  `mbar_bound` (`Nat.mul_div_le_mul_div_assoc`, `Nat.div_le_div_left` and `Nat.div_le_div_right`, each against a proof
  through `Nat.le_div_iff_mul_le`, `Nat.mul_le_mul_left` and `Nat.le_trans`, with `Nat.mul_assoc` in the first; the
  closing `rw [Nat.add_comm 1]` with `Nat.lt_succ_of_le` against `omega`); `localEmitted_props` (the source's whole
  proof, `unfold localEmitted` and `cases` on `L p`, against a proof by `rcases` on `L p` that states the two values of
  `localEmitted` as `have`s, each by `simp only [localEmitted, hLp]` against `unfold localEmitted` with `rw [hLp]`;
  inside the source's proof, the empty-set `simp` against `Set.notMem_empty` against `False.elim` (membership in `∅`
  is `False` by definition), and `exact local_walk_props ...` against `dsimp only` first; inside the second proof, the
  empty-set `Set.notMem_empty` against `False.elim`); `thm_exact_pipeline` (the
  source's term against the same term with the implicits named, `(mbar := 1 + (D * total c + cap - 1) / cap)` and
  `(E := localEmitted δ cap part c L)`).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.Pipeline

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.CountMap ProveDog.RegularPaving.ThresholdPaving
  ProveDog.DecisionTheory.L1MDE.MergeWalk ProveDog.DecisionTheory.L1MDE.Exact

variable {D cap : ℕ} {c : CountMap}

/-- `m_n = 1 + ceil(D n / cap)` exceeds `D * floor(n / (cap + 1))`, the hypothesis of Lem-SEB and Thm-Exact. -/
theorem mbar_bound (hcap : 1 ≤ cap) (D n : ℕ) : D * (n / (cap + 1)) < 1 + (D * n + cap - 1) / cap := by
  have hpos : 0 < cap + 1 := by omega
  have hcpos : 0 < cap := by omega
  have h1 : D * (n / (cap + 1)) ≤ D * n / (cap + 1) := by
    first
    | exact Nat.mul_div_le_mul_div_assoc D n (cap + 1)
    | (have h0 : n / (cap + 1) ≤ n / (cap + 1) := Nat.le_refl _
       rw [Nat.le_div_iff_mul_le hpos] at h0
       rw [Nat.le_div_iff_mul_le hpos, Nat.mul_assoc]
       exact Nat.mul_le_mul_left D h0)
  have h2 : D * n / (cap + 1) ≤ D * n / cap := by
    first
    | exact Nat.div_le_div_left (by omega) (by omega)
    | (have h0 : D * n / (cap + 1) ≤ D * n / (cap + 1) := Nat.le_refl _
       rw [Nat.le_div_iff_mul_le hpos] at h0
       rw [Nat.le_div_iff_mul_le hcpos]
       exact Nat.le_trans (Nat.mul_le_mul_left (D * n / (cap + 1)) (show cap ≤ cap + 1 by omega)) h0)
  have h3 : D * n / cap ≤ (D * n + cap - 1) / cap := by
    first
    | exact Nat.div_le_div_right (by omega)
    | (have h0 : D * n / cap ≤ D * n / cap := Nat.le_refl _
       rw [Nat.le_div_iff_mul_le hcpos] at h0
       rw [Nat.le_div_iff_mul_le hcpos]
       exact Nat.le_trans h0 (show D * n ≤ D * n + cap - 1 by omega))
  first
  | (rw [Nat.add_comm 1]
     exact Nat.lt_succ_of_le (Nat.le_trans h1 (Nat.le_trans h2 h3)))
  | omega

/-- Each partition's emitted subtrees satisfy the hypotheses of `thm_exact_distributed`. -/
theorem localEmitted_props (hc : AtDepth D c) (hG : CondG D cap c) {part : Label → ℕ} {δ : ℕ} (hδD : δ ≤ D)
    (L : ℕ → Option (Label × List Label))
    (hnone : ∀ p, L p = none → ∀ l, l ∉ (localCounts part p c).support)
    (hsome : ∀ p x0 rest, L p = some (x0, rest) →
      (x0 :: rest).Pairwise IsStrictLeftOf ∧ ∀ l, l ∈ (localCounts part p c).support ↔ l ∈ x0 :: rest)
    (p : ℕ) :
    (∀ e ∈ localEmitted δ cap part c L p, ∀ e' ∈ localEmitted δ cap part c L p, e ≠ e' → ¬ AncOrSelf e e') ∧
    (∀ e ∈ localEmitted δ cap part c L p,
      mass (localCounts part p c) e ≤ cap ∧ 0 < mass (localCounts part p c) e ∧ δ ≤ e.length) ∧
    (∀ l ∈ (localCounts part p c).support, ∃ e ∈ localEmitted δ cap part c L p, AncOrSelf e l) := by
  first
  | (unfold localEmitted
     cases h : L p with
     | none =>
       refine ⟨?_, ?_, ?_⟩
       · first
         | (simp; done)
         | exact fun e he => absurd he (Set.notMem_empty e)
         | exact fun e he => False.elim he
       · first
         | (simp; done)
         | exact fun e he => absurd he (Set.notMem_empty e)
         | exact fun e he => False.elim he
       · intro l hl
         exact absurd hl (hnone p h l)
     | some xr =>
       obtain ⟨x0, rest⟩ := xr
       obtain ⟨hs, hl⟩ := hsome p x0 rest h
       first
       | exact local_walk_props hc hG hδD x0 rest hs hl
       | (dsimp only
          exact local_walk_props hc hG hδD x0 rest hs hl))
  | (rcases hLp : L p with _ | xr
     · have hE : localEmitted δ cap part c L p = ∅ := by
         first
         | (simp only [localEmitted, hLp]; done)
         | (unfold localEmitted
            rw [hLp])
       rw [hE]
       refine ⟨?_, ?_, ?_⟩
       · first
         | exact fun e he => absurd he (Set.notMem_empty e)
         | exact fun e he => False.elim he
       · first
         | exact fun e he => absurd he (Set.notMem_empty e)
         | exact fun e he => False.elim he
       · intro l hl
         exact absurd hl (hnone p hLp l)
     · obtain ⟨x0, rest⟩ := xr
       obtain ⟨hs, hl⟩ := hsome p x0 rest hLp
       have hE : localEmitted δ cap part c L p = emittedD δ cap (localCounts part p c) x0 rest := by
         first
         | (simp only [localEmitted, hLp]; done)
         | (unfold localEmitted
            rw [hLp])
       rw [hE]
       exact local_walk_props hc hG hδD x0 rest hs hl)

/-- **Thm-Exact, merge half, end to end.** Assume (G), `cap >= 1`, a safe depth limit `delta <= D` for the
partitioner `part`, and for each partition its stored labels in strictly left-right order (or none). Run the local
walk `W(delta)` on every partition, raise its outputs (`driverAtoms`), list them in left-right order and run the
driver's walk `W(0)` over them. With `m_n = 1 + ceil(D n / cap)`, the result is exactly the set of point-holding leaves
of every terminal run of SEBTreeMC on one machine. -/
theorem thm_exact_pipeline (hc : AtDepth D c) (hG : CondG D cap c) (hcap : 1 ≤ cap)
    {part : Label → ℕ} {δ : ℕ} (hδD : δ ≤ D) (hsafe : SafeDepth part δ c)
    (L : ℕ → Option (Label × List Label))
    (hnone : ∀ p, L p = none → ∀ l, l ∉ (localCounts part p c).support)
    (hsome : ∀ p x0 rest, L p = some (x0, rest) →
      (x0 :: rest).Pairwise IsStrictLeftOf ∧ ∀ l, l ∈ (localCounts part p c).support ↔ l ∈ x0 :: rest)
    (y0 : Label) (ys : List Label) (hsort : (y0 :: ys).Pairwise IsStrictLeftOf)
    (hlist : ∀ y, y ∈ y0 :: ys ↔ y ∈ driverAtoms δ (localEmitted δ cap part c L))
    {k : ℕ} {S : Finset Label} (hr : ReachIn D cap (1 + (D * total c + cap - 1) / cap) c k S)
    (hstop : ¬ ∃ S', SEBStep D cap (1 + (D * total c + cap - 1) / cap) c S S')
    (u : Label) : u ∈ mergeOutput cap c y0 ys ↔ u ∈ leavesOf S ∧ 0 < mass c u := by
  first
  | exact (thm_exact_distributed hc hG (mbar_bound hcap D (total c)) hsafe
      (fun p => (localEmitted_props hc hG hδD L hnone hsome p).1)
      (fun p => (localEmitted_props hc hG hδD L hnone hsome p).2.1)
      (fun p => (localEmitted_props hc hG hδD L hnone hsome p).2.2)
      y0 ys hsort hlist hr hstop u)
  | exact (thm_exact_distributed (mbar := 1 + (D * total c + cap - 1) / cap) (E := localEmitted δ cap part c L)
      hc hG (mbar_bound hcap D (total c)) hsafe
      (fun p => (localEmitted_props hc hG hδD L hnone hsome p).1)
      (fun p => (localEmitted_props hc hG hδD L hnone hsome p).2.1)
      (fun p => (localEmitted_props hc hG hδD L hnone hsome p).2.2)
      y0 ys hsort hlist hr hstop u)

end ProveDog.DecisionTheory.L1MDE.Pipeline

#print axioms ProveDog.DecisionTheory.L1MDE.Pipeline.mbar_bound
#print axioms ProveDog.DecisionTheory.L1MDE.Pipeline.localEmitted_props
#print axioms ProveDog.DecisionTheory.L1MDE.Pipeline.thm_exact_pipeline
