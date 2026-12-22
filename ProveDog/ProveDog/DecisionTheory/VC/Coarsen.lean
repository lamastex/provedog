/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.VC.Coarsen
public import ProveDogDefs.ProveDog.DecisionTheory.VC.HistogramConsistency
public import ProveDogDefs.ProveDog.DecisionTheory.VC.HistogramDev
public import ProveDogDefs.ProveDog.DecisionTheory.VC.EmpiricalHoeffding
public import ProveDogDefs.ProveDog.DecisionTheory.VC.LugosiNobel
public import ProveDogDefs.ProveDog.DecisionTheory.VC.GlivenkoCantelli
public import ProveDog.ProveDog.DecisionTheory.VC.HistogramConsistency
public import ProveDog.ProveDog.DecisionTheory.VC.EmpiricalSLLN
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Logic.Pairwise
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.MeasureTheory.OuterMeasure.Basic
public import Mathlib.Order.Filter.Finite
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Consistency by coarsening: the proofs (the proof layer)

Map home: ProveDog.ProveDog.DecisionTheory.VC.Coarsen. Of the three layers, this is the proof layer. The two
definitions, `nodeUnion` and `shallowNodes`, live in the Defs layer, `ProveDogDefs.ProveDog.DecisionTheory.VC.Coarsen`,
and each theorem below is stated, with the same name, the same statement and an unproved body, in the Statements layer,
`ProveDogStatements.ProveDog.DecisionTheory.VC.Coarsen`, which this module never imports. It imports the Defs layers the
Statements import (Coarsen, HistogramConsistency, HistogramDev, EmpiricalHoeffding, LugosiNobel, GlivenkoCantelli), the
proof modules of VC.HistogramConsistency (for its frozen theorem `lugosi_nobel_theorem1`) and VC.EmpiricalSLLN (for its
frozen theorem `cnt_div_tendsto_all`), both cited, never re-proved, the Statements' Mathlib files, and two tactic files
(`linarith`, `positivity`).

Lean step 6 (4), C1b of the Thm-Coarsen plan: condition (c) of Lugosi and Nobel's Theorem 1 from the monograph's (M2),
for partitions whose cells come from a fixed hierarchy of cells (`cell : V → Set X`, with a depth `dep`) in which the deep
cells are small. Given `γ > 0`, choose `k` so that every cell of depth at least `k` has diameter below `γ`; then the
coarse region of the chosen partition lies in the union `U_n` of its cells of depth less than `k`, together with the
uncovered region (of `P`-mass zero), and `P(U_n) ≤ μ_n(U_n) + |P(U_n) - μ_n(U_n)|`. Here `U_n` is one of the finitely
many unions of shallow cells, so the strong law (`cnt_div_tendsto_all`) makes the second term small uniformly, and (M2)
makes the first small (`coarse_tendsto_zero`). `consistency_of_coarsening` is then Lugosi-Nobel Theorem 1 with (c)
replaced by (M2).

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module
`provedog/ProveDog/DecisionTheory/VC/Coarsen.lean` (namespace `ProveDog.DecisionTheory.VC`, shared there with the rest of
the VC trunk) into the release's own namespace, `ProveDog.DecisionTheory.VC.Coarsen`. The source's definitions
`nodeUnion` and `shallowNodes` sit in the Defs layer, which this module imports and never redefines. The `variable` and
`open` lines are the Statements' own, so the names the proofs use from the closure are read in their release homes:
`coarse` and `smallCell` (`ProveDog.DecisionTheory.VC.HistogramConsistency`), `histo` (`...HistogramDev`), `cnt`
(`...EmpiricalHoeffding`), `cellTraces` (`...LugosiNobel`) and `firstN` (`...GlivenkoCantelli`). The Statements do not
open EmpiricalSLLN, so its theorem is cited by its frozen Statements name, fully qualified,
`ProveDog.DecisionTheory.VC.EmpiricalSLLN.cnt_div_tendsto_all`; `lugosi_nobel_theorem1` is cited fully qualified as
well, `ProveDog.DecisionTheory.VC.HistogramConsistency.lugosi_nobel_theorem1` (HistogramConsistency is ported in
parallel; its frozen Statements signature is the source's). Every hypothesis is the statement's own; no statement's text
changes; the theorems keep the source's order (which is the Statements' order). Where a proof differs from the source's:
- Five private helpers hold the source's inline steps of `coarse_tendsto_zero`, each with the source's step first:
  `coarsen_measurableSet_nodeUnion_aux` (the source's `Finset.measurableSet_biUnion T (fun v _ => hcell v)` argument of
  `hS`, kept first, against the same after `unfold nodeUnion`); `coarsen_dep_lt_of_mem_shallowNodes_aux` (the source's
  `unfold shallowNodes at hv`, `mem_image.mp`, `mem_filter.mp` steps of `hTsub`, against `simp only` with the same three
  names); `coarsen_mem_shallowNodes_aux` and `coarsen_mem_nodeUnion_aux` (the source's
  `Set.mem_iUnion₂.mpr ⟨_, mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hdep⟩, rfl⟩, _⟩` step of `hsub`, split in two,
  each against the same after `unfold`, and `Finset.mem_image_of_mem` for the first); `coarsen_mem_coarse_aux` (the
  source's `simp only [coarse, Set.mem_union] at hy`, `rcases` and `Set.mem_iUnion₂.mp` steps of `hsub`, against
  `unfold coarse at hy` with `rw [Set.mem_union] at hy`, and against `unfold` with a bare `rcases`). `hTsub` is now a
  term over the second helper; `hsub`'s first branch builds `hyc` (the source's `rw [← hlab]; exact hyj`, against
  `rw [hlab] at hyj` and `▸`) and `hyU` from the third and fourth.
- Tactics outside the imports are replaced: `by_contra hcon` (`hdep`, inside `hsub`) becomes a case split on
  `Nat.lt_or_ge`, its second branch closed by `exfalso` and the source's `apply hns; intro a ha b hb; rw [hlab] at ha hb`
  steps, with `hge` in place of `not_lt.mp hcon` (against the same after `unfold smallCell`, and against a term with `▸`).
- `first` keeps the source's step first and a direct proof after it, each closing its goal on its own (PORT LESSON 6),
  also in: `hε2` (`positivity`, its tactic file imported, against `half_pos hε`); `hF` (the source's
  `(Filter.eventually_all_finset _).mpr` against `rw [Filter.eventually_all_finset]` and against its alias
  `Finset.eventually_all`); `hsub`'s two branches (`Or.inl` / `Or.inr` read through the union against
  `Set.mem_union_left` / `Set.mem_union_right`); `hPle`'s `h2`, now given its type (`measure_union_le (μ := P)` against
  the same without the named argument); the last step (the source's `have h3 := (abs_lt.mp h1).1` and `linarith`
  against `neg_abs_le` and `linarith`).
- No bound variable is renamed. The `#print axioms` lines follow `end`, one per Statements theorem, fully qualified, in
  the Statements' order (the source printed them inside its namespace).
- Every other step is the source's own proof, unchanged. The names the port relies on are confirmed, in this order of
  trust: used by a green release proof module (`Finset.measurableSet_biUnion`, `Metric.tendsto_atTop`, `Real.dist_eq`,
  `sub_zero`, `abs_of_nonneg`, `ENNReal.toReal_nonneg`, `ENNReal.toReal_mono`, `measure_mono`, `measure_union_le`,
  `measure_ne_top`, `le_abs_self`, `neg_abs_le`, `half_pos`, `Filter.Eventually.and`, `Set.mem_iUnion₂`,
  `Finset.mem_filter`, `Finset.mem_image`, `Finset.mem_image_of_mem`, `Finset.mem_univ`, `Nat.lt_or_ge`, `filter_upwards`,
  `exfalso`); used by the v4.32 source (`Filter.eventually_all_finset`, `Metric.tendsto_nhds`, `Filter.eventually_atTop`,
  `Finset.mem_powerset`, `abs_lt`, `Set.mem_union`, `add_zero`); read under the v4.32 Mathlib only, standing only as
  later `first` alternatives (`Finset.eventually_all`, `Set.mem_union_left`, `Set.mem_union_right`).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.VC.Coarsen

open MeasureTheory ProbabilityTheory Filter Finset Topology Metric Function
open scoped ENNReal Classical
open ProveDog.DecisionTheory.VC.HistogramConsistency ProveDog.DecisionTheory.VC.HistogramDev
  ProveDog.DecisionTheory.VC.EmpiricalHoeffding ProveDog.DecisionTheory.VC.LugosiNobel
  ProveDog.DecisionTheory.VC.GlivenkoCantelli

variable {X : Type*} [MetricSpace X] [ProperSpace X] [MeasurableSpace X] [BorelSpace X]

/-! ### Helpers (private to this proof module) -/

/-- The union of measurable cells over a finite set of nodes is measurable (the source's inline argument of `hS`). -/
private theorem coarsen_measurableSet_nodeUnion_aux {V : Type*} {cell : V → Set X}
    (hcell : ∀ v, MeasurableSet (cell v)) (T : Finset V) : MeasurableSet (nodeUnion cell T) := by
  first
  | exact Finset.measurableSet_biUnion T (fun v _ => hcell v)
  | (unfold nodeUnion
     exact Finset.measurableSet_biUnion T (fun v _ => hcell v))

/-- A node of `shallowNodes dep lab k` has depth less than `k` (the source's inline step of `hTsub`). -/
private theorem coarsen_dep_lt_of_mem_shallowNodes_aux {V : Type*} {m : ℕ} (dep : V → ℕ) (lab : Fin m → V)
    {k : ℕ} {v : V} (hv : v ∈ shallowNodes dep lab k) : dep v < k := by
  first
  | (unfold shallowNodes at hv
     obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
     exact (mem_filter.mp hj).2)
  | (simp only [shallowNodes, mem_image, mem_filter] at hv
     obtain ⟨j, ⟨_, hj⟩, rfl⟩ := hv
     exact hj)

/-- The label of a cell of depth less than `k` is a node of `shallowNodes dep lab k` (the source's inline step of
`hsub`). -/
private theorem coarsen_mem_shallowNodes_aux {V : Type*} {m : ℕ} (dep : V → ℕ) (lab : Fin m → V) {k : ℕ}
    {j : Fin m} (hj : dep (lab j) < k) : lab j ∈ shallowNodes dep lab k := by
  first
  | exact mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩, rfl⟩
  | (unfold shallowNodes
     exact mem_image.mpr ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩, rfl⟩)
  | (unfold shallowNodes
     exact mem_image_of_mem lab (mem_filter.mpr ⟨mem_univ _, hj⟩))

/-- A point of the cell of a node of `T` lies in the union of the cells of `T` (the source's inline step of `hsub`). -/
private theorem coarsen_mem_nodeUnion_aux {V : Type*} {cell : V → Set X} {T : Finset V} {v : V} (hv : v ∈ T)
    {y : X} (hy : y ∈ cell v) : y ∈ nodeUnion cell T := by
  first
  | exact Set.mem_iUnion₂.mpr ⟨v, hv, hy⟩
  | (unfold nodeUnion
     exact Set.mem_iUnion₂.mpr ⟨v, hv, hy⟩)

/-- A point of the coarse region lies in a cell that is not `γ`-small, or outside every cell (the source's inline
steps of `hsub`). -/
private theorem coarsen_mem_coarse_aux {m : ℕ} {A : Fin m → Set X} {γ : ℝ} {y : X} (hy : y ∈ coarse A γ) :
    (∃ j, ¬ smallCell A γ j ∧ y ∈ A j) ∨ y ∈ (⋃ j, A j)ᶜ := by
  first
  | (simp only [coarse, Set.mem_union] at hy
     rcases hy with hy | hy
     · obtain ⟨j, hj, hyj⟩ := Set.mem_iUnion₂.mp hy
       exact Or.inl ⟨j, (mem_filter.mp hj).2, hyj⟩
     · exact Or.inr hy)
  | (unfold coarse at hy
     rw [Set.mem_union] at hy
     rcases hy with hy | hy
     · obtain ⟨j, hj, hyj⟩ := Set.mem_iUnion₂.mp hy
       exact Or.inl ⟨j, (mem_filter.mp hj).2, hyj⟩
     · exact Or.inr hy)
  | (unfold coarse at hy
     rcases hy with hy | hy
     · obtain ⟨j, hj, hyj⟩ := Set.mem_iUnion₂.mp hy
       exact Or.inl ⟨j, (mem_filter.mp hj).2, hyj⟩
     · exact Or.inr hy)

/-! ### Consistency by coarsening -/

/-- **(M2) gives (c).** For partitions labelled by a cell hierarchy whose deep cells are small, whose cells cover
`P`-almost everything, and whose shallow cells carry vanishing empirical mass (M2), the mass of the coarse region
tends to zero almost surely, for every `γ > 0`. -/
theorem coarse_tendsto_zero {V : Type*} [Countable (Finset V)] (cell : V → Set X)
    (hcell : ∀ v, MeasurableSet (cell v)) (dep : V → ℕ) (shallow : ℕ → Finset V)
    (hshallow : ∀ k v, v ∈ shallow k ↔ dep v < k)
    (hsmall : ∀ γ > 0, ∃ k, ∀ v, k ≤ dep v → ∀ y ∈ cell v, ∀ z ∈ cell v, dist y z < γ)
    {ι : Type*} {m : ℕ → ℕ} (pt : ∀ n, ι → Fin (m n) → Set X) (lab : ∀ n, ι → Fin (m n) → V)
    (hlab : ∀ n i j, pt n i j = cell (lab n i j))
    (P : Measure X) [IsProbabilityMeasure P] (hcover : ∀ n i, P (⋃ j, pt n i j)ᶜ = 0)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : ℕ → Ω → X} (hξ : ∀ i, Measurable (ξ i)) (hind : iIndepFun ξ μ) (hlaw : ∀ i, μ.map (ξ i) = P)
    (I : ℕ → Ω → ι)
    (hM2 : ∀ᵐ ω ∂μ, ∀ k, Tendsto (fun n => cnt (nodeUnion cell (shallowNodes dep (lab n (I n ω)) k))
        (firstN ξ n ω) / n) atTop (𝓝 0)) :
    ∀ γ > 0, ∀ᵐ ω ∂μ, Tendsto (fun n => (P (coarse (pt n (I n ω)) γ)).toReal) atTop (𝓝 0) := by
  intro γ hγ
  obtain ⟨k, hk⟩ := hsmall γ hγ
  have hS := ProveDog.DecisionTheory.VC.EmpiricalSLLN.cnt_div_tendsto_all P μ (fun T : Finset V => nodeUnion cell T)
    (fun T => coarsen_measurableSet_nodeUnion_aux hcell T) hξ hind hlaw
  filter_upwards [hS, hM2] with ω hω hm2
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε2 : 0 < ε / 2 := by
    first
    | positivity
    | exact half_pos hε
  -- the strong law, uniformly over the finitely many unions of shallow cells
  have hF : ∀ᶠ n in atTop, ∀ T ∈ (shallow k).powerset,
      dist (cnt (nodeUnion cell T) (firstN ξ n ω) / n) (P (nodeUnion cell T)).toReal < ε / 2 := by
    first
    | exact (Filter.eventually_all_finset _).mpr (fun T _ => (Metric.tendsto_nhds.mp (hω T)) (ε / 2) hε2)
    | (rw [Filter.eventually_all_finset]
       exact fun T _ => (Metric.tendsto_nhds.mp (hω T)) (ε / 2) hε2)
    | exact (Finset.eventually_all _).mpr (fun T _ => (Metric.tendsto_nhds.mp (hω T)) (ε / 2) hε2)
  have hG := (Metric.tendsto_nhds.mp (hm2 k)) (ε / 2) hε2
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hF.and hG)
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨hFn, hGn⟩ := hN n hn
  have hTsub : shallowNodes dep (lab n (I n ω)) k ∈ (shallow k).powerset :=
    mem_powerset.mpr (fun v hv =>
      (hshallow k v).mpr (coarsen_dep_lt_of_mem_shallowNodes_aux dep (lab n (I n ω)) hv))
  have h1 := hFn _ hTsub
  rw [Real.dist_eq] at h1 hGn
  rw [sub_zero] at hGn
  -- the coarse region lies in the shallow cells and the uncovered region
  have hsub : coarse (pt n (I n ω)) γ
      ⊆ nodeUnion cell (shallowNodes dep (lab n (I n ω)) k) ∪ (⋃ j, pt n (I n ω) j)ᶜ := by
    intro y hy
    rcases coarsen_mem_coarse_aux hy with ⟨j, hns, hyj⟩ | hy
    · have hdep : dep (lab n (I n ω) j) < k := by
        rcases Nat.lt_or_ge (dep (lab n (I n ω) j)) k with hlt | hge
        · exact hlt
        · exfalso
          first
          | (apply hns
             intro a ha b hb
             rw [hlab] at ha hb
             exact hk _ hge a ha b hb)
          | (apply hns
             unfold smallCell
             intro a ha b hb
             rw [hlab] at ha hb
             exact hk _ hge a ha b hb)
          | exact hns (fun a ha b hb =>
              hk _ hge a (hlab n (I n ω) j ▸ ha) b (hlab n (I n ω) j ▸ hb))
      have hyc : y ∈ cell (lab n (I n ω) j) := by
        first
        | (rw [← hlab]
           exact hyj)
        | (rw [hlab] at hyj
           exact hyj)
        | exact hlab n (I n ω) j ▸ hyj
      have hyU : y ∈ nodeUnion cell (shallowNodes dep (lab n (I n ω)) k) :=
        coarsen_mem_nodeUnion_aux (coarsen_mem_shallowNodes_aux dep (lab n (I n ω)) hdep) hyc
      first
      | exact Or.inl hyU
      | exact Set.mem_union_left _ hyU
    · first
      | exact Or.inr hy
      | exact Set.mem_union_right _ hy
  have hPle : (P (coarse (pt n (I n ω)) γ)).toReal
      ≤ (P (nodeUnion cell (shallowNodes dep (lab n (I n ω)) k))).toReal := by
    have h2 : P (nodeUnion cell (shallowNodes dep (lab n (I n ω)) k) ∪ (⋃ j, pt n (I n ω) j)ᶜ)
        ≤ P (nodeUnion cell (shallowNodes dep (lab n (I n ω)) k)) + P (⋃ j, pt n (I n ω) j)ᶜ := by
      first
      | exact measure_union_le (μ := P) (nodeUnion cell (shallowNodes dep (lab n (I n ω)) k))
          (⋃ j, pt n (I n ω) j)ᶜ
      | exact measure_union_le _ _
    rw [hcover n (I n ω), add_zero] at h2
    exact ENNReal.toReal_mono (measure_ne_top _ _) ((measure_mono hsub).trans h2)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
  have h4 := le_abs_self (cnt (nodeUnion cell (shallowNodes dep (lab n (I n ω)) k)) (firstN ξ n ω) / n)
  first
  | (have h3 := (abs_lt.mp h1).1
     linarith)
  | (have h3 := neg_abs_le (cnt (nodeUnion cell (shallowNodes dep (lab n (I n ω)) k)) (firstN ξ n ω) / n
         - (P (nodeUnion cell (shallowNodes dep (lab n (I n ω)) k))).toReal)
     linarith)

/-- **Consistency by coarsening, abstract form**: Lugosi-Nobel Theorem 1 with condition (c) replaced by (M2), for
partitions labelled by a cell hierarchy whose deep cells are small. -/
theorem consistency_of_coarsening (ν : Measure X) [ν.Regular] {V : Type*} [Countable (Finset V)]
    (cell : V → Set X) (hcell : ∀ v, MeasurableSet (cell v)) (dep : V → ℕ) (shallow : ℕ → Finset V)
    (hshallow : ∀ k v, v ∈ shallow k ↔ dep v < k)
    (hsmall : ∀ γ > 0, ∃ k, ∀ v, k ≤ dep v → ∀ y ∈ cell v, ∀ z ∈ cell v, dist y z < γ)
    {ι : Type*} [Countable ι] {m : ℕ → ℕ} (pt : ∀ n, ι → Fin (m n) → Set X) (lab : ∀ n, ι → Fin (m n) → V)
    (hlab : ∀ n i j, pt n i j = cell (lab n i j))
    (hm : ∀ n i k, MeasurableSet (pt n i k)) (hdisj : ∀ n i, Pairwise (Disjoint on pt n i))
    (htop : ∀ n i k, ν (pt n i k) ≠ ∞)
    (P : Measure X) [IsProbabilityMeasure P] {f : X → ℝ} (hf : Integrable f ν) (hf0 : ∀ y, 0 ≤ f y)
    (hP : ∀ s, MeasurableSet s → (P s).toReal = ∫ y in s, f y ∂ν)
    (hcover : ∀ n i, P (⋃ j, pt n i j)ᶜ = 0)
    (D : ℕ → ℕ) (hD : ∀ n (x : Fin n → X), (cellTraces (pt n) x).card ≤ D n) (hD1 : ∀ n, 1 ≤ D n)
    (ha : Tendsto (fun n : ℕ => (m n : ℝ) / n) atTop (𝓝 0))
    (hb : Tendsto (fun n : ℕ => Real.log (D n) / n) atTop (𝓝 0))
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ξ : ℕ → Ω → X} (hξ : ∀ i, Measurable (ξ i)) (hind : iIndepFun ξ μ) (hlaw : ∀ i, μ.map (ξ i) = P)
    (I : ℕ → Ω → ι)
    (hM2 : ∀ᵐ ω ∂μ, ∀ k, Tendsto (fun n => cnt (nodeUnion cell (shallowNodes dep (lab n (I n ω)) k))
        (firstN ξ n ω) / n) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => ∫ y, |f y - histo ν (pt n (I n ω))
        (fun k => cnt (pt n (I n ω) k) (firstN ξ n ω) / n) y| ∂ν) atTop (𝓝 0) :=
  ProveDog.DecisionTheory.VC.HistogramConsistency.lugosi_nobel_theorem1 ν pt hm hdisj htop P hf hf0 hP D hD hD1
    ha hb hξ hind hlaw I
    (coarse_tendsto_zero cell hcell dep shallow hshallow hsmall pt lab hlab P hcover hξ hind hlaw I hM2)

end ProveDog.DecisionTheory.VC.Coarsen

#print axioms ProveDog.DecisionTheory.VC.Coarsen.coarse_tendsto_zero
#print axioms ProveDog.DecisionTheory.VC.Coarsen.consistency_of_coarsening
