/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.VC.GlivenkoCantelli
public import ProveDogDefs.ProveDog.DecisionTheory.VC.LugosiNobel
public import ProveDog.ProveDog.DecisionTheory.VC.LugosiNobel
public import ProveDog.ProveDog.DecisionTheory.VC.Inequality
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Corollary 1 of Lugosi and Nobel (1996): the proofs (the proof layer)

Map home: ProveDog.ProveDog.DecisionTheory.VC.GlivenkoCantelli (a partial upstream split kept whole at its home: only
`map_firstN`'s core is upstream-bound, and `firstN` stays ours; three layers: definitions, statements, proofs). Of the
three layers, this is the proof layer. The one definition, the sample of the first `n` points `firstN`, lives in the
Defs layer, `ProveDogDefs.ProveDog.DecisionTheory.VC.GlivenkoCantelli`, and each theorem below is stated, with the same
name, the same statement and an unproved body, in the Statements layer,
`ProveDogStatements.ProveDog.DecisionTheory.VC.GlivenkoCantelli`, which this module never imports. It imports the Defs
layers the Statements import (GlivenkoCantelli's and LugosiNobel's, for `firstN`, `partDev` and `cellTraces`), the
proof modules of VC.LugosiNobel and VC.Inequality, for their frozen theorems `lugosi_nobel_lemma1` and `measurable_cnt`
(cited, never re-proved), and narrow Mathlib.

The module is Corollary 1 of Lugosi and Nobel (1996) (Ann. Statist. 24:687-706, p.691), the almost-sure uniform
convergence over families of partitions, a Glivenko-Cantelli theorem for partitions. An i.i.d. sequence `ξ i : Ω → X`
with law `P` (independent, each `μ.map (ξ i) = P`) gives, for each `n`, the sample `firstN ξ n ω : Fin n → X`, whose
law is `P^n` (`map_firstN`, by Mathlib's `iIndepFun.map_fun_eq_pi_map`). The first Borel-Cantelli lemma
(`MeasureTheory.ae_eventually_notMem`) then turns any summable sequence of tail bounds on `P^n` into an almost-sure
statement on the sequence (`ae_eventually_firstN_notMem`). With Lemma 1 (`lugosi_nobel_lemma1`) as the tail bound at
`ε = 1 / (k + 1)` for every `k`, and `ae_all_iff` over `k`: if `∑ n 2^(m n) D n exp (-n (ε/2)^2 / 32) < ∞` for every
`ε > 0`, then almost surely, for every `ε > 0`, eventually every partition of the `n`-th family has deviation at most
`n ε`. The paper's hypotheses (a) `m n / n → 0` and (b) `log Δ*_n / n → 0` imply the summability; that step (real
analysis) is not here, so the corollary is stated with the summability itself.

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module
`ProveDog/DecisionTheory/VC/GlivenkoCantelli.lean` (namespace `ProveDog.DecisionTheory.VC`, shared there with
LugosiNobel, Inequality and the rest of the VC trunk) into the release's own namespace,
`ProveDog.DecisionTheory.VC.GlivenkoCantelli` (the source's one definition, `firstN`, sits in
the Defs layer, which this module imports and never redefines). The Statements' `variable` and `open` lines are kept
unchanged, `open ProveDog.DecisionTheory.VC.LugosiNobel` among them, so `partDev` and `cellTraces` (LugosiNobel's Defs)
and `lugosi_nobel_lemma1` (LugosiNobel's proof module) are read in their release home under the source's own names.
Every hypothesis is the statement's own; no statement's text changes; there is no private helper. Where a proof differs
from the source's:
- `measurable_partDev`: the source's `measurable_cnt` now lives in `ProveDog.DecisionTheory.VC.Inequality`, which the
  Statements do not open; it is cited by its full name, `ProveDog.DecisionTheory.VC.Inequality.measurable_cnt`, and no
  `open` line is added. The closing step is a `first` (PORT LESSON 6), as the release's VC.Inequality closes its own
  `measurable_cnt`: the source's `Finset.measurable_sum` term first; the same term with `Finset.measurable_fun_sum`
  (the pointwise lambda form) second; and a `Finset.induction_on` proof over the cells, by `Finset.sum_empty`,
  `measurable_const`, `Finset.sum_insert` and `Measurable.add`, third (its bound variables `a`, `s`, `ha`, `ih` are the
  port's, the `k` of the source's term read as `a`).
- `ae_eventually_firstN_notMem`: `hmeas`, the source's term `fun n => measurable_pi_lambda _ (fun j => hξ j)` (source
  l.51), becomes a tactic block, `intro n` then a `first`, each alternative closing its goal on its own:
  `Measurable.of_eval (fun j => hξ j)` first; `measurable_pi_iff.mpr (fun j => hξ j)` second;
  `rw [measurable_pi_iff]` with `intro j` and `exact hξ j` third; the source's own `measurable_pi_lambda` term
  (deprecated at v4.36) last.
- The `#print axioms` lines, inside the source's namespace before its `end`, follow `end` here, one per Statements
  theorem, fully qualified.
- Every other step is the source's own proof, unchanged, with no bound variable renamed and no named argument dropped:
  all of `map_firstN` (`iIndepFun.precomp` with `Fin.val_injective`, `iIndepFun.map_fun_eq_pi_map` with its named
  argument `f`, `Measurable.aemeasurable`, `Eq.trans`, `congr 1`, `funext`); the rest of `ae_eventually_firstN_notMem`
  (`Measure.map_apply`, `simpa only`, `MeasureTheory.ae_eventually_notMem`); and all of `lugosi_nobel_corollary1`
  (`positivity`, `MeasurableSet.iUnion`, `measurableSet_lt`, `measurable_const`, `mul_assoc`, `Summable.mul_left`,
  `ne_top_of_le_ne_top`, `ENNReal.ofReal_ne_top` with its named argument `r`, `ENNReal.ofReal_tsum_of_nonneg`,
  `ENNReal.tsum_le_tsum`, `filter_upwards`, `simp only` with the let-bound `E`, `Set.mem_iUnion`, `Set.mem_setOf_eq`,
  `not_exists`, `not_lt`, `ae_all_iff`, `exists_nat_one_div_lt`, `mul_le_mul_of_nonneg_left`, `Nat.cast_nonneg`,
  `linarith`). Each of these names is the v4.32 source's own, and the source compiled at Lean and Mathlib v4.36.0 in
  the JRSSB measurement run p9 with the l.51 fix as its only change (the plan above, sec 1, sec 4 and sec 6:
  VC.GlivenkoCantelli at level L3). Green release modules use `measurableSet_lt`, `MeasurableSet.iUnion`, `measurable_const`,
  `continuous_abs`, `Measurable.sub`, `Measurable.aemeasurable`, `not_lt`, `Set.mem_iUnion`, `Set.mem_setOf_eq`,
  `mul_le_mul_of_nonneg_left`, `Nat.cast_nonneg`, `positivity` and `linarith` (VC.Inequality, VC.SignCube,
  VC.EmpiricalHoeffding, L1MDE.GapRounds, RegularPaving.Aspect); `ne_top_of_le_ne_top`, `ENNReal.ofReal_ne_top`,
  `Finset.measurable_sum`, `Finset.induction_on`, `Finset.sum_empty` and `Finset.sum_insert` appear in green release
  modules too (RegularPaving.Cube, VC.Inequality, RegularPaving.CellIntegral, L1MDERate), there inside `first`.
  `Finset.measurable_fun_sum`, `Measurable.add` (dot notation) and `measurable_pi_iff` are read under the v4.32 Mathlib
  only (`provedog/.lake/packages/mathlib`, 81a5d257, not the pin) and stand here only as later `first` alternatives;
  `Measurable.of_eval` is not in that Mathlib and is confirmed at the pin only by the p9 record.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.VC.GlivenkoCantelli

open MeasureTheory ProbabilityTheory Filter Real Function
open scoped ENNReal
open ProveDog.DecisionTheory.VC.LugosiNobel

variable {X : Type*} [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- **The first `n` points of an i.i.d. sequence have the law `P^n`.** -/
lemma map_firstN {ξ : ℕ → Ω → X} (hξ : ∀ i, Measurable (ξ i)) (hind : iIndepFun ξ μ)
    (hlaw : ∀ i, μ.map (ξ i) = P) (n : ℕ) :
    μ.map (firstN ξ n) = Measure.pi (fun _ : Fin n => P) := by
  have hind' : iIndepFun (fun j : Fin n => ξ j) μ := hind.precomp Fin.val_injective
  refine (iIndepFun.map_fun_eq_pi_map (f := fun j : Fin n => ξ j)
    (fun j : Fin n => (hξ j).aemeasurable) hind').trans ?_
  congr 1
  funext j
  exact hlaw j

/-- **Borel-Cantelli on the samples of an i.i.d. sequence.** If the `P^n`-probabilities of the events `E n` are
summable, then almost surely the sample of the first `n` points avoids `E n` for all large `n`. -/
theorem ae_eventually_firstN_notMem {ξ : ℕ → Ω → X} (hξ : ∀ i, Measurable (ξ i)) (hind : iIndepFun ξ μ)
    (hlaw : ∀ i, μ.map (ξ i) = P) {E : ∀ n, Set (Fin n → X)} (hE : ∀ n, MeasurableSet (E n))
    (hsum : ∑' n, (Measure.pi fun _ : Fin n => P) (E n) ≠ ∞) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, firstN ξ n ω ∉ E n := by
  have hmeas : ∀ n, Measurable (firstN ξ n) := by
    intro n
    first
    | exact Measurable.of_eval (fun j => hξ j)
    | exact measurable_pi_iff.mpr (fun j => hξ j)
    | (rw [measurable_pi_iff]
       intro j
       exact hξ j)
    | exact measurable_pi_lambda _ (fun j => hξ j)
  have heq : ∀ n, μ (firstN ξ n ⁻¹' E n) = (Measure.pi fun _ : Fin n => P) (E n) := by
    intro n
    rw [← map_firstN P μ hξ hind hlaw n, Measure.map_apply (hmeas n) (hE n)]
  have hs : ∑' n, μ (firstN ξ n ⁻¹' E n) ≠ ∞ := by
    simpa only [heq] using hsum
  exact ae_eventually_notMem hs

lemma measurable_partDev {ι : Type*} [Countable ι] {m : ℕ} (pt : ι → Fin m → Set X)
    (hm : ∀ i k, MeasurableSet (pt i k)) {n : ℕ} (i : ι) :
    Measurable (fun x : Fin n → X => partDev P pt i x) := by
  unfold partDev
  first
  | exact Finset.measurable_sum _
      (fun k _ => continuous_abs.measurable.comp
        ((ProveDog.DecisionTheory.VC.Inequality.measurable_cnt (hm i k)).sub measurable_const))
  | exact Finset.measurable_fun_sum _
      (fun k _ => continuous_abs.measurable.comp
        ((ProveDog.DecisionTheory.VC.Inequality.measurable_cnt (hm i k)).sub measurable_const))
  | (refine Finset.induction_on (Finset.univ : Finset (Fin m)) ?_ ?_
     · simp only [Finset.sum_empty]
       exact measurable_const
     · intro a s ha ih
       simp only [Finset.sum_insert ha]
       exact (continuous_abs.measurable.comp
         ((ProveDog.DecisionTheory.VC.Inequality.measurable_cnt (hm i a)).sub measurable_const)).add ih)

/-- **Corollary 1 of Lugosi and Nobel (1996)**, with the summability of Lemma 1's bound as the hypothesis: almost
surely, for every `ε > 0`, eventually every partition of the `n`-th family has count deviation at most `n ε`. -/
theorem lugosi_nobel_corollary1 {ι : Type*} [Countable ι] {m : ℕ → ℕ} (pt : ∀ n, ι → Fin (m n) → Set X)
    (hm : ∀ n i k, MeasurableSet (pt n i k)) (hdisj : ∀ n i, Pairwise (Disjoint on pt n i))
    (D : ℕ → ℕ) (hD : ∀ n (x : Fin n → X), (cellTraces (pt n) x).card ≤ D n)
    (hsum : ∀ ε > 0, Summable fun n : ℕ => ((2 ^ m n * D n : ℕ) : ℝ) * exp (-(n * (ε / 2) ^ 2) / 32))
    {ξ : ℕ → Ω → X} (hξ : ∀ i, Measurable (ξ i)) (hind : iIndepFun ξ μ) (hlaw : ∀ i, μ.map (ξ i) = P) :
    ∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ n in atTop, ∀ i, partDev P (pt n) i (firstN ξ n ω) ≤ n * ε := by
  have hk : ∀ k : ℕ, ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      ∀ i, partDev P (pt n) i (firstN ξ n ω) ≤ n * (1 / ((k : ℝ) + 1)) := by
    intro k
    have hε : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    let E : ∀ n, Set (Fin n → X) :=
      fun n => ⋃ i, {x | (n : ℝ) * (1 / ((k : ℝ) + 1)) < partDev P (pt n) i x}
    have hEm : ∀ n, MeasurableSet (E n) := fun n => MeasurableSet.iUnion fun i =>
      measurableSet_lt measurable_const (measurable_partDev P (pt n) (hm n) i)
    have hbound : ∀ n, (Measure.pi fun _ : Fin n => P) (E n)
        ≤ ENNReal.ofReal (8 * (((2 ^ m n * D n : ℕ) : ℝ)
            * exp (-(n * ((1 / ((k : ℝ) + 1)) / 2) ^ 2) / 32))) := by
      intro n
      rw [← mul_assoc]
      exact lugosi_nobel_lemma1 P (pt n) (hm n) (hdisj n) n (D n) (hD n) hε
    have hsm := (hsum _ hε).mul_left 8
    have hs : ∑' n, (Measure.pi fun _ : Fin n => P) (E n) ≠ ∞ := by
      refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := ∑' n : ℕ, 8 * (((2 ^ m n * D n : ℕ) : ℝ)
        * exp (-(n * ((1 / ((k : ℝ) + 1)) / 2) ^ 2) / 32)))) ?_
      rw [ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsm]
      exact ENNReal.tsum_le_tsum hbound
    filter_upwards [ae_eventually_firstN_notMem P μ hξ hind hlaw hEm hs] with ω hω
    filter_upwards [hω] with n hn i
    simp only [E, Set.mem_iUnion, Set.mem_setOf_eq, not_exists, not_lt] at hn
    exact hn i
  rw [← ae_all_iff] at hk
  filter_upwards [hk] with ω hω ε hε
  obtain ⟨k, hkε⟩ := exists_nat_one_div_lt hε
  filter_upwards [hω k] with n hn i
  have h1 := hn i
  have h2 : (n : ℝ) * (1 / ((k : ℝ) + 1)) ≤ n * ε :=
    mul_le_mul_of_nonneg_left hkε.le (Nat.cast_nonneg n)
  linarith

end ProveDog.DecisionTheory.VC.GlivenkoCantelli

#print axioms ProveDog.DecisionTheory.VC.GlivenkoCantelli.map_firstN
#print axioms ProveDog.DecisionTheory.VC.GlivenkoCantelli.ae_eventually_firstN_notMem
#print axioms ProveDog.DecisionTheory.VC.GlivenkoCantelli.measurable_partDev
#print axioms ProveDog.DecisionTheory.VC.GlivenkoCantelli.lugosi_nobel_corollary1
