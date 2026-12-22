/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.VC.GlivenkoCantelli
public import ProveDogDefs.ProveDog.DecisionTheory.VC.LugosiNobel
public import ProveDog.ProveDog.DecisionTheory.VC.GlivenkoCantelli
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Order.Filter.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum

/-!
# Corollary 1 of Lugosi and Nobel (1996) under the paper's (a) and (b): the proofs (the proof layer)

Map home: ProveDog.ProveDog.DecisionTheory.VC.Summability. Of the three layers (definitions, statements,
proofs), this is the proof layer. The module has no definition, so it has no Defs layer of its own; each theorem below
is stated, with the same name, the same statement and an unproved body, in the Statements layer,
`ProveDogStatements.ProveDog.DecisionTheory.VC.Summability`, which this module never imports. It imports the Defs layers
the Statements import (GlivenkoCantelli's, for `firstN`, and LugosiNobel's, for `partDev` and `cellTraces`), the proof
module of VC.GlivenkoCantelli, for its frozen theorem `lugosi_nobel_corollary1` (cited, never re-proved), and narrow
Mathlib.

The module is the hypotheses of Lugosi and Nobel (1996), Corollary 1 (Ann. Statist. 24:687-706, p.691), in the paper's
own form. Their condition (a) `m(A_n) / n → 0` (sublinear maximal cell count) and condition (b) `log Δ*_n(A_n) / n → 0`
(subexponential growth) imply that Lemma 1's bound `2^m D exp(-n (ε/2)^2 / 32)` is summable for every `ε > 0`
(`summable_of_sublinear`): eventually `2^(m n) D n ≤ exp (c n / 2)` with `c = ε^2 / 128`, so the terms are dominated by
the geometric series `exp (-c / 2)^n`. Here `D n` bounds the labelled cell traces (`cellTraces`), as in
`lugosi_nobel_lemma1`. With this, `lugosi_nobel_corollary1_ab` is Corollary 1 under the paper's (a) and (b).

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module
`ProveDog/DecisionTheory/VC/Summability.lean` (namespace `ProveDog.DecisionTheory.VC`, shared there with
GlivenkoCantelli, LugosiNobel and the rest of the VC trunk) into the release's own namespace,
`ProveDog.DecisionTheory.VC.Summability`. The Statements' `variable` and `open` lines are
kept unchanged, `open ProveDog.DecisionTheory.VC.GlivenkoCantelli ProveDog.DecisionTheory.VC.LugosiNobel` among them,
so `firstN` (GlivenkoCantelli's Defs), `partDev` and `cellTraces` (LugosiNobel's Defs) and `lugosi_nobel_corollary1`
(GlivenkoCantelli's proof module) are read in their release homes under the source's own names. Every hypothesis is
the statement's own; no statement's text changes; there is no private helper. Where a proof differs from the source's,
all in `summable_of_sublinear`:
- Tactics outside the imports are replaced (PORT LESSON 2): `set c : ℝ := ε ^ 2 / 128 with hc` and
  `set δ : ℝ := c / (2 * (Real.log 2 + 1)) with hδ` become `obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ε ^ 2 / 128 := ⟨_, rfl⟩`
  and likewise for `δ` (`generalize`'s effect, as the release's VC.Inequality does for its `G` and `B`), with the
  source's names `c`, `hc`, `δ`, `hδ`, and `hc` and `hδ` reading as `set` gave them (`c = ...`, `δ = ...`). Neither
  `set` replaced anything in the goal or the context (no `ε ^ 2 / 128` nor `c / (2 * (Real.log 2 + 1))` occurs there),
  so the only steps that read through the local definition, `hc0` and `hδ0` (`positivity` on an opaque `c` or `δ`),
  now rewrite first: `rw [hc]` before `hc0`'s `positivity`, `rw [hδ]` before `hδ0`'s. `norm_num`, `positivity`,
  `field_simp`, `linarith`, `ring` and `filter_upwards` stay, with their files imported (`push_cast` and
  `exact_mod_cast` are Lean core's).
- `first` keeps the source's step first and a direct proof after it, each closing its goal on its own (PORT LESSON 6),
  in: `hc0` (`positivity` against `div_pos` with `pow_pos`), `hδ0` (`positivity` against `div_pos` with `linarith`), and
  `hδ'`, whose `field_simp` now meets an opaque `c` where the source had a `set` variable: the source's
  `rw [hδ]; field_simp` first, the same followed by `ring` second, and a direct proof third, `div_eq_iff` on `hδ`
  reversed to `c = δ * (2 * (Real.log 2 + 1))` then `linarith` (its two `have`s, `hL` and `hmul`, are the port's).
- The `#print axioms` lines, inside the source's namespace before its `end`, follow `end` here, one per Statements
  theorem, fully qualified.
- Every other step is the source's own proof, unchanged, with no bound variable renamed and no named argument dropped:
  in `summable_of_sublinear`, `Real.log_nonneg`, `Tendsto.eventually` with `gt_mem_nhds`, `exp_pos` (Mathlib's
  `Real.exp_pos`, through `open Real`), `Real.exp_lt_exp`, `Real.exp_zero`, `Summable.of_norm_bounded_eventually` with
  its named argument `g`, `summable_geometric_of_lt_one`, `Nat.cofinite_eq_atTop`, `filter_upwards` with
  `eventually_gt_atTop`, `Nat.cast_pos`, `div_lt_iff₀`, `exact_mod_cast`, `Real.exp_nat_mul`, `Real.exp_log`,
  `mul_le_mul_of_nonneg_right`, `Real.norm_eq_abs`, `abs_of_nonneg`, `push_cast`, `Real.exp_add` and
  `Real.exp_le_exp`; and all of `lugosi_nobel_corollary1_ab`, the source's one term. Each of these names is the v4.32
  source's own, and the source compiled unchanged at Lean and Mathlib v4.36.0 (fc4f59e5) in the JRSSB measurement run
  p9; `Summable.of_norm_bounded_eventually` and `summable_geometric_of_lt_one`
  are also `#check`ed at the pin by `provedog/release/search/ClassifyDecisionVCSummability.lean`. Green release modules use `Real.log_nonneg`, `Real.exp_log` (L1MDE.CertifiedSearch, L1MDE.ChainFree),
  `Real.exp_nat_mul` (VC.SignCube), `Real.exp_pos`, `Real.exp_add`, `Real.exp_le_exp`, `Nat.cast_pos`, `div_eq_iff`
  (VC.Inequality), `div_lt_iff₀` (L1MDE.GapRounds), `mul_le_mul_of_nonneg_right`, `abs_of_nonneg`, `div_pos` and
  `pow_pos`; the port adds only `div_pos`, `pow_pos`, `div_eq_iff` and `LT.lt.ne'`, all four used by green release
  modules.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.VC.Summability

open MeasureTheory ProbabilityTheory Filter Real Function Topology
open ProveDog.DecisionTheory.VC.GlivenkoCantelli ProveDog.DecisionTheory.VC.LugosiNobel

/-- **(a) and (b) give summability.** If `m n / n → 0` and `log (D n) / n → 0` with every `D n ≥ 1`, then for every
`ε > 0` the bound of Lugosi-Nobel Lemma 1 is summable in `n`. -/
theorem summable_of_sublinear {m D : ℕ → ℕ} (hD1 : ∀ n, 1 ≤ D n)
    (ha : Tendsto (fun n : ℕ => (m n : ℝ) / n) atTop (𝓝 0))
    (hb : Tendsto (fun n : ℕ => Real.log (D n) / n) atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Summable fun n : ℕ => ((2 ^ m n * D n : ℕ) : ℝ) * exp (-(n * (ε / 2) ^ 2) / 32) := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = ε ^ 2 / 128 := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    rw [hc]
    first
    | positivity
    | exact div_pos (pow_pos hε 2) (by norm_num)
  have hlog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = c / (2 * (Real.log 2 + 1)) := ⟨_, rfl⟩
  have hδ0 : 0 < δ := by
    rw [hδ]
    first
    | positivity
    | exact div_pos hc0 (by linarith)
  have hδ' : δ * (Real.log 2 + 1) = c / 2 := by
    first
    | (rw [hδ]
       field_simp
       done)
    | (rw [hδ]
       field_simp
       ring
       done)
    | (have hL : (2 : ℝ) * (Real.log 2 + 1) ≠ 0 :=
         (show (0 : ℝ) < 2 * (Real.log 2 + 1) by linarith).ne'
       have hmul : c = δ * (2 * (Real.log 2 + 1)) := (div_eq_iff hL).mp hδ.symm
       linarith)
  have hA := ha.eventually (gt_mem_nhds hδ0)
  have hB := hb.eventually (gt_mem_nhds hδ0)
  have hr0 : 0 ≤ exp (-(c / 2)) := (exp_pos _).le
  have hr1 : exp (-(c / 2)) < 1 := by
    have h := Real.exp_lt_exp.mpr (show -(c / 2) < 0 by linarith)
    rwa [Real.exp_zero] at h
  refine Summable.of_norm_bounded_eventually (g := fun n : ℕ => exp (-(c / 2)) ^ n)
    (summable_geometric_of_lt_one hr0 hr1) ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hA, hB, eventually_gt_atTop 0] with n hAn hBn hn
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hm : (m n : ℝ) < δ * n := by rwa [div_lt_iff₀ hn'] at hAn
  have hlog : Real.log (D n) < δ * n := by rwa [div_lt_iff₀ hn'] at hBn
  have hDpos : (0 : ℝ) < D n := by exact_mod_cast hD1 n
  have h2 : exp ((m n : ℝ) * Real.log 2) = (2 : ℝ) ^ m n := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have hexp : -((n : ℝ) * (ε / 2) ^ 2) / 32 = -(c * n) := by
    rw [hc]
    ring
  have h1 : (m n : ℝ) * Real.log 2 ≤ δ * n * Real.log 2 := mul_le_mul_of_nonneg_right hm.le hlog2
  have hδn : δ * n * Real.log 2 + δ * n = c / 2 * n := by
    rw [← hδ']
    ring
  have hle : (m n : ℝ) * Real.log 2 + Real.log (D n) + -(c * n) ≤ (n : ℝ) * -(c / 2) := by
    linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← Real.exp_nat_mul]
  calc ((2 ^ m n * D n : ℕ) : ℝ) * exp (-((n : ℝ) * (ε / 2) ^ 2) / 32)
      = exp ((m n : ℝ) * Real.log 2) * exp (Real.log (D n)) * exp (-(c * n)) := by
        rw [h2, Real.exp_log hDpos, hexp]
        push_cast
        ring
    _ = exp ((m n : ℝ) * Real.log 2 + Real.log (D n) + -(c * n)) := by
        rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ exp ((n : ℝ) * -(c / 2)) := Real.exp_le_exp.mpr hle

variable {X : Type*} [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

/-- **Corollary 1 of Lugosi and Nobel (1996), under the paper's conditions (a) and (b).** -/
theorem lugosi_nobel_corollary1_ab {ι : Type*} [Countable ι] {m : ℕ → ℕ} (pt : ∀ n, ι → Fin (m n) → Set X)
    (hm : ∀ n i k, MeasurableSet (pt n i k)) (hdisj : ∀ n i, Pairwise (Disjoint on pt n i))
    (D : ℕ → ℕ) (hD : ∀ n (x : Fin n → X), (cellTraces (pt n) x).card ≤ D n) (hD1 : ∀ n, 1 ≤ D n)
    (ha : Tendsto (fun n : ℕ => (m n : ℝ) / n) atTop (𝓝 0))
    (hb : Tendsto (fun n : ℕ => Real.log (D n) / n) atTop (𝓝 0))
    {ξ : ℕ → Ω → X} (hξ : ∀ i, Measurable (ξ i)) (hind : iIndepFun ξ μ) (hlaw : ∀ i, μ.map (ξ i) = P) :
    ∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ n in atTop, ∀ i, partDev P (pt n) i (firstN ξ n ω) ≤ n * ε :=
  lugosi_nobel_corollary1 P μ pt hm hdisj D hD (fun _ hε => summable_of_sublinear hD1 ha hb hε) hξ hind hlaw

end ProveDog.DecisionTheory.VC.Summability

#print axioms ProveDog.DecisionTheory.VC.Summability.summable_of_sublinear
#print axioms ProveDog.DecisionTheory.VC.Summability.lugosi_nobel_corollary1_ab
