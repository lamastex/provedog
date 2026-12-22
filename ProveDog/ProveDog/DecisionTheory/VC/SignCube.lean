/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.VC.SignCube
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Order.GroupWithZero.Defs
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Nat.Cast.Order.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp

/-!
# Hoeffding on the sign cube: the proofs (the proof layer)

Map home: ProveDog.ProveDog.DecisionTheory.VC.SignCube (with VC.Inequality it is the
`ProveDog.Cslib.MachineLearning.PACLearning.VCInequality` PR set, and it becomes a one-line re-export once that PR is
accepted; three layers: definitions, statements, proofs). Of the three layers, this is the proof layer. The
definitions (`sgn`, `signSum`) live in the Defs layer, `ProveDogDefs.ProveDog.DecisionTheory.VC.SignCube`, and each
theorem below is stated, with the same name, the same statement and an unproved body, in the Statements layer,
`ProveDogStatements.ProveDog.DecisionTheory.VC.SignCube`, which this module never imports. It imports the Defs layer
and narrow Mathlib only.

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module
`ProveDog/DecisionTheory/VC/SignCube.lean` (namespace `ProveDog.DecisionTheory.VC`, shared there with `Inequality`)
into the release's own namespace, `ProveDog.DecisionTheory.VC.SignCube` (the source's two
definitions, `sgn` and `signSum`, move verbatim into the Defs layer, which this module imports and never redefines).
Every hypothesis is the statement's own; no statement's text changes. Where this proof differs from the source's:
- `prod_cosh_le`'s calc step bounds the factorised moment termwise with `Finset.prod_le_prod` (nonneg + pointwise-`≤`
  hypotheses, the semiring form, applied in the source via `apply Finset.prod_le_prod` and two bullets). At v4.36
  the semiring form is `Finset.prod_le_prod₀`, and `Finset.prod_le_prod` is the one-hypothesis ordered-monoid form. The two bullets are kept as two `have`s (`hnonneg`,
  `hub`) built first, then `first | exact Finset.prod_le_prod₀ hnonneg hub | exact Finset.prod_le_prod0 hnonneg hub |
  exact Finset.prod_le_prod hnonneg hub`, each alternative closing the goal from the same two `have`s (PORT LESSON 6).
- `card_signSum_ge_le`'s `set l : ℝ := r / n with hl` becomes `generalize hl : r / n = l` (PORT LESSON 2, `set` ->
  `generalize`). Under `set`, `l` is a local definition defeq to `r / n` and `hl : l = r / n`; under `generalize`,
  `l` is an opaque variable and `hl : r / n = l` (the equation points the other way). Two spots relied on the old
  defeq and are adjusted: `hl0`'s proof, `div_nonneg hr hn'.le` directly (defeq to `0 ≤ l`) in the source, becomes
  `by rw [← hl]; exact div_nonneg hr hn'.le`; and `hexp`'s `rw [hl]` (rewriting `l` to `r / n`) becomes `rw [← hl]`
  (since `hl` now reads the other way). Every other use of `l` in this theorem (`hpt`, `hsum`, `htot`, `hkey`, the
  closing calc) is already symbolic in `l` and needs no change.
- Every other step is the source's own proof, unchanged: every Mathlib name it relies on (`Finset.mul_sum`,
  `Real.exp_sum`, `Fintype.sum_bool`, `Real.cosh_eq`, `Fintype.prod_sum`, `Finset.prod_congr`,
  `Real.cosh_le_exp_half_sq`, `sq_abs`, `abs_nonneg`, `Finset.prod_const`, `Finset.card_univ`, `Fintype.card_fin`,
  `mul_pow`, `Real.exp_nat_mul`, `Nat.cast_pos`, `div_nonneg`, `le_abs'`, `mul_le_mul_of_nonneg_left`,
  `Real.exp_le_exp`, `Real.exp_pos`, `Finset.mem_filter`, `Finset.sum_const`, `nsmul_eq_mul`, `Finset.sum_le_sum`,
  `Finset.sum_le_sum_of_subset_of_nonneg`, `Finset.filter_subset`, `Finset.sum_add_distrib`, `Real.exp_neg`,
  `le_mul_inv_iff₀`, `Real.exp_add`, `Finset.mem_univ`, `Finset.mem_biUnion`, `Finset.card_le_card`,
  `Finset.card_biUnion_le`) is one the v4.32 source itself already used for this same step; no other step here
  needs a `first` fallback.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.VC.SignCube

open Finset Real
open scoped Classical

/-- The exponential moment over the cube factorises. -/
lemma sum_exp_signSum (n : ℕ) (w : Fin n → ℝ) (l : ℝ) :
    ∑ σ : Fin n → Bool, exp (l * signSum w σ) = ∏ j, 2 * cosh (l * w j) := by
  have h1 : ∀ σ : Fin n → Bool, exp (l * signSum w σ) = ∏ j, exp (l * w j * sgn (σ j)) := by
    intro σ
    rw [signSum, Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl (fun j _ => ?_)
    rw [mul_assoc]
  have h2 : ∀ j : Fin n, 2 * cosh (l * w j) = ∑ b : Bool, exp (l * w j * sgn b) := by
    intro j
    rw [Fintype.sum_bool, Real.cosh_eq]
    have e1 : l * w j * sgn true = -(l * w j) := by simp [sgn]
    have e2 : l * w j * sgn false = l * w j := by simp [sgn]
    rw [e1, e2]
    ring
  simp_rw [h1]
  rw [show (∏ j, 2 * cosh (l * w j)) = ∏ j, ∑ b : Bool, exp (l * w j * sgn b) from
    Finset.prod_congr rfl (fun j _ => h2 j)]
  exact (Fintype.prod_sum (fun (j : Fin n) (b : Bool) => exp (l * w j * sgn b))).symm

/-- The factorised moment is at most `2^n * exp (n * l^2 / 2)` when every `|w j| ≤ 1`. -/
lemma prod_cosh_le (n : ℕ) (w : Fin n → ℝ) (hw : ∀ j, |w j| ≤ 1) (l : ℝ) :
    ∏ j, 2 * cosh (l * w j) ≤ 2 ^ n * exp (n * (l ^ 2 / 2)) := by
  calc ∏ j, 2 * cosh (l * w j) ≤ ∏ _j : Fin n, 2 * exp (l ^ 2 / 2) := by
        have hnonneg : ∀ j ∈ (univ : Finset (Fin n)), (0 : ℝ) ≤ 2 * cosh (l * w j) :=
          fun j _ => (mul_pos two_pos (Real.cosh_pos _)).le
        have hub : ∀ j ∈ (univ : Finset (Fin n)), 2 * cosh (l * w j) ≤ 2 * exp (l ^ 2 / 2) := by
          intro j _
          have hc := Real.cosh_le_exp_half_sq (l * w j)
          have hw2 : (w j) ^ 2 ≤ 1 := by
            rw [← sq_abs]
            nlinarith [abs_nonneg (w j), hw j]
          have hsq : (l * w j) ^ 2 / 2 ≤ l ^ 2 / 2 := by
            have e : (l * w j) ^ 2 = l ^ 2 * (w j) ^ 2 := by ring
            rw [e]
            nlinarith [sq_nonneg l]
          have he := Real.exp_le_exp.mpr hsq
          linarith
        first
        | exact Finset.prod_le_prod₀ hnonneg hub
        | exact Finset.prod_le_prod0 hnonneg hub
        | exact Finset.prod_le_prod hnonneg hub
    _ = 2 ^ n * exp (n * (l ^ 2 / 2)) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, Real.exp_nat_mul]

/-- **Hoeffding on the sign cube.** If every `|w j| ≤ 1` and `r ≥ 0`, at most
`2 * 2^n * exp (-r^2 / (2n))` sign vectors give `r ≤ |∑ j, w j * sgn (σ j)|`. -/
theorem card_signSum_ge_le {n : ℕ} (hn : 0 < n) (w : Fin n → ℝ) (hw : ∀ j, |w j| ≤ 1)
    {r : ℝ} (hr : 0 ≤ r) :
    ((univ.filter fun σ : Fin n → Bool => r ≤ |signSum w σ|).card : ℝ)
      ≤ 2 * 2 ^ n * exp (-r ^ 2 / (2 * n)) := by
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  generalize hl : r / n = l
  have hl0 : 0 ≤ l := by
    rw [← hl]
    exact div_nonneg hr hn'.le
  have hpt : ∀ σ ∈ univ.filter (fun σ : Fin n → Bool => r ≤ |signSum w σ|),
      exp (l * r) ≤ exp (l * signSum w σ) + exp (-l * signSum w σ) := by
    intro σ hσ
    rw [Finset.mem_filter] at hσ
    rcases le_abs'.mp hσ.2 with h | h
    · have hle : l * r ≤ -l * signSum w σ := by nlinarith
      have := Real.exp_le_exp.mpr hle
      linarith [Real.exp_pos (l * signSum w σ)]
    · have hle : l * r ≤ l * signSum w σ := mul_le_mul_of_nonneg_left h hl0
      have := Real.exp_le_exp.mpr hle
      linarith [Real.exp_pos (-l * signSum w σ)]
  have hsum : ((univ.filter fun σ : Fin n → Bool => r ≤ |signSum w σ|).card : ℝ) * exp (l * r)
      ≤ ∑ σ : Fin n → Bool, (exp (l * signSum w σ) + exp (-l * signSum w σ)) := by
    calc ((univ.filter fun σ : Fin n → Bool => r ≤ |signSum w σ|).card : ℝ) * exp (l * r)
        = ∑ σ ∈ univ.filter (fun σ : Fin n → Bool => r ≤ |signSum w σ|), exp (l * r) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ σ ∈ univ.filter (fun σ : Fin n → Bool => r ≤ |signSum w σ|),
            (exp (l * signSum w σ) + exp (-l * signSum w σ)) := Finset.sum_le_sum hpt
      _ ≤ ∑ σ : Fin n → Bool, (exp (l * signSum w σ) + exp (-l * signSum w σ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun σ _ _ => by positivity)
  have htot : ∑ σ : Fin n → Bool, (exp (l * signSum w σ) + exp (-l * signSum w σ))
      ≤ 2 * (2 ^ n * exp (n * (l ^ 2 / 2))) := by
    rw [Finset.sum_add_distrib, sum_exp_signSum, sum_exp_signSum]
    have h1 := prod_cosh_le n w hw l
    have h2 := prod_cosh_le n w hw (-l)
    rw [neg_sq] at h2
    linarith
  have hpos := Real.exp_pos (l * r)
  have hkey : ((univ.filter fun σ : Fin n → Bool => r ≤ |signSum w σ|).card : ℝ)
      ≤ 2 * 2 ^ n * exp (n * (l ^ 2 / 2)) * exp (-(l * r)) := by
    rw [Real.exp_neg, le_mul_inv_iff₀ hpos]
    linarith
  have hexp : (n : ℝ) * (l ^ 2 / 2) + -(l * r) = -r ^ 2 / (2 * n) := by
    rw [← hl]
    field_simp
    ring
  calc ((univ.filter fun σ : Fin n → Bool => r ≤ |signSum w σ|).card : ℝ)
      ≤ 2 * 2 ^ n * exp (n * (l ^ 2 / 2)) * exp (-(l * r)) := hkey
    _ = 2 * 2 ^ n * exp (-r ^ 2 / (2 * n)) := by
        rw [mul_assoc, ← Real.exp_add, hexp]

/-- **The union over a finite set of weight vectors** (the traces of a class on the sample). -/
theorem card_exists_signSum_ge_le {n : ℕ} (hn : 0 < n) (W : Finset (Fin n → ℝ))
    (hW : ∀ w ∈ W, ∀ j, |w j| ≤ 1) {r : ℝ} (hr : 0 ≤ r) :
    ((univ.filter fun σ : Fin n → Bool => ∃ w ∈ W, r ≤ |signSum w σ|).card : ℝ)
      ≤ W.card * (2 * 2 ^ n * exp (-r ^ 2 / (2 * n))) := by
  have hsub : univ.filter (fun σ : Fin n → Bool => ∃ w ∈ W, r ≤ |signSum w σ|)
      ⊆ W.biUnion (fun w => univ.filter fun σ : Fin n → Bool => r ≤ |signSum w σ|) := by
    intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    obtain ⟨w, hw, h⟩ := hσ
    exact Finset.mem_biUnion.mpr ⟨w, hw, by simp [h]⟩
  calc ((univ.filter fun σ : Fin n → Bool => ∃ w ∈ W, r ≤ |signSum w σ|).card : ℝ)
      ≤ ((W.biUnion (fun w => univ.filter fun σ : Fin n → Bool => r ≤ |signSum w σ|)).card : ℝ) := by
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ ∑ w ∈ W, ((univ.filter fun σ : Fin n → Bool => r ≤ |signSum w σ|).card : ℝ) := by
        exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _w ∈ W, (2 * 2 ^ n * exp (-r ^ 2 / (2 * n))) :=
        Finset.sum_le_sum fun w hw => card_signSum_ge_le hn w (hW w hw) hr
    _ = W.card * (2 * 2 ^ n * exp (-r ^ 2 / (2 * n))) := by
        rw [Finset.sum_const, nsmul_eq_mul]

end ProveDog.DecisionTheory.VC.SignCube

#print axioms ProveDog.DecisionTheory.VC.SignCube.sum_exp_signSum
#print axioms ProveDog.DecisionTheory.VC.SignCube.prod_cosh_le
#print axioms ProveDog.DecisionTheory.VC.SignCube.card_signSum_ge_le
#print axioms ProveDog.DecisionTheory.VC.SignCube.card_exists_signSum_ge_le
