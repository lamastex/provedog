/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.Moments.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Algebra.Order.Monoid.NatCast
public import Mathlib.Data.Nat.Cast.Order.Ring
public import Mathlib.Data.Nat.Cast.Order.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-!
# The maximal inequality for finitely many sub-Gaussian variables: the proofs (the proof layer)

Map home: ProveDog.Mathlib.Probability.Moments.SubGaussian. Of the three layers (definitions, statements, proofs), this is the proof layer. The module
has no definition of its own (it proves Mathlib-style lemmas over Mathlib's own `HasSubgaussianMGF`), so it has no
Defs layer. Each theorem below is stated, with the same name, the same statement and an unproved body, in the
Statements layer, `ProveDogStatements.Mathlib.Probability.Moments.SubGaussian`, which this module never imports. It
imports only that Statements module's own four Mathlib files, plus the narrow Mathlib files its own proofs need
(Finset's `sup'` and sum combinators, order and arithmetic lemmas on `ℝ` and `ℕ`, the Bochner integral's linearity
and monotonicity, and the integrability of a finite sum and of a binary `sup`), and four Mathlib tactic files.

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module `IasCert/L1MDE/SubgaussianMax.lean`
(namespace `IasCert.L1MDE.SubgaussianMax`, `open MeasureTheory ProbabilityTheory`); the four declarations move to
Mathlib's own namespace `ProbabilityTheory` (so this module's `open` is `MeasureTheory` only, matching the
Statements', since the module now IS `ProbabilityTheory`), with the Statements' own `open scoped NNReal`, its
`variable` line placed exactly where the Statements has it (after `log_le_div_add_log`, before
`integrable_finsetSup`), and its section-free structure. Every hypothesis is the statement's own; no definition
moved, so there is no Defs layer and no private helper of this module's own: the source's four declarations
(`log_le_div_add_log`, `integrable_finsetSup`, `integral_sup_le`, `integral_sup_le_sqrt`) are exactly the
Statements' four, named, bound and ordered the same, and all four stay public (the PR upstreams all four, so none
is a private helper in the release sense). The source's own three `first` hedges (`hRval` and `hform` inside
`integral_sup_le`, `hu2'` inside `integral_sup_le_sqrt`, each a `simp`/`field_simp` step kept first against a
`ring`-closed alternative second) are kept unchanged: the source already wrote them defensively against a
`simp`/`field_simp` call either closing the goal outright or leaving a `ring`-shaped remainder, exactly PORT LESSON
6's case, and each alternative closes its goal on its own. No other step uses a construct PORT LESSON 2, 3, 4, 5 or
8 flags (no `by_contra`, `push_neg`, `set`, `norm_num`, `left`/`right`, `split_ifs`, a bare order lemma on `Nat`, a
`(by omega)`-typed implicit needing a name, or a deprecated `if_pos`/`if_neg`/`dif_pos`/`dif_neg`): every other step
is an unconditional `rw`/`have`/`calc` naming one Mathlib lemma, each confirmed below.

Every outside name was first read, with a matching signature, under the internal tree's
`provedog/.lake/packages/mathlib/Mathlib/` (pinned at v4.32.0, `81a5d257`, NOT the v4.36.0 build pin `fc4f59e5`):
`Finset.sup'_apply`, `Finset.sup'_induction`, `Finset.exists_mem_eq_sup'` (`Mathlib.Data.Finset.Lattice.Fold`);
`Integrable.sup`, `integrable_finsetSum`, `integrable_const`, `Integrable.div_const`
(`Mathlib.MeasureTheory.Function.L1Space.Integrable`); `integral_finsetSum`, `integral_add`, `integral_div`,
`integral_const_mul`, `integral_mono` (`Mathlib.MeasureTheory.Integral.Bochner.Basic`); `HasSubgaussianMGF`,
`.integrable_exp_mul`, `.mgf_le`, `.integrable` (`Mathlib.Probability.Moments.SubGaussian`, the Statements' own
import: the Statements' own theorem hypotheses already fix this structure's field names for the release's pinned
Mathlib); `mgf_pos` (`Mathlib.Probability.Moments.Basic`, the Statements' own import); `Real.log_le_sub_one_of_pos`,
`Real.log_div`, `Real.log_mul`, `Real.log_exp`, `Real.le_log_iff_exp_le`, `Real.log_le_log`, `Real.log_pos`
(`Mathlib.Analysis.SpecialFunctions.Log.Basic`, the Statements' own import); `Real.sqrt_pos`, `Real.sq_sqrt`,
`Real.sqrt_sq` (`Mathlib.Analysis.Real.Sqrt`, the Statements' own import); `Real.exp_pos`
(`Mathlib.Analysis.Complex.Exponential`); `Finset.sum_pos`, `Finset.single_le_sum`, `Finset.sum_le_sum`
(`Mathlib.Algebra.Order.BigOperators.Group.Finset`); `Finset.sum_const` (`Mathlib.Algebra.BigOperators.Group.
Finset.Basic`, the same import a green release module, `ProveDog.RegularPaving.ThresholdPaving`, already uses for
the same name); `Finset.card_pos`, `Finset.Nonempty.card_pos` (`Mathlib.Data.Finset.Card`, the same import that
green module already uses); `nsmul_eq_mul` (`Mathlib.Algebra.Ring.Defs`); `div_pos`, `mul_pos`, `div_nonneg`,
`mul_nonneg`, `le_div_iff₀` (`Mathlib.Algebra.Order.GroupWithZero.Basic`; `mul_pos` and `mul_nonneg` are aliases
there, of `Left.mul_pos` and `Left.mul_nonneg`); `div_self`, `div_eq_iff` (`Mathlib.Algebra.GroupWithZero.Units.
Basic`); `two_pos`, `zero_le_two` (`Mathlib.Algebra.Order.Monoid.NatCast`; `two_pos` is an alias of `zero_lt_two`);
`Nat.cast_pos` (`Mathlib.Data.Nat.Cast.Order.Ring`); `Nat.one_lt_cast` (`Mathlib.Data.Nat.Cast.Order.Basic`).
Of these, only `Finset.exists_mem_eq_sup'` is also confirmed by a green v4.36 release module
(`ProveDog.DecisionTheory.L1MDE.OneDelta`, which uses it three times). This was the first proof module of the
release to touch `Mathlib.Probability.Moments.*`, `Finset.sup'` or the Bochner integral's linearity lemmas, so when
it was written every other name above was confirmed only at the v4.32 pin. That is superseded: every name above is
confirmed at the v4.36 pin (Mathlib fc4f59e5) .

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

open MeasureTheory
open scoped NNReal

namespace ProbabilityTheory

/-- The tangent line of the logarithm at `a`: `log y <= y / a + log a - 1` for `y, a > 0`. -/
lemma log_le_div_add_log {y a : ℝ} (hy : 0 < y) (ha : 0 < a) : Real.log y ≤ y / a + Real.log a - 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hy ha)
  rw [Real.log_div hy.ne' ha.ne'] at h
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A finite pointwise supremum of integrable functions is integrable. -/
lemma integrable_finsetSup {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (Y : ι → Ω → ℝ)
    (hY : ∀ i ∈ s, Integrable (Y i) μ) : Integrable (fun ω => s.sup' hs (fun i => Y i ω)) μ := by
  have h : (fun ω => s.sup' hs (fun i => Y i ω)) = s.sup' hs Y := by
    funext ω
    rw [Finset.sup'_apply]
  rw [h]
  apply Finset.sup'_induction (p := fun f : Ω → ℝ => Integrable f μ)
  · intro f hf g hg
    exact hf.sup hg
  · exact hY

/-- **Maximal inequality, for one `t > 0`.** If each `Y i` has a sub-Gaussian MGF with parameter `c`, then
`E max_{i ∈ s} Y i <= log |s| / t + c t / 2`. -/
theorem integral_sup_le {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (Y : ι → Ω → ℝ) (c : ℝ≥0)
    (hY : ∀ i ∈ s, HasSubgaussianMGF (Y i) c μ) {t : ℝ} (ht : 0 < t) :
    ∫ ω, s.sup' hs (fun i => Y i ω) ∂μ ≤ Real.log s.card / t + c * t / 2 := by
  have ht0 : t ≠ 0 := ht.ne'
  have hexp : ∀ i ∈ s, Integrable (fun ω => Real.exp (t * Y i ω)) μ :=
    fun i hi => (hY i hi).integrable_exp_mul t
  have hSpos : ∀ ω, 0 < ∑ i ∈ s, Real.exp (t * Y i ω) :=
    fun ω => Finset.sum_pos (fun i _ => Real.exp_pos _) hs
  have hSint : Integrable (fun ω => ∑ i ∈ s, Real.exp (t * Y i ω)) μ := integrable_finsetSum s hexp
  have ha_eq : ∫ ω, ∑ i ∈ s, Real.exp (t * Y i ω) ∂μ = ∑ i ∈ s, mgf (Y i) μ t :=
    integral_finsetSum s hexp
  obtain ⟨a, ha⟩ : ∃ a, a = ∫ ω, ∑ i ∈ s, Real.exp (t * Y i ω) ∂μ := ⟨_, rfl⟩
  have hapos : 0 < a := by
    rw [ha, ha_eq]
    exact Finset.sum_pos (fun i hi => mgf_pos (hexp i hi)) hs
  -- pointwise: `t * max <= log S <= S / a + log a - 1`
  have hpt : ∀ ω, t * s.sup' hs (fun i => Y i ω)
      ≤ (∑ i ∈ s, Real.exp (t * Y i ω)) / a + (Real.log a - 1) := by
    intro ω
    obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup' hs (fun i => Y i ω)
    have h1 : t * s.sup' hs (fun i => Y i ω) ≤ Real.log (∑ j ∈ s, Real.exp (t * Y j ω)) := by
      rw [Real.le_log_iff_exp_le (hSpos ω), heq]
      exact Finset.single_le_sum (f := fun j => Real.exp (t * Y j ω)) (fun j _ => (Real.exp_pos _).le) hi
    have h2 := log_le_div_add_log (hSpos ω) hapos
    linarith
  have hMint : Integrable (fun ω => s.sup' hs (fun i => Y i ω)) μ :=
    integrable_finsetSup s hs Y (fun i hi => (hY i hi).integrable)
  have hRint : Integrable (fun ω => (∑ i ∈ s, Real.exp (t * Y i ω)) / a + (Real.log a - 1)) μ :=
    (hSint.div_const a).add (integrable_const (Real.log a - 1))
  have hRval : ∫ ω, ((∑ i ∈ s, Real.exp (t * Y i ω)) / a + (Real.log a - 1)) ∂μ = Real.log a := by
    rw [integral_add (hSint.div_const a) (integrable_const (Real.log a - 1)), integral_div, ← ha,
      div_self hapos.ne']
    first
      | (simp; ring)
      | simp
  have hmain : t * ∫ ω, s.sup' hs (fun i => Y i ω) ∂μ ≤ Real.log a :=
    calc t * ∫ ω, s.sup' hs (fun i => Y i ω) ∂μ = ∫ ω, t * s.sup' hs (fun i => Y i ω) ∂μ :=
          (integral_const_mul t _).symm
      _ ≤ ∫ ω, ((∑ i ∈ s, Real.exp (t * Y i ω)) / a + (Real.log a - 1)) ∂μ :=
          integral_mono (hMint.const_mul t) hRint hpt
      _ = Real.log a := hRval
  have hcard : (0 : ℝ) < s.card := Nat.cast_pos.mpr hs.card_pos
  have hale : a ≤ s.card * Real.exp (c * t ^ 2 / 2) := by
    rw [ha, ha_eq]
    calc ∑ i ∈ s, mgf (Y i) μ t ≤ ∑ i ∈ s, Real.exp (c * t ^ 2 / 2) :=
          Finset.sum_le_sum (fun i hi => (hY i hi).mgf_le t)
      _ = s.card * Real.exp (c * t ^ 2 / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hloga : Real.log a ≤ Real.log s.card + c * t ^ 2 / 2 :=
    calc Real.log a ≤ Real.log (s.card * Real.exp (c * t ^ 2 / 2)) := Real.log_le_log hapos hale
      _ = Real.log s.card + c * t ^ 2 / 2 := by
          rw [Real.log_mul hcard.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hfin : t * ∫ ω, s.sup' hs (fun i => Y i ω) ∂μ ≤ Real.log s.card + c * t ^ 2 / 2 :=
    hmain.trans hloga
  have hform : Real.log s.card / t + c * t / 2 = (Real.log s.card + c * t ^ 2 / 2) / t := by
    first
      | (field_simp; ring)
      | field_simp
  rw [hform, le_div_iff₀ ht, mul_comm (∫ ω, s.sup' hs (fun i => Y i ω) ∂μ) t]
  exact hfin

/-- **Maximal inequality.** If each of `|s| >= 2` variables has a sub-Gaussian MGF with parameter `c > 0`, then
`E max_{i ∈ s} Y i <= sqrt(2 c log |s|)`. -/
theorem integral_sup_le_sqrt {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (Y : ι → Ω → ℝ) (c : ℝ≥0)
    (hY : ∀ i ∈ s, HasSubgaussianMGF (Y i) c μ) (hc : 0 < c) (hN : 2 ≤ s.card) :
    ∫ ω, s.sup' hs (fun i => Y i ω) ∂μ ≤ Real.sqrt (2 * c * Real.log s.card) := by
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  have hc0 : (c : ℝ) ≠ 0 := hc'.ne'
  have hL : 0 < Real.log s.card := Real.log_pos (Nat.one_lt_cast.mpr (by omega))
  obtain ⟨u, hu⟩ : ∃ u, u = Real.sqrt (2 * Real.log s.card / c) := ⟨_, rfl⟩
  have hu0 : 0 < u := by
    rw [hu]
    exact Real.sqrt_pos.mpr (div_pos (mul_pos two_pos hL) hc')
  have hu2 : u ^ 2 = 2 * Real.log s.card / c := by
    rw [hu]
    exact Real.sq_sqrt (div_nonneg (mul_nonneg zero_le_two hL.le) hc'.le)
  have hu2' : (c : ℝ) * u ^ 2 = 2 * Real.log s.card := by
    rw [hu2]
    first
      | (field_simp; ring)
      | field_simp
  have h1 : Real.log s.card / u = c * u / 2 := by
    rw [div_eq_iff hu0.ne']
    linear_combination (-1 / 2 : ℝ) * hu2'
  have hcu : Real.sqrt (2 * c * Real.log s.card) = c * u := by
    rw [← Real.sqrt_sq (mul_nonneg hc'.le hu0.le)]
    congr 1
    linear_combination (-(c : ℝ)) * hu2'
  refine (integral_sup_le s hs Y c hY hu0).trans (le_of_eq ?_)
  rw [h1, hcu]
  ring

end ProbabilityTheory

#print axioms ProbabilityTheory.log_le_div_add_log
#print axioms ProbabilityTheory.integrable_finsetSup
#print axioms ProbabilityTheory.integral_sup_le
#print axioms ProbabilityTheory.integral_sup_le_sqrt
