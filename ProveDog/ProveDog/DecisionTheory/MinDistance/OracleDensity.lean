/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.MinDistance.OracleDensity
public import ProveDog.ProveDog.DecisionTheory.MinDistance
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith

/-!
# The minimum-distance oracle inequality for general densities: the proofs (the proof layer)

Map home: ProveDog.ProveDog.DecisionTheory.MinDistance.OracleDensity. Of the three layers (definitions, statements,
proofs), this is the proof layer. The two definitions, `yset` (the Yatracos set of an ordered pair of candidates) and
`dev` (the deviation over the Yatracos class), live in the Defs layer,
`ProveDogDefs.ProveDog.DecisionTheory.MinDistance.OracleDensity`, and each theorem below is stated, with the same
name, the same statement and an unproved body, in the Statements layer,
`ProveDogStatements.ProveDog.DecisionTheory.MinDistance.OracleDensity`, which this module never imports. It imports the
Defs layer of OracleDensity (for `yset` and `dev`), the proof module of MinDistance (for its frozen theorem
`min_distance_oracle`, cited, never re-proved), the Statements layer's three Mathlib files, `Mathlib.Data.Finset.Max`
(for `Finset.exists_min_image`, which the source reached only transitively; `MinDistance.Oracle` imports it by name)
and one tactic file (`Linarith`).

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module `IasCert/L1MDE/OracleDensity.lean`
(namespace `IasCert.L1MDE.OracleDensity`). The ten theorems move to the per-module namespace
`ProveDog.DecisionTheory.MinDistance.OracleDensity`; their statements are otherwise the source's, and `yset` and `dev`
are not declared here (the Defs layer holds them verbatim). Every hypothesis is the statement's own. Where a proof
differs from the source's:
- `oracle`'s call to the source's flat `ProveDog.DecisionTheory.min_distance_oracle` is now the per-module
  `ProveDog.DecisionTheory.MinDistance.min_distance_oracle` (the flat name survives only as MinDistance's deprecated
  alias), cited by its frozen Statements name, never re-proved.
- Six private helpers hold the source's Mathlib steps that no green v4.36 release module uses (confirmed only by the
  v4.32 source and the old pin, Mathlib 81a5d257), each as `first | <the source's step> | <a fallback>`, each
  alternative closing its goal on its own: `density_integrable_abs_aux` (`Integrable.abs`, against `Integrable.norm`;
  used by `abs_setIntegral_le_half`, `integral_abs_eq_two_setIntegral`, `err_triangle`); `density_integrable_sub_aux`
  (`Integrable.sub`, against `Integrable.fun_sub` and `Integrable.sub'`; `pair_step`, `dev_le_half_err`,
  `err_triangle`); `density_add_compl_aux` (`integral_add_compl`, against `integral_add_compl₀` on
  `MeasurableSet.nullMeasurableSet`; the two Scheffé lemmas); `density_abs_integral_le_aux`
  (`abs_integral_le_integral_abs`, against `norm_integral_le_integral_norm`, since `‖r‖ = |r|` on `ℝ` by definition;
  `abs_setIntegral_le_half`); `density_setIntegral_congr_aux` (`setIntegral_congr_fun`, against `integral_congr_ae` of
  `ae_restrict_of_forall_mem`; `integral_abs_eq_two_setIntegral`); `density_setIntegral_sub_aux` (`integral_sub` on
  `Integrable.integrableOn`, against `Integrable.restrict`; `pair_step`, `dev_le_half_err`). `integral_add_compl` and
  `abs_integral_le_integral_abs` are also `#check`ed by the recorded v4.36 search
  `provedog/release/search/ClassifyL1MDEOracleDensity.lean` (the map's 4.1a row).
- `integral_abs_eq_two_setIntegral`: `hA.compl` becomes a `have` (`MeasurableSet.compl`, against the structure field
  `MeasurableSpace.measurableSet_compl`), and the source's `rw [integral_neg] at hoff` rewrites by a `have`
  (`rw [integral_neg]`, against `integral_neg'`).
- `pair_step`: the off-set sign step `sub_nonpos.mpr` becomes `first | <it> | linarith`, after a `show` of the
  beta-reduced goal.
- Unchanged from the source, on names a green v4.36 release module uses: `measurableSet_yset` (`measurableSet_lt`, as
  `RegularPaving.Cube`), `gap_le_dev` and `dev_le` (`unfold dev`, `Finset.le_sup'`, `Finset.sup'_le`, as
  `RegularPaving.Aspect`), `exists_min_dev` (`Finset.exists_min_image`, as `MinDistance.Oracle`), and the steps on
  `integral_sub`, `integral_add`, `integral_mono`, `Integrable.add`, `abs_le`, `abs_sub_le`, `le_abs_self`,
  `neg_abs_le`, `add_le_add`, `abs_of_nonneg`, `abs_of_nonpos`, `sub_nonneg`, `sub_self` and `linarith`.
- No deprecated aliases are added: the Statements docstring promises none for the source's `IasCert.L1MDE` names.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.MinDistance.OracleDensity

open MeasureTheory

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-! ### Helpers (private to this proof module): the source's Mathlib steps, each kept first -/

/-- An integrable function's absolute value is integrable (the source's `Integrable.abs`). -/
private theorem density_integrable_abs_aux {g : α → ℝ} (hg : Integrable g μ) :
    Integrable (fun x => |g x|) μ := by
  first
  | exact hg.abs
  | exact hg.norm

/-- The difference of two integrable functions is integrable (the source's `Integrable.sub`). -/
private theorem density_integrable_sub_aux {g k : α → ℝ} (hg : Integrable g μ) (hk : Integrable k μ) :
    Integrable (fun x => g x - k x) μ := by
  first
  | exact hg.sub hk
  | exact hg.fun_sub hk
  | exact hg.sub' hk

/-- `∫_A g + ∫_{Aᶜ} g = ∫ g` (the source's `integral_add_compl`). -/
private theorem density_add_compl_aux {g : α → ℝ} (hg : Integrable g μ) {A : Set α}
    (hA : MeasurableSet A) :
    ∫ x in A, g x ∂μ + ∫ x in Aᶜ, g x ∂μ = ∫ x, g x ∂μ := by
  first
  | exact integral_add_compl hA hg
  | exact integral_add_compl₀ hA.nullMeasurableSet hg

/-- `|∫_B g| <= ∫_B |g|` (the source's `abs_integral_le_integral_abs`). -/
private theorem density_abs_integral_le_aux (g : α → ℝ) (B : Set α) :
    |∫ x in B, g x ∂μ| ≤ ∫ x in B, |g x| ∂μ := by
  first
  | exact abs_integral_le_integral_abs
  | exact (norm_integral_le_integral_norm g : ‖∫ x in B, g x ∂μ‖ ≤ ∫ x in B, ‖g x‖ ∂μ)

/-- Integrands equal on a measurable set have equal set integrals (the source's `setIntegral_congr_fun`). -/
private theorem density_setIntegral_congr_aux {g k : α → ℝ} {B : Set α} (hB : MeasurableSet B)
    (h : ∀ x ∈ B, g x = k x) : ∫ x in B, g x ∂μ = ∫ x in B, k x ∂μ := by
  first
  | exact setIntegral_congr_fun hB h
  | exact integral_congr_ae (ae_restrict_of_forall_mem hB h)

/-- `∫_B (g - k) = ∫_B g - ∫_B k` for integrable `g` and `k` (the source's `integral_sub` on `integrableOn`). -/
private theorem density_setIntegral_sub_aux {g k : α → ℝ} (hg : Integrable g μ) (hk : Integrable k μ)
    (B : Set α) : ∫ x in B, (g x - k x) ∂μ = ∫ x in B, g x ∂μ - ∫ x in B, k x ∂μ := by
  first
  | exact integral_sub hg.integrableOn hk.integrableOn
  | exact integral_sub hg.restrict hk.restrict

/-! ### Scheffé's bound and identity -/

/-- **Scheffé's bound.** If `∫ g = 0`, then `|∫_A g| <= (1/2) ∫ |g|` for every measurable set `A`. -/
theorem abs_setIntegral_le_half {g : α → ℝ} (hg : Integrable g μ) (h0 : ∫ x, g x ∂μ = 0)
    {A : Set α} (hA : MeasurableSet A) :
    |∫ x in A, g x ∂μ| ≤ (1 / 2) * ∫ x, |g x| ∂μ := by
  have hsplit := density_add_compl_aux hg hA
  have habs := density_add_compl_aux (density_integrable_abs_aux hg) hA
  have h1 : |∫ x in A, g x ∂μ| ≤ ∫ x in A, |g x| ∂μ := density_abs_integral_le_aux g A
  have h2 : |∫ x in Aᶜ, g x ∂μ| ≤ ∫ x in Aᶜ, |g x| ∂μ := density_abs_integral_le_aux g Aᶜ
  rw [h0] at hsplit
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- **Scheffé's identity.** If `∫ g = 0`, `g >= 0` on the measurable set `A` and `g <= 0` off it, then
`∫ |g| = 2 ∫_A g`. -/
theorem integral_abs_eq_two_setIntegral {g : α → ℝ} (hg : Integrable g μ) (h0 : ∫ x, g x ∂μ = 0)
    {A : Set α} (hA : MeasurableSet A) (hpos : ∀ x ∈ A, 0 ≤ g x) (hneg : ∀ x ∈ Aᶜ, g x ≤ 0) :
    ∫ x, |g x| ∂μ = 2 * ∫ x in A, g x ∂μ := by
  have hsplit := density_add_compl_aux hg hA
  have habs := density_add_compl_aux (density_integrable_abs_aux hg) hA
  have hAc : MeasurableSet Aᶜ := by
    first
    | exact hA.compl
    | exact MeasurableSpace.measurableSet_compl _ A hA
  have hon : ∫ x in A, |g x| ∂μ = ∫ x in A, g x ∂μ :=
    density_setIntegral_congr_aux hA (fun x hx => abs_of_nonneg (hpos x hx))
  have hoff : ∫ x in Aᶜ, |g x| ∂μ = ∫ x in Aᶜ, -g x ∂μ :=
    density_setIntegral_congr_aux hAc (fun x hx => abs_of_nonpos (hneg x hx))
  have hn : ∫ x in Aᶜ, -g x ∂μ = -∫ x in Aᶜ, g x ∂μ := by
    first
    | (rw [integral_neg]; done)
    | exact integral_neg' g
  rw [hn] at hoff
  rw [h0] at hsplit
  linarith

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-! ### The Yatracos sets and the deviation -/

/-- A Yatracos set of measurable candidates is measurable
(= Mathlib's `measurableSet_lt` with `yset` unfolded). -/
theorem measurableSet_yset (p : ι → α → ℝ) (hp : ∀ i, Measurable (p i)) (i j : ι) :
    MeasurableSet (yset p i j) :=
  measurableSet_lt (hp j) (hp i)

/-- The gap on one Yatracos set is at most the deviation. -/
theorem gap_le_dev (p : ι → α → ℝ) (e : Set α → ℝ) (μ : Measure α) (h : α → ℝ) (i j : ι) :
    |∫ x in yset p i j, h x ∂μ - e (yset p i j)| ≤ dev p e μ h := by
  unfold dev
  exact Finset.le_sup' (fun ij : ι × ι => |∫ x in yset p ij.1 ij.2, h x ∂μ - e (yset p ij.1 ij.2)|)
    (Finset.mem_univ (i, j))

/-- A bound on every gap bounds the deviation. -/
theorem dev_le (p : ι → α → ℝ) (e : Set α → ℝ) (μ : Measure α) (h : α → ℝ) {c : ℝ}
    (H : ∀ i j, |∫ x in yset p i j, h x ∂μ - e (yset p i j)| ≤ c) : dev p e μ h ≤ c := by
  unfold dev
  exact Finset.sup'_le _ _ (fun ij _ => H ij.1 ij.2)

/-! ### The four proof steps of `min_distance_oracle` -/

/-- **The pair step, proved.** For candidates of equal integral, `∫ |p i - p j| <= 2 Δ_i + 2 Δ_j`: Scheffé's
identity on the Yatracos set `{p j < p i}`, then the gaps of `p i` and `p j` there. -/
theorem pair_step (p : ι → α → ℝ) (e : Set α → ℝ) (hp : ∀ i, Measurable (p i))
    (hpi : ∀ i, Integrable (p i) μ) (i j : ι) (h : ∫ x, p i x ∂μ = ∫ x, p j x ∂μ) :
    ∫ x, |p i x - p j x| ∂μ ≤ 2 * dev p e μ (p i) + 2 * dev p e μ (p j) := by
  have hA := measurableSet_yset p hp i j
  have hg : Integrable (fun x => p i x - p j x) μ := density_integrable_sub_aux (hpi i) (hpi j)
  have h0 : ∫ x, (p i x - p j x) ∂μ = 0 := by
    rw [integral_sub (hpi i) (hpi j), h, sub_self]
  have hL : ∫ x, |p i x - p j x| ∂μ = 2 * ∫ x in yset p i j, (p i x - p j x) ∂μ :=
    integral_abs_eq_two_setIntegral hg h0 hA
      (fun x hx => sub_nonneg.mpr (le_of_lt (show p j x < p i x from hx)))
      (fun x hx => by
        have hle : p i x ≤ p j x := not_lt.mp (show ¬ (p j x < p i x) from hx)
        show p i x - p j x ≤ 0
        first
        | exact sub_nonpos.mpr hle
        | linarith)
  have hsub : ∫ x in yset p i j, (p i x - p j x) ∂μ
      = ∫ x in yset p i j, p i x ∂μ - ∫ x in yset p i j, p j x ∂μ :=
    density_setIntegral_sub_aux (hpi i) (hpi j) (yset p i j)
  have hi := gap_le_dev p e μ (p i) i j
  have hj := gap_le_dev p e μ (p j) i j
  have h1 := le_abs_self (∫ x in yset p i j, p i x ∂μ - e (yset p i j))
  have h2 := neg_abs_le (∫ x in yset p i j, p j x ∂μ - e (yset p i j))
  rw [hL, hsub]
  linarith

/-- **The truth-side deviation step `hdev`, proved.** Each candidate's deviation is at most half its `L1` error
plus the truth's deviation: `Δ_k <= (1/2) ∫ |p k - f| + Δ`. -/
theorem dev_le_half_err (p : ι → α → ℝ) (e : Set α → ℝ) (f : α → ℝ) (hp : ∀ i, Measurable (p i))
    (hpi : ∀ i, Integrable (p i) μ) (hf : Integrable f μ)
    (hmass : ∀ i, ∫ x, p i x ∂μ = ∫ x, f x ∂μ) (k : ι) :
    dev p e μ (p k) ≤ (1 / 2) * ∫ x, |p k x - f x| ∂μ + dev p e μ f := by
  apply dev_le
  intro i j
  have hA := measurableSet_yset p hp i j
  have hg : Integrable (fun x => p k x - f x) μ := density_integrable_sub_aux (hpi k) hf
  have h0 : ∫ x, (p k x - f x) ∂μ = 0 := by
    rw [integral_sub (hpi k) hf, hmass k, sub_self]
  have hS := abs_setIntegral_le_half hg h0 hA
  have hsub : ∫ x in yset p i j, (p k x - f x) ∂μ
      = ∫ x in yset p i j, p k x ∂μ - ∫ x in yset p i j, f x ∂μ :=
    density_setIntegral_sub_aux (hpi k) hf (yset p i j)
  rw [hsub] at hS
  have hΔ := gap_le_dev p e μ f i j
  calc |∫ x in yset p i j, p k x ∂μ - e (yset p i j)|
      ≤ |∫ x in yset p i j, p k x ∂μ - ∫ x in yset p i j, f x ∂μ|
        + |∫ x in yset p i j, f x ∂μ - e (yset p i j)| := abs_sub_le _ _ _
    _ ≤ (1 / 2) * ∫ x, |p k x - f x| ∂μ + dev p e μ f := add_le_add hS hΔ

/-- **The truth-side triangle step `htri`, proved.** The `L1` triangle inequality through the truth:
`∫ |p i - f| <= ∫ |p j - f| + ∫ |p i - p j|`. -/
theorem err_triangle (p : ι → α → ℝ) (f : α → ℝ) (hpi : ∀ i, Integrable (p i) μ) (hf : Integrable f μ)
    (i j : ι) :
    ∫ x, |p i x - f x| ∂μ ≤ ∫ x, |p j x - f x| ∂μ + ∫ x, |p i x - p j x| ∂μ := by
  have hif : Integrable (fun x => |p i x - f x|) μ :=
    density_integrable_abs_aux (density_integrable_sub_aux (hpi i) hf)
  have hjf : Integrable (fun x => |p j x - f x|) μ :=
    density_integrable_abs_aux (density_integrable_sub_aux (hpi j) hf)
  have hij : Integrable (fun x => |p i x - p j x|) μ :=
    density_integrable_abs_aux (density_integrable_sub_aux (hpi i) (hpi j))
  have hsum : Integrable (fun x => |p j x - f x| + |p i x - p j x|) μ := hjf.add hij
  have hpt : ∀ x, |p i x - f x| ≤ |p j x - f x| + |p i x - p j x| := fun x => by
    have := abs_sub_le (p i x) (p j x) (f x)
    linarith
  rw [← integral_add hjf hij]
  exact integral_mono hif hsum hpt

/-- **The selection step.** Over finitely many candidates a minimiser of the deviation exists. -/
theorem exists_min_dev (p : ι → α → ℝ) (e : Set α → ℝ) (μ : Measure α) :
    ∃ iHat : ι, ∀ k, dev p e μ (p iHat) ≤ dev p e μ (p k) := by
  obtain ⟨i, -, hi⟩ :=
    Finset.exists_min_image Finset.univ (fun k => dev p e μ (p k)) Finset.univ_nonempty
  exact ⟨i, fun k => hi k (Finset.mem_univ k)⟩

/-! ### Thm-Oracle (i) -/

/-- **Thm-Oracle (i), for general densities.** Let the candidates `p θ` be measurable and integrable with the
same integral as the integrable `f`, `e` any set function (the validation empirical measure), and `iHat` a
minimiser of the deviation `Δ_θ = dev p e μ (p θ)` over the Yatracos class. Then, with `Δ = dev p e μ f`,
`∫ |p iHat - f| <= 3 ∫ |p θ - f| + 4 Δ` for every candidate `θ`. All four proof steps of
`min_distance_oracle` are proved here; none is a hypothesis. -/
theorem oracle (p : ι → α → ℝ) (f : α → ℝ) (e : Set α → ℝ)
    (hp : ∀ i, Measurable (p i)) (hpi : ∀ i, Integrable (p i) μ) (hf : Integrable f μ)
    (hmass : ∀ i, ∫ x, p i x ∂μ = ∫ x, f x ∂μ)
    (iHat : ι) (hsel : ∀ k, dev p e μ (p iHat) ≤ dev p e μ (p k)) :
    ∀ j, ∫ x, |p iHat x - f x| ∂μ ≤ 3 * ∫ x, |p j x - f x| ∂μ + 4 * dev p e μ f :=
  ProveDog.DecisionTheory.MinDistance.min_distance_oracle
    (fun k => ∫ x, |p k x - f x| ∂μ) (fun k => dev p e μ (p k))
    (fun i j => ∫ x, |p i x - p j x| ∂μ) (dev p e μ f) iHat hsel
    (fun j => pair_step p e hp hpi iHat j ((hmass iHat).trans (hmass j).symm))
    (fun k => dev_le_half_err p e f hp hpi hf hmass k)
    (fun j => err_triangle p f hpi hf iHat j)

end ProveDog.DecisionTheory.MinDistance.OracleDensity

#print axioms ProveDog.DecisionTheory.MinDistance.OracleDensity.abs_setIntegral_le_half
#print axioms ProveDog.DecisionTheory.MinDistance.OracleDensity.integral_abs_eq_two_setIntegral
#print axioms ProveDog.DecisionTheory.MinDistance.OracleDensity.measurableSet_yset
#print axioms ProveDog.DecisionTheory.MinDistance.OracleDensity.gap_le_dev
#print axioms ProveDog.DecisionTheory.MinDistance.OracleDensity.dev_le
#print axioms ProveDog.DecisionTheory.MinDistance.OracleDensity.pair_step
#print axioms ProveDog.DecisionTheory.MinDistance.OracleDensity.dev_le_half_err
#print axioms ProveDog.DecisionTheory.MinDistance.OracleDensity.err_triangle
#print axioms ProveDog.DecisionTheory.MinDistance.OracleDensity.exists_min_dev
#print axioms ProveDog.DecisionTheory.MinDistance.OracleDensity.oracle
