/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.VC.HistogramDev
public import ProveDogDefs.ProveDog.DecisionTheory.VC.HistogramOp
public import ProveDogDefs.ProveDog.DecisionTheory.VC.LugosiNobel
public import ProveDogDefs.ProveDog.DecisionTheory.VC.EmpiricalHoeffding
public import ProveDogDefs.ProveDog.DecisionTheory.VC.HistogramApprox
public import ProveDog.ProveDog.DecisionTheory.VC.HistogramDev
public import ProveDog.ProveDog.DecisionTheory.VC.HistogramOp
public import ProveDog.ProveDog.DecisionTheory.VC.HistogramApprox
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Logic.Pairwise
public import Mathlib.Tactic.Linarith

/-!
# The L1 error of the data histogram on one partition: the proofs (the proof layer)

Map home: ProveDog.ProveDog.DecisionTheory.VC.HistogramDensity. Of the three layers, this is the proof layer. The
module has no definition, so it has no Defs layer of its own; each theorem below is stated, with the same name, the same
statement and an unproved body, in the Statements layer,
`ProveDogStatements.ProveDog.DecisionTheory.VC.HistogramDensity`, which this module never imports. It imports the Defs
layers the Statements import (HistogramDev for `histo`, HistogramOp for `histOp`, LugosiNobel for `partDev`,
EmpiricalHoeffding for `cnt`) and HistogramApprox's; the proof modules of HistogramDev, HistogramOp and HistogramApprox
(for their frozen theorems `histDev_le_partDev`, `histOp_contraction`, `sum_indicator_le` and
`integral_abs_sub_histOp_le`, cited, never re-proved); the Statements' Mathlib files; and one tactic file
(`linarith`).

Lean step 6 (3), T1-D's deterministic half for Lugosi and Nobel (1996), Theorem 1 (p.693-695): the L1 error of the data
histogram on ONE partition, with the paper's decomposition (10) assembled from T1-A (`histOp_contraction`), T1-B
(`histDev_le_partDev`) and T1-C (`integral_abs_sub_histOp_le`). With `f` integrable, `P` its law on the cells
(`(P (A k)).toReal = ∫_{A k} f dν`), any integrable `g` and any set `G` of cells on which `g` oscillates by at most `δ`,
the empirical histogram `f_n` (cell masses `cnt (A k) / n`) has
`∫ |f - f_n| ≤ 5 ∫ |f - g| + δ ∑_{k ∈ G} ν(A k) + 2 ∑_{k ∉ G} ∫_{A k} |f| + ∫_{(⋃ k, A k)ᶜ} |f| + partDev / n`.
The paper's constant is `3 ν{diam ≥ γ}` after moving `g` back to `f` with `|ν(A) - μ(A)| ≤ ε / 2`; we move it with
`∫ |f - g|` directly, so our constant in front of `∫ |f - g|` is 5. The almost-sure assembly under (a), (b), (c)
chooses `g` continuous with compact support and `G` the cells of small diameter that meet its support.

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module
`provedog/ProveDog/DecisionTheory/VC/HistogramDensity.lean` (namespace `ProveDog.DecisionTheory.VC`, shared there with
the rest of the VC trunk) into the release's per-module namespace, `ProveDog.DecisionTheory.VC.HistogramDensity`, with
the Statements' `open` and `variable` lines, so `histo`, `histOp`, `cnt` and `partDev` are read in their release homes
(Defs layers, never redefined). Every hypothesis is the statement's own; no statement's text changes; the theorems keep
the source's order (which is the Statements' order); there is no private helper, no renamed bound variable and no
dropped named argument. Where a proof differs from the source's:
- `histDev_le_partDev` and `histOp_contraction` (and `sum_indicator_le`, in a fallback) resolve through the Statements'
  opens of HistogramDev and HistogramOp, as in the source. The Statements do not open HistogramApprox, so its theorem is
  cited by its frozen Statements name, fully qualified,
  `ProveDog.DecisionTheory.VC.HistogramApprox.integral_abs_sub_histOp_le` (no `open` is added).
- The drift fix of the JRSSB port plan's sec 6: `integrable_finset_sum` and `integral_finset_sum` (unknown at v4.36)
  become `integrable_finsetSum` and `integral_finsetSum` (`integrable_histo`; the third alternative of
  `sum_setIntegral_le`), the names and forms the green `HistogramOp`, `HistogramDev` and `RegularPaving.CellIntegral`
  use.
- `sum_setIntegral_le` is REWRITTEN (map rule 5; 4.1's row: "its proof rewritten to make them"): the cell integrals over
  `S` are the integral over `⋃ k ∈ S, A k` (`integral_biUnion_finset`, with `hdisj.set_pairwise _` and per-cell
  integrability), which is at most the whole integral (`setIntegral_le_integral`). This is the recorded search's
  COMPILED transfer Q1c (`provedog/release/search/ClassifyDecisionVCHistogramDensity.lean`, run 3, Mathlib fc4f59e5),
  first with its `simpa using hφ0 y` for the a.e. nonnegativity, then with `hφ0 y` read through `(0 : X → ℝ) y = 0`
  by definition. The source's `calc` stands as a third alternative only (the finsetSum renames, `subset_univ` written
  `Finset.subset_univ`, the three steps as `have`s joined by `le_trans`, so no `calc` sits inside a `first`).
- `integrable_histo`: the source's per-cell term `(integrableOn_const (htop k)).integrable_indicator (hm k)` becomes a
  `have hk` with a `first`, against `integrable_indicator_iff` and against `integrableOn_const_iff` with
  `lt_top_iff_ne_top`, as the green `HistogramDev` and `RegularPaving.CellIntegral` have them; the source's
  `unfold histo` (`histo` under-applied) is kept first, against a `show` of the unfolded sum.
- `first` keeps the source's step first and a direct proof after it, each closing its goal on its own, also in:
  `histOp_eq_histo_of_law` (`unfold histOp`, `congr 1`, `funext`, against the term
  `congrArg (histo ν A) (funext ...)`); `integral_abs_sub_histo_le` (`iHf` and `iHg`: the term
  `integrable_histo ν (pt i) hm htop _` read through `histOp`'s definition, against `unfold histOp` then that term;
  `hsym`: `congr 1` with `funext`, against `integral_congr_ae` of `Filter.Eventually.of_forall` with `abs_sub_comm`;
  `hgf`: `simpa [Real.norm_eq_abs] using norm_sub_le ...`, against `abs_sub_abs_le_abs_sub` and `abs_sub_comm`
  closed by `linarith`).
- A tactic file is imported by its own file, `Mathlib.Tactic.Linarith` (the Statements import none). The source's
  `_ =∫` (`hd1`) is spaced `_ = ∫`. The source's four `#print axioms` lines (inside its namespace) become one per
  Statements theorem after `end`, by full name, in the Statements' order.
- Every other step is the source's own proof, unchanged. The source compiled at Lean and Mathlib v4.36.0 with the
  finsetSum rename as its only change in the JRSSB measurement run p9, so every name the source relies on stands at the pin; of the names the port adds,
  `integral_biUnion_finset` (CellIntegral), `Pairwise.set_pairwise` (LugosiNobel), `integral_congr_ae` (CellIntegral,
  OracleDensity), `abs_sub_abs_le_abs_sub` (Inequality), `Finset.subset_univ` (ScheffeFinite), `le_trans`
  (L1MDERate), `le_of_eq` and the three per-cell integrability forms (HistogramDev) are used by green release
  modules, and `setIntegral_le_integral` and `Filter.Eventually.of_forall` by the source and by the compiled Q1c. No
  name rests on the v4.32 Mathlib (81a5d257) alone.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.VC.HistogramDensity

open MeasureTheory Finset Real Function
open scoped ENNReal
open ProveDog.DecisionTheory.VC.HistogramDev ProveDog.DecisionTheory.VC.HistogramOp
  ProveDog.DecisionTheory.VC.EmpiricalHoeffding ProveDog.DecisionTheory.VC.LugosiNobel

variable {X : Type*} [MeasurableSpace X] (ν : Measure X)

lemma integrable_histo {m : ℕ} (A : Fin m → Set X) (hm : ∀ k, MeasurableSet (A k)) (htop : ∀ k, ν (A k) ≠ ∞)
    (c : Fin m → ℝ) : Integrable (histo ν A c) ν := by
  have hk : ∀ k ∈ (Finset.univ : Finset (Fin m)),
      Integrable ((A k).indicator (fun _ => c k / (ν (A k)).toReal)) ν := by
    intro k _
    first
    | exact (integrableOn_const (htop k)).integrable_indicator (hm k)
    | exact (integrable_indicator_iff (hm k)).2 (integrableOn_const (htop k))
    | exact ((integrableOn_const_iff (C := c k / (ν (A k)).toReal)).2
        (Or.inr (lt_top_iff_ne_top.2 (htop k)))).integrable_indicator (hm k)
  first
  | (unfold histo
     exact integrable_finsetSum _ hk)
  | (show Integrable (fun y => ∑ k, (A k).indicator (fun _ => c k / (ν (A k)).toReal) y) ν
     exact integrable_finsetSum _ hk)

/-- If `P` is the law of `f` on the cells, the histogram operator applied to `f` is the histogram of `P`'s cell
masses (the paper's `f~_n`). -/
lemma histOp_eq_histo_of_law {m : ℕ} (A : Fin m → Set X) (P : Measure X) {f : X → ℝ}
    (hP : ∀ k, (P (A k)).toReal = ∫ y in A k, f y ∂ν) :
    histOp ν A f = histo ν A (fun k => (P (A k)).toReal) := by
  first
  | (unfold histOp
     congr 1
     funext k
     exact (hP k).symm)
  | exact congrArg (histo ν A) (funext fun k => (hP k).symm)

/-- Over disjoint measurable cells, the cell integrals of a nonnegative integrable function sum to at most its
integral. -/
lemma sum_setIntegral_le {m : ℕ} (A : Fin m → Set X) (hm : ∀ k, MeasurableSet (A k))
    (hdisj : Pairwise (Disjoint on A)) {φ : X → ℝ} (hφ : Integrable φ ν) (hφ0 : ∀ y, 0 ≤ φ y)
    (S : Finset (Fin m)) : ∑ k ∈ S, ∫ y in A k, φ y ∂ν ≤ ∫ y, φ y ∂ν := by
  first
  | (rw [← integral_biUnion_finset S (fun k _ => hm k) (hdisj.set_pairwise _) (fun k _ => hφ.integrableOn)]
     exact setIntegral_le_integral hφ (Filter.Eventually.of_forall (fun y => by simpa using hφ0 y)))
  | (rw [← integral_biUnion_finset S (fun k _ => hm k) (hdisj.set_pairwise _) (fun k _ => hφ.integrableOn)]
     exact setIntegral_le_integral hφ (Filter.Eventually.of_forall (fun y => hφ0 y)))
  | (have h1 : ∑ k ∈ S, ∫ y in A k, φ y ∂ν ≤ ∑ k, ∫ y in A k, φ y ∂ν :=
       Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
         (fun k _ _ => setIntegral_nonneg (hm k) (fun y _ => hφ0 y))
     have h2 : ∑ k, ∫ y in A k, φ y ∂ν = ∫ y, ∑ k, (A k).indicator φ y ∂ν := by
       rw [integral_finsetSum _ (fun k _ => hφ.indicator (hm k))]
       exact Finset.sum_congr rfl (fun k _ => (integral_indicator (hm k)).symm)
     have h3 : ∫ y, ∑ k, (A k).indicator φ y ∂ν ≤ ∫ y, φ y ∂ν :=
       integral_mono (integrable_finsetSum _ (fun k _ => hφ.indicator (hm k))) hφ
         (fun y => sum_indicator_le A hdisj φ hφ0 y)
     exact le_trans h1 ((le_of_eq h2).trans h3))

/-- **The L1 error of the data histogram on one partition** (Lugosi and Nobel 1996, (10)-(15)). -/
theorem integral_abs_sub_histo_le (P : Measure X) [IsProbabilityMeasure P] {ι : Type*} {m : ℕ}
    (pt : ι → Fin m → Set X) (i : ι) (hm : ∀ k, MeasurableSet (pt i k)) (htop : ∀ k, ν (pt i k) ≠ ∞)
    (hdisj : Pairwise (Disjoint on pt i))
    {f g : X → ℝ} (hf : Integrable f ν) (hg : Integrable g ν)
    (hP : ∀ k, (P (pt i k)).toReal = ∫ y in pt i k, f y ∂ν)
    (G : Finset (Fin m)) {δ : ℝ} (hosc : ∀ k ∈ G, ∀ y ∈ pt i k, ∀ z ∈ pt i k, |g y - g z| ≤ δ)
    {n : ℕ} (hn : 0 < n) (x : Fin n → X) :
    ∫ y, |f y - histo ν (pt i) (fun k => cnt (pt i k) x / n) y| ∂ν
      ≤ 5 * ∫ y, |f y - g y| ∂ν + δ * ∑ k ∈ G, (ν (pt i k)).toReal
        + 2 * ∑ k ∈ Gᶜ, ∫ y in pt i k, |f y| ∂ν + ∫ y in (⋃ k, pt i k)ᶜ, |f y| ∂ν
        + partDev P pt i x / n := by
  have hHf := histOp_eq_histo_of_law ν (pt i) P hP
  have iHf : Integrable (histOp ν (pt i) f) ν := by
    first
    | exact integrable_histo ν (pt i) hm htop _
    | (unfold histOp
       exact integrable_histo ν (pt i) hm htop _)
  have iHg : Integrable (histOp ν (pt i) g) ν := by
    first
    | exact integrable_histo ν (pt i) hm htop _
    | (unfold histOp
       exact integrable_histo ν (pt i) hm htop _)
  have iHn : Integrable (histo ν (pt i) (fun k => cnt (pt i k) x / n)) ν := integrable_histo ν (pt i) hm htop _
  have iHP : Integrable (histo ν (pt i) (fun k => (P (pt i k)).toReal)) ν := integrable_histo ν (pt i) hm htop _
  have K1 : Integrable (fun y => |f y - g y|) ν := (hf.sub hg).abs
  -- (a) the estimation error, T1-B
  have ha : ∫ y, |f y - histo ν (pt i) (fun k => cnt (pt i k) x / n) y| ∂ν
      ≤ ∫ y, |f y - histOp ν (pt i) f y| ∂ν + partDev P pt i x / n := by
    have I1 : Integrable (fun y => |f y - histo ν (pt i) (fun k => cnt (pt i k) x / n) y|) ν := (hf.sub iHn).abs
    have I3 : Integrable (fun y => |f y - histOp ν (pt i) f y|) ν := (hf.sub iHf).abs
    have I4 : Integrable (fun y => |histo ν (pt i) (fun k => cnt (pt i k) x / n) y
        - histo ν (pt i) (fun k => (P (pt i k)).toReal) y|) ν := (iHn.sub iHP).abs
    calc ∫ y, |f y - histo ν (pt i) (fun k => cnt (pt i k) x / n) y| ∂ν
        ≤ ∫ y, (|f y - histOp ν (pt i) f y| + |histo ν (pt i) (fun k => cnt (pt i k) x / n) y
            - histo ν (pt i) (fun k => (P (pt i k)).toReal) y|) ∂ν := by
          refine integral_mono I1 (I3.add I4) (fun y => ?_)
          have e : histOp ν (pt i) f y = histo ν (pt i) (fun k => (P (pt i k)).toReal) y := congrFun hHf y
          show |f y - histo ν (pt i) (fun k => cnt (pt i k) x / n) y|
            ≤ |f y - histOp ν (pt i) f y| + |histo ν (pt i) (fun k => cnt (pt i k) x / n) y
              - histo ν (pt i) (fun k => (P (pt i k)).toReal) y|
          rw [← e, abs_sub_comm (histo ν (pt i) (fun k => cnt (pt i k) x / n) y)]
          exact abs_sub_le _ _ _
      _ = ∫ y, |f y - histOp ν (pt i) f y| ∂ν + ∫ y, |histo ν (pt i) (fun k => cnt (pt i k) x / n) y
            - histo ν (pt i) (fun k => (P (pt i k)).toReal) y| ∂ν := integral_add I3 I4
      _ ≤ ∫ y, |f y - histOp ν (pt i) f y| ∂ν + partDev P pt i x / n :=
          add_le_add le_rfl (histDev_le_partDev ν P pt i hm htop hdisj hn x)
  -- (b) moving f to g through the histogram operator, T1-A
  have hb : ∫ y, |f y - histOp ν (pt i) f y| ∂ν
      ≤ 2 * ∫ y, |f y - g y| ∂ν + ∫ y, |g y - histOp ν (pt i) g y| ∂ν := by
    have J2 : Integrable (fun y => |g y - histOp ν (pt i) g y|) ν := (hg.sub iHg).abs
    have J3 : Integrable (fun y => |histOp ν (pt i) g y - histOp ν (pt i) f y|) ν := (iHg.sub iHf).abs
    have J12 : Integrable (fun y => |f y - g y| + |g y - histOp ν (pt i) g y|) ν := K1.add J2
    have hcon := histOp_contraction ν (pt i) hm htop hdisj hg hf
    have hsym : ∫ y, |g y - f y| ∂ν = ∫ y, |f y - g y| ∂ν := by
      first
      | (congr 1
         funext y
         exact abs_sub_comm _ _)
      | exact integral_congr_ae (Filter.Eventually.of_forall (fun y => abs_sub_comm (g y) (f y)))
    have hle : ∫ y, |f y - histOp ν (pt i) f y| ∂ν
        ≤ ∫ y, (|f y - g y| + |g y - histOp ν (pt i) g y| + |histOp ν (pt i) g y - histOp ν (pt i) f y|) ∂ν := by
      refine integral_mono (hf.sub iHf).abs (J12.add J3) (fun y => ?_)
      have h1 := abs_sub_le (f y) (g y) (histOp ν (pt i) f y)
      have h2 := abs_sub_le (g y) (histOp ν (pt i) g y) (histOp ν (pt i) f y)
      show |f y - histOp ν (pt i) f y|
        ≤ |f y - g y| + |g y - histOp ν (pt i) g y| + |histOp ν (pt i) g y - histOp ν (pt i) f y|
      linarith
    rw [integral_add J12 J3, integral_add K1 J2] at hle
    linarith
  -- (c) the approximation error of g, T1-C
  have hc := ProveDog.DecisionTheory.VC.HistogramApprox.integral_abs_sub_histOp_le ν (pt i) hm htop hdisj hg G hosc
  -- (d) moving g back to f on the coarse cells and the uncovered region
  have hgf : ∀ y, |g y| ≤ |f y| + |f y - g y| := fun y => by
    first
    | simpa [Real.norm_eq_abs] using norm_sub_le (f y) (f y - g y)
    | (have h1 := abs_sub_abs_le_abs_sub (g y) (f y)
       have h2 := abs_sub_comm (g y) (f y)
       linarith)
  have hd1 : ∀ k, ∫ y in pt i k, |g y| ∂ν ≤ ∫ y in pt i k, |f y| ∂ν + ∫ y in pt i k, |f y - g y| ∂ν := by
    intro k
    calc ∫ y in pt i k, |g y| ∂ν ≤ ∫ y in pt i k, (|f y| + |f y - g y|) ∂ν :=
          setIntegral_mono hg.abs.integrableOn (Integrable.add hf.abs.integrableOn K1.integrableOn)
            (fun y => hgf y)
      _ = ∫ y in pt i k, |f y| ∂ν + ∫ y in pt i k, |f y - g y| ∂ν :=
          integral_add hf.abs.integrableOn K1.integrableOn
  have hsum : ∑ k ∈ Gᶜ, ∫ y in pt i k, |g y| ∂ν
      ≤ ∑ k ∈ Gᶜ, ∫ y in pt i k, |f y| ∂ν + ∑ k ∈ Gᶜ, ∫ y in pt i k, |f y - g y| ∂ν := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun k _ => hd1 k)
  have hd2 := sum_setIntegral_le ν (pt i) hm hdisj K1 (fun y => abs_nonneg _) Gᶜ
  have hd3 : ∫ y in (⋃ k, pt i k)ᶜ, |g y| ∂ν
      ≤ ∫ y in (⋃ k, pt i k)ᶜ, |f y| ∂ν + ∫ y, |f y - g y| ∂ν := by
    have hU : ∫ y in (⋃ k, pt i k)ᶜ, |f y - g y| ∂ν ≤ ∫ y, |f y - g y| ∂ν :=
      setIntegral_le_integral K1 (Filter.Eventually.of_forall (fun y => abs_nonneg _))
    have hle : ∫ y in (⋃ k, pt i k)ᶜ, |g y| ∂ν
        ≤ ∫ y in (⋃ k, pt i k)ᶜ, (|f y| + |f y - g y|) ∂ν :=
      setIntegral_mono hg.abs.integrableOn (Integrable.add hf.abs.integrableOn K1.integrableOn)
        (fun y => hgf y)
    rw [integral_add hf.abs.integrableOn K1.integrableOn] at hle
    linarith
  linarith

end ProveDog.DecisionTheory.VC.HistogramDensity

#print axioms ProveDog.DecisionTheory.VC.HistogramDensity.integrable_histo
#print axioms ProveDog.DecisionTheory.VC.HistogramDensity.histOp_eq_histo_of_law
#print axioms ProveDog.DecisionTheory.VC.HistogramDensity.sum_setIntegral_le
#print axioms ProveDog.DecisionTheory.VC.HistogramDensity.integral_abs_sub_histo_le
