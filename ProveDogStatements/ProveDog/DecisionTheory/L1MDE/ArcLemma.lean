/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.ArcLemma
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.RoundsOnPath
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.CertifiedSearch
public import ProveDogDefs.ProveDog.DecisionTheory.MinDistance.OracleDensity
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.ArcPath
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Exact
public import ProveDogDefs.ProveDog.RegularPaving.CellIntegral
public import ProveDogDefs.ProveDog.RegularPaving.Locate
public import ProveDogDefs.ProveDog.RegularPaving.Aspect
public import ProveDogDefs.ProveDog.RegularPaving.ThresholdPaving
public import ProveDogDefs.ProveDog.RegularPaving.CountMap
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Notation.Indicator
public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Data.Nat.Cast.Order.Ring
public import Mathlib.Data.Set.Disjoint
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Empty
public import Mathlib.Data.Finset.Erase
public import Mathlib.Data.Finset.SDiff
public import Mathlib.Logic.Function.Iterate

/-!
# Lem-Arc on the book's histograms: the statements (the Statements layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.ArcLemma. This is the `ProveDogStatements` layer: every theorem of
the proof module, with the SAME name and statement and a `sorry` body. It imports only Defs layers (this module's,
for `dens`, `stateHist`, `pathHist`, `stepL1` and `pathErr`; RoundsOnPath's (`stepLen`); CertifiedSearch's (`arc`,
`supGap`); OracleDensity's (`dev`); ArcPath's (`arcLen`); Exact's (`BackStep`, `BackFrom`); CellIntegral's (`hist`);
Locate's (`bookCell`, `mid`); Aspect's (`splitAxis`); ThresholdPaving's (`AncClosed`, `leavesOf`, `internalSet`,
`IsCherry`); CountMap's (`CountMap`, `AtDepth`, `total`, `mass`) and Labels' (`Label`, `AncOrSelf`, `truncate`,
`parent`)) and Mathlib, never a proof module, and it is never imported together with the proof module. RoundsLemma and
Backtrack, whose theorems the proof module cites, have no Defs layer, so they are not imported here. This file is its
own Lake target, outside `lake check` (`sorryAx` is not a standard axiom): comparator's challenge side, the proof module
its solution side. Its Mathlib imports are the proof module's, less the tactic files, so that each statement (Lebesgue
measure `volume` on `Fin d → ℝ`, the Bochner and set integrals, `Integrable`, `Measurable`, the iterate `f^[n]`, the
finite sums and the casts from `ℕ` to `ℝ`) elaborates with the same instances on both sides. The two `variable` lines
and the `open` lines are part of the statements and are kept.

Split from the module `ProveDog.ProveDog.DecisionTheory.L1MDE.ArcLemma` of the v4.32 development (namespace unchanged,
`ProveDog.DecisionTheory.L1MDE.ArcLemma`). No theorem sits in a Defs layer, so all thirteen are here, and their
statement text is that of the v4.32 development: no statement names a moved module's constant in full. The namespaces
opened move from ProveDog's v4.32 development modules `L1MDE.Labels`, `L1MDE.CountMap`, `L1MDE.ThresholdPaving`,
`L1MDE.Exact`, `L1MDE.CertifiedSearch` and `L1MDE.OracleDensity` and from ArcPath's old namespace to
`ProveDog.RegularPaving.Labels`,
`ProveDog.RegularPaving.CountMap`, `ProveDog.RegularPaving.ThresholdPaving`, `ProveDog.DecisionTheory.L1MDE.Exact`,
`ProveDog.DecisionTheory.L1MDE.CertifiedSearch`, `ProveDog.DecisionTheory.MinDistance.OracleDensity` and
`ProveDog.DecisionTheory.L1MDE.ArcPath` (RoundsOnPath, CellIntegral, Locate and Aspect keep theirs), and each selective
`open` names only the definitions among the source's names. `IsCherry`, which the source took from Exact, now sits in
ThresholdPaving's Defs layer, so it is opened from there. The theorems the source also opened
(Labels' none; CountMap's `mass_children`; ThresholdPaving's `mem_leavesOf`, `mem_internalSet_iff`, `mass_root`,
`mass_le_mass_truncate`, `truncate_length_cons`, `ancClosed_erase_cherry`; Exact's `back_inv`; Backtrack's
`backT_from`; CertifiedSearch's `cherry_step`, `err_lipschitz`, `err_between`, `score_lower_sup`; OracleDensity's
`abs_setIntegral_le_half`, `err_triangle`, `dev_le_half_err`; RoundsLemma's `path_card_iterate`; RoundsOnPath's
`stepLen_merge`, `arc_stepLen_le`; CellIntegral's `integral_hist`, `measurable_hist`, `integrable_hist`,
`integral_hist_eq_one`, `volume_bookCell`, `volume_bookCell_pos`, `disjoint_bookCell`; Locate's `mem_bookCell_true`,
`mem_bookCell_false`, `mem_bookCell_of_cons`) live in proof modules, which this layer never imports, and no statement
names them. `OracleDensity` is opened for `dev` only, and MinDistance's `Oracle`, which shares that name, is not
opened. The docstring of `arc_pointwise` drops the source's provenance parenthetical; its statement is unchanged.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.ArcLemma

open MeasureTheory
open ProveDog.RegularPaving.Labels (Label AncOrSelf truncate parent)
open ProveDog.RegularPaving.CountMap (CountMap AtDepth total mass)
open ProveDog.RegularPaving.ThresholdPaving (AncClosed leavesOf internalSet IsCherry)
open ProveDog.DecisionTheory.L1MDE.Exact (BackStep BackFrom)
open ProveDog.DecisionTheory.L1MDE.CertifiedSearch (arc supGap)
open ProveDog.DecisionTheory.MinDistance.OracleDensity (dev)
open ProveDog.DecisionTheory.L1MDE.ArcPath (arcLen)
open ProveDog.DecisionTheory.L1MDE.RoundsOnPath (stepLen)
open ProveDog.RegularPaving.CellIntegral (hist)
open ProveDog.RegularPaving.Locate (bookCell mid)
open ProveDog.RegularPaving.Aspect (splitAxis)

variable {d : ℕ} [NeZero d]

/-! ### Merging one cherry: the leaves -/

/-- **Merging a cherry changes only its leaves.** For an ancestor-closed split set `S` and a cherry `u` of `S`, the
leaves of `S \ {u}` are those of `S` with the two children `u0`, `u1` traded for `u`:
`Σ_{L(S)} g + g u = Σ_{L(S \ u)} g + (g (u0) + g (u1))`, for every `g` into an additive commutative monoid. -/
theorem sum_leaves_merge {M : Type*} [AddCommMonoid M] {S : Finset Label} (hI : AncClosed (· ∈ S)) {u : Label}
    (hu : IsCherry S u) (g : Label → M) :
    ∑ l ∈ leavesOf S, g l + g u = ∑ l ∈ leavesOf (S.erase u), g l + (g (false :: u) + g (true :: u)) := by
  sorry

/-- **The `L1` triangle inequality for errors**: `|∫ |F - f| - ∫ |G - f|| <= ∫ |F - G|` (OracleDensity's
`err_triangle`, both ways, on the two-candidate family `cond b F G`). -/
theorem err_step {α : Type*} [MeasurableSpace α] {μ : Measure α} (F G f : α → ℝ) (hF : Integrable F μ)
    (hG : Integrable G μ) (hf : Integrable f μ) :
    |∫ x, |F x - f x| ∂μ - ∫ x, |G x - f x| ∂μ| ≤ ∫ x, |F x - G x| ∂μ := by
  sorry

variable {xlo w0 : Fin d → ℝ} {D cap : ℕ} {c : CountMap}

/-- A node of `I(s*)` holds more than `cap >= 0` points, so the sample is nonempty: `n' > 0`. -/
theorem total_pos_of_internal (hc : AtDepth D c) {u : Label} (h : u ∈ internalSet cap c D) : 0 < total c := by
  sorry

/-! ### Lem-Arc (i): one merge in `L1` -/

/-- **Lem-Arc (i), one step.** Let `S` be an ancestor-closed split set, `u` a cherry of `S` above the finest depth, and
the sample nonempty. Merging `u` changes the histogram only on the cell of `u`, and the `L1` distance of the two
histograms is `|#(u0) - #(u1)| / n'` (ArcPath's `arcLen c u` over `n'`): before the merge the halves of `x_u` carry
`2 #(ub) / (n' vol(x_u))`, after it both carry `#(u) / (n' vol(x_u))`, `#(u) = #(u0) + #(u1)` (CountMap's
`mass_children`), and each half has volume `vol(x_u) / 2` (CertifiedSearch's `cherry_step`). -/
theorem merge_step (hw : ∀ i, 0 < w0 i) (hc : AtDepth D c) {S : Finset Label} (hI : AncClosed (· ∈ S))
    {u : Label} (hu : IsCherry S u) (hD : u.length < D) (hn : 0 < total c) :
    (∀ x, x ∉ bookCell xlo w0 u → stateHist xlo w0 c S x = stateHist xlo w0 c (S.erase u) x) ∧
    ∫ x, |stateHist xlo w0 c S x - stateHist xlo w0 c (S.erase u) x| ∂volume = arcLen c u / (total c : ℝ) := by
  sorry

/-! ### Lem-Arc (i) on `P` -/

/-- **Lem-Arc (i) on `P`.** Step `t < H` merges the least-count cherry `u` of `θ_t` (RoundsOnPath's `stepLen_merge`),
changes the histogram only on the cell of `u`, and has `L1` length `∫ |f_t - f_{t+1}| = |#(uL) - #(uR)| / n'`. -/
theorem step_book (hw : ∀ i, 0 < w0 i) (hc : AtDepth D c) (next : Finset Label → Finset Label)
    (hnext : ∀ T, BackFrom (internalSet cap c D) c T → T.Nonempty → BackStep c T (next T)) (hroot : next ∅ = ∅)
    (t : ℕ) (ht : t < (internalSet cap c D).card) :
    ∃ u, IsCherry (next^[t] (internalSet cap c D)) u ∧
      next^[t + 1] (internalSet cap c D) = (next^[t] (internalSet cap c D)).erase u ∧
      (∀ x, x ∉ bookCell xlo w0 u →
        pathHist xlo w0 D cap c next t x = pathHist xlo w0 D cap c next (t + 1) x) ∧
      stepL1 xlo w0 D cap c next t =
        |(mass c (false :: u) : ℝ) - (mass c (true :: u) : ℝ)| / (total c : ℝ) := by
  sorry

/-- **The `L1` step length is RoundsOnPath's `stepLen`, at every step**: `|#(uL) - #(uR)|/n'` for the cherry merged
at step `t < H`, and `0 = 0` past the root (`θ_t = θ_{t+1} = ∅`). -/
theorem stepL1_eq_stepLen (hw : ∀ i, 0 < w0 i) (hc : AtDepth D c) (next : Finset Label → Finset Label)
    (hnext : ∀ T, BackFrom (internalSet cap c D) c T → T.Nonempty → BackStep c T (next T)) (hroot : next ∅ = ∅)
    (t : ℕ) : stepL1 xlo w0 D cap c next t = stepLen D cap c next t := by
  sorry

/-! ### Every `f_t` is a density -/

/-- **The leaves of every state of `P` hold all `n'` points**: each merge keeps the leaf counts' sum
(`sum_leaves_merge`, `#(u) = #(u0) + #(u1)`), and at the root the one leaf holds `n'` (`mass_root`). -/
theorem sum_mass_path (hc : AtDepth D c) (next : Finset Label → Finset Label)
    (hnext : ∀ T, BackFrom (internalSet cap c D) c T → T.Nonempty → BackStep c T (next T)) (hroot : next ∅ = ∅)
    (t : ℕ) : ∑ l ∈ leavesOf (next^[t] (internalSet cap c D)), mass c l = total c := by
  sorry

/-- `f_t` is measurable (CellIntegral's `measurable_hist`). -/
theorem measurable_pathHist (next : Finset Label → Finset Label) (t : ℕ) :
    Measurable (pathHist xlo w0 D cap c next t) := by
  sorry

/-- `f_t` is integrable (CellIntegral's `integrable_hist`). -/
theorem integrable_pathHist (next : Finset Label → Finset Label) (t : ℕ) :
    Integrable (pathHist xlo w0 D cap c next t) volume := by
  sorry

/-- **Every `f_t` integrates to one** (CellIntegral's `integral_hist_eq_one`, with `sum_mass_path`), for a nonempty
sample. -/
theorem integral_pathHist (hw : ∀ i, 0 < w0 i) (hc : AtDepth D c) (hn : 0 < total c)
    (next : Finset Label → Finset Label)
    (hnext : ∀ T, BackFrom (internalSet cap c D) c T → T.Nonempty → BackStep c T (next T)) (hroot : next ∅ = ∅)
    (t : ℕ) : ∫ x, pathHist xlo w0 D cap c next t x ∂volume = 1 := by
  sorry

/-! ### Lem-Arc (iv): scores are lower bounds -/

/-- **Lem-Arc (iv), every finite class.** For every state `θ_t`, every finite nonempty class `C` of measurable sets and
every validation set function `e` (`μ_{φn}`): `err(t) >= 2 (Δ_t(C) - Δ(C))`, with
`Δ_t(C) = max_{A ∈ C} |∫_A f_t - μ_{φn}(A)|` and `Δ(C) = max_{A ∈ C} |μ_{φn}(A) - μ(A)|`. `f_t` and `f` integrate to
one, so Scheffé's bound gives `2 |∫_A f_t - μ(A)| <= err(t)` (OracleDensity's `abs_setIntegral_le_half`), and
CertifiedSearch's `score_lower_sup` adds the deviation. -/
theorem score_le_err (hw : ∀ i, 0 < w0 i) (hc : AtDepth D c) (hn : 0 < total c)
    (next : Finset Label → Finset Label)
    (hnext : ∀ T, BackFrom (internalSet cap c D) c T → T.Nonempty → BackStep c T (next T)) (hroot : next ∅ = ∅)
    (f : (Fin d → ℝ) → ℝ) (hf : Integrable f volume) (hf1 : ∫ x, f x ∂volume = 1) (t : ℕ)
    (C : Finset (Set (Fin d → ℝ))) (hC : C.Nonempty) (hmeas : ∀ A ∈ C, MeasurableSet A)
    (e : Set (Fin d → ℝ) → ℝ) :
    2 * (supGap C hC (fun A => ∫ x in A, pathHist xlo w0 D cap c next t x ∂volume) e -
      supGap C hC e (fun A => ∫ x in A, f x ∂volume)) ≤ pathErr xlo w0 D cap c next f t := by
  sorry

/-! ### Lem-Arc as written -/

/-- **Lem-Arc (The path in `L_1`), as written**, on the backtrack path `P` under (T)
(`next`), with `f_t` the book's histogram of `θ_t` on `ℝ^d`, `err(t) = ∫ |f_t - f|` for a density `f`, and
`arc(t, t') = Σ_{t <= i < t'} ∫ |f_i - f_{i+1}|`:
- (i) a step `t < H` merging the cherry `u` (children holding `#(uL)`, `#(uR)` points) changes the histogram only on the
  cherry, and `∫ |f_t - f_{t+1}| = |#(uL) - #(uR)| / n'`; so this `L1` length is RoundsOnPath's `stepLen` at every step;
- (ii) `|err(t) - err(t')| <= arc(t, t')` for `t <= t'`, and `arc(0, H) <= D`;
- (iii) if `t` lies between `s` and `s'`, `err(t) >= (err(s) + err(s') - arc(s, s')) / 2`;
- (iv) for every state `θ_t` and every finite nonempty class `C` of measurable sets, `err(t) >= 2 (Δ_t(C) - Δ(C))`;
  and on the Yatracos class `A_P` of the states of `P` (OracleDensity's `dev`), `Δ_k(A_P) <= err(k) / 2 + Δ(A_P)`. -/
theorem lem_arc_book (hw : ∀ i, 0 < w0 i) (hc : AtDepth D c) (hn : 0 < total c)
    (next : Finset Label → Finset Label)
    (hnext : ∀ T, BackFrom (internalSet cap c D) c T → T.Nonempty → BackStep c T (next T)) (hroot : next ∅ = ∅)
    (f : (Fin d → ℝ) → ℝ) (hf : Integrable f volume) (hf1 : ∫ x, f x ∂volume = 1) :
    -- (i)
    ((∀ t < (internalSet cap c D).card, ∃ u, IsCherry (next^[t] (internalSet cap c D)) u ∧
        next^[t + 1] (internalSet cap c D) = (next^[t] (internalSet cap c D)).erase u ∧
        (∀ x, x ∉ bookCell xlo w0 u →
          pathHist xlo w0 D cap c next t x = pathHist xlo w0 D cap c next (t + 1) x) ∧
        stepL1 xlo w0 D cap c next t =
          |(mass c (false :: u) : ℝ) - (mass c (true :: u) : ℝ)| / (total c : ℝ)) ∧
      ∀ t, stepL1 xlo w0 D cap c next t = stepLen D cap c next t) ∧
    -- (ii)
    ((∀ t t', t ≤ t' →
        |pathErr xlo w0 D cap c next f t - pathErr xlo w0 D cap c next f t'| ≤
          arc (stepL1 xlo w0 D cap c next) t t') ∧
      arc (stepL1 xlo w0 D cap c next) 0 (internalSet cap c D).card ≤ D) ∧
    -- (iii)
    (∀ s t s', s ≤ t → t ≤ s' →
      (pathErr xlo w0 D cap c next f s + pathErr xlo w0 D cap c next f s' -
        arc (stepL1 xlo w0 D cap c next) s s') / 2 ≤ pathErr xlo w0 D cap c next f t) ∧
    -- (iv), every finite nonempty class of measurable sets
    (∀ (t : ℕ) (C : Finset (Set (Fin d → ℝ))) (hC : C.Nonempty), (∀ A ∈ C, MeasurableSet A) →
      ∀ e : Set (Fin d → ℝ) → ℝ,
        2 * (supGap C hC (fun A => ∫ x in A, pathHist xlo w0 D cap c next t x ∂volume) e -
          supGap C hC e (fun A => ∫ x in A, f x ∂volume)) ≤ pathErr xlo w0 D cap c next f t) ∧
    -- (iv), on the Yatracos class `A_P` of the states of `P`
    (∀ (e : Set (Fin d → ℝ) → ℝ) (k : Fin ((internalSet cap c D).card + 1)),
      dev (fun j : Fin ((internalSet cap c D).card + 1) => pathHist xlo w0 D cap c next j) e volume
          (pathHist xlo w0 D cap c next k) ≤
        (1 / 2) * pathErr xlo w0 D cap c next f k +
          dev (fun j : Fin ((internalSet cap c D).card + 1) => pathHist xlo w0 D cap c next j) e volume f) := by
  sorry

/-- **Lem-Arc (iv) for every class, pointwise.** For every state `θ_t` of `P` and every measurable set `A`,
`2 |∫_A f_t - ∫_A f| <= err(t)` (OracleDensity's `abs_setIntegral_le_half` on `f_t - f`, which integrates to `0`). So
for any class `C` of measurable sets, finite or not (boxes included), and any set function `e`,
`|∫_A f_t - e(A)| <= err(t)/2 + |e(A) - ∫_A f|` for each `A ∈ C`: the book's 'every class' is one supremum step
away. -/
theorem arc_pointwise (hw : ∀ i, 0 < w0 i) (hc : AtDepth D c) (hn : 0 < total c)
    (next : Finset Label → Finset Label)
    (hnext : ∀ T, BackFrom (internalSet cap c D) c T → T.Nonempty → BackStep c T (next T)) (hroot : next ∅ = ∅)
    (f : (Fin d → ℝ) → ℝ) (hf : Integrable f volume) (hf1 : ∫ x, f x ∂volume = 1) (t : ℕ)
    {A : Set (Fin d → ℝ)} (hA : MeasurableSet A) :
    2 * |(∫ x in A, pathHist xlo w0 D cap c next t x ∂volume) - ∫ x in A, f x ∂volume| ≤
      pathErr xlo w0 D cap c next f t := by
  sorry

end ProveDog.DecisionTheory.L1MDE.ArcLemma
