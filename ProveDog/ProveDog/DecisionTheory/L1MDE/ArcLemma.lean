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
public import ProveDog.ProveDog.DecisionTheory.L1MDE.RoundsOnPath
public import ProveDog.ProveDog.DecisionTheory.L1MDE.RoundsLemma
public import ProveDog.ProveDog.DecisionTheory.L1MDE.CertifiedSearch
public import ProveDog.ProveDog.DecisionTheory.MinDistance.OracleDensity
public import ProveDog.ProveDog.DecisionTheory.L1MDE.ArcPath
public import ProveDog.ProveDog.DecisionTheory.L1MDE.Exact
public import ProveDog.ProveDog.DecisionTheory.L1MDE.Backtrack
public import ProveDog.ProveDog.RegularPaving.CellIntegral
public import ProveDog.ProveDog.RegularPaving.Locate
public import ProveDog.ProveDog.RegularPaving.Aspect
public import ProveDog.ProveDog.RegularPaving.ThresholdPaving
public import ProveDog.ProveDog.RegularPaving.CountMap
public import ProveDog.ProveDog.RegularPaving.Labels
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
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Lem-Arc on the book's histograms: the proofs (the proof layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.ArcLemma. Of the three layers (definitions, statements, proofs), this is the proof layer. The definitions
(`dens`, `stateHist`, `pathHist`, `stepL1`, `pathErr`) live in the Defs layer,
`ProveDogDefs.ProveDog.DecisionTheory.L1MDE.ArcLemma`, and each theorem below is stated, with the same name, the same
statement and an unproved body, in the Statements layer, `ProveDogStatements.ProveDog.DecisionTheory.L1MDE.ArcLemma`,
which this module never imports. It imports the Statements layer's Defs layers (ArcLemma's own, RoundsOnPath's,
CertifiedSearch's, OracleDensity's, ArcPath's, Exact's, CellIntegral's, Locate's, Aspect's, ThresholdPaving's,
CountMap's and Labels'); the proof modules of every module the source imported, at their release homes: RoundsOnPath
(`stepLen_merge`, `arc_stepLen_le`) and RoundsLemma (`path_card_iterate`), both ported in parallel and cited by their
frozen Statements names; CertifiedSearch (`cherry_step`, `err_lipschitz`, `err_between`, `score_lower_sup`);
OracleDensity (`abs_setIntegral_le_half`, `err_triangle`, `dev_le_half_err`); ArcPath and Aspect (definitions only:
`arcLen`, `splitAxis`); Exact (`back_inv`); Backtrack (`backT_from`; no Defs layer); CellIntegral (`integral_hist`,
`measurable_hist`, `integrable_hist`, `integral_hist_eq_one`, `volume_bookCell`, `volume_bookCell_pos`,
`disjoint_bookCell`); Locate (`mem_bookCell_true`, `mem_bookCell_false`, `mem_bookCell_of_cons`); ThresholdPaving
(`mem_leavesOf`, `mem_internalSet_iff`, `mass_root`, `mass_le_mass_truncate`, `truncate_length_cons`,
`ancClosed_erase_cherry`); CountMap (`mass_children`) and Labels (`truncate_length`, `truncate_of_le`, for two
helpers), all cited, never re-proved; the Statements layer's Mathlib files and three tactic files (`field_simp`,
`linarith`, `ring`).

DIFFERENCES FROM THE BOOK, STATED PLAINLY (the v4.32 module's list, kept unchanged):
1. (iv) is stated for FINITE nonempty classes of measurable sets (`Δ_t(C)` and `Δ(C)` are CertifiedSearch's `supGap`,
   a maximum), and for `A_P` through OracleDensity's `dev`; `arc_pointwise` gives the pointwise Scheffé clause for every
   measurable set, so (iv) holds for every class one supremum step away. `Δ(C)` is written
   `max_{A ∈ C} |μ_{φn}(A) - μ(A)|`, the book's `|μ(A) - μ_{φn}(A)|` up to the symmetry of `|·|`.
2. `f` is any integrable function with `∫ f = 1` (nonnegativity is not used), and `μ_{φn}` any set function `e`.
   `n' = total c > 0` (`hn`) is a premise of `lem_arc_book`; only (iv) uses it. In (i) `n' > 0` is derived
   (`total_pos_of_internal`).
3. The book's arc length of a step is its `L1` distance (`stepL1`), proved equal to RoundsOnPath's `stepLen`
   (`|#(uL) - #(uR)|/n'`), and (ii)'s bound `arc(0, H) <= D` is RoundsOnPath's `arc_stepLen_le` transported.
4. (ii)'s Lipschitz claim is for `t <= t'` (the book's `arc(t, t')` sums over `t <= i < t'`).
5. "`b = 0` for a lone child" needs no case: an empty child is a leaf of count `0`.
6. Setting, not extra hypotheses: `d >= 1` (`NeZero d`), positive root widths (`hw`), the count map at the finest depth
   (`AtDepth D c`), (T) (`next`, `hnext`, `hroot`). Neither (G) nor `cap >= 1` is needed.

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module
`ProveDog/ProveDog/DecisionTheory/L1MDE/ArcLemma.lean` (namespace `ProveDog.DecisionTheory.L1MDE.ArcLemma`, unchanged),
with `IasCert.L1MDE.Labels`, `IasCert.L1MDE.CountMap`, `IasCert.L1MDE.ThresholdPaving`, `IasCert.L1MDE.Exact`,
`IasCert.L1MDE.Backtrack`, `IasCert.L1MDE.CertifiedSearch`, `IasCert.L1MDE.OracleDensity` and
`ProveDog.L1MDE.ArcPath` read as the release's `ProveDog.RegularPaving.Labels`, `ProveDog.RegularPaving.CountMap`,
`ProveDog.RegularPaving.ThresholdPaving`, `ProveDog.DecisionTheory.L1MDE.Exact`,
`ProveDog.DecisionTheory.L1MDE.Backtrack`, `ProveDog.DecisionTheory.L1MDE.CertifiedSearch`,
`ProveDog.DecisionTheory.MinDistance.OracleDensity` and `ProveDog.DecisionTheory.L1MDE.ArcPath`. The source's five
definitions are in the Defs layer; this module defines nothing. The statements are unchanged and in the Statements
layer's order. Every hypothesis is the statement's own. Where a proof departs from the source's:
- OPEN: the Statements' exact `open` lines are kept, and further selective `open` lines name the cited theorems (the
  source opened them with its definitions) at their release namespaces; `IsCherry` and `ancClosed_erase_cherry`, the
  source's Exact names, are ThresholdPaving's.
- `sum_leaves_merge`: the closing `abel` becomes the private helper `arcLemma_add_aux` (a rewrite chain on `add_comm`
  and `add_assoc`, `ac_rfl` second), so no `Mathlib.Tactic.Abel` import; the source's `right` becomes
  `refine Or.inr ?_`.
- Private helpers, never in Defs, each `first | <the source's step> | <a direct proof>`, each alternative closing its
  goal on its own (the source's Mathlib names below are confirmed only at the v4.32 Mathlib, 81a5d257, or used by no
  green release module bare):
  - `arcLemma_add_sum_erase` (`Finset.add_sum_erase`, against `Finset.sum_insert` with `Finset.insert_erase`;
    `sum_leaves_merge`);
  - `arcLemma_notMem_erase` (`Finset.notMem_erase`, against `Finset.mem_erase`; `sum_leaves_merge`);
  - `arcLemma_sum_singleton` (`Finset.sum_singleton`, against `simp`; `sum_mass_path` and the next helper);
  - `arcLemma_sum_pair` (`Finset.sum_pair`, against `Finset.sum_insert` with `arcLemma_sum_singleton`; `merge_step`);
  - `arcLemma_empty_or_nonempty` (`Finset.eq_empty_or_nonempty`, against `by_cases` on `Finset.Nonempty`, as the green
    Backtrack; `stepL1_eq_stepLen`, `sum_mass_path`);
  - `arcLemma_truncate_zero_aux` (`truncate 0 l = []`: the source's `simp [truncate]`, against Labels'
    `truncate_length`; copied from the green ThresholdPaving's helper; `total_pos_of_internal`);
  - `arcLemma_integral_congr_aux` (the source's `congr 1` / `funext` step on an integral, against `congrArg` of
    `funext`; `err_step`, `merge_step`, `stepL1_eq_stepLen`);
  - `arcLemma_integrable_sub_aux` (`Integrable.sub`, against `Integrable.fun_sub` and `Integrable.sub'`) and
    `arcLemma_setIntegral_sub_aux` (`integral_sub` on `Integrable.integrableOn`, against `Integrable.restrict`), as the
    green OracleDensity's helpers (`score_le_err`, `arc_pointwise`).
- `merge_step`'s `habs`: the source's `simp only [hist, Finset.sum_pair hft, ...]` becomes one `have` (`hR`, the
  histogram on the cherry's two halves as two indicators, by `arcLemma_sum_pair`) and a `simp only` on the indicator
  lemmas alone; `hft` (`simp`, against `cases`); `hnf` / `hnt` (`simp [truncate] at h2`, against Labels'
  `truncate_of_le` and `cases`); `hvb` (`List.length_cons`, `pow_succ`, `div_div`, against `pow_succ` and `ring`);
  `hdb` (`field_simp`, `field_simp` with `ring`, against `ring`, which inverts the product); `hcover` keeps `not_le`
  (as the green Locate).
- `sum_leaves_merge`: `simp only [truncate_length_cons] at hw` (against `rw`), `simp at hl` on the lengths (against
  `omega`) and `hft'` (`simp`, against `cases`) in `first`.
- `stepL1_eq_stepLen`: `hs` (`Finset.empty_sdiff`, against `Finset.sdiff_empty`); the zero integral
  (`integral_zero _ _`, against `integral_zero` and `simp`).
- `sum_mass_path`: `hL0` (`if_neg`, against `simp`).
- The source's thirteen `#print axioms` lines are after `end`, fully qualified, in the Statements' order.
- Every other step is the source's own, read against the release modules' frozen signatures.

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

open ProveDog.RegularPaving.Labels (truncate_length truncate_of_le)
open ProveDog.RegularPaving.CountMap (mass_children)
open ProveDog.RegularPaving.ThresholdPaving (mem_leavesOf mem_internalSet_iff mass_root mass_le_mass_truncate
  truncate_length_cons ancClosed_erase_cherry)
open ProveDog.DecisionTheory.L1MDE.Exact (back_inv)
open ProveDog.DecisionTheory.L1MDE.Backtrack (backT_from)
open ProveDog.DecisionTheory.L1MDE.CertifiedSearch (cherry_step err_lipschitz err_between score_lower_sup)
open ProveDog.DecisionTheory.MinDistance.OracleDensity (abs_setIntegral_le_half err_triangle dev_le_half_err)
open ProveDog.DecisionTheory.L1MDE.RoundsLemma (path_card_iterate)
open ProveDog.DecisionTheory.L1MDE.RoundsOnPath (stepLen_merge arc_stepLen_le)
open ProveDog.RegularPaving.CellIntegral (integral_hist measurable_hist integrable_hist integral_hist_eq_one
  volume_bookCell volume_bookCell_pos disjoint_bookCell)
open ProveDog.RegularPaving.Locate (mem_bookCell_true mem_bookCell_false mem_bookCell_of_cons)

variable {d : ℕ} [NeZero d]

/-! ### Helpers (private to this proof module) -/

/-- `a + (b + R) + c = c + R + (a + b)` in an additive commutative monoid (the source's closing `abel`). -/
private theorem arcLemma_add_aux {M : Type*} [AddCommMonoid M] (a b c R : M) :
    a + (b + R) + c = c + R + (a + b) := by
  first
  | (rw [add_comm (a + (b + R)) c, add_comm b R, ← add_assoc a R b, add_comm a R, add_assoc R a b,
      ← add_assoc c R (a + b)]; done)
  | ac_rfl

/-- `g a + Σ_{s \ a} g = Σ_s g` for `a ∈ s` (the source's `Finset.add_sum_erase`). -/
private theorem arcLemma_add_sum_erase {M : Type*} [AddCommMonoid M] (s : Finset Label) (g : Label → M)
    {a : Label} (h : a ∈ s) : g a + ∑ x ∈ s.erase a, g x = ∑ x ∈ s, g x := by
  first
  | exact Finset.add_sum_erase s g h
  | (have e : ∑ x ∈ insert a (s.erase a), g x = g a + ∑ x ∈ s.erase a, g x :=
       Finset.sum_insert (fun hh => (Finset.mem_erase.1 hh).1 rfl)
     rw [← e, Finset.insert_erase h])

/-- `u ∉ S.erase u` (the source's `Finset.notMem_erase`). -/
private theorem arcLemma_notMem_erase (u : Label) (S : Finset Label) : u ∉ S.erase u := by
  first
  | exact Finset.notMem_erase u S
  | exact fun h => (Finset.mem_erase.1 h).1 rfl

/-- A sum over one label (the source's `Finset.sum_singleton`). -/
private theorem arcLemma_sum_singleton {M : Type*} [AddCommMonoid M] (g : Label → M) (a : Label) :
    ∑ l ∈ ({a} : Finset Label), g l = g a := by
  first
  | exact Finset.sum_singleton g a
  | (simp; done)

/-- A sum over two distinct labels (the source's `Finset.sum_pair`). -/
private theorem arcLemma_sum_pair {M : Type*} [AddCommMonoid M] (g : Label → M) {a b : Label} (h : a ≠ b) :
    ∑ l ∈ ({a, b} : Finset Label), g l = g a + g b := by
  first
  | exact Finset.sum_pair h
  | (have e : ∑ l ∈ insert a ({b} : Finset Label), g l = g a + ∑ l ∈ ({b} : Finset Label), g l :=
       Finset.sum_insert (fun hb => h (Finset.mem_singleton.1 hb))
     rw [e, arcLemma_sum_singleton g b])

/-- A split set is empty or nonempty (the source's `Finset.eq_empty_or_nonempty`). -/
private theorem arcLemma_empty_or_nonempty (T : Finset Label) : T = ∅ ∨ T.Nonempty := by
  first
  | exact T.eq_empty_or_nonempty
  | (by_cases hne : T.Nonempty
     · exact Or.inr hne
     · exact Or.inl (Finset.ext fun x => ⟨fun hx => (hne ⟨x, hx⟩).elim, fun hx => absurd hx (Finset.notMem_empty x)⟩))

/-- The depth-`0` ancestor of every label is the root (the source's inline `simp [truncate]` step; the green
ThresholdPaving's helper). -/
private theorem arcLemma_truncate_zero_aux (l : Label) : truncate 0 l = [] := by
  first
  | (simp [truncate]; done)
  | (rcases hT : truncate 0 l with _ | ⟨b, t⟩
     · first | rfl | exact hT
     · have h := truncate_length 0 l
       rw [hT] at h
       have h' : t.length + 1 = min 0 l.length := h
       exfalso
       omega)

/-- Integrands equal everywhere have equal integrals (the source's `congr 1` / `funext` step). -/
private theorem arcLemma_integral_congr_aux {α : Type*} [MeasurableSpace α] {μ : Measure α} {F G : α → ℝ}
    (h : ∀ x, F x = G x) : ∫ x, F x ∂μ = ∫ x, G x ∂μ := by
  first
  | (congr 1
     funext x
     exact h x)
  | exact congrArg (fun H : α → ℝ => ∫ x, H x ∂μ) (funext h)

/-- The difference of two integrable functions is integrable (the source's `Integrable.sub`). -/
private theorem arcLemma_integrable_sub_aux {α : Type*} [MeasurableSpace α] {μ : Measure α} {g k : α → ℝ}
    (hg : Integrable g μ) (hk : Integrable k μ) : Integrable (fun x => g x - k x) μ := by
  first
  | exact hg.sub hk
  | exact hg.fun_sub hk
  | exact hg.sub' hk

/-- `∫_B (g - k) = ∫_B g - ∫_B k` for integrable `g` and `k` (the source's `integral_sub` on `integrableOn`). -/
private theorem arcLemma_setIntegral_sub_aux {α : Type*} [MeasurableSpace α] {μ : Measure α} {g k : α → ℝ}
    (hg : Integrable g μ) (hk : Integrable k μ) (B : Set α) :
    ∫ x in B, (g x - k x) ∂μ = ∫ x in B, g x ∂μ - ∫ x in B, k x ∂μ := by
  first
  | exact integral_sub hg.integrableOn hk.integrableOn
  | exact integral_sub hg.restrict hk.restrict

/-! ### Merging one cherry: the leaves -/

/-- **Merging a cherry changes only its leaves.** For an ancestor-closed split set `S` and a cherry `u` of `S`, the
leaves of `S \ {u}` are those of `S` with the two children `u0`, `u1` traded for `u`:
`Σ_{L(S)} g + g u = Σ_{L(S \ u)} g + (g (u0) + g (u1))`, for every `g` into an additive commutative monoid. -/
theorem sum_leaves_merge {M : Type*} [AddCommMonoid M] {S : Finset Label} (hI : AncClosed (· ∈ S)) {u : Label}
    (hu : IsCherry S u) (g : Label → M) :
    ∑ l ∈ leavesOf S, g l + g u = ∑ l ∈ leavesOf (S.erase u), g l + (g (false :: u) + g (true :: u)) := by
  have hI' : AncClosed (· ∈ S.erase u) := ancClosed_erase_cherry hI hu
  have hfS : (false :: u) ∈ leavesOf S := (mem_leavesOf hI).2 ⟨hu.2.1, Or.inr hu.1⟩
  have htS : (true :: u) ∈ leavesOf S := (mem_leavesOf hI).2 ⟨hu.2.2, Or.inr hu.1⟩
  have huS : u ∉ leavesOf S := fun h => ((mem_leavesOf hI).1 h).1 hu.1
  -- `u` is a leaf after the merge (as in Exact's `back_step_is_seb`)
  have huS' : u ∈ leavesOf (S.erase u) := by
    rw [mem_leavesOf hI']
    refine ⟨arcLemma_notMem_erase u S, ?_⟩
    cases u with
    | nil => exact Or.inl rfl
    | cons b w =>
      refine Or.inr ?_
      have hwS : w ∈ S := by
        have h1 := hI w.length (b :: w) hu.1
        first
        | (simp only [truncate_length_cons] at h1; exact h1)
        | (rw [truncate_length_cons] at h1; exact h1)
      show w ∈ S.erase (b :: w)
      refine Finset.mem_erase.2 ⟨fun h => ?_, hwS⟩
      have hl := congrArg List.length h
      first
      | (simp at hl; done)
      | (have hl' : w.length = w.length + 1 := hl
         omega)
  -- the children of `u` are not leaves after the merge: their parent `u` is no longer split
  have hchild' : ∀ b : Bool, (b :: u) ∉ leavesOf (S.erase u) := by
    intro b h
    rcases ((mem_leavesOf hI').1 h).2 with h0 | hp
    · exact List.cons_ne_nil b u h0
    · have hp' : u ∈ S.erase u := hp
      exact arcLemma_notMem_erase u S hp'
  -- every other leaf after the merge was a leaf before
  have hA : ∀ l, l ∈ leavesOf (S.erase u) → l ≠ u → l ∈ leavesOf S := by
    intro l hl hlu
    obtain ⟨hl1, hl2⟩ := (mem_leavesOf hI').1 hl
    refine (mem_leavesOf hI).2 ⟨fun h => hl1 (Finset.mem_erase.2 ⟨hlu, h⟩), ?_⟩
    rcases hl2 with h0 | hp
    · exact Or.inl h0
    · have hp' : parent l ∈ S.erase u := hp
      exact Or.inr (Finset.mem_of_mem_erase hp')
  -- every leaf before, other than the two children, is a leaf after
  have hB : ∀ l, l ∈ leavesOf S → l ≠ false :: u → l ≠ true :: u → l ∈ leavesOf (S.erase u) := by
    intro l hl hlf hlt
    obtain ⟨hl1, hl2⟩ := (mem_leavesOf hI).1 hl
    refine (mem_leavesOf hI').2 ⟨fun h => hl1 (Finset.mem_of_mem_erase (show l ∈ S.erase u from h)), ?_⟩
    cases l with
    | nil => exact Or.inl rfl
    | cons b w =>
      rcases hl2 with h0 | hp
      · exact absurd h0 (List.cons_ne_nil b w)
      · refine Or.inr ?_
        have hwS : w ∈ S := hp
        have hwu : w ≠ u := by
          intro e
          rw [e] at hlf hlt
          cases b
          · exact hlf rfl
          · exact hlt rfl
        exact Finset.mem_erase.2 ⟨hwu, hwS⟩
  have hft' : (true :: u) ≠ (false :: u) := by
    first
    | (simp; done)
    | (intro h; cases h)
  have htS' : (true :: u) ∈ (leavesOf S).erase (false :: u) := Finset.mem_erase.2 ⟨hft', htS⟩
  have hR : (leavesOf (S.erase u)).erase u = ((leavesOf S).erase (false :: u)).erase (true :: u) := by
    ext l
    simp only [Finset.mem_erase]
    constructor
    · rintro ⟨hlu, hl⟩
      exact ⟨fun e => hchild' true (by rw [← e]; exact hl), fun e => hchild' false (by rw [← e]; exact hl),
        hA l hl hlu⟩
    · rintro ⟨hlt, hlf, hl⟩
      exact ⟨fun e => huS (by rw [← e]; exact hl), hB l hl hlf hlt⟩
  rw [← arcLemma_add_sum_erase (leavesOf S) g hfS, ← arcLemma_add_sum_erase _ g htS',
    ← arcLemma_add_sum_erase (leavesOf (S.erase u)) g huS', hR]
  exact arcLemma_add_aux _ _ _ _

/-- **The `L1` triangle inequality for errors**: `|∫ |F - f| - ∫ |G - f|| <= ∫ |F - G|` (OracleDensity's
`err_triangle`, both ways, on the two-candidate family `cond b F G`). -/
theorem err_step {α : Type*} [MeasurableSpace α] {μ : Measure α} (F G f : α → ℝ) (hF : Integrable F μ)
    (hG : Integrable G μ) (hf : Integrable f μ) :
    |∫ x, |F x - f x| ∂μ - ∫ x, |G x - f x| ∂μ| ≤ ∫ x, |F x - G x| ∂μ := by
  have hp : ∀ b : Bool, Integrable (cond b F G) μ := by
    intro b
    cases b
    · exact hG
    · exact hF
  have h1 : ∫ x, |F x - f x| ∂μ ≤ ∫ x, |G x - f x| ∂μ + ∫ x, |F x - G x| ∂μ :=
    err_triangle (fun b : Bool => cond b F G) f hp hf true false
  have h2 : ∫ x, |G x - f x| ∂μ ≤ ∫ x, |F x - f x| ∂μ + ∫ x, |G x - F x| ∂μ :=
    err_triangle (fun b : Bool => cond b F G) f hp hf false true
  have h3 : ∫ x, |G x - F x| ∂μ = ∫ x, |F x - G x| ∂μ :=
    arcLemma_integral_congr_aux (fun x => abs_sub_comm (G x) (F x))
  rw [h3] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

variable {xlo w0 : Fin d → ℝ} {D cap : ℕ} {c : CountMap}

/-- A node of `I(s*)` holds more than `cap >= 0` points, so the sample is nonempty: `n' > 0`. -/
theorem total_pos_of_internal (hc : AtDepth D c) {u : Label} (h : u ∈ internalSet cap c D) : 0 < total c := by
  have hint := (mem_internalSet_iff hc).1 h
  have h1 := mass_le_mass_truncate hc 0 u
  have h2 : truncate 0 u = [] := arcLemma_truncate_zero_aux u
  rw [h2, mass_root] at h1
  have h3 : cap < mass c u := hint.1
  omega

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
  -- the pointwise difference lives on the three cells of the cherry (`sum_leaves_merge`)
  have hdiff : ∀ x, stateHist xlo w0 c S x - stateHist xlo w0 c (S.erase u) x =
      (bookCell xlo w0 (false :: u)).indicator (fun _ => dens xlo w0 c (false :: u)) x +
      (bookCell xlo w0 (true :: u)).indicator (fun _ => dens xlo w0 c (true :: u)) x -
      (bookCell xlo w0 u).indicator (fun _ => dens xlo w0 c u) x := by
    intro x
    have h : stateHist xlo w0 c S x + (bookCell xlo w0 u).indicator (fun _ => dens xlo w0 c u) x =
        stateHist xlo w0 c (S.erase u) x +
          ((bookCell xlo w0 (false :: u)).indicator (fun _ => dens xlo w0 c (false :: u)) x +
            (bookCell xlo w0 (true :: u)).indicator (fun _ => dens xlo w0 c (true :: u)) x) :=
      sum_leaves_merge hI hu (fun l => (bookCell xlo w0 l).indicator (fun _ => dens xlo w0 c l) x)
    linarith
  -- the cells of the two children are the halves of the cell of `u`
  have hft : (false :: u) ≠ (true :: u) := by
    first
    | (simp; done)
    | (intro h; cases h)
  have hsub : ∀ (b : Bool) (x : Fin d → ℝ), x ∈ bookCell xlo w0 (b :: u) → x ∈ bookCell xlo w0 u :=
    fun _ _ hx => mem_bookCell_of_cons hw hx
  have hcover : ∀ x, x ∈ bookCell xlo w0 u →
      x ∈ bookCell xlo w0 (false :: u) ∨ x ∈ bookCell xlo w0 (true :: u) := by
    intro x hx
    by_cases h : mid xlo w0 u ≤ x (splitAxis w0 u.length)
    · exact Or.inr (mem_bookCell_true hx h)
    · exact Or.inl (mem_bookCell_false hx (not_le.mp h))
  have hnf : ¬ AncOrSelf (false :: u) (true :: u) := by
    intro h
    have h2 : truncate (false :: u).length (true :: u) = false :: u := h.2
    first
    | (simp [truncate] at h2; done)
    | (have h3 : truncate (true :: u).length (true :: u) = false :: u := h2
       rw [truncate_of_le (p := true :: u) (Nat.le_refl _)] at h3
       cases h3)
  have hnt : ¬ AncOrSelf (true :: u) (false :: u) := by
    intro h
    have h2 : truncate (true :: u).length (false :: u) = true :: u := h.2
    first
    | (simp [truncate] at h2; done)
    | (have h3 : truncate (false :: u).length (false :: u) = true :: u := h2
       rw [truncate_of_le (p := false :: u) (Nat.le_refl _)] at h3
       cases h3)
  have hdisj : Disjoint (bookCell xlo w0 (false :: u)) (bookCell xlo w0 (true :: u)) :=
    disjoint_bookCell hw hnf hnt
  refine ⟨fun x hx => ?_, ?_⟩
  · -- off the cell of `u` nothing changes
    have hf : x ∉ bookCell xlo w0 (false :: u) := fun h => hx (hsub false x h)
    have ht : x ∉ bookCell xlo w0 (true :: u) := fun h => hx (hsub true x h)
    have h := hdiff x
    rw [Set.indicator_of_notMem hf, Set.indicator_of_notMem ht, Set.indicator_of_notMem hx] at h
    linarith
  · -- `|f_S - f_{S \ u}|` is the histogram on the two halves with values `|f(ub) - f(u)|`
    have habs : ∀ x, |stateHist xlo w0 c S x - stateHist xlo w0 c (S.erase u) x| =
        hist xlo w0 {false :: u, true :: u} (fun l => |dens xlo w0 c l - dens xlo w0 c u|) x := by
      intro x
      have hR : hist xlo w0 {false :: u, true :: u} (fun l => |dens xlo w0 c l - dens xlo w0 c u|) x =
          (bookCell xlo w0 (false :: u)).indicator (fun _ => |dens xlo w0 c (false :: u) - dens xlo w0 c u|) x +
          (bookCell xlo w0 (true :: u)).indicator (fun _ => |dens xlo w0 c (true :: u) - dens xlo w0 c u|) x :=
        arcLemma_sum_pair (fun l => (bookCell xlo w0 l).indicator (fun _ => |dens xlo w0 c l - dens xlo w0 c u|) x)
          hft
      rw [hdiff x, hR]
      by_cases hf : x ∈ bookCell xlo w0 (false :: u)
      · have ht : x ∉ bookCell xlo w0 (true :: u) := fun h => Set.disjoint_left.1 hdisj hf h
        have hxu : x ∈ bookCell xlo w0 u := hsub false x hf
        simp only [Set.indicator_of_mem hf, Set.indicator_of_notMem ht, Set.indicator_of_mem hxu, add_zero]
      · by_cases ht : x ∈ bookCell xlo w0 (true :: u)
        · have hxu : x ∈ bookCell xlo w0 u := hsub true x ht
          simp only [Set.indicator_of_notMem hf, Set.indicator_of_mem ht, Set.indicator_of_mem hxu, zero_add]
        · have hxu : x ∉ bookCell xlo w0 u := fun h => (hcover x h).elim hf ht
          simp only [Set.indicator_of_notMem hf, Set.indicator_of_notMem ht, Set.indicator_of_notMem hxu, add_zero,
            sub_self, abs_zero]
    -- the volumes and the values on the cherry
    have hv : 0 < (volume (bookCell xlo w0 u)).toReal := volume_bookCell_pos hw u
    have hv0 : (volume (bookCell xlo w0 u)).toReal ≠ 0 := ne_of_gt hv
    have hnR : (0 : ℝ) < (total c : ℝ) := Nat.cast_pos.2 hn
    have hn0 : (total c : ℝ) ≠ 0 := ne_of_gt hnR
    have hvb : ∀ b : Bool,
        (volume (bookCell xlo w0 (b :: u))).toReal = (volume (bookCell xlo w0 u)).toReal / 2 := by
      intro b
      rw [volume_bookCell hw, volume_bookCell hw]
      first
      | (rw [List.length_cons, pow_succ, div_div]; done)
      | (rw [List.length_cons, pow_succ]; ring; done)
    have hdb : ∀ b : Bool, dens xlo w0 c (b :: u) =
        2 * (mass c (b :: u) : ℝ) / ((total c : ℝ) * (volume (bookCell xlo w0 u)).toReal) := by
      intro b
      unfold dens
      rw [hvb b]
      first
      | (field_simp; done)
      | (field_simp; ring; done)
      | (ring; done)
    have hm : (mass c u : ℝ) = (mass c (false :: u) : ℝ) + (mass c (true :: u) : ℝ) := by
      exact_mod_cast mass_children hc hD
    have hdu : dens xlo w0 c u = ((mass c (false :: u) : ℝ) + (mass c (true :: u) : ℝ)) /
        ((total c : ℝ) * (volume (bookCell xlo w0 u)).toReal) := by
      unfold dens
      rw [hm]
    calc ∫ x, |stateHist xlo w0 c S x - stateHist xlo w0 c (S.erase u) x| ∂volume
        = ∫ x, hist xlo w0 {false :: u, true :: u} (fun l => |dens xlo w0 c l - dens xlo w0 c u|) x ∂volume :=
          arcLemma_integral_congr_aux habs
      _ = ∑ l ∈ ({false :: u, true :: u} : Finset Label),
            (volume (bookCell xlo w0 l)).toReal * |dens xlo w0 c l - dens xlo w0 c u| :=
          integral_hist _ _
      _ = (volume (bookCell xlo w0 (false :: u))).toReal * |dens xlo w0 c (false :: u) - dens xlo w0 c u| +
            (volume (bookCell xlo w0 (true :: u))).toReal * |dens xlo w0 c (true :: u) - dens xlo w0 c u| :=
          arcLemma_sum_pair (fun l => (volume (bookCell xlo w0 l)).toReal * |dens xlo w0 c l - dens xlo w0 c u|) hft
      _ = arcLen c u / (total c : ℝ) := by
          rw [hvb false, hvb true, hdb false, hdb true, hdu]
          exact cherry_step (mass c (false :: u) : ℝ) (mass c (true :: u) : ℝ) (total c : ℝ)
            (volume (bookCell xlo w0 u)).toReal hnR hv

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
  have hne : (next^[t] (internalSet cap c D)).Nonempty := by
    apply Finset.card_pos.1
    rw [path_card_iterate next hnext hroot t]
    omega
  obtain ⟨u, hu, -, he, -⟩ := stepLen_merge next hnext hroot hne
  have hb := back_inv hc (backT_from next hnext hroot t)
  have hmem : u ∈ internalSet cap c D := hb.2.1 hu.1
  have hD : u.length < D := ((mem_internalSet_iff hc).1 hmem).2
  have hM := merge_step (xlo := xlo) hw hc hb.1 hu hD (total_pos_of_internal hc hmem)
  refine ⟨u, hu, he, fun x hx => ?_, ?_⟩
  · show stateHist xlo w0 c (next^[t] (internalSet cap c D)) x =
      stateHist xlo w0 c (next^[t + 1] (internalSet cap c D)) x
    rw [he]
    exact hM.1 x hx
  · show ∫ x, |stateHist xlo w0 c (next^[t] (internalSet cap c D)) x -
      stateHist xlo w0 c (next^[t + 1] (internalSet cap c D)) x| ∂volume = _
    rw [he]
    exact hM.2

/-- **The `L1` step length is RoundsOnPath's `stepLen`, at every step**: `|#(uL) - #(uR)|/n'` for the cherry merged
at step `t < H`, and `0 = 0` past the root (`θ_t = θ_{t+1} = ∅`). -/
theorem stepL1_eq_stepLen (hw : ∀ i, 0 < w0 i) (hc : AtDepth D c) (next : Finset Label → Finset Label)
    (hnext : ∀ T, BackFrom (internalSet cap c D) c T → T.Nonempty → BackStep c T (next T)) (hroot : next ∅ = ∅)
    (t : ℕ) : stepL1 xlo w0 D cap c next t = stepLen D cap c next t := by
  rcases arcLemma_empty_or_nonempty (next^[t] (internalSet cap c D)) with h0 | hne
  · have h1 : next^[t + 1] (internalSet cap c D) = ∅ := by
      rw [Function.iterate_succ_apply', h0, hroot]
    have hs : stepLen D cap c next t = 0 := by
      unfold stepLen
      first
      | (rw [h0, Finset.empty_sdiff, Finset.sum_empty]; done)
      | (rw [h0, h1, Finset.sdiff_empty, Finset.sum_empty]; done)
    rw [hs]
    show ∫ x, |stateHist xlo w0 c (next^[t] (internalSet cap c D)) x -
      stateHist xlo w0 c (next^[t + 1] (internalSet cap c D)) x| ∂volume = 0
    rw [h0, h1]
    have hz : ∫ x, |stateHist xlo w0 c ∅ x - stateHist xlo w0 c ∅ x| ∂volume =
        ∫ _ : (Fin d → ℝ), (0 : ℝ) ∂volume :=
      arcLemma_integral_congr_aux (fun x => by simp only [sub_self, abs_zero])
    rw [hz]
    first
    | exact integral_zero _ _
    | exact integral_zero
    | (simp; done)
  · obtain ⟨u, hu, -, he, hlen⟩ := stepLen_merge next hnext hroot hne
    have hb := back_inv hc (backT_from next hnext hroot t)
    have hmem : u ∈ internalSet cap c D := hb.2.1 hu.1
    have hD : u.length < D := ((mem_internalSet_iff hc).1 hmem).2
    rw [hlen]
    show ∫ x, |stateHist xlo w0 c (next^[t] (internalSet cap c D)) x -
      stateHist xlo w0 c (next^[t + 1] (internalSet cap c D)) x| ∂volume = _
    rw [he]
    exact (merge_step (xlo := xlo) hw hc hb.1 hu hD (total_pos_of_internal hc hmem)).2

/-! ### Every `f_t` is a density -/

/-- **The leaves of every state of `P` hold all `n'` points**: each merge keeps the leaf counts' sum
(`sum_leaves_merge`, `#(u) = #(u0) + #(u1)`), and at the root the one leaf holds `n'` (`mass_root`). -/
theorem sum_mass_path (hc : AtDepth D c) (next : Finset Label → Finset Label)
    (hnext : ∀ T, BackFrom (internalSet cap c D) c T → T.Nonempty → BackStep c T (next T)) (hroot : next ∅ = ∅)
    (t : ℕ) : ∑ l ∈ leavesOf (next^[t] (internalSet cap c D)), mass c l = total c := by
  have hstep : ∀ s, ∑ l ∈ leavesOf (next^[s] (internalSet cap c D)), mass c l =
      ∑ l ∈ leavesOf (next^[s + 1] (internalSet cap c D)), mass c l := by
    intro s
    rcases arcLemma_empty_or_nonempty (next^[s] (internalSet cap c D)) with h0 | hne
    · have h1 : next^[s + 1] (internalSet cap c D) = ∅ := by
        rw [Function.iterate_succ_apply', h0, hroot]
      rw [h0, h1]
    · obtain ⟨u, hu, -, he, -⟩ := stepLen_merge next hnext hroot hne
      have hb := back_inv hc (backT_from next hnext hroot s)
      have hD : u.length < D := ((mem_internalSet_iff hc).1 (hb.2.1 hu.1)).2
      have h := sum_leaves_merge hb.1 hu (mass c)
      have hm := mass_children hc hD
      rw [he]
      omega
  have hL0 : leavesOf (∅ : Finset Label) = {[]} := by
    unfold leavesOf
    first
    | exact if_neg (Finset.notMem_empty _)
    | (simp; done)
  have hpast : ∀ s, (internalSet cap c D).card ≤ s →
      ∑ l ∈ leavesOf (next^[s] (internalSet cap c D)), mass c l = total c := by
    intro s hs
    have h0 : next^[s] (internalSet cap c D) = ∅ := by
      apply Finset.card_eq_zero.1
      rw [path_card_iterate next hnext hroot s]
      omega
    rw [h0, hL0, arcLemma_sum_singleton (mass c) [], mass_root]
  have key : ∀ k s, (internalSet cap c D).card ≤ s + k →
      ∑ l ∈ leavesOf (next^[s] (internalSet cap c D)), mass c l = total c := by
    intro k
    induction k with
    | zero =>
      intro s hs
      exact hpast s (by omega)
    | succ k ih =>
      intro s hs
      rw [hstep s]
      exact ih (s + 1) (by omega)
  exact key (internalSet cap c D).card t (by omega)

/-- `f_t` is measurable (CellIntegral's `measurable_hist`). -/
theorem measurable_pathHist (next : Finset Label → Finset Label) (t : ℕ) :
    Measurable (pathHist xlo w0 D cap c next t) := by
  show Measurable (hist xlo w0 (leavesOf (next^[t] (internalSet cap c D))) (dens xlo w0 c))
  exact measurable_hist _ _

/-- `f_t` is integrable (CellIntegral's `integrable_hist`). -/
theorem integrable_pathHist (next : Finset Label → Finset Label) (t : ℕ) :
    Integrable (pathHist xlo w0 D cap c next t) volume := by
  show Integrable (hist xlo w0 (leavesOf (next^[t] (internalSet cap c D))) (dens xlo w0 c)) volume
  exact integrable_hist _ _

/-- **Every `f_t` integrates to one** (CellIntegral's `integral_hist_eq_one`, with `sum_mass_path`), for a nonempty
sample. -/
theorem integral_pathHist (hw : ∀ i, 0 < w0 i) (hc : AtDepth D c) (hn : 0 < total c)
    (next : Finset Label → Finset Label)
    (hnext : ∀ T, BackFrom (internalSet cap c D) c T → T.Nonempty → BackStep c T (next T)) (hroot : next ∅ = ∅)
    (t : ℕ) : ∫ x, pathHist xlo w0 D cap c next t x ∂volume = 1 := by
  show ∫ x, hist xlo w0 (leavesOf (next^[t] (internalSet cap c D))) (dens xlo w0 c) x ∂volume = 1
  exact integral_hist_eq_one hw (leavesOf (next^[t] (internalSet cap c D))) (mass c) hn
    (sum_mass_path hc next hnext hroot t)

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
  refine score_lower_sup C hC (fun A => ∫ x in A, pathHist xlo w0 D cap c next t x ∂volume) e
    (fun A => ∫ x in A, f x ∂volume) (pathErr xlo w0 D cap c next f t) (fun A hA => ?_)
  have hF : Integrable (pathHist xlo w0 D cap c next t) volume := integrable_pathHist next t
  have hg : Integrable (fun x => pathHist xlo w0 D cap c next t x - f x) volume :=
    arcLemma_integrable_sub_aux hF hf
  have h0 : ∫ x, (pathHist xlo w0 D cap c next t x - f x) ∂volume = 0 := by
    rw [integral_sub hF hf, integral_pathHist (xlo := xlo) hw hc hn next hnext hroot t, hf1, sub_self]
  have hS : |∫ x in A, (pathHist xlo w0 D cap c next t x - f x) ∂volume| ≤
      (1 / 2) * ∫ x, |pathHist xlo w0 D cap c next t x - f x| ∂volume :=
    abs_setIntegral_le_half hg h0 (hmeas A hA)
  have hsub : ∫ x in A, (pathHist xlo w0 D cap c next t x - f x) ∂volume =
      ∫ x in A, pathHist xlo w0 D cap c next t x ∂volume - ∫ x in A, f x ∂volume :=
    arcLemma_setIntegral_sub_aux hF hf A
  rw [hsub] at hS
  show 2 * |∫ x in A, pathHist xlo w0 D cap c next t x ∂volume - ∫ x in A, f x ∂volume| ≤
    ∫ x, |pathHist xlo w0 D cap c next t x - f x| ∂volume
  linarith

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
  have hL1 : ∀ t, stepL1 xlo w0 D cap c next t = stepLen D cap c next t :=
    stepL1_eq_stepLen hw hc next hnext hroot
  have hstep : ∀ i, |pathErr xlo w0 D cap c next f i - pathErr xlo w0 D cap c next f (i + 1)| ≤
      stepL1 xlo w0 D cap c next i := fun i =>
    err_step (pathHist xlo w0 D cap c next i) (pathHist xlo w0 D cap c next (i + 1)) f
      (integrable_pathHist next i) (integrable_pathHist next (i + 1)) hf
  refine ⟨⟨fun t ht => step_book hw hc next hnext hroot t ht, hL1⟩,
    ⟨fun t t' h => err_lipschitz (pathErr xlo w0 D cap c next f) (stepL1 xlo w0 D cap c next) hstep h, ?_⟩,
    fun s t s' h1 h2 =>
      err_between (pathErr xlo w0 D cap c next f) (stepL1 xlo w0 D cap c next) hstep h1 h2,
    fun t C hC hmeas e => score_le_err hw hc hn next hnext hroot f hf hf1 t C hC hmeas e,
    fun e k => ?_⟩
  · rw [show stepL1 xlo w0 D cap c next = stepLen D cap c next from funext hL1]
    exact arc_stepLen_le hc next hnext hroot
  · exact dev_le_half_err (fun j : Fin ((internalSet cap c D).card + 1) => pathHist xlo w0 D cap c next j) e f
      (fun j => measurable_pathHist next j) (fun j => integrable_pathHist next j) hf
      (fun j => (integral_pathHist (xlo := xlo) hw hc hn next hnext hroot j).trans hf1.symm) k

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
  have hp := integrable_pathHist (xlo := xlo) (w0 := w0) (D := D) (cap := cap) (c := c) next t
  have hg : Integrable (fun x => pathHist xlo w0 D cap c next t x - f x) volume :=
    arcLemma_integrable_sub_aux hp hf
  have h0 : ∫ x, (pathHist xlo w0 D cap c next t x - f x) ∂volume = 0 := by
    rw [MeasureTheory.integral_sub hp hf, integral_pathHist (xlo := xlo) hw hc hn next hnext hroot t, hf1, sub_self]
  have h := abs_setIntegral_le_half hg h0 hA
  rw [arcLemma_setIntegral_sub_aux hp hf A] at h
  unfold pathErr
  linarith

end ProveDog.DecisionTheory.L1MDE.ArcLemma

#print axioms ProveDog.DecisionTheory.L1MDE.ArcLemma.sum_leaves_merge
#print axioms ProveDog.DecisionTheory.L1MDE.ArcLemma.err_step
#print axioms ProveDog.DecisionTheory.L1MDE.ArcLemma.total_pos_of_internal
#print axioms ProveDog.DecisionTheory.L1MDE.ArcLemma.merge_step
#print axioms ProveDog.DecisionTheory.L1MDE.ArcLemma.step_book
#print axioms ProveDog.DecisionTheory.L1MDE.ArcLemma.stepL1_eq_stepLen
#print axioms ProveDog.DecisionTheory.L1MDE.ArcLemma.sum_mass_path
#print axioms ProveDog.DecisionTheory.L1MDE.ArcLemma.measurable_pathHist
#print axioms ProveDog.DecisionTheory.L1MDE.ArcLemma.integrable_pathHist
#print axioms ProveDog.DecisionTheory.L1MDE.ArcLemma.integral_pathHist
#print axioms ProveDog.DecisionTheory.L1MDE.ArcLemma.score_le_err
#print axioms ProveDog.DecisionTheory.L1MDE.ArcLemma.lem_arc_book
#print axioms ProveDog.DecisionTheory.L1MDE.ArcLemma.arc_pointwise
