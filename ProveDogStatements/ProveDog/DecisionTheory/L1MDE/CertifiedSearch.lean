/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.CertifiedSearch
public import ProveDogDefs.ProveDog.DecisionTheory.MinDistance
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Finset.Max

/-!
# The certified search: the statements (the Statements layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.CertifiedSearch. This is the `ProveDogStatements` layer: every
theorem of the proof module, with the SAME name and statement and a `sorry` body. It imports only Defs layers (its own,
for `arc` and `supGap`, and MinDistance's, for `L1`) and Mathlib, never a proof module, and it is never imported
together with the proof module. It is its own Lake target, outside `lake check` (`sorryAx` is not a standard axiom):
comparator's challenge side, the proof module its solution side. Its Mathlib imports are among the proof module's,
which imports these and more (its tactic files and three big-operator files), so that each statement elaborates with
the same instances on both sides.

Split from ProveDog's v4.32 development module `L1MDE.CertifiedSearch`. The names move from ProveDog's v4.32
development module `L1MDE.CertifiedSearch` to `ProveDog.DecisionTheory.L1MDE.CertifiedSearch`. `L1` (MinDistance's)
now sits in the namespace `ProveDog.DecisionTheory.MinDistance`, which this file opens where the source opened the
shared namespace `ProveDog.DecisionTheory`; the statements are otherwise unchanged. `L1` is kept as the source has it
(it is not unified with total variation here).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.CertifiedSearch

open Finset
open ProveDog.DecisionTheory.MinDistance

/-! ### Lem-Arc (i): the length of one backtrack step -/

/-- **Lem-Arc (i).** A cherry of volume `v` whose two halves hold `a` and `b` of the `n` training points has densities
`2a/(n v)` and `2b/(n v)` on its halves before the merge and `(a+b)/(n v)` on both after it. The `L1` change, half a
volume on each half, is `|a - b| / n` (`b = 0` for a lone child). -/
theorem cherry_step (a b n v : ℝ) (hn : 0 < n) (hv : 0 < v) :
    v / 2 * |2 * a / (n * v) - (a + b) / (n * v)|
      + v / 2 * |2 * b / (n * v) - (a + b) / (n * v)| = |a - b| / n := by
  sorry

/-! ### Lem-Arc (ii): arc length -/

/-- Arc length adds along the path. -/
theorem arc_add (d : ℕ → ℝ) {s t u : ℕ} (h1 : s ≤ t) (h2 : t ≤ u) :
    arc d s t + arc d t u = arc d s u := by
  sorry

/-- **Lem-Arc (ii), first claim.** The error is 1-Lipschitz in arc length: `|err t - err t'| ≤ arc(t, t')`. -/
theorem err_lipschitz (err d : ℕ → ℝ) (hstep : ∀ i, |err i - err (i + 1)| ≤ d i)
    {t t' : ℕ} (h : t ≤ t') : |err t - err t'| ≤ arc d t t' := by
  sorry

/-- **Lem-Arc (ii), second claim.** Each internal node `u` of the starting paving is merged once, at a step whose
length times `n'` is `|a_u - b_u| ≤ #(u)` (`hlen`); the internal nodes at one depth are disjoint, so their counts sum
to at most `n'` (`hlevel`); their depths are below `D` (`hdepth`). Then the whole path has length at most `D`. -/
theorem total_arc_le {N : Type*} (I : Finset N) (depth : N → ℕ) (D : ℕ) (len cnt : N → ℝ) (n : ℝ)
    (hn : 0 < n) (hdepth : ∀ u ∈ I, depth u < D) (hlen : ∀ u ∈ I, n * len u ≤ cnt u)
    (hlevel : ∀ k < D, ∑ u ∈ I.filter (fun u => depth u = k), cnt u ≤ n) :
    ∑ u ∈ I, len u ≤ D := by
  sorry

/-! ### Lem-Arc (iii): errors between two states -/

/-- **Lem-Arc (iii).** If `t` lies between `s` and `s'` on the path, `err t ≥ (err s + err s' - arc(s, s')) / 2`. -/
theorem err_between (err d : ℕ → ℝ) (hstep : ∀ i, |err i - err (i + 1)| ≤ d i)
    {s t s' : ℕ} (h1 : s ≤ t) (h2 : t ≤ s') :
    (err s + err s' - arc d s s') / 2 ≤ err t := by
  sorry

/-- The nearer end of a stretch of the path is within half its arc length: for `s ≤ t ≤ s'`,
`min (err s) (err s') ≤ err t + arc(s, s') / 2`. -/
theorem nearer_end (err d : ℕ → ℝ) (hstep : ∀ i, |err i - err (i + 1)| ≤ d i)
    {s t s' : ℕ} (h1 : s ≤ t) (h2 : t ≤ s') :
    min (err s) (err s') ≤ err t + arc d s s' / 2 := by
  sorry

/-! ### Lem-Arc (iv): scores are lower bounds -/

/-- **Lem-Arc (iv), one set.** If the Scheffe step `2 |∫_A f_s - μ(A)| ≤ err s` holds for a set `A` and the validation
mass `μ_n(A)` is within `Δ` of `μ(A)`, then `err s ≥ 2 (|∫_A f_s - μ_n(A)| - Δ)`. -/
theorem score_lower (e sc mu tr Δ : ℝ) (hsch : 2 * |sc - tr| ≤ e) (hdev : |mu - tr| ≤ Δ) :
    2 * (|sc - mu| - Δ) ≤ e := by
  sorry

/-- **Lem-Arc (iv).** For every class `C` on which the Scheffe step holds, the score `Δ_s(C)` (the largest gap between
the candidate's masses and the validation masses) and the deviation `Δ(C)` (between the validation masses and the
true masses) satisfy `err s ≥ 2 (Δ_s(C) - Δ(C))`. -/
theorem score_lower_sup {α : Type*} (C : Finset α) (hC : C.Nonempty) (sc mu tr : α → ℝ) (e : ℝ)
    (hsch : ∀ A ∈ C, 2 * |sc A - tr A| ≤ e) :
    2 * (supGap C hC sc mu - supGap C hC mu tr) ≤ e := by
  sorry

/-- **The Scheffe step on a finite cell set, proved.** For mass functions of equal total mass, the gap on any set of
cells is at most half their `L1` distance: `2 |p(A) - q(A)| ≤ L1(p, q)`. -/
theorem two_abs_mass_sub_le_L1 {X : Type*} [Fintype X] (p q : X → ℝ) (h : ∑ x, p x = ∑ x, q x)
    (A : Finset X) : 2 * |∑ x ∈ A, p x - ∑ x ∈ A, q x| ≤ L1 p q := by
  sorry

/-- **Lem-Arc (iv) on a finite cell set, with no hypothesis.** For a candidate `p` and a target `q` of equal total mass
on a finite set of cells (the depth-D cell masses of sec-resolution), the validation masses `mu` and a finite class of
sets of cells: `L1(p, q) ≥ 2 (Δ_p(C) - Δ(C))`. -/
theorem score_lower_finite {X : Type*} [Fintype X] {α : Type*} (C : Finset α) (hC : C.Nonempty)
    (cell : α → Finset X) (p mu q : X → ℝ) (hmass : ∑ x, p x = ∑ x, q x) :
    2 * (supGap C hC (fun A => ∑ x ∈ cell A, p x) (fun A => ∑ x ∈ cell A, mu x)
        - supGap C hC (fun A => ∑ x ∈ cell A, mu x) (fun A => ∑ x ∈ cell A, q x)) ≤ L1 p q := by
  sorry

/-! ### The gap lower bound and Thm-Certified -/

/-- **The gap lower bound.** If the scores of `s` and `s'` are lower bounds on their errors up to `Δbar` (Lem-Arc (iv)
on the event `Δ(A_P) ≤ Δbar`), every state `t` between them has error at least
`Δ_s + Δ_{s'} - 2 Δbar - arc(s, s') / 2`. -/
theorem gap_lower (err d : ℕ → ℝ) (hstep : ∀ i, |err i - err (i + 1)| ≤ d i) (score : ℕ → ℝ) (Δbar : ℝ)
    {s t s' : ℕ} (hs : 2 * (score s - Δbar) ≤ err s) (hs' : 2 * (score s' - Δbar) ≤ err s')
    (h1 : s ≤ t) (h2 : t ≤ s') :
    score s + score s' - 2 * Δbar - arc d s s' / 2 ≤ err t := by
  sorry

/-- **The core of Thm-Certified.** Let `U` be the scored states, containing both ends `0` and `L` of the path, let
`lower s s'` bound the error of every state strictly between `s` and `s'` from below, and let every gap be settled:
for consecutive states `s < s'` of `U` with a state between them, `arc(s, s') / 2 ≤ max (ξ lower s s') ε0`. Then for
every state `t*` of the path some scored state has error at most `(1 + ξ) err t* + ε0`. -/
theorem certified_min (err d : ℕ → ℝ) (hstep : ∀ i, |err i - err (i + 1)| ≤ d i) (lower : ℕ → ℕ → ℝ)
    (ξ ε0 : ℝ) (hξ : 0 ≤ ξ) (hε : 0 ≤ ε0) (herr : ∀ t, 0 ≤ err t)
    (L : ℕ) (U : Finset ℕ) (h0 : 0 ∈ U) (hL : L ∈ U)
    (hlower : ∀ s ∈ U, ∀ s' ∈ U, ∀ t, s < t → t < s' → lower s s' ≤ err t)
    (hsettled : ∀ s ∈ U, ∀ s' ∈ U, s < s' → (∀ u ∈ U, ¬ (s < u ∧ u < s')) → (∃ t, s < t ∧ t < s') →
        arc d s s' / 2 ≤ max (ξ * lower s s') ε0)
    (tstar : ℕ) (htstar : tstar ≤ L) :
    ∃ u ∈ U, err u ≤ (1 + ξ) * err tstar + ε0 := by
  sorry

/-- **Thm-Certified.** Let `U` be the scored states, with both ends of the path; let each score be a lower bound on its
state's error up to `Δbar` (`hscore`: Lem-Arc (iv) on the event `E = {Δ(A_P) ≤ Δbar}`); let every gap be settled with
the gap lower bound `Δ_s + Δ_{s'} - 2 Δbar - arc/2`; and let the minimum-distance estimate over `U` satisfy the oracle
inequality over `U` (`horacle`: Thm-Oracle(i), `oracle_finite`, on `E`). Then its error `errHat` is at most
`3 (1 + ξ) err t + 3 ε0 + 4 Δbar` for every state `t` of the path, i.e. `3 (1 + ξ) min_P err + 3 ε0 + 4 Δbar`. -/
theorem thm_certified (err d score : ℕ → ℝ) (hstep : ∀ i, |err i - err (i + 1)| ≤ d i)
    (herr : ∀ t, 0 ≤ err t) (ξ ε0 Δbar errHat : ℝ) (hξ : 0 ≤ ξ) (hε : 0 ≤ ε0)
    (L : ℕ) (U : Finset ℕ) (h0 : 0 ∈ U) (hL : L ∈ U)
    (hscore : ∀ s ∈ U, 2 * (score s - Δbar) ≤ err s)
    (hsettled : ∀ s ∈ U, ∀ s' ∈ U, s < s' → (∀ u ∈ U, ¬ (s < u ∧ u < s')) → (∃ t, s < t ∧ t < s') →
        arc d s s' / 2 ≤ max (ξ * (score s + score s' - 2 * Δbar - arc d s s' / 2)) ε0)
    (horacle : ∀ u ∈ U, errHat ≤ 3 * err u + 4 * Δbar) :
    ∀ t ≤ L, errHat ≤ 3 * (1 + ξ) * err t + 3 * ε0 + 4 * Δbar := by
  sorry

/-! ### Cor-Certified: the tail -/

/-- The tail of the event `E_n` in Cor-Certified: `2 (n+1)^2 e^{-log(2 (n+1)^2 n^2)} = n^{-2}`. -/
theorem tail_eq (n : ℝ) (hn : 0 < n) :
    2 * (n + 1) ^ 2 * Real.exp (-Real.log (2 * (n + 1) ^ 2 * n ^ 2)) = (n ^ 2)⁻¹ := by
  sorry

/-- **Cor-Certified, the tail.** With `|P| ≤ n + 1` and `Δbar_n = sqrt(log(2 (n+1)^2 n^2) / (2 φ n))`, the bound
`2 |P|^2 e^{-2 φ n Δbar_n^2}` of Prop-OneDelta is `n^{-2}`, summable, so Borel-Cantelli applies. -/
theorem cor_certified_tail (n φ : ℝ) (hn : 1 ≤ n) (hφ : 0 < φ) :
    2 * (n + 1) ^ 2 * Real.exp (-(2 * φ * n) *
        (Real.sqrt (Real.log (2 * (n + 1) ^ 2 * n ^ 2) / (2 * φ * n))) ^ 2) = (n ^ 2)⁻¹ := by
  sorry

end ProveDog.DecisionTheory.L1MDE.CertifiedSearch
