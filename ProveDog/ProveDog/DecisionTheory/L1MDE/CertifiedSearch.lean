/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.CertifiedSearch
public import ProveDogDefs.ProveDog.DecisionTheory.MinDistance
public import ProveDogDefs.ProveDog.DecisionTheory.ScheffeFinite
public import ProveDog.ProveDog.DecisionTheory.ScheffeFinite
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity

/-!
# The certified search: the proofs (the proof layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.CertifiedSearch. Of the three layers (definitions, statements, proofs), this is the proof layer. The
definitions `arc` and `supGap` live in the Defs layer, `ProveDogDefs.ProveDog.DecisionTheory.L1MDE.CertifiedSearch`,
and each theorem below is stated, with the same name, the same statement and an unproved body, in the Statements
layer, `ProveDogStatements.ProveDog.DecisionTheory.L1MDE.CertifiedSearch`, which this module never imports. It imports
the Statements layer's Defs layers (its own, and MinDistance's, for `L1`), ScheffeFinite's Defs layer (for `tv`) and
proof module (for its frozen theorems `scheffe_argmax` and `scheffe_eq_half_L1`, cited by their full names, never
re-proved), the Statements layer's Mathlib files, and narrow Mathlib for the rest: the big-operator files (the sum
lemmas) and the tactic files of `linarith` / `nlinarith`, `field_simp`, `ring` and `positivity`.

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module `IasCert/L1MDE/CertifiedSearch.lean`
(namespace `IasCert.L1MDE.CertifiedSearch`), with `ProveDog.DecisionTheory.L1` read as the release's
`ProveDog.DecisionTheory.MinDistance.L1` and `ProveDog.DecisionTheory.{tv, scheffe_argmax, scheffe_eq_half_L1}` as
`ProveDog.DecisionTheory.ScheffeFinite.{tv, scheffe_argmax, scheffe_eq_half_L1}`. The source reached those names by
importing `IasCert.L1MDE.OracleInequality`; it used no theorem of OracleInequality or MinDistance (Thm-Oracle(i),
`oracle_finite`, enters `thm_certified` only as its hypothesis `horacle`), so neither the proof module of
`MinDistance.Oracle` nor that of `MinDistance` is imported here. The statements are unchanged and every hypothesis is
the statement's own. No deprecated alias is added: the Statements layer's docstring names none. Where a proof departs
from the source's:
- The definitions `arc` and `supGap` are not here: they moved to the Defs layer verbatim. `#print axioms` follows
  `end`, one line per theorem, by its full name.
- Order lemmas on `ℕ` (`certified_min`): `lt_of_le_of_ne` (`tstar < L`) becomes `omega`; `lt_trans` becomes
  `Nat.lt_trans`, stated as a `have` (`hss'`); `.le` becomes `Nat.le_of_lt` (also in `thm_certified`).
- `cor_certified_tail` states the `Real.sq_sqrt` step as a `have` (`hsq`) before its rewrite, and the product step
  `h3` of `hx` inside `hx`'s proof.
- `first` keeps the source's step first and a direct proof after it, each closing its goal on its own, in:
  `cherry_step`, `tail_eq` and `cor_certified_tail`'s `hmul` (`field_simp` then `ring`, against a direct computation:
  a `calc` by `ring` and `mul_div_mul_left`; `mul_inv`, `mul_assoc`, `mul_inv_cancel₀`; `div_eq_mul_inv`,
  `mul_comm`, `mul_assoc`, `mul_inv_cancel₀`); `arc_add` (`Finset.sum_Ico_consecutive` with `f` named second);
  `err_lipschitz` (`Nat.le_induction` against an induction on the length `k` with `t' = t + k`, its base by `simp`
  against `Finset.Ico_self` and `Finset.sum_empty`); `total_arc_le` (`Finset.sum_fiberwise_of_maps_to` against
  `Finset.sum_filter`, `Finset.sum_comm` and `simp`; the `Finset.sum_const`, `Finset.card_range`, `nsmul_eq_mul`
  rewrite against `simp`; `le_of_mul_le_mul_left` against `nlinarith`); `score_lower_sup` (`Finset.sup'_le` and
  `Finset.le_sup'` with explicit `f` against `unfold supGap` with `apply` or the named `f`);
  `two_abs_mass_sub_le_L1` (the source's ScheffeFinite steps against a direct proof splitting `univ` into `A` and
  `Aᶜ` by `Finset.sum_compl_add_sum`, with `Finset.abs_sum_le_sum_abs` on each part); `certified_min` (`Finset.max'`
  and `Finset.min'` against `Finset.exists_max_image` and `Finset.exists_min_image`; `mul_le_mul_of_nonneg_left`
  against `linarith` on `mul_nonneg` of `sub_nonneg`); `cor_certified_tail` (`mul_le_mul` against
  `mul_le_mul_of_nonneg_left` for `hx`; `Real.sq_sqrt` against `pow_two` and `Real.mul_self_sqrt` for `hsq`).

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
  have hnv : 0 < n * v := mul_pos hn hv
  have hn0 : n ≠ 0 := ne_of_gt hn
  have hv0 : v ≠ 0 := ne_of_gt hv
  have h1 : 2 * a / (n * v) - (a + b) / (n * v) = (a - b) / (n * v) := by ring
  have h2 : 2 * b / (n * v) - (a + b) / (n * v) = -((a - b) / (n * v)) := by ring
  rw [h1, h2, abs_neg, abs_div, abs_of_pos hnv]
  first
  | (field_simp; done)
  | (field_simp; ring; done)
  | (calc v / 2 * (|a - b| / (n * v)) + v / 2 * (|a - b| / (n * v)) = v * |a - b| / (v * n) := by ring
       _ = |a - b| / n := mul_div_mul_left _ _ hv0)

/-! ### Lem-Arc (ii): arc length -/

/-- Arc length adds along the path. -/
theorem arc_add (d : ℕ → ℝ) {s t u : ℕ} (h1 : s ≤ t) (h2 : t ≤ u) :
    arc d s t + arc d t u = arc d s u := by
  first
  | exact Finset.sum_Ico_consecutive d h1 h2
  | (unfold arc
     exact Finset.sum_Ico_consecutive (f := d) h1 h2)

/-- **Lem-Arc (ii), first claim.** The error is 1-Lipschitz in arc length: `|err t - err t'| ≤ arc(t, t')`. -/
theorem err_lipschitz (err d : ℕ → ℝ) (hstep : ∀ i, |err i - err (i + 1)| ≤ d i)
    {t t' : ℕ} (h : t ≤ t') : |err t - err t'| ≤ arc d t t' := by
  first
  | (induction t', h using Nat.le_induction with
     | base => simp [arc]
     | succ m hm ih =>
       have hsplit : arc d t (m + 1) = arc d t m + d m := by
         unfold arc
         exact Finset.sum_Ico_succ_top hm d
       rw [hsplit]
       calc |err t - err (m + 1)| ≤ |err t - err m| + |err m - err (m + 1)| := abs_sub_le _ _ _
         _ ≤ arc d t m + d m := add_le_add ih (hstep m))
  | (obtain ⟨k, rfl⟩ : ∃ k, t' = t + k := ⟨t' - t, by omega⟩
     clear h
     induction k with
     | zero =>
       first
       | (simp [arc]; done)
       | (have h0 : arc d t (t + 0) = 0 := by
            unfold arc
            rw [Nat.add_zero, Finset.Ico_self, Finset.sum_empty]
          rw [h0, Nat.add_zero, sub_self, abs_zero]
          all_goals exact le_refl _)
     | succ k ih =>
       have hsplit : arc d t (t + (k + 1)) = arc d t (t + k) + d (t + k) := by
         unfold arc
         rw [show t + (k + 1) = t + k + 1 by omega]
         exact Finset.sum_Ico_succ_top (Nat.le_add_right t k) d
       have h1 : |err t - err (t + (k + 1))|
           ≤ |err t - err (t + k)| + |err (t + k) - err (t + (k + 1))| := abs_sub_le _ _ _
       have h2 : |err (t + k) - err (t + (k + 1))| ≤ d (t + k) := hstep (t + k)
       rw [hsplit]
       linarith)

/-- **Lem-Arc (ii), second claim.** Each internal node `u` of the starting paving is merged once, at a step whose
length times `n'` is `|a_u - b_u| ≤ #(u)` (`hlen`); the internal nodes at one depth are disjoint, so their counts sum
to at most `n'` (`hlevel`); their depths are below `D` (`hdepth`). Then the whole path has length at most `D`. -/
theorem total_arc_le {N : Type*} (I : Finset N) (depth : N → ℕ) (D : ℕ) (len cnt : N → ℝ) (n : ℝ)
    (hn : 0 < n) (hdepth : ∀ u ∈ I, depth u < D) (hlen : ∀ u ∈ I, n * len u ≤ cnt u)
    (hlevel : ∀ k < D, ∑ u ∈ I.filter (fun u => depth u = k), cnt u ≤ n) :
    ∑ u ∈ I, len u ≤ D := by
  have hfib : ∑ k ∈ range D, ∑ u ∈ I.filter (fun u => depth u = k), cnt u = ∑ u ∈ I, cnt u := by
    first
    | exact Finset.sum_fiberwise_of_maps_to (fun u hu => Finset.mem_range.mpr (hdepth u hu)) cnt
    | (simp only [Finset.sum_filter]
       rw [Finset.sum_comm]
       refine Finset.sum_congr rfl (fun u hu => ?_)
       simp [hdepth u hu, Finset.mem_range.mpr (hdepth u hu)])
  have hcnt : ∑ u ∈ I, cnt u ≤ D * n := by
    rw [← hfib]
    calc ∑ k ∈ range D, ∑ u ∈ I.filter (fun u => depth u = k), cnt u ≤ ∑ _k ∈ range D, n :=
          Finset.sum_le_sum (fun k hk => hlevel k (Finset.mem_range.mp hk))
      _ = D * n := by
          first
          | (rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; done)
          | (simp; done)
  have hmul : n * ∑ u ∈ I, len u ≤ n * D := by
    rw [Finset.mul_sum]
    calc ∑ u ∈ I, n * len u ≤ ∑ u ∈ I, cnt u := Finset.sum_le_sum hlen
      _ ≤ D * n := hcnt
      _ = n * D := mul_comm _ _
  first
  | exact le_of_mul_le_mul_left hmul hn
  | nlinarith

/-! ### Lem-Arc (iii): errors between two states -/

/-- **Lem-Arc (iii).** If `t` lies between `s` and `s'` on the path, `err t ≥ (err s + err s' - arc(s, s')) / 2`. -/
theorem err_between (err d : ℕ → ℝ) (hstep : ∀ i, |err i - err (i + 1)| ≤ d i)
    {s t s' : ℕ} (h1 : s ≤ t) (h2 : t ≤ s') :
    (err s + err s' - arc d s s') / 2 ≤ err t := by
  have ha := (abs_le.mp (err_lipschitz err d hstep h1)).2
  have hb := (abs_le.mp (err_lipschitz err d hstep h2)).1
  have hc := arc_add d h1 h2
  linarith

/-- The nearer end of a stretch of the path is within half its arc length: for `s ≤ t ≤ s'`,
`min (err s) (err s') ≤ err t + arc(s, s') / 2`. -/
theorem nearer_end (err d : ℕ → ℝ) (hstep : ∀ i, |err i - err (i + 1)| ≤ d i)
    {s t s' : ℕ} (h1 : s ≤ t) (h2 : t ≤ s') :
    min (err s) (err s') ≤ err t + arc d s s' / 2 := by
  have ha := (abs_le.mp (err_lipschitz err d hstep h1)).2
  have hb := (abs_le.mp (err_lipschitz err d hstep h2)).1
  have hc := arc_add d h1 h2
  rcases le_total (arc d s t) (arc d t s') with h | h
  · exact le_trans (min_le_left _ _) (by linarith)
  · exact le_trans (min_le_right _ _) (by linarith)

/-! ### Lem-Arc (iv): scores are lower bounds -/

/-- **Lem-Arc (iv), one set.** If the Scheffe step `2 |∫_A f_s - μ(A)| ≤ err s` holds for a set `A` and the validation
mass `μ_n(A)` is within `Δ` of `μ(A)`, then `err s ≥ 2 (|∫_A f_s - μ_n(A)| - Δ)`. -/
theorem score_lower (e sc mu tr Δ : ℝ) (hsch : 2 * |sc - tr| ≤ e) (hdev : |mu - tr| ≤ Δ) :
    2 * (|sc - mu| - Δ) ≤ e := by
  have h := abs_sub_le sc tr mu
  have h' : |tr - mu| = |mu - tr| := abs_sub_comm tr mu
  linarith

/-- **Lem-Arc (iv).** For every class `C` on which the Scheffe step holds, the score `Δ_s(C)` (the largest gap between
the candidate's masses and the validation masses) and the deviation `Δ(C)` (between the validation masses and the
true masses) satisfy `err s ≥ 2 (Δ_s(C) - Δ(C))`. -/
theorem score_lower_sup {α : Type*} (C : Finset α) (hC : C.Nonempty) (sc mu tr : α → ℝ) (e : ℝ)
    (hsch : ∀ A ∈ C, 2 * |sc A - tr A| ≤ e) :
    2 * (supGap C hC sc mu - supGap C hC mu tr) ≤ e := by
  obtain ⟨A, hA, hmax⟩ := Finset.exists_max_image C (fun A => |sc A - mu A|) hC
  have h1 : supGap C hC sc mu ≤ |sc A - mu A| := by
    first
    | exact Finset.sup'_le hC (fun A => |sc A - mu A|) hmax
    | (unfold supGap
       apply Finset.sup'_le
       exact hmax)
  have h2 : |mu A - tr A| ≤ supGap C hC mu tr := by
    first
    | exact Finset.le_sup' (fun A => |mu A - tr A|) hA
    | (unfold supGap
       exact Finset.le_sup' (f := fun A => |mu A - tr A|) hA)
  have h3 := score_lower e (sc A) (mu A) (tr A) _ (hsch A hA) h2
  linarith

/-- **The Scheffe step on a finite cell set, proved.** For mass functions of equal total mass, the gap on any set of
cells is at most half their `L1` distance: `2 |p(A) - q(A)| ≤ L1(p, q)`. -/
theorem two_abs_mass_sub_le_L1 {X : Type*} [Fintype X] (p q : X → ℝ) (h : ∑ x, p x = ∑ x, q x)
    (A : Finset X) : 2 * |∑ x ∈ A, p x - ∑ x ∈ A, q x| ≤ L1 p q := by
  first
  | (have h1 := ProveDog.DecisionTheory.ScheffeFinite.scheffe_argmax p q A
     have h2 := ProveDog.DecisionTheory.ScheffeFinite.scheffe_argmax q p A
     rw [ProveDog.DecisionTheory.ScheffeFinite.scheffe_eq_half_L1 p q h] at h1
     rw [ProveDog.DecisionTheory.ScheffeFinite.scheffe_eq_half_L1 q p h.symm] at h2
     have hs : ∑ x, |q x - p x| = ∑ x, |p x - q x| :=
       Finset.sum_congr rfl (fun x _ => abs_sub_comm (q x) (p x))
     have hneg : ∑ x ∈ A, (q x - p x) = -∑ x ∈ A, (p x - q x) := by
       rw [← Finset.sum_neg_distrib]
       exact Finset.sum_congr rfl (fun x _ => by ring)
     unfold ProveDog.DecisionTheory.ScheffeFinite.tv at h1 h2
     rw [hs, hneg] at h2
     rw [← Finset.sum_sub_distrib]
     unfold L1
     have hab : |∑ x ∈ A, (p x - q x)| ≤ (1 / 2) * ∑ x, |p x - q x| :=
       abs_le.mpr ⟨by linarith, by linarith⟩
     linarith)
  | (classical
     have hf : ∑ x, (p x - q x) = 0 := by
       rw [Finset.sum_sub_distrib, h, sub_self]
     have hsplit := Finset.sum_compl_add_sum A (fun x => p x - q x)
     have hsplitAbs := Finset.sum_compl_add_sum A (fun x => |p x - q x|)
     have hA := abs_le.mp (Finset.abs_sum_le_sum_abs (fun x => p x - q x) A)
     have hB := abs_le.mp (Finset.abs_sum_le_sum_abs (fun x => p x - q x) Aᶜ)
     rw [← Finset.sum_sub_distrib]
     unfold L1
     have hab : |∑ x ∈ A, (p x - q x)| ≤ (1 / 2) * ∑ x, |p x - q x| :=
       abs_le.mpr ⟨by linarith [hA.1, hA.2, hB.1, hB.2], by linarith [hA.1, hA.2, hB.1, hB.2]⟩
     linarith)

/-- **Lem-Arc (iv) on a finite cell set, with no hypothesis.** For a candidate `p` and a target `q` of equal total mass
on a finite set of cells (the depth-D cell masses of sec-resolution), the validation masses `mu` and a finite class of
sets of cells: `L1(p, q) ≥ 2 (Δ_p(C) - Δ(C))`. -/
theorem score_lower_finite {X : Type*} [Fintype X] {α : Type*} (C : Finset α) (hC : C.Nonempty)
    (cell : α → Finset X) (p mu q : X → ℝ) (hmass : ∑ x, p x = ∑ x, q x) :
    2 * (supGap C hC (fun A => ∑ x ∈ cell A, p x) (fun A => ∑ x ∈ cell A, mu x)
        - supGap C hC (fun A => ∑ x ∈ cell A, mu x) (fun A => ∑ x ∈ cell A, q x)) ≤ L1 p q :=
  score_lower_sup C hC _ _ _ (L1 p q) (fun A _ => two_abs_mass_sub_le_L1 p q hmass (cell A))

/-! ### The gap lower bound and Thm-Certified -/

/-- **The gap lower bound.** If the scores of `s` and `s'` are lower bounds on their errors up to `Δbar` (Lem-Arc (iv)
on the event `Δ(A_P) ≤ Δbar`), every state `t` between them has error at least
`Δ_s + Δ_{s'} - 2 Δbar - arc(s, s') / 2`. -/
theorem gap_lower (err d : ℕ → ℝ) (hstep : ∀ i, |err i - err (i + 1)| ≤ d i) (score : ℕ → ℝ) (Δbar : ℝ)
    {s t s' : ℕ} (hs : 2 * (score s - Δbar) ≤ err s) (hs' : 2 * (score s' - Δbar) ≤ err s')
    (h1 : s ≤ t) (h2 : t ≤ s') :
    score s + score s' - 2 * Δbar - arc d s s' / 2 ≤ err t := by
  have h := err_between err d hstep h1 h2
  linarith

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
  by_cases hin : tstar ∈ U
  · refine ⟨tstar, hin, ?_⟩
    have := mul_nonneg hξ (herr tstar)
    linarith
  · have hne0 : tstar ≠ 0 := fun h => hin (by rw [h]; exact h0)
    have hneL : tstar ≠ L := fun h => hin (by rw [h]; exact hL)
    have hpos : 0 < tstar := Nat.pos_of_ne_zero hne0
    have hltL : tstar < L := by omega
    have hSb : (U.filter (· < tstar)).Nonempty := ⟨0, Finset.mem_filter.mpr ⟨h0, hpos⟩⟩
    have hSa : (U.filter (tstar < ·)).Nonempty := ⟨L, Finset.mem_filter.mpr ⟨hL, hltL⟩⟩
    obtain ⟨s, hsmem, hsmax⟩ :
        ∃ s ∈ U.filter (· < tstar), ∀ u ∈ U.filter (· < tstar), u ≤ s := by
      first
      | exact ⟨_, Finset.max'_mem _ hSb, fun u hu => Finset.le_max' _ u hu⟩
      | exact Finset.exists_max_image (U.filter (· < tstar)) (fun u => u) hSb
    obtain ⟨s', hs'mem, hs'min⟩ :
        ∃ s' ∈ U.filter (tstar < ·), ∀ u ∈ U.filter (tstar < ·), s' ≤ u := by
      first
      | exact ⟨_, Finset.min'_mem _ hSa, fun u hu => Finset.min'_le _ u hu⟩
      | exact Finset.exists_min_image (U.filter (tstar < ·)) (fun u => u) hSa
    rw [Finset.mem_filter] at hsmem hs'mem
    obtain ⟨hsU, hslt⟩ := hsmem
    obtain ⟨hs'U, hs'gt⟩ := hs'mem
    have hcons : ∀ u ∈ U, ¬ (s < u ∧ u < s') := by
      rintro u hu ⟨hu1, hu2⟩
      rcases lt_trichotomy u tstar with h | h | h
      · have := hsmax u (Finset.mem_filter.mpr ⟨hu, h⟩)
        omega
      · exact hin (by rw [← h]; exact hu)
      · have := hs'min u (Finset.mem_filter.mpr ⟨hu, h⟩)
        omega
    have hss' : s < s' := Nat.lt_trans hslt hs'gt
    have hset := hsettled s hsU s' hs'U hss' hcons ⟨tstar, hslt, hs'gt⟩
    have hlow := hlower s hsU s' hs'U tstar hslt hs'gt
    have hnear := nearer_end err d hstep (Nat.le_of_lt hslt) (Nat.le_of_lt hs'gt)
    have hmax : max (ξ * lower s s') ε0 ≤ ξ * err tstar + ε0 := by
      apply max_le
      · first
        | (have := mul_le_mul_of_nonneg_left hlow hξ
           linarith)
        | linarith [mul_nonneg hξ (sub_nonneg.mpr hlow)]
      · have := mul_nonneg hξ (herr tstar)
        linarith
    rcases le_total (err s) (err s') with h | h
    · refine ⟨s, hsU, ?_⟩
      rw [min_eq_left h] at hnear
      linarith
    · refine ⟨s', hs'U, ?_⟩
      rw [min_eq_right h] at hnear
      linarith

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
  intro t ht
  obtain ⟨u, hu, hle⟩ := certified_min err d hstep
    (fun s s' => score s + score s' - 2 * Δbar - arc d s s' / 2) ξ ε0 hξ hε herr L U h0 hL
    (fun s hs s' hs' t h1 h2 =>
      gap_lower err d hstep score Δbar (hscore s hs) (hscore s' hs') (Nat.le_of_lt h1) (Nat.le_of_lt h2))
    hsettled t ht
  have := horacle u hu
  linarith

/-! ### Cor-Certified: the tail -/

/-- The tail of the event `E_n` in Cor-Certified: `2 (n+1)^2 e^{-log(2 (n+1)^2 n^2)} = n^{-2}`. -/
theorem tail_eq (n : ℝ) (hn : 0 < n) :
    2 * (n + 1) ^ 2 * Real.exp (-Real.log (2 * (n + 1) ^ 2 * n ^ 2)) = (n ^ 2)⁻¹ := by
  have hn1p : 0 < n + 1 := by linarith
  have hpos : 0 < 2 * (n + 1) ^ 2 * n ^ 2 :=
    mul_pos (mul_pos two_pos (pow_pos hn1p 2)) (pow_pos hn 2)
  have hn0 : n ≠ 0 := ne_of_gt hn
  have hn1 : n + 1 ≠ 0 := ne_of_gt hn1p
  have ha : (2 * (n + 1) ^ 2 : ℝ) ≠ 0 := ne_of_gt (mul_pos two_pos (pow_pos hn1p 2))
  rw [Real.exp_neg, Real.exp_log hpos]
  first
  | (field_simp; done)
  | (field_simp; ring; done)
  | (rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ ha, one_mul])

/-- **Cor-Certified, the tail.** With `|P| ≤ n + 1` and `Δbar_n = sqrt(log(2 (n+1)^2 n^2) / (2 φ n))`, the bound
`2 |P|^2 e^{-2 φ n Δbar_n^2}` of Prop-OneDelta is `n^{-2}`, summable, so Borel-Cantelli applies. -/
theorem cor_certified_tail (n φ : ℝ) (hn : 1 ≤ n) (hφ : 0 < φ) :
    2 * (n + 1) ^ 2 * Real.exp (-(2 * φ * n) *
        (Real.sqrt (Real.log (2 * (n + 1) ^ 2 * n ^ 2) / (2 * φ * n))) ^ 2) = (n ^ 2)⁻¹ := by
  have hn0 : 0 < n := by linarith
  have h1 : (1 : ℝ) ≤ n ^ 2 := by nlinarith
  have h2 : (1 : ℝ) ≤ 2 * (n + 1) ^ 2 := by nlinarith
  have hx : (1 : ℝ) ≤ 2 * (n + 1) ^ 2 * n ^ 2 := by
    first
    | (have h3 := mul_le_mul h2 h1 zero_le_one (by positivity : (0 : ℝ) ≤ 2 * (n + 1) ^ 2)
       linarith)
    | (have h3 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * (n + 1) ^ 2)
       linarith)
  have hlog : 0 ≤ Real.log (2 * (n + 1) ^ 2 * n ^ 2) := Real.log_nonneg hx
  have hden : 0 < 2 * φ * n := mul_pos (mul_pos two_pos hφ) hn0
  have hφ0 : φ ≠ 0 := ne_of_gt hφ
  have hn0' : n ≠ 0 := ne_of_gt hn0
  have hsq : (Real.sqrt (Real.log (2 * (n + 1) ^ 2 * n ^ 2) / (2 * φ * n))) ^ 2
      = Real.log (2 * (n + 1) ^ 2 * n ^ 2) / (2 * φ * n) := by
    first
    | exact Real.sq_sqrt (div_nonneg hlog hden.le)
    | (rw [pow_two]
       exact Real.mul_self_sqrt (div_nonneg hlog hden.le))
  rw [hsq]
  have hcancel : -(2 * φ * n) * (Real.log (2 * (n + 1) ^ 2 * n ^ 2) / (2 * φ * n))
      = -Real.log (2 * (n + 1) ^ 2 * n ^ 2) := by
    have hne : 2 * φ * n ≠ 0 := ne_of_gt hden
    have hmul : (2 * φ * n) * (Real.log (2 * (n + 1) ^ 2 * n ^ 2) / (2 * φ * n))
        = Real.log (2 * (n + 1) ^ 2 * n ^ 2) := by
      first
      | (field_simp; done)
      | (field_simp; ring; done)
      | (rw [div_eq_mul_inv, mul_comm (Real.log (2 * (n + 1) ^ 2 * n ^ 2)), ← mul_assoc,
           mul_inv_cancel₀ hne, one_mul])
    rw [neg_mul, hmul]
  rw [hcancel]
  exact tail_eq n hn0

end ProveDog.DecisionTheory.L1MDE.CertifiedSearch

#print axioms ProveDog.DecisionTheory.L1MDE.CertifiedSearch.cherry_step
#print axioms ProveDog.DecisionTheory.L1MDE.CertifiedSearch.arc_add
#print axioms ProveDog.DecisionTheory.L1MDE.CertifiedSearch.err_lipschitz
#print axioms ProveDog.DecisionTheory.L1MDE.CertifiedSearch.total_arc_le
#print axioms ProveDog.DecisionTheory.L1MDE.CertifiedSearch.err_between
#print axioms ProveDog.DecisionTheory.L1MDE.CertifiedSearch.nearer_end
#print axioms ProveDog.DecisionTheory.L1MDE.CertifiedSearch.score_lower
#print axioms ProveDog.DecisionTheory.L1MDE.CertifiedSearch.score_lower_sup
#print axioms ProveDog.DecisionTheory.L1MDE.CertifiedSearch.two_abs_mass_sub_le_L1
#print axioms ProveDog.DecisionTheory.L1MDE.CertifiedSearch.score_lower_finite
#print axioms ProveDog.DecisionTheory.L1MDE.CertifiedSearch.gap_lower
#print axioms ProveDog.DecisionTheory.L1MDE.CertifiedSearch.certified_min
#print axioms ProveDog.DecisionTheory.L1MDE.CertifiedSearch.thm_certified
#print axioms ProveDog.DecisionTheory.L1MDE.CertifiedSearch.tail_eq
#print axioms ProveDog.DecisionTheory.L1MDE.CertifiedSearch.cor_certified_tail
