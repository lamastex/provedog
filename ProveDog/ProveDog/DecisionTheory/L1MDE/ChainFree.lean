/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.CertifiedSearch
public import ProveDog.ProveDog.DecisionTheory.L1MDE.CertifiedSearch
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# The chain-free path: the proofs (the proof layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.ChainFree. Of the three layers (definitions, statements, proofs), this is the proof layer. The module has no
definition, so it has no Defs layer of its own. Its four theorems, `chain_step`, `chain_step_le`,
`thm_certified_chainfree` and `tail_chainfree`, are stated, with the same names, the same statements and unproved
bodies, in the Statements layer, `ProveDogStatements.ProveDog.DecisionTheory.L1MDE.ChainFree`, which this module never
imports. It imports the Statements layer's own Defs layer (CertifiedSearch's, for `arc`) and its two Mathlib files; the
proof module of CertifiedSearch, for its frozen theorems `cherry_step` and `thm_certified`, cited, never re-proved; and
the tactic files FieldSimp, Linarith, LinearCombination, NormNum and Ring.

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module
`ProveDog/ProveDog/DecisionTheory/L1MDE/ChainFree.lean` (namespace `ProveDog.DecisionTheory.L1MDE.ChainFree`,
unchanged), with `IasCert.L1MDE.CertifiedSearch` read as the release's `ProveDog.DecisionTheory.L1MDE.CertifiedSearch`
(`arc` from its Defs layer; `cherry_step` and `thm_certified` from its proof module, which is ported in parallel and is
cited by its frozen Statements names). The statements are unchanged, and every proof is still the source's. Every
hypothesis is the statement's own. No deprecated alias is added: the namespace and the names are unchanged. Where a
proof departs from the source's:
- The opens: the Statements layer's `open ProveDog.DecisionTheory.L1MDE.CertifiedSearch (arc)` is kept, and the two
  theorems the source opened beside `arc` (`cherry_step`, `thm_certified`) are opened by a second selective `open` below
  it, in their release namespace.
- The source's two helpers, `chain_zpow_eq` (`2^(1-m) = 2/2^m`) and `chain_factor_le` (`2 - 2/2^m ≤ m`), public
  theorems there with `#print axioms` lines, are `private` here, with the same names and statements and no
  `#print axioms` line (the Statements layer states only the four theorems).
- One import is added, `Mathlib.Tactic.LinearCombination`, for the direct alternatives of the field steps below.
- The source's guards `first | (field_simp; ring) | field_simp` end each alternative with `done`, so an alternative that
  leaves a goal fails and passes to the next instead of being kept with the goal open (`ring` falls back to `ring_nf`).
- New `have`s for the direct alternatives, each a `mul_inv_cancel₀`: `hpi` (`2^m * (2^m)⁻¹ = 1`) and `hvi`
  (`v * v⁻¹ = 1`) in `chain_step`; `hki` (`(2 φ n) * (2 φ n)⁻¹ = 1`) in `tail_chainfree`'s `hcancel`; `hni`
  (`n * n⁻¹ = 1`) in `tail_chainfree`.
- `first` keeps the source's step first and a direct proof after it, each closing its goal on its own, in:
  `chain_zpow_eq` (`zpow_one_sub_natCast₀`; then `zpow_sub₀` with `zpow_one` and `zpow_natCast`; against a rewrite of
  `1 - m` to `1 + -m` with `zpow_add₀`, `zpow_one`, `zpow_neg`, `zpow_natCast` and `div_eq_mul_inv`);
  `chain_factor_le` (`norm_num` at `m = 0` and `m = 1` against `simp`; `div_pos two_pos (pow_pos two_pos m)` against the
  same with `norm_num` for `0 < 2`); `chain_step` (`pow_pos two_pos m` and `one_le_pow₀ one_le_two` against the same
  with `norm_num` for the numeral; the field steps `hA` and the closing equation: `field_simp; ring`, then
  `field_simp`, against `linear_combination` with `hpi` and `hvi`); `chain_step_le` (`mul_le_mul_of_nonneg_left`
  against `nlinarith`); `thm_certified_chainfree`, the step bound `hstep'` (`by_cases` with `if_pos` / `if_neg`
  against `cases` on the Boolean `chain i`, each case closed by `exact`, the `if` on a Boolean literal reducing);
  `tail_chainfree` (`mul_pos (mul_pos two_pos hφ) hn0` against the same with `norm_num` for `0 < 2`;
  `Nat.cast_nonneg` against `exact_mod_cast Nat.zero_le`; `mul_le_mul` against `nlinarith`; the field steps `hmul` and
  `hfin`: `field_simp; ring`, then `field_simp`, against `linear_combination` with `hki` and `hni`).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.ChainFree

open ProveDog.DecisionTheory.L1MDE.CertifiedSearch (arc)
open ProveDog.DecisionTheory.L1MDE.CertifiedSearch (cherry_step thm_certified)

/-! ### Helpers (private to this proof module): the integer exponent `1 - m` -/

/-- `2^(1-m) = 2 / 2^m`, the exponent `1 - m` an integer (`zpow`) and `m` a natural number. -/
private theorem chain_zpow_eq (m : ℕ) : (2 : ℝ) ^ ((1 : ℤ) - m) = 2 / 2 ^ m := by
  have h2 : (2 : ℝ) ≠ 0 := two_ne_zero
  first
  | exact zpow_one_sub_natCast₀ h2 m
  | (rw [zpow_sub₀ h2, zpow_one, zpow_natCast]; done)
  | (rw [show (1 : ℤ) - (m : ℤ) = 1 + -(m : ℤ) by omega, zpow_add₀ h2, zpow_one, zpow_neg, zpow_natCast,
       div_eq_mul_inv]; done)

/-- `2 - 2/2^m ≤ m` for every `m : ℕ`: both sides are `0` at `m = 0` and `1` at `m = 1`, and for `m ≥ 2`,
`2 - 2/2^m < 2 ≤ m`. -/
private theorem chain_factor_le (m : ℕ) : 2 - 2 / (2 : ℝ) ^ m ≤ (m : ℝ) := by
  rcases (show m < 2 ∨ 2 ≤ m by omega) with h | h
  · rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
    · first
      | (norm_num; done)
      | (simp; done)
    · first
      | (norm_num; done)
      | (simp; done)
  · have h2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast h
    have hpos : (0 : ℝ) < 2 / 2 ^ m := by
      first
      | exact div_pos two_pos (pow_pos two_pos m)
      | exact div_pos (by norm_num) (pow_pos (by norm_num) m)
    linarith

/-! ### Lem-ChainFree (ii): the length of a chain step -/

/-- **Lem-ChainFree (ii), the chain step.** The `c` of the `n` training points in a cell `w_0` of volume `v` are spread
over the cell `w_m ⊇ w_0` of volume `2^m v`. Before, the height is `c/(n v)` on `w_0` and `0` on `w_m \ w_0`, of volume
`(2^m - 1) v`; after, it is `c/(n 2^m v)` on all of `w_m`; the histograms agree off `w_m`. The `L1` change is
`c (2 - 2^(1-m)) / n`. It holds for every `m` (at `m = 0` both sides are `0`), so the book's `m ≥ 1` is not assumed. -/
theorem chain_step (c n v : ℝ) (m : ℕ) (hn : 0 < n) (hv : 0 < v) (hc : 0 ≤ c) :
    v * |c / (n * v) - c / (n * (2 ^ m * v))|
      + (2 ^ m - 1) * v * |0 - c / (n * (2 ^ m * v))| = c * (2 - (2 : ℝ) ^ ((1 : ℤ) - m)) / n := by
  have hn0 : n ≠ 0 := ne_of_gt hn
  have hv0 : v ≠ 0 := ne_of_gt hv
  have hp : (0 : ℝ) < 2 ^ m := by
    first
    | exact pow_pos two_pos m
    | exact pow_pos (by norm_num) m
  have hp0 : (2 : ℝ) ^ m ≠ 0 := ne_of_gt hp
  have hp1 : (1 : ℝ) ≤ 2 ^ m := by
    first
    | exact one_le_pow₀ one_le_two
    | exact one_le_pow₀ (by norm_num)
  have hden : 0 < n * (2 ^ m * v) := mul_pos hn (mul_pos hp hv)
  have hx : 0 ≤ c / (n * (2 ^ m * v)) := div_nonneg hc hden.le
  -- the two cancellations the direct alternatives use
  have hpi : (2 : ℝ) ^ m * ((2 : ℝ) ^ m)⁻¹ = 1 := mul_inv_cancel₀ hp0
  have hvi : v * v⁻¹ = 1 := mul_inv_cancel₀ hv0
  -- on `w_0` the height falls by `c (2^m - 1) / (n 2^m v) ≥ 0`
  have hA : c / (n * v) - c / (n * (2 ^ m * v)) = c * (2 ^ m - 1) / (n * (2 ^ m * v)) := by
    first
    | (field_simp; ring; done)
    | (field_simp; done)
    | linear_combination (-(c / (n * v))) * hpi
  have hA0 : 0 ≤ c * (2 ^ m - 1) / (n * (2 ^ m * v)) :=
    div_nonneg (mul_nonneg hc (sub_nonneg.mpr hp1)) hden.le
  -- on `w_m \ w_0` it rises from `0`
  have hB0 : 0 - c / (n * (2 ^ m * v)) ≤ 0 := by linarith
  rw [hA, abs_of_nonneg hA0, abs_of_nonpos hB0, chain_zpow_eq m]
  first
  | (field_simp; ring; done)
  | (field_simp; done)
  | linear_combination (2 * c / n * (v * v⁻¹)) * hpi + (2 * c / n * (1 - ((2 : ℝ) ^ m)⁻¹)) * hvi

/-- **Lem-ChainFree (ii), the bound by the counts.** `c (2 - 2^(1-m)) ≤ m c`: `n'` times a chain step's length is at
most the sum of the counts of the `m` nodes `w_1, ..., w_m` it merges, each holding the same `c` points. Shared equally
among them, it gives each node the bound `hlen` of CertifiedSearch's `total_arc_le`, as `|a - b| ≤ a + b` does for a
branching merge, so that `arc_c(0, H_c) ≤ D`. It holds for every `m` (at `m = 0` both sides are `0`). -/
theorem chain_step_le (c : ℝ) (m : ℕ) (hc : 0 ≤ c) :
    c * (2 - (2 : ℝ) ^ ((1 : ℤ) - m)) ≤ (m : ℝ) * c := by
  rw [chain_zpow_eq m, mul_comm (m : ℝ) c]
  first
  | exact mul_le_mul_of_nonneg_left (chain_factor_le m) hc
  | nlinarith [chain_factor_le m, hc]

/-! ### Thm-Certified along the chain-free path -/

/-- **Thm-Certified along `P_c`** (Lem-ChainFree (ii) and the paragraph after it; Cor-Certified (e), proof step 2).
The states of `P_c` are indexed `0, ..., L = H_c`. Step `i` is a chain step when `chain i`, of `m i` cells above a cell
of volume `v i` holding `c i` points, and a branching merge otherwise, of a cherry of volume `v i` whose halves hold
`a i` and `b i` points (`c i` is not read at a branching merge, nor `a i`, `b i` at a chain step).
- `hstep` is the `L1` triangle inequality `|err i - err (i+1)| ≤ ∫ |f_i - f_{i+1}|`, the integral written on the cells
  that change, as `chain_step` and CertifiedSearch's `cherry_step` model them.
- `d i` is the step's length as the search computes it from the counts (`1/n'` times the key of Dfn-ChainFree's
  least-difference rule): `c (2 - 2^(1-m)) / n'` or `|a - b| / n'`. So `arc d` is `arc_c`.
With every gap of `U` settled along `arc_c`, each score a lower bound on its state's error up to `Δbar` (`hscore`) and
the oracle inequality over `U` (`horacle`), as in `thm_certified`, the estimate's error `errHat` is at most
`3 (1 + ξ) err t + 3 ε0 + 4 Δbar` for every state `t` of `P_c`: at `t = 0`, the merged histogram `θ_0`, the bound that
step 2 of the proof of Cor-Certified (e) uses. -/
theorem thm_certified_chainfree (err score : ℕ → ℝ) (chain : ℕ → Bool) (a b c v : ℕ → ℝ) (m : ℕ → ℕ) (n : ℝ)
    (hn : 0 < n) (hv : ∀ i, 0 < v i) (hc : ∀ i, 0 ≤ c i)
    (hstep : ∀ i, |err i - err (i + 1)| ≤
      (if chain i then
        v i * |c i / (n * v i) - c i / (n * (2 ^ m i * v i))|
          + (2 ^ m i - 1) * v i * |0 - c i / (n * (2 ^ m i * v i))|
      else
        v i / 2 * |2 * a i / (n * v i) - (a i + b i) / (n * v i)|
          + v i / 2 * |2 * b i / (n * v i) - (a i + b i) / (n * v i)|))
    (d : ℕ → ℝ)
    (hd : ∀ i, d i = (if chain i then c i * (2 - (2 : ℝ) ^ ((1 : ℤ) - m i)) / n else |a i - b i| / n))
    (herr : ∀ t, 0 ≤ err t) (ξ ε0 Δbar errHat : ℝ) (hξ : 0 ≤ ξ) (hε : 0 ≤ ε0)
    (L : ℕ) (U : Finset ℕ) (h0 : 0 ∈ U) (hL : L ∈ U)
    (hscore : ∀ s ∈ U, 2 * (score s - Δbar) ≤ err s)
    (hsettled : ∀ s ∈ U, ∀ s' ∈ U, s < s' → (∀ u ∈ U, ¬ (s < u ∧ u < s')) → (∃ t, s < t ∧ t < s') →
        arc d s s' / 2 ≤ max (ξ * (score s + score s' - 2 * Δbar - arc d s s' / 2)) ε0)
    (horacle : ∀ u ∈ U, errHat ≤ 3 * err u + 4 * Δbar) :
    ∀ t ≤ L, errHat ≤ 3 * (1 + ξ) * err t + 3 * ε0 + 4 * Δbar := by
  -- the step lengths bound the change of the error: CertifiedSearch's one hypothesis on the path
  have hstep' : ∀ i, |err i - err (i + 1)| ≤ d i := by
    intro i
    refine le_trans (hstep i) (le_of_eq ?_)
    rw [hd i]
    first
    | (by_cases hch : chain i = true
       · rw [if_pos hch, if_pos hch]
         exact chain_step (c i) n (v i) (m i) hn (hv i) (hc i)
       · rw [if_neg hch, if_neg hch]
         exact cherry_step (a i) (b i) n (v i) hn (hv i))
    | (cases hch : chain i
       · exact cherry_step (a i) (b i) n (v i) hn (hv i)
       · exact chain_step (c i) n (v i) (m i) hn (hv i) (hc i))
  exact thm_certified err d score hstep' herr ξ ε0 Δbar errHat hξ hε L U h0 hL hscore hsettled horacle

/-! ### Cor-Certified (e): the tail -/

/-- **Cor-Certified (e), the tail** (proof step 1). With `|P_c| ≤ 3n` and `Δbar_n = sqrt(log(18 n^4) / (2 φ n))`, the
bound `2 |P_c|^2 e^{-2 φ n Δbar_n^2}` of Prop-OneDelta on `P_c` is at most `n^{-2}`, summable, so Borel-Cantelli
applies whatever the tails. `|P_c|` is the natural number `p`; `n` is a real `≥ 1`, as in CertifiedSearch's
`cor_certified_tail`. The book has `<`, from `|P_c| ≤ 3n' - 1 < 3n` (Lem-ChainFree (i), a later step); `≤` at
`|P_c| ≤ 3n` is the form that holds up to the bound itself, and it is all that Borel-Cantelli needs. -/
theorem tail_chainfree (n φ : ℝ) (p : ℕ) (hn : 1 ≤ n) (hφ : 0 < φ) (hp : (p : ℝ) ≤ 3 * n) :
    2 * (p : ℝ) ^ 2 * Real.exp (-(2 * φ * n) *
        (Real.sqrt (Real.log (18 * n ^ 4) / (2 * φ * n))) ^ 2) ≤ (n ^ 2)⁻¹ := by
  have hn0 : 0 < n := by linarith
  have hn0' : n ≠ 0 := ne_of_gt hn0
  have hφ0 : φ ≠ 0 := ne_of_gt hφ
  -- `18 n^4 ≥ 1`, so its logarithm is nonnegative
  have h4 : (1 : ℝ) ≤ n ^ 4 := one_le_pow₀ hn
  have hx : (1 : ℝ) ≤ 18 * n ^ 4 := by linarith
  have hpos : (0 : ℝ) < 18 * n ^ 4 := by linarith
  have hlog : 0 ≤ Real.log (18 * n ^ 4) := Real.log_nonneg hx
  have hden : 0 < 2 * φ * n := by
    first
    | exact mul_pos (mul_pos two_pos hφ) hn0
    | exact mul_pos (mul_pos (by norm_num) hφ) hn0
  -- the exponent: `-(2 φ n) Δbar_n^2 = -log(18 n^4)`
  rw [Real.sq_sqrt (div_nonneg hlog hden.le)]
  have hcancel : -(2 * φ * n) * (Real.log (18 * n ^ 4) / (2 * φ * n)) = -Real.log (18 * n ^ 4) := by
    have hne : 2 * φ * n ≠ 0 := ne_of_gt hden
    have hki : (2 * φ * n) * (2 * φ * n)⁻¹ = 1 := mul_inv_cancel₀ hne
    have hmul : (2 * φ * n) * (Real.log (18 * n ^ 4) / (2 * φ * n)) = Real.log (18 * n ^ 4) := by
      first
      | (field_simp; ring; done)
      | (field_simp; done)
      | linear_combination (Real.log (18 * n ^ 4)) * hki
    rw [neg_mul, hmul]
  rw [hcancel, Real.exp_neg, Real.exp_log hpos]
  -- `0 ≤ p ≤ 3 n` gives `p^2 ≤ 9 n^2`, and `(n^2)⁻¹ - 2 p^2 (18 n^4)⁻¹ = (9 n^2 - p^2) / (9 n^4)`
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := by
    first
    | exact Nat.cast_nonneg p
    | exact_mod_cast Nat.zero_le p
  have hp2 : (p : ℝ) ^ 2 ≤ 9 * n ^ 2 := by
    calc (p : ℝ) ^ 2 = (p : ℝ) * (p : ℝ) := by ring
      _ ≤ (3 * n) * (3 * n) := by
        first
        | exact mul_le_mul hp hp hp0 (by linarith)
        | nlinarith [hp, hp0]
      _ = 9 * n ^ 2 := by ring
  have hni : n * n⁻¹ = 1 := mul_inv_cancel₀ hn0'
  have hfin : (n ^ 2)⁻¹ - 2 * (p : ℝ) ^ 2 * (18 * n ^ 4)⁻¹ = (9 * n ^ 2 - (p : ℝ) ^ 2) / (9 * n ^ 4) := by
    first
    | (field_simp; ring; done)
    | (field_simp; done)
    | linear_combination (-(n⁻¹ ^ 2 * (1 + n * n⁻¹))) * hni
  have hnn : 0 ≤ (9 * n ^ 2 - (p : ℝ) ^ 2) / (9 * n ^ 4) :=
    div_nonneg (sub_nonneg.mpr hp2) (by linarith)
  linarith

end ProveDog.DecisionTheory.L1MDE.ChainFree

#print axioms ProveDog.DecisionTheory.L1MDE.ChainFree.chain_step
#print axioms ProveDog.DecisionTheory.L1MDE.ChainFree.chain_step_le
#print axioms ProveDog.DecisionTheory.L1MDE.ChainFree.thm_certified_chainfree
#print axioms ProveDog.DecisionTheory.L1MDE.ChainFree.tail_chainfree
