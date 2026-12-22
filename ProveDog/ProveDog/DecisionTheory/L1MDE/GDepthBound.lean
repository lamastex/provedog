/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Depth
public import ProveDogDefs.ProveDog.RegularPaving.ThresholdPaving
public import ProveDogDefs.ProveDog.RegularPaving.CountMap
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import ProveDog.ProveDog.DecisionTheory.L1MDE.Depth
public import ProveDog.ProveDog.RegularPaving.ThresholdPaving
public import ProveDog.ProveDog.RegularPaving.CountMap
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Lem-Threshold (iii), the (G)-depth `D^G`: the proofs (the proof layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.GDepthBound. Of the three layers (definitions, statements, proofs), this is the proof layer. The module has no
definition, so it has no Defs layer of its own. Its eight theorems are stated, with the same names, the same statements
and unproved bodies, in the Statements layer, `ProveDogStatements.ProveDog.DecisionTheory.L1MDE.GDepthBound`, which this
module never imports. It imports the Statements layer's own Defs layers (Depth's, for `gDepth`, and those of
ThresholdPaving, CountMap and Labels) and its Mathlib file (`Mathlib.Analysis.SpecialFunctions.Log.Base`, for
`Real.logb`); the proof modules of Depth (`le_gDepth`, `gDepth_le`, `condG_mono`, `condG_iff_gDepth_le`,
`condG_gDepth`, `gDepth_eq_zero_iff`, `leafSet_coarsen`, `leaf_length_le_gDepth`, `exists_leaf_length_eq_gDepth`,
`card_support_le_pow`), ThresholdPaving (`internal_depth_lt`, `isLeaf_cons_iff`, `isLeafD_iff`, `mem_leafSet`,
`card_leafSet_le`) and CountMap (`total_coarsen`, `atDepth_coarsen`), for their frozen theorems, cited, never re-proved;
and the two big-operator files of the green ThresholdPaving port (`Finset.sum_const`, `Finset.sum_le_sum`).

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module
`ProveDog/ProveDog/DecisionTheory/L1MDE/GDepthBound.lean` (namespace `ProveDog.DecisionTheory.L1MDE.GDepthBound`,
unchanged), with `IasCert.L1MDE.Labels`, `IasCert.L1MDE.CountMap`, `IasCert.L1MDE.ThresholdPaving` and
`ProveDog.L1MDE.Depth` read as the release's `ProveDog.RegularPaving.Labels`, `ProveDog.RegularPaving.CountMap`,
`ProveDog.RegularPaving.ThresholdPaving` and `ProveDog.DecisionTheory.L1MDE.Depth`. Depth's proof module is ported in
parallel and is cited by its frozen Statements names. The statements are unchanged. Every hypothesis is the
statement's own. No private helpers. No deprecated aliases: the namespace is unchanged and the Statements layer names
none. Where a proof departs from the source's:
- Order lemmas on `ℕ`: `le_rfl` (`total_le_two_pow_mul`, `card_leafSet_le_gDepth`) becomes `Nat.le_refl`; `le_trans`
  (`condG_of_cells_le_one`, `lem_threshold_iii`) becomes `Nat.le_trans`; `absurd hroot (not_lt.2 _)`
  (`gDepth_eq_one_add_max`, the root case) becomes the `gDepth_eq_zero_iff` bound as a `have`, then `exfalso` and
  `omega`; `Nat.mul_le_mul _ le_rfl` (`total_le_two_pow_mul`) becomes `Nat.mul_le_mul_right`, as in the green
  ThresholdPaving port.
- Where the source left a `by omega` argument, it gets its type: `Nat.cast_pos.2 (show 0 < cap by omega)`
  (`div_cap_le_two_pow_gDepth`, `logb_div_cap_le_gDepth`).
- `div_cap_le_two_pow_gDepth` states the source's cast step (`exact_mod_cast` of `total_le_two_pow_gDepth_mul`) as a
  `have` before the division step; `logb_div_cap_le_gDepth` states `0 < n / cap` and `n / cap <= 2^(D^G)` (the source's
  `div_pos` and `div_cap_le_two_pow_gDepth` arguments) as `have`s; `gDepth_eq_one_add_max` states the over-full parent
  (`cap < #(v)`) as a `have`.
- `first` keeps the source's step first and a direct proof second (and third), each closing its goal on its own, in:
  `gDepth_eq_one_add_max` (the root case: `rw [List.length_nil] at hlen` against `hlen.symm` by unfolding; the child
  case: `rcases` on the leaf's second clause with `hp.1` against ThresholdPaving's `isLeafD_iff` and `isLeaf_cons_iff`;
  `rw [← hlen, List.length_cons]` against `exact hlen` by unfolding); `total_le_two_pow_mul` (the sum as `rfl` against
  `unfold total Finsupp.sum`; `Nat.mul_le_mul_right` against `Nat.mul_le_mul`); `div_cap_le_two_pow_gDepth`
  (`div_le_iff₀` against `div_le_of_le_mul₀`); `logb_div_cap_le_gDepth` (`one_lt_two` against `exact_mod_cast` of
  `1 < 2` in `ℕ`; at `n = 0`, the source's `Nat.cast_zero`, `zero_div`, `Real.logb_zero`, `Nat.cast_nonneg` against
  `simp` and against the unfolded `logb` with `Real.log_zero`; at `n > 0`, the source's calc on
  `Real.logb_le_logb_of_le`, `Real.logb_pow`, `Real.logb_self_eq_one` against `Real.logb_le_iff_le_rpow` with
  `Real.rpow_natCast`, and against the unfolded `logb` with `div_le_iff₀`, `Real.log_pos`, `Real.log_pow` and
  `Real.log_le_log`).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.GDepthBound

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.CountMap ProveDog.RegularPaving.ThresholdPaving
  ProveDog.DecisionTheory.L1MDE.Depth

variable {cap M : ℕ} {c : CountMap}

/-! ### The value of `D^G` -/

/-- **Lem-Threshold (iii), "otherwise `1 + max {|u| : #(u) > cap}`".** Under (G) at the finest depth, when the root
holds more than `cap` points, some over-full node `u` has `|u| + 1 = D^G`, and every over-full node has
`|u| + 1 <= D^G`. -/
theorem gDepth_eq_one_add_max (hc : AtDepth M c) (hG : CondG M cap c) (hroot : cap < mass c []) :
    (∃ u : Label, cap < mass c u ∧ u.length + 1 = gDepth cap c M) ∧
      ∀ u : Label, cap < mass c u → u.length + 1 ≤ gDepth cap c M := by
  refine ⟨?_, fun u hu => le_gDepth hc hu (internal_depth_lt (u := u) hc hG hu)⟩
  obtain ⟨w, hw, hlen⟩ := exists_leaf_length_eq_gDepth (cap := cap) hc
  rw [mem_leafSet hc] at hw
  cases w with
  | nil =>
    have h0 : gDepth cap c M = 0 := by
      first
      | (rw [List.length_nil] at hlen
         exact hlen.symm)
      | exact hlen.symm
    have hle : mass c [] ≤ cap := (gDepth_eq_zero_iff hc hG).1 h0
    exfalso
    omega
  | cons b v =>
    have hv : cap < mass c v := by
      first
      | (rcases hw.2 with h0 | hp
         · exact absurd h0 (List.cons_ne_nil b v)
         · exact hp.1)
      | exact ((isLeaf_cons_iff b v).1 ((isLeafD_iff hc hG).1 hw)).2
    refine ⟨v, hv, ?_⟩
    first
    | (rw [← hlen, List.length_cons]; done)
    | exact hlen

/-! ### `2^(D^G) >= n / cap` -/

/-- **Lem-Threshold (iii), the counting step.** Under (G) at depth `D`, on a count map at depth `D`, the at most `2^D`
occupied depth-`D` cells each hold at most `cap` points: `n <= 2^D * cap`. -/
theorem total_le_two_pow_mul {D : ℕ} {e : CountMap} (he : AtDepth D e) (hG : CondG D cap e) :
    total e ≤ 2 ^ D * cap :=
  calc total e = ∑ l ∈ e.support, e l := by
        first
        | rfl
        | (unfold total Finsupp.sum
           all_goals rfl)
    _ ≤ ∑ _l ∈ e.support, cap := Finset.sum_le_sum fun l hl => hG l (he l hl)
    _ = e.support.card * cap := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ 2 ^ D * cap := by
        first
        | exact Nat.mul_le_mul_right cap (card_support_le_pow he)
        | exact Nat.mul_le_mul (card_support_le_pow he) (Nat.le_refl cap)

/-- **Lem-Threshold (iii), `2^(D^G) >= n / cap`, multiplied out.** Under (G) at the finest depth,
`n <= 2^(D^G) * cap`: (G) holds at `D^G` (`condG_gDepth`). No `cap >= 1` is needed in this form. -/
theorem total_le_two_pow_gDepth_mul (hc : AtDepth M c) (hG : CondG M cap c) :
    total c ≤ 2 ^ gDepth cap c M * cap := by
  have h := total_le_two_pow_mul (cap := cap) (atDepth_coarsen hc (gDepth_le (cap := cap) hc))
    (condG_gDepth hc hG)
  rw [total_coarsen] at h
  exact h

/-- **Lem-Threshold (iii), `2^(D^G) >= n / cap`.** Under (G) at the finest depth and `cap >= 1`. -/
theorem div_cap_le_two_pow_gDepth (hc : AtDepth M c) (hG : CondG M cap c) (hcap : 1 ≤ cap) :
    (total c : ℝ) / cap ≤ 2 ^ gDepth cap c M := by
  have hcap0 : (0 : ℝ) < cap := Nat.cast_pos.2 (show 0 < cap by omega)
  have h : (total c : ℝ) ≤ 2 ^ gDepth cap c M * cap := by
    exact_mod_cast total_le_two_pow_gDepth_mul hc hG
  first
  | (rw [div_le_iff₀ hcap0]
     exact h)
  | exact div_le_of_le_mul₀ hcap0.le (pow_nonneg zero_le_two _) h

/-- **Lem-Threshold (iii), "so `D^G >= log2(n / cap)`".** Under (G) at the finest depth and `cap >= 1`. At `n = 0`
the left side is Mathlib's `logb 2 0 = 0`. -/
theorem logb_div_cap_le_gDepth (hc : AtDepth M c) (hG : CondG M cap c) (hcap : 1 ≤ cap) :
    Real.logb 2 ((total c : ℝ) / cap) ≤ (gDepth cap c M : ℝ) := by
  have h12 : (1 : ℝ) < 2 := by
    first
    | exact one_lt_two
    | exact_mod_cast (show (1 : ℕ) < 2 by omega)
  rcases Nat.eq_zero_or_pos (total c) with h0 | hpos
  · rw [h0]
    first
    | (rw [Nat.cast_zero, zero_div, Real.logb_zero]
       exact Nat.cast_nonneg _)
    | (simp; done)
    | (show Real.log (((0 : ℕ) : ℝ) / cap) / Real.log 2 ≤ (gDepth cap c M : ℝ)
       rw [Nat.cast_zero, zero_div, Real.log_zero, zero_div]
       exact_mod_cast Nat.zero_le (gDepth cap c M))
  · have hn : (0 : ℝ) < total c := Nat.cast_pos.2 hpos
    have hcap0 : (0 : ℝ) < cap := Nat.cast_pos.2 (show 0 < cap by omega)
    have hx : (0 : ℝ) < (total c : ℝ) / cap := div_pos hn hcap0
    have hle : (total c : ℝ) / cap ≤ 2 ^ gDepth cap c M := div_cap_le_two_pow_gDepth hc hG hcap
    first
    | (calc Real.logb 2 ((total c : ℝ) / cap) ≤ Real.logb 2 ((2 : ℝ) ^ gDepth cap c M) :=
            Real.logb_le_logb_of_le h12 hx hle
         _ = (gDepth cap c M : ℝ) := by rw [Real.logb_pow, Real.logb_self_eq_one h12, mul_one])
    | (rw [Real.logb_le_iff_le_rpow h12 hx, Real.rpow_natCast]
       exact hle)
    | (show Real.log ((total c : ℝ) / cap) / Real.log 2 ≤ (gDepth cap c M : ℝ)
       rw [div_le_iff₀ (Real.log_pos h12), ← Real.log_pow]
       exact Real.log_le_log hx hle)

/-! ### The leaves of `s*` -/

/-- **Lem-Threshold (iii), `|L(s*)| <= 1 + D^G floor(n / (cap + 1))`.** Lem-Threshold (i)'s count
(`card_leafSet_le`) at depth `D^G`, where `s*_{D^G} = s*` (`leafSet_coarsen`). With no (G) and no `cap >= 1` it holds
for `s*_M` and the `gDepth` of any count map; under (G) at `M` that is `s*` and `D^G`. -/
theorem card_leafSet_le_gDepth (hc : AtDepth M c) :
    (leafSet M cap c).card ≤ 1 + gDepth cap c M * (total c / (cap + 1)) := by
  have e : leafSet (gDepth cap c M) cap (coarsen (gDepth cap c M) c) = leafSet M cap c :=
    leafSet_coarsen hc (Nat.le_refl _) (gDepth_le (cap := cap) hc)
  have h := card_leafSet_le (cap := cap) (atDepth_coarsen hc (gDepth_le (cap := cap) hc))
  rw [e, total_coarsen] at h
  exact h

/-! ### "`D^G` is finite", in the count model -/

/-- **Lem-Threshold (iii), "if the points are distinct, `D^G` is finite", the count model's analogue.** When every
depth-`M` cell holds at most one point (the depth-`M` cells separate the points) and `cap >= 1`, (G) holds at `M`, so
`D^G <= M`. That cells of some finite depth separate distinct points of `R^d` is not here (it rests on
Lem-Aspect (iv)). -/
theorem condG_of_cells_le_one (h1 : ∀ l : Label, l.length = M → c l ≤ 1) (hcap : 1 ≤ cap) : CondG M cap c :=
  fun l hl => Nat.le_trans (h1 l hl) hcap

/-! ### Lem-Threshold (iii) -/

/-- **Lem-Threshold (iii).** For a count map at a finest depth `M` with (G) at `M` (`D^G <= M`, the model's
"`D^G` is finite"): (G) at `D` gives (G) at every `D' >= D`, and `s*_{D'} = s*` for `D' <= M` (`condG_mono`,
`condG_iff_gDepth_le`, `leafSet_coarsen`); for `D <= M`, (G) holds at `D` exactly when `D^G <= D`, so `D^G` is the
least depth at which (G) holds (`condG_iff_gDepth_le`); the leaves of `leafSet M cap c` are those of `s*`
(`mem_leafSet`, `isLeafD_iff`); `gDepth <= M` (`gDepth_le`, for every count map); `D^G = 0` exactly when
`#(rho) <= cap` (`gDepth_eq_zero_iff`); otherwise `D^G = 1 + max {|u| : #(u) > cap}` (`gDepth_eq_one_add_max`), the
depth of `s*` (`exists_leaf_length_eq_gDepth`, `leaf_length_le_gDepth`); `n <= 2^(D^G) * cap`
(`total_le_two_pow_gDepth_mul`), and with `cap >= 1`, `n / cap <= 2^(D^G)` and `log2(n / cap) <= D^G` over the reals
(`div_cap_le_two_pow_gDepth`, `logb_div_cap_le_gDepth`); and `|L(s*)| <= 1 + D^G floor(n / (cap + 1))`
(`card_leafSet_le_gDepth`).
The first conjunct takes `hG` from the setting, though the sentence needs none: for `D <= M`, (G) at `M` follows from
(G) at `D` (`condG_mono` up to `M`, then `coarsen_of_shallow`), and for `D' > M` the model's (G) at `D'` holds
vacuously, since no label is deeper than `M`. -/
theorem lem_threshold_iii (hc : AtDepth M c) (hG : CondG M cap c) :
    (∀ D D' : ℕ, D ≤ D' → CondG D cap (coarsen D c) →
      CondG D' cap (coarsen D' c) ∧ (D' ≤ M → leafSet D' cap (coarsen D' c) = leafSet M cap c)) ∧
    (∀ D : ℕ, D ≤ M → (CondG D cap (coarsen D c) ↔ gDepth cap c M ≤ D)) ∧
    (∀ u : Label, u ∈ leafSet M cap c ↔ IsLeaf cap c u) ∧
    gDepth cap c M ≤ M ∧
    (gDepth cap c M = 0 ↔ mass c [] ≤ cap) ∧
    (cap < mass c [] → (∃ u : Label, cap < mass c u ∧ u.length + 1 = gDepth cap c M) ∧
      ∀ u : Label, cap < mass c u → u.length + 1 ≤ gDepth cap c M) ∧
    (∃ u ∈ leafSet M cap c, u.length = gDepth cap c M) ∧
    (∀ u ∈ leafSet M cap c, u.length ≤ gDepth cap c M) ∧
    total c ≤ 2 ^ gDepth cap c M * cap ∧
    (1 ≤ cap → (total c : ℝ) / cap ≤ 2 ^ gDepth cap c M ∧
      Real.logb 2 ((total c : ℝ) / cap) ≤ (gDepth cap c M : ℝ)) ∧
    (leafSet M cap c).card ≤ 1 + gDepth cap c M * (total c / (cap + 1)) := by
  refine ⟨fun D D' hDD' hGD => ⟨condG_mono hc hDD' hGD, fun hD'M => ?_⟩,
    fun D hDM => condG_iff_gDepth_le hc hG hDM, fun u => (mem_leafSet hc).trans (isLeafD_iff hc hG),
    gDepth_le hc, gDepth_eq_zero_iff hc hG, gDepth_eq_one_add_max hc hG, exists_leaf_length_eq_gDepth hc,
    fun u hu => leaf_length_le_gDepth hc hu, total_le_two_pow_gDepth_mul hc hG,
    fun hcap => ⟨div_cap_le_two_pow_gDepth hc hG hcap, logb_div_cap_le_gDepth hc hG hcap⟩,
    card_leafSet_le_gDepth hc⟩
  have hgD : gDepth cap c M ≤ D := (condG_iff_gDepth_le hc hG (Nat.le_trans hDD' hD'M)).1 hGD
  exact leafSet_coarsen hc (Nat.le_trans hgD hDD') hD'M

end ProveDog.DecisionTheory.L1MDE.GDepthBound

#print axioms ProveDog.DecisionTheory.L1MDE.GDepthBound.gDepth_eq_one_add_max
#print axioms ProveDog.DecisionTheory.L1MDE.GDepthBound.total_le_two_pow_mul
#print axioms ProveDog.DecisionTheory.L1MDE.GDepthBound.total_le_two_pow_gDepth_mul
#print axioms ProveDog.DecisionTheory.L1MDE.GDepthBound.div_cap_le_two_pow_gDepth
#print axioms ProveDog.DecisionTheory.L1MDE.GDepthBound.logb_div_cap_le_gDepth
#print axioms ProveDog.DecisionTheory.L1MDE.GDepthBound.card_leafSet_le_gDepth
#print axioms ProveDog.DecisionTheory.L1MDE.GDepthBound.condG_of_cells_le_one
#print axioms ProveDog.DecisionTheory.L1MDE.GDepthBound.lem_threshold_iii
