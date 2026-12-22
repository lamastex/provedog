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
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Lem-Threshold (iii), the (G)-depth `D^G`: the statements (the Statements layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.GDepthBound. This is the `ProveDogStatements` layer: every theorem of
the proof module, with the SAME name and statement and a `sorry` body. The module has no definition, so it has no Defs
layer of its own: this file imports only Defs layers (Depth's, for `gDepth`, and those of ThresholdPaving, CountMap and
Labels) and Mathlib, never a proof module, and it is never imported together with the proof module. It is its own Lake
target, outside `lake check` (`sorryAx` is not a standard axiom): comparator's challenge side, the proof module its
solution side. Its Mathlib import is the proof module's (`Real.logb`, from
`Mathlib.Analysis.SpecialFunctions.Log.Base`), so that each statement elaborates with the same instances on both sides.

Split from the v4.32 development's `ProveDog.ProveDog.DecisionTheory.L1MDE.GDepthBound` (already at its home; the
namespace `ProveDog.DecisionTheory.L1MDE.GDepthBound` is unchanged). The statement texts are unchanged: only the
namespaces opened move, from ProveDog's v4.32 development modules `L1MDE.Labels`, `L1MDE.CountMap` and
`L1MDE.ThresholdPaving` and Depth's old namespace `ProveDog.L1MDE.Depth` to `ProveDog.RegularPaving.Labels`,
`ProveDog.RegularPaving.CountMap`, `ProveDog.RegularPaving.ThresholdPaving` and
`ProveDog.DecisionTheory.L1MDE.Depth`, where the same definitions (`Label`, `CountMap`, `AtDepth`, `mass`, `total`,
`coarsen`, `CondG`, `leafSet`, `IsLeaf`, `gDepth`) now live.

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
  sorry

/-! ### `2^(D^G) >= n / cap` -/

/-- **Lem-Threshold (iii), the counting step.** Under (G) at depth `D`, on a count map at depth `D`, the at most `2^D`
occupied depth-`D` cells each hold at most `cap` points: `n <= 2^D * cap`. -/
theorem total_le_two_pow_mul {D : ℕ} {e : CountMap} (he : AtDepth D e) (hG : CondG D cap e) :
    total e ≤ 2 ^ D * cap := by
  sorry

/-- **Lem-Threshold (iii), `2^(D^G) >= n / cap`, multiplied out.** Under (G) at the finest depth,
`n <= 2^(D^G) * cap`: (G) holds at `D^G` (`condG_gDepth`). No `cap >= 1` is needed in this form. -/
theorem total_le_two_pow_gDepth_mul (hc : AtDepth M c) (hG : CondG M cap c) :
    total c ≤ 2 ^ gDepth cap c M * cap := by
  sorry

/-- **Lem-Threshold (iii), `2^(D^G) >= n / cap`.** Under (G) at the finest depth and `cap >= 1`. -/
theorem div_cap_le_two_pow_gDepth (hc : AtDepth M c) (hG : CondG M cap c) (hcap : 1 ≤ cap) :
    (total c : ℝ) / cap ≤ 2 ^ gDepth cap c M := by
  sorry

/-- **Lem-Threshold (iii), "so `D^G >= log2(n / cap)`".** Under (G) at the finest depth and `cap >= 1`. At `n = 0`
the left side is Mathlib's `logb 2 0 = 0`. -/
theorem logb_div_cap_le_gDepth (hc : AtDepth M c) (hG : CondG M cap c) (hcap : 1 ≤ cap) :
    Real.logb 2 ((total c : ℝ) / cap) ≤ (gDepth cap c M : ℝ) := by
  sorry

/-! ### The leaves of `s*` -/

/-- **Lem-Threshold (iii), `|L(s*)| <= 1 + D^G floor(n / (cap + 1))`.** Lem-Threshold (i)'s count
(`card_leafSet_le`) at depth `D^G`, where `s*_{D^G} = s*` (`leafSet_coarsen`). With no (G) and no `cap >= 1` it holds
for `s*_M` and the `gDepth` of any count map; under (G) at `M` that is `s*` and `D^G`. -/
theorem card_leafSet_le_gDepth (hc : AtDepth M c) :
    (leafSet M cap c).card ≤ 1 + gDepth cap c M * (total c / (cap + 1)) := by
  sorry

/-! ### "`D^G` is finite", in the count model -/

/-- **Lem-Threshold (iii), "if the points are distinct, `D^G` is finite", the count model's analogue.** When every
depth-`M` cell holds at most one point (the depth-`M` cells separate the points) and `cap >= 1`, (G) holds at `M`, so
`D^G <= M`. That cells of some finite depth separate distinct points of `R^d` is not here (it rests on
Lem-Aspect (iv)). -/
theorem condG_of_cells_le_one (h1 : ∀ l : Label, l.length = M → c l ≤ 1) (hcap : 1 ≤ cap) : CondG M cap c := by
  sorry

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
  sorry

end ProveDog.DecisionTheory.L1MDE.GDepthBound
