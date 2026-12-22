/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Consistency
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.SEB
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.PQThreshold
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Exact
public import ProveDogDefs.ProveDog.DecisionTheory.VC.CorCoarsen
public import ProveDogDefs.ProveDog.RegularPaving.Cube
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import ProveDogDefs.ProveDog.RegularPaving.CountMap
public import ProveDogDefs.ProveDog.RegularPaving.ThresholdPaving
public import ProveDogDefs.ProveDog.RegularPaving.Union
public import ProveDogDefs.ProveDog.DecisionTheory.VC.Coarsen
public import ProveDogDefs.ProveDog.DecisionTheory.VC.EmpiricalHoeffding
public import ProveDogDefs.ProveDog.DecisionTheory.VC.GlivenkoCantelli
public import ProveDogDefs.ProveDog.DecisionTheory.VC.HistogramDev
public import ProveDog.ProveDog.DecisionTheory.L1MDE.SEB
public import ProveDog.ProveDog.DecisionTheory.L1MDE.PQThreshold
public import ProveDog.ProveDog.DecisionTheory.L1MDE.Exact
public import ProveDog.ProveDog.DecisionTheory.VC.CorCoarsen
public import ProveDog.ProveDog.DecisionTheory.VC.Coarsen
public import ProveDog.ProveDog.DecisionTheory.VC.EmpiricalSLLN
public import ProveDog.ProveDog.RegularPaving.Cube
public import ProveDog.ProveDog.RegularPaving.ThresholdPaving
public import ProveDog.ProveDog.RegularPaving.Labels
public import ProveDog.ProveDog.RegularPaving.Union
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
public import Mathlib.MeasureTheory.MeasurableSpace.Constructions
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.MeasureTheory.Measure.Map
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.OuterMeasure.AE
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Pi
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.ProperSpace
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Finite
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.ENNReal.Real
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Archimedean.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Nat.Cast.Order.Field
public import Mathlib.Data.Int.Order.Basic
public import Mathlib.Data.Finset.Empty
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max
public import Mathlib.Logic.Equiv.List
public import Mathlib.Logic.Pairwise
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.SplitIfs
public import Mathlib.Tactic.GCongr

/-!
# Thm-Consistency, SEBTreeMC is `L_1`-consistent: the proofs (the proof layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.Consistency. Of the three layers (definitions, statements, proofs), this is the proof layer. The one
definition (`SEBTerminal`, a terminal state of SEBTreeMC) lives in the Defs layer,
`ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Consistency`, and each theorem below is stated, with the same name, the same
statement and an unproved body, in the Statements layer, `ProveDogStatements.ProveDog.DecisionTheory.L1MDE.Consistency`,
which this module never imports. It imports the Defs layers of the Statements layer (this module's, SEB, PQThreshold,
CorCoarsen, Cube, Labels, CountMap, ThresholdPaving, Coarsen, EmpiricalHoeffding, GlivenkoCantelli, HistogramDev) and
of Exact and Union; the proof modules of SEB (for `sebRun_inv`, `exists_of_not_countCrit`,
`maxLeaf_mem_internalSet`), PQThreshold (for `split_leaf_le`, `splitRun_order`, `splitRun_inv`), Exact (for
`ancClosed_insert_leaf`), Union (for `ancClosed_empty`), ThresholdPaving (for `mass_child_le`, `mem_leavesOf`,
`card_leavesOf`, `mem_internalAt`, `card_internalSet_le`, `mass_le_mass_truncate`), Labels (for `truncate_length`,
`enc_bounds`, `enc_injective`), Cube (for `measurableSet_cell`, `mem_upTo`, `volume_cell_ne_top`,
`volume_cell_small`), EmpiricalSLLN (for `cnt_div_tendsto_all`), and, ported in parallel, CorCoarsen (for `mem_oshallow`,
`measurableSet_ocell`, `osmall`, `ocell_ne_top`, `leafLab_mem`, `disjoint_ppt`, `cover_ppt`, `card_cellTraces_le`,
`atDepth_cmap`, `total_cmap`, `mass_cmap`, `cnt_nonneg_rp`, `cnt_biUnion_le_rp`, `cell_prob_small`) and Coarsen (for
`consistency_of_coarsening`), each cited under its frozen Statements name, never re-proved; and narrow Mathlib (the
Statements layer's files, with the tactic files `Linarith`, `Positivity`, `Ring`, `NormNum`, `SplitIfs`, `GCongr`).

THE MODEL is SEB's. SEBTreeMC with depth cap `D` is the splitting queue of `ψ_D` from the root (PQThreshold's
`SplitRun (psiD D c) ∅ k θ x`, any tie-breaking), splitting while the count criterion fails and the paving has fewer
than `mbar` leaves, and stopped by the count criterion or the leaf cap; `SEBTerminal D cap mbar c S` says that `S` is
the split set at the stop of such a run. The sample's count map is CorCoarsen's `cmap D x`, and the partition is
CorCoarsen's `ppt mbar S` (the leaves of `S`, padded with empty cells to `mbar` cells). The proof is
`CorCoarsen.cor_coarsen`'s, through Coarsen's `consistency_of_coarsening` (Lugosi-Nobel Theorem 1, with (c) replaced by
(M2)): (a) and (b) because a terminal state is a tree with at most `mbar_n` leaves (`sebTerminal_good`); (M2) without
the monograph's `c_n`, by the bound `max(cap_n, n / M)` on every shallow leaf once `mbar_n > H M` (`sebTerminal_leaf`,
`sebTerminal_leaf_le`, `shallow_cnt_le_of_bound`), with `H` from CorCoarsen's `cell_prob_small` and the strong law on the
cells of depth `<= H` (`cnt_div_tendsto_all`).

DIFFERENCES FROM THE MONOGRAPH, STATED PLAINLY (the v4.32 module's list, kept): (1) the root box is the half-open cube
`[-1,1)^d` and `P` is supported on it (`hroot`), as in `cor_coarsen`; (2) the reference measure `ν` is any regular
measure whose cells have finite mass shrinking with depth (`hcellfin`, `hνsmall`); Lebesgue measure, the monograph's,
satisfies both (`thm_consistency_volume`); (3) the depth cap `D_n` is finite; (4) `mbar_n >= 1` for every `n`
(`hmbar1`); (5) each partition is padded to `mbar_n` cells with empty cells, and (b) counts `8^mbar_n` labelled traces;
(6) (M2) is proved without `c_n`. Not here: `D_n = ∞`; the law of the ties; a data-chosen root box.

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module
`ProveDog/ProveDog/DecisionTheory/L1MDE/Consistency.lean` (namespace `ProveDog.DecisionTheory.L1MDE.Consistency`,
unchanged). The source's shared `ProveDog.DecisionTheory.VC` and `ProveDog.DecisionTheory.VC.RP` are read as the
release's per-module namespaces (CorCoarsen, Cube, Coarsen, EmpiricalHoeffding, GlivenkoCantelli, HistogramDev,
EmpiricalSLLN), `IasCert.L1MDE.Labels`, `IasCert.L1MDE.CountMap`, `IasCert.L1MDE.ThresholdPaving` as
`ProveDog.RegularPaving.Labels`, `ProveDog.RegularPaving.CountMap`, `ProveDog.RegularPaving.ThresholdPaving`,
`ProveDog.L1MDE.PQThreshold` as `ProveDog.DecisionTheory.L1MDE.PQThreshold`, `IasCert.L1MDE.Exact` as
`ProveDog.DecisionTheory.L1MDE.Exact` and `ProveDog.L1MDE.Union` as `ProveDog.RegularPaving.Union`. The source's
definition `SEBTerminal` is the Defs layer's; this module defines nothing. The statements are the Statements layer's, in
its order; one statement's text differs from the source's, to the same constant (`exists_maxLeaf_psiD` names
PQThreshold's `IsMaxLeaf` by its release name). Every hypothesis is the statement's own. Where a proof departs from the
source's:
- OPEN: the Statements layer's `open` lines exactly, so the theorems the source opened beside the definitions are named
  in full: PQThreshold's `split_leaf_le`, `splitRun_order`, `splitRun_inv` and `IsMaxLeaf`, SEB's `sebRun_inv`,
  `exists_of_not_countCrit` and `maxLeaf_mem_internalSet`, Exact's `ancClosed_insert_leaf`, Union's `ancClosed_empty`
  and EmpiricalSLLN's `cnt_div_tendsto_all`.
- MOVED LEMMAS: the source's `CorMergeNoG.cell_prob_small` is cited at its release home,
  `ProveDog.DecisionTheory.VC.CorCoarsen.cell_prob_small`, and `CorMergeNoG.volume_cell_ne_top` /
  `CorMergeNoG.volume_cell_small` at theirs, `ProveDog.RegularPaving.Cube.volume_cell_ne_top` /
  `ProveDog.RegularPaving.Cube.volume_cell_small` (statements unchanged). No name of CorMergeNoG's own Statements is used,
  so its proof module is not imported (narrow imports); the source imported it for these three lemmas only.
- Two private helpers, never in Defs: `consistency_psiD_of_lt_aux` and `consistency_psiD_of_not_lt_aux` evaluate `psiD`
  at depth `< D` and `>= D`. They are the green SEB port's `seb_psiD_of_lt_aux` / `seb_psiD_of_not_lt_aux` (private
  there), copied verbatim under new names; they serve only the second alternatives of `first` below.
- `prioMono_psiD`: `hlen` is a `first` (the source's `simp only [List.length_cons]`, then `rfl`); the source's
  `unfold psiD` with `split_ifs <;> omega` is kept first, against a case split on `Nat.lt_or_ge` rewriting by the helpers.
- `sebRun_lt_mbar`, `sebTerminal_good`, `sebTerminal_leaf`: `sebRun_inv` names its implicit `(cap := cap)`; `le_rfl` on
  `ℕ` becomes `Nat.le_refl`.
- `sebTerminal_leaf`: `right` becomes `refine Or.inr ?_`; `Finset.notMem_empty` stands in a `first` with `simp at h0`
  (as the green SEB port's `sebRun_inv`); `h1` and `h2` are stated with their types on `psiD`; the last step, the
  source's `le_trans` on `ℤ`, `unfold psiD`, the deprecated `if_pos` / `if_neg` rewrites, `by_cases` and
  `exact_mod_cast`, is kept first, against the helpers' rewrites of `h1` and `h2`, a case split on `Nat.lt_or_ge` and
  `omega`.
- `mem_internalSet_of_lt`: the `(by omega)` argument of `mem_internalAt` is given its type, `show u.length ≤ D by omega`
  (PORT LESSON 4, as the green ThresholdPaving's `mem_internalSet_iff`).
- `sebTerminal_leaf_le`: `right` becomes `refine Or.inr ?_`; the two `by_contra` (with `not_le.1`, `not_lt.1`) become
  case splits on `Nat.lt_or_ge`; `lt_of_lt_of_le` becomes `Nat.lt_of_lt_of_le`.
- `sebRun_exists_aux`: `not_le.1` on `ℕ` becomes `Nat.not_le.1`; the `show`s name `IsMaxLeaf` by its release name.
- `shallow_cnt_le_of_bound`: `hsel` is a `first` (the source's term `if_pos hS`, deprecated, against `unfold sel` with
  `simp [hS]`); `h0` (the source's `simp [ocell, cnt]` against `unfold cnt` with `simp [ocell]`); `hsub`'s unfolding
  step (the source's `simp only [shallowNodes, ...]` against `unfold shallowNodes` with `Finset.mem_image` and
  `Finset.mem_filter`) and its last step (`Finset.mem_insert_of_mem` against `Finset.mem_insert` with `Or.inr`); the
  source's `set ... with hs` becomes `generalize hs : ... = s` and the image-subset step a `have` (the green
  ThresholdPaving's `shallow_leaves_mass_le`, the same count), its `(by norm_num)` for `0 < 2` becomes `(by omega)`; the
  `rw [...]; rfl` ending becomes `rw [...]` then `all_goals rfl` (PORT LESSON 5).
- `thm_consistency`: `hb`'s pointwise equation is a `first` (the source's `push_cast`, `Real.log_pow`, `ring`, against
  `Nat.cast_pow` first); `hAM` (the source's `mul_one_div` with `div_lt_div_iff₀` against a `ring` equation and
  `div_lt_iff₀`); in `hdeep`, `hw.le` / `hw.ge` become `Nat.le_of_eq`, the source's `rw [div_lt_div_iff₀, one_mul,
  ← mass_cmap] at h4` with `exact_mod_cast` moves into the proof of `h5` as a `first` (against `div_lt_iff₀`, a `ring`
  equation, `lt_div_iff₀`, `← mass_cmap`), and `le_trans` / `h5.le` become `Nat.le_trans` / `Nat.le_of_lt`; in
  `hcount`, `e1` (`Nat.div_add_mod` against `Nat.mod_add_div` with `omega`) and `e4` (`Nat.div_le_of_le_mul` against a
  case split on `Nat.lt_or_ge` with `Nat.le_div_iff_mul_le`, `Nat.add_mul`, `Nat.mul_comm` and `omega`); in `hleaf`,
  `Nat.cast_div_le` against `le_div_iff₀` with `Nat.le_div_iff_mul_le`; the `calc`'s first step
  (`div_le_div_of_nonneg_right` against `gcongr`), its equation (the source's rewrites against a `ring` equation, then
  `div_self` and `mul_one`) and its strict step (`add_lt_add` against `linarith`); and `consistency_of_coarsening`'s
  `hD1` (`Nat.one_le_pow` against `positivity` and `omega`).
- `first` keeps the source's step first and a direct proof after it, each closing its goal on its own (PORT LESSON 6),
  at exactly the places listed above.
- Every other step is the source's own. Outside names: used by a green release proof module, or by the v4.32 source.
  No name rests on the v4.32 Mathlib alone.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.Consistency

open MeasureTheory ProbabilityTheory Filter Finset Topology
open ProveDog.DecisionTheory.VC.CorCoarsen ProveDog.RegularPaving.Cube ProveDog.DecisionTheory.VC.Coarsen
  ProveDog.DecisionTheory.VC.EmpiricalHoeffding ProveDog.DecisionTheory.VC.GlivenkoCantelli
  ProveDog.DecisionTheory.VC.HistogramDev
open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.CountMap ProveDog.RegularPaving.ThresholdPaving
open ProveDog.DecisionTheory.L1MDE.PQThreshold (SplitRun PrioMono)
open ProveDog.DecisionTheory.L1MDE.SEB (CountCrit psiD)
open scoped ENNReal Classical

variable {d : ℕ} [NeZero d]

/-! ### SEBTreeMC's terminal states, and how much a shallow leaf holds -/

section Run

variable {D cap mbar : ℕ} {c : CountMap}

/-! #### Helpers (private to this proof module) -/

/-- At depth `< D`, `ψ_D` is the count (the green SEB port's `seb_psiD_of_lt_aux`). -/
private theorem consistency_psiD_of_lt_aux {u : Label} (h : u.length < D) : psiD D c u = (mass c u : ℤ) := by
  first
  | (unfold psiD
     simp [h]
     done)
  | (unfold psiD
     split <;> (first | rfl | contradiction))
  | (show (if u.length < D then (mass c u : ℤ) else -1) = (mass c u : ℤ)
     rw [if_pos h])

/-- At depth `>= D`, `ψ_D` is `-1` (the green SEB port's `seb_psiD_of_not_lt_aux`). -/
private theorem consistency_psiD_of_not_lt_aux {u : Label} (h : ¬ u.length < D) : psiD D c u = -1 := by
  first
  | (unfold psiD
     simp [h]
     done)
  | (unfold psiD
     split <;> (first | rfl | contradiction))
  | (show (if u.length < D then (mass c u : ℤ) else -1) = -1
     rw [if_neg h])

/-! #### The theorems -/

/-- **`ψ_D` is a monotone priority** (PQThreshold's `PrioMono`): a child of depth `< D` holds at most its parent's
points, and a deeper child has priority `-1`. -/
theorem prioMono_psiD (hc : AtDepth D c) : PrioMono (psiD D c) := by
  intro b u
  have hm := mass_child_le hc b u
  have hlen : (b :: u).length = u.length + 1 := by
    first
    | (simp only [List.length_cons]; done)
    | rfl
  first
  | (unfold psiD
     split_ifs <;> omega)
  | (rcases Nat.lt_or_ge (b :: u).length D with h1 | h1
     · rw [consistency_psiD_of_lt_aux (c := c) h1,
         consistency_psiD_of_lt_aux (c := c) (show u.length < D by omega)]
       omega
     · rw [consistency_psiD_of_not_lt_aux (c := c) (show ¬ (b :: u).length < D by omega)]
       rcases Nat.lt_or_ge u.length D with h2 | h2
       · rw [consistency_psiD_of_lt_aux (c := c) h2]
         omega
       · rw [consistency_psiD_of_not_lt_aux (c := c) (show ¬ u.length < D by omega)]
         all_goals omega)

/-- Along a run of SEBTreeMC with leaf cap `mbar ≥ 1`, the number of splits stays below `mbar`: each split is made with
fewer than `mbar` leaves, one more than the splits before it (the step of SEB's `lem_seb_noG`). -/
theorem sebRun_lt_mbar (hc : AtDepth D c) (hmbar : 1 ≤ mbar) {k : ℕ} {θ : ℕ → Finset Label}
    {x : ℕ → Label} (hrun : SplitRun (psiD D c) ∅ k θ x)
    (hgo : ∀ j < k, ¬ CountCrit D cap c (θ j) ∧ (leavesOf (θ j)).card < mbar) : k < mbar := by
  rcases Nat.eq_zero_or_pos k with h0 | hpos
  · omega
  · obtain ⟨hI', -, hcard'⟩ := ProveDog.DecisionTheory.L1MDE.SEB.sebRun_inv (cap := cap) hc hrun
      (fun j hj => (hgo j hj).1) (k - 1) (by omega)
    have hL := card_leavesOf hI'
    have hlt := (hgo (k - 1) (by omega)).2
    omega

/-- **Thm-Consistency's partitions, (a) and (b).** A terminal state of SEBTreeMC with leaf cap `mbar ≥ 1` is a tree
with at most `mbar` leaves (CorCoarsen's `Good`), whatever the tie-breaking and whichever rule stopped it. -/
theorem sebTerminal_good (hc : AtDepth D c) (hmbar : 1 ≤ mbar) {S : Finset Label}
    (h : SEBTerminal D cap mbar c S) : Good mbar S := by
  obtain ⟨k, θ, x, hrun, hgo, -, rfl⟩ := h
  obtain ⟨hI, -, hcard⟩ := ProveDog.DecisionTheory.L1MDE.SEB.sebRun_inv (cap := cap) hc hrun
    (fun j hj => (hgo j hj).1) k (Nat.le_refl k)
  have hk := sebRun_lt_mbar hc hmbar hrun hgo
  refine ⟨hI, ?_⟩
  rw [card_leavesOf hI]
  omega

/-- **Thm-Consistency's proof, "how many points a shallow leaf holds"** (no `c_n`). Let `l` be a leaf of depth `< D`
of a terminal state `S`. If the count criterion stopped the run, `l` holds at most `cap` points. Otherwise the leaf
cap stopped it after `mbar - 1` splits, and `l` with the split nodes are `mbar` distinct nodes of depth `< D`, each
holding at least the points of `l` (Prop-PQThreshold (i): no leaf has a larger `ψ_D` than a split node). -/
theorem sebTerminal_leaf (hc : AtDepth D c) (hmbar : 1 ≤ mbar) {S : Finset Label}
    (h : SEBTerminal D cap mbar c S) {l : Label} (hl : l ∈ leavesOf S) (hlD : l.length < D) :
    mass c l ≤ cap ∨
      ((insert l S).card = mbar ∧ ∀ u ∈ insert l S, mass c l ≤ mass c u ∧ u.length < D) := by
  obtain ⟨k, θ, x, hrun, hgo, hstop, rfl⟩ := h
  have hinv := ProveDog.DecisionTheory.L1MDE.SEB.sebRun_inv (cap := cap) hc hrun (fun j hj => (hgo j hj).1)
  obtain ⟨hI, -, hcard⟩ := hinv k (Nat.le_refl k)
  have hk := sebRun_lt_mbar hc hmbar hrun hgo
  by_cases hcc : CountCrit D cap c (θ k)
  · exact Or.inl (hcc l hl hlD)
  · refine Or.inr ?_
    have hm : mbar ≤ (leavesOf (θ k)).card := hstop.resolve_left hcc
    have hL := card_leavesOf hI
    have hlnot : l ∉ θ k := ((mem_leavesOf hI).1 hl).1
    have hcard' : (insert l (θ k)).card = mbar := by
      rw [Finset.card_insert_of_notMem hlnot]
      omega
    refine ⟨hcard', fun u hu => ?_⟩
    rcases Finset.mem_insert.1 hu with hul | hu'
    · rw [hul]
      exact ⟨Nat.le_refl _, hlD⟩
    · obtain ⟨-, -, hmem⟩ := ProveDog.DecisionTheory.L1MDE.PQThreshold.splitRun_inv
        ProveDog.RegularPaving.Union.ancClosed_empty hrun k (Nat.le_refl k)
      rcases hmem u hu' with h0 | ⟨i, hi, hxi⟩
      · first
        | exact absurd h0 (Finset.notMem_empty u)
        | (simp at h0; done)
      · rw [← hxi]
        obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
        have hstep := hrun.2 k' (by omega)
        have hl' : l ∈ leavesOf (insert (x k') (θ k')) := by
          rw [← hstep.2]
          exact hl
        have h1 : psiD D c l ≤ psiD D c (x k') :=
          ProveDog.DecisionTheory.L1MDE.PQThreshold.split_leaf_le (prioMono_psiD hc) (hinv k' (by omega)).1
            hstep.1 hl'
        have h2 : psiD D c (x k') ≤ psiD D c (x i) :=
          ProveDog.DecisionTheory.L1MDE.PQThreshold.splitRun_order (prioMono_psiD hc)
            ProveDog.RegularPaving.Union.ancClosed_empty hrun i k' (by omega) (by omega)
        first
        | (have h3 := le_trans h1 h2
           unfold psiD at h3
           rw [if_pos hlD] at h3
           by_cases hxD : (x i).length < D
           · rw [if_pos hxD] at h3
             exact ⟨by exact_mod_cast h3, hxD⟩
           · rw [if_neg hxD] at h3
             exfalso
             omega)
        | (rw [consistency_psiD_of_lt_aux (c := c) hlD] at h1
           rcases Nat.lt_or_ge (x i).length D with hxD | hxD
           · rw [consistency_psiD_of_lt_aux (c := c) hxD] at h2
             exact ⟨by omega, hxD⟩
           · rw [consistency_psiD_of_not_lt_aux (c := c) (show ¬ (x i).length < D by omega)] at h2
             exfalso
             omega)

/-- A node of depth `< H <= D` holding more than `cap` points lies in `internalSet cap c H` (ThresholdPaving's
`mem_internalSet_iff`, read at a depth `H` shallower than the count map's). -/
theorem mem_internalSet_of_lt (hc : AtDepth D c) {H : ℕ} (hHD : H ≤ D) {u : Label} (hint : Internal cap c u)
    (hu : u.length < H) : u ∈ internalSet cap c H := by
  unfold internalSet
  rw [Finset.mem_biUnion]
  exact ⟨u.length, Finset.mem_range.2 hu, (mem_internalAt hc (show u.length ≤ D by omega)).2 ⟨rfl, hint⟩⟩

/-- **Thm-Consistency's proof, the bound on a shallow leaf** (no `c_n`). If every node of depth `>= H` (`H <= D`)
holds at most `t` points, and `mbar > H * floor(n / (t + 1))`, then every leaf of depth `< D` of a terminal state
holds at most `cap` or at most `t` points: otherwise the `mbar` nodes of `sebTerminal_leaf` would all hold more than
`t` points, so all have depth `< H`, and there are at most `H * floor(n / (t + 1))` such nodes (Lem-Threshold (i)). -/
theorem sebTerminal_leaf_le (hc : AtDepth D c) (hmbar : 1 ≤ mbar) {S : Finset Label}
    (h : SEBTerminal D cap mbar c S) {H t : ℕ} (hHD : H ≤ D)
    (hdeep : ∀ u : Label, H ≤ u.length → mass c u ≤ t) (hcount : H * (total c / (t + 1)) < mbar)
    {l : Label} (hl : l ∈ leavesOf S) (hlD : l.length < D) : mass c l ≤ cap ∨ mass c l ≤ t := by
  rcases sebTerminal_leaf hc hmbar h hl hlD with h1 | ⟨hcard, hall⟩
  · exact Or.inl h1
  · refine Or.inr ?_
    rcases Nat.lt_or_ge t (mass c l) with hlt' | hle
    · exfalso
      have hsub : insert l S ⊆ internalSet t c H := by
        intro u hu
        obtain ⟨hlu, -⟩ := hall u hu
        have hint : t < mass c u := Nat.lt_of_lt_of_le hlt' hlu
        have huH : u.length < H := by
          rcases Nat.lt_or_ge u.length H with huH | hge
          · exact huH
          · have h2 := hdeep u hge
            omega
        exact mem_internalSet_of_lt hc hHD hint huH
      have h1 := Finset.card_le_card hsub
      have h2 := card_internalSet_le t c H
      omega
    · exact hle

/-- **SEBTreeMC can always take a step while the count criterion fails**: the leaves form a nonempty finite set, so a
leaf of largest `ψ_D` exists (any of the tied ones), and it lies in `S_{cap,D}` (SEB's `maxLeaf_mem_internalSet`). -/
theorem exists_maxLeaf_psiD (hc : AtDepth D c) {S : Finset Label} (hcc : ¬ CountCrit D cap c S) :
    ∃ u, ProveDog.DecisionTheory.L1MDE.PQThreshold.IsMaxLeaf (psiD D c) S u ∧ u ∈ internalSet cap c D := by
  obtain ⟨w, hwL, -, -⟩ := ProveDog.DecisionTheory.L1MDE.SEB.exists_of_not_countCrit hcc
  obtain ⟨u, huL, hmax⟩ := Finset.exists_max_image (leavesOf S) (psiD D c) ⟨w, hwL⟩
  have hu : ProveDog.DecisionTheory.L1MDE.PQThreshold.IsMaxLeaf (psiD D c) S u := ⟨huL, hmax⟩
  exact ⟨u, hu, ProveDog.DecisionTheory.L1MDE.SEB.maxLeaf_mem_internalSet hc hu hcc⟩

/-- **A run of SEBTreeMC can always be continued to a stop.** From an ancestor-closed state `S ⊆ S_{cap,D}` with
`|S_{cap,D}| <= |S| + m`, the `ψ_D` queue has a run that splits a leaf of largest `ψ_D` while the count criterion fails
and the paving has fewer than `mbar` leaves, and that stops, by the count criterion or by the leaf cap, within `m`
splits: each split adds a new node of `S_{cap,D}` (`exists_maxLeaf_psiD`, as in SEB's `sebRun_card_le`), so the
splits cannot outrun `|S_{cap,D}|`. -/
theorem sebRun_exists_aux (hc : AtDepth D c) (m : ℕ) :
    ∀ S : Finset Label, (internalSet cap c D).card ≤ S.card + m → S ⊆ internalSet cap c D →
      AncClosed (· ∈ S) →
      ∃ (k : ℕ) (θ : ℕ → Finset Label) (x : ℕ → Label), SplitRun (psiD D c) S k θ x ∧
        (∀ j < k, ¬ CountCrit D cap c (θ j) ∧ (leavesOf (θ j)).card < mbar) ∧
        (CountCrit D cap c (θ k) ∨ mbar ≤ (leavesOf (θ k)).card) := by
  induction m with
  | zero =>
    intro S hm hsub hS
    by_cases hstop : CountCrit D cap c S ∨ mbar ≤ (leavesOf S).card
    · exact ⟨0, fun _ => S, fun _ => [], ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩,
        fun j hj => absurd hj (Nat.not_lt_zero j), hstop⟩
    · obtain ⟨hcc, -⟩ := not_or.1 hstop
      obtain ⟨u, hu, huT⟩ := exists_maxLeaf_psiD hc hcc
      have hnot : u ∉ S := ((mem_leavesOf hS).1 hu.1).1
      have hcard := Finset.card_insert_of_notMem hnot
      have hsub' : insert u S ⊆ internalSet cap c D := Finset.insert_subset_iff.2 ⟨huT, hsub⟩
      have h1 := Finset.card_le_card hsub'
      exfalso
      omega
  | succ m ih =>
    intro S hm hsub hS
    by_cases hstop : CountCrit D cap c S ∨ mbar ≤ (leavesOf S).card
    · exact ⟨0, fun _ => S, fun _ => [], ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩,
        fun j hj => absurd hj (Nat.not_lt_zero j), hstop⟩
    · obtain ⟨hcc, hle⟩ := not_or.1 hstop
      have hlt : (leavesOf S).card < mbar := Nat.not_le.1 hle
      obtain ⟨u, hu, huT⟩ := exists_maxLeaf_psiD hc hcc
      have hnot : u ∉ S := ((mem_leavesOf hS).1 hu.1).1
      have hcard := Finset.card_insert_of_notMem hnot
      have hsub' : insert u S ⊆ internalSet cap c D := Finset.insert_subset_iff.2 ⟨huT, hsub⟩
      obtain ⟨k, θ, x, ⟨h0, hrun⟩, hgo, hend⟩ := ih (insert u S) (by omega) hsub'
        (ProveDog.DecisionTheory.L1MDE.Exact.ancClosed_insert_leaf hS hu.1)
      refine ⟨k + 1, (fun i => match i with
        | 0 => S
        | r + 1 => θ r), (fun i => match i with
        | 0 => u
        | r + 1 => x r), ⟨rfl, fun i hi => ?_⟩, fun j hj => ?_, hend⟩
      · cases i with
        | zero =>
          show ProveDog.DecisionTheory.L1MDE.PQThreshold.IsMaxLeaf (psiD D c) S u ∧ θ 0 = insert u S
          exact ⟨hu, h0⟩
        | succ r =>
          show ProveDog.DecisionTheory.L1MDE.PQThreshold.IsMaxLeaf (psiD D c) (θ r) (x r) ∧
            θ (r + 1) = insert (x r) (θ r)
          exact hrun r (by omega)
      · cases j with
        | zero =>
          show ¬ CountCrit D cap c S ∧ (leavesOf S).card < mbar
          exact ⟨hcc, hlt⟩
        | succ r =>
          show ¬ CountCrit D cap c (θ r) ∧ (leavesOf (θ r)).card < mbar
          exact hgo r (by omega)

/-- **A terminal state of SEBTreeMC exists** (the non-vacuity of `thm_consistency`'s `hT`): from the root, split a leaf
of largest `ψ_D` while the count criterion fails and the paving has fewer than `mbar` leaves; the run stops, by one of
the two rules, after at most `|S_{cap,D}|` splits (`sebRun_exists_aux` from `S = ∅`). Which run (the law of the ties)
is not chosen here. -/
theorem exists_sebTerminal (hc : AtDepth D c) : ∃ S, SEBTerminal D cap mbar c S := by
  obtain ⟨k, θ, x, hrun, hgo, hstop⟩ := sebRun_exists_aux (cap := cap) (mbar := mbar) hc
    (internalSet cap c D).card ∅ (by omega) (Finset.empty_subset _) ProveDog.RegularPaving.Union.ancClosed_empty
  exact ⟨θ k, k, θ, x, hrun, hgo, hstop, rfl⟩

end Run

/-! ### (M2) for one sample, for any tree with at most `m` leaves -/

/-- **The shallow cells of a partition, counted** (CorCoarsen's `shallow_cnt_le`, with the bound on each leaf as a
hypothesis): if every leaf of depth `< k` of a tree with at most `m` leaves holds at most `B` points, the cells of depth
`< k` of its partition hold at most `2^k B` points, once `k <= D`. -/
lemma shallow_cnt_le_of_bound {n D m k : ℕ} (x : Fin n → Fin d → ℝ) (hx : ∀ j, x j ∈ cell (d := d) [])
    (hk : k ≤ D) {S : Finset (List Bool)} (hS : Good m S) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ u ∈ leavesOf S, u.length < k → ((mass (cmap D x) u : ℕ) : ℝ) ≤ B) :
    cnt (nodeUnion ocell (shallowNodes odep (plab m S) k)) x ≤ (2 : ℝ) ^ k * B := by
  have hsel : sel m S = S := by
    first
    | exact if_pos hS
    | (unfold sel
       simp [hS])
  have h0 : cnt (ocell (d := d) none) x = 0 := by
    first
    | (simp [ocell, cnt]; done)
    | (unfold cnt
       simp [ocell])
  have hsub : shallowNodes odep (plab m S) k
      ⊆ insert none (((leavesOf S).filter (fun u => u.length < k)).image some) := by
    intro v hv
    have hv' : ∃ j, odep (plab m S j) < k ∧ plab m S j = v := by
      first
      | (simp only [shallowNodes, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at hv
         exact hv)
      | (unfold shallowNodes at hv
         rw [Finset.mem_image] at hv
         obtain ⟨j, hj, hjv⟩ := hv
         exact ⟨j, (Finset.mem_filter.1 hj).2, hjv⟩)
    obtain ⟨j, hjk, rfl⟩ := hv'
    rcases h : plab m S j with _ | u
    · exact Finset.mem_insert_self _ _
    · rw [h] at hjk
      have hl : leafLab (sel m S) j.1 = some u := h
      rw [hsel] at hl
      have hmem : some u ∈ ((leavesOf S).filter (fun u => u.length < k)).image some :=
        Finset.mem_image.2 ⟨u, Finset.mem_filter.2 ⟨leafLab_mem hl, hjk⟩, rfl⟩
      first
      | exact Finset.mem_insert_of_mem hmem
      | exact Finset.mem_insert.2 (Or.inr hmem)
  have hcard : ((leavesOf S).filter (fun u => u.length < k)).card ≤ 2 ^ k := by
    generalize hs : (leavesOf S).filter (fun u => u.length < k) = s
    have hsubr : s.image enc ⊆ Finset.range (2 ^ k) := by
      intro y hy
      rw [Finset.mem_image] at hy
      obtain ⟨u, hu, rfl⟩ := hy
      rw [Finset.mem_range]
      rw [← hs, Finset.mem_filter] at hu
      have hlen : u.length < k := hu.2
      have hb := (enc_bounds u).2
      have hp : 2 ^ (u.length + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    rw [← Finset.card_image_of_injective s enc_injective]
    calc (s.image enc).card ≤ (Finset.range (2 ^ k)).card := Finset.card_le_card hsubr
      _ = 2 ^ k := Finset.card_range _
  calc cnt (nodeUnion ocell (shallowNodes odep (plab m S) k)) x
      ≤ ∑ v ∈ shallowNodes odep (plab m S) k, cnt (ocell v) x := cnt_biUnion_le_rp ocell _ x
    _ ≤ ∑ v ∈ insert none (((leavesOf S).filter (fun u => u.length < k)).image some), cnt (ocell v) x :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => cnt_nonneg_rp _ _)
    _ = ∑ u ∈ (leavesOf S).filter (fun u => u.length < k), cnt (cell u) x := by
        rw [Finset.sum_insert (by simp), Finset.sum_image (fun a _ b _ h => Option.some.inj h), h0, zero_add]
        all_goals rfl
    _ ≤ ∑ _u ∈ (leavesOf S).filter (fun u => u.length < k), B := by
        refine Finset.sum_le_sum (fun u hu => ?_)
        have hmem : u ∈ leavesOf S := (Finset.mem_filter.1 hu).1
        have hlen : u.length < k := (Finset.mem_filter.1 hu).2
        rw [← mass_cmap x hx (by omega : u.length ≤ D)]
        exact hB u hmem hlen
    _ = (((leavesOf S).filter (fun u => u.length < k)).card : ℝ) * B := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ k * B := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hB0

/-! ### Thm-Consistency -/

section Main

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Thm-Consistency: SEBTreeMC is `L_1`-consistent** (Sainudiin-Teng 2019, Thm 1). Let `ξ 0, ξ 1, ...` be i.i.d.
with law `P`, a law on the root box with density `f` with respect to `ν` (a regular measure whose cells have finite
mass shrinking with depth: Lebesgue measure). For each `n` and `ω` let `T n ω` be the terminal state of a run of
SEBTreeMC on the first `n` points with count limit `cap n`, leaf cap `mbar n` and depth cap `D n` (any tie-breaking,
either stop). If `cap n / n -> 0`, `mbar n -> oo`, `mbar n / n -> 0` and `D n -> oo`, the histogram on the leaves of
`T n ω` satisfies `int |f - f_n| dν -> 0` almost surely. `hT` is instantiable (`exists_sebTerminal`):
`T := fun n ω => Classical.choose (exists_sebTerminal (atDepth_cmap (D n) (firstN ξ n ω)))`. -/
theorem thm_consistency (ν : Measure (Fin d → ℝ)) [ν.Regular] (hcellfin : ∀ q, ν (cell (d := d) q) ≠ ∞)
    (hνsmall : ∀ δ : ℝ≥0∞, 0 < δ → ∃ k, ∀ q : List Bool, k ≤ q.length → ν (cell (d := d) q) < δ)
    (P : Measure (Fin d → ℝ)) [IsProbabilityMeasure P] {f : (Fin d → ℝ) → ℝ} (hf : Integrable f ν)
    (hf0 : ∀ y, 0 ≤ f y) (hP : ∀ s, MeasurableSet s → (P s).toReal = ∫ y in s, f y ∂ν)
    (hroot : P (cell (d := d) [])ᶜ = 0)
    (cap mbar D : ℕ → ℕ) (hmbar1 : ∀ n, 1 ≤ mbar n)
    (hcap : Tendsto (fun n => (cap n : ℝ) / n) atTop (𝓝 0))
    (hmbar : Tendsto mbar atTop atTop) (hmbarn : Tendsto (fun n => (mbar n : ℝ) / n) atTop (𝓝 0))
    (hD : Tendsto D atTop atTop)
    {ξ : ℕ → Ω → Fin d → ℝ} (hξ : ∀ i, Measurable (ξ i)) (hind : iIndepFun ξ μ)
    (hlaw : ∀ i, μ.map (ξ i) = P)
    (T : ℕ → Ω → Finset (List Bool))
    (hT : ∀ n ω, SEBTerminal (D n) (cap n) (mbar n) (cmap (D n) (firstN ξ n ω)) (T n ω)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => ∫ y, |f y - histo ν (ppt (mbar n) (T n ω))
        (fun k => cnt (ppt (d := d) (mbar n) (T n ω) k) (firstN ξ n ω) / n) y| ∂ν)
      atTop (𝓝 0) := by
  -- (b): log (8^mbar_n) / n -> 0
  have hb : Tendsto (fun n : ℕ => Real.log ((8 ^ mbar n : ℕ) : ℝ) / n) atTop (𝓝 0) := by
    have he : (fun n : ℕ => Real.log ((8 ^ mbar n : ℕ) : ℝ) / n)
        = fun n : ℕ => Real.log 8 * (((mbar n : ℕ) : ℝ) / n) := by
      funext n
      first
      | (push_cast
         rw [Real.log_pow]
         ring)
      | (rw [Nat.cast_pow, Real.log_pow]
         push_cast
         ring)
    rw [he]
    simpa using hmbarn.const_mul (Real.log 8)
  -- almost surely every point lies in the root box
  have hin : ∀ᵐ ω ∂μ, ∀ i, ξ i ω ∈ cell (d := d) [] := by
    rw [ae_all_iff]
    intro i
    have h : μ (ξ i ⁻¹' (cell (d := d) [])ᶜ) = 0 := by
      rw [← Measure.map_apply (hξ i) (measurableSet_cell []).compl, hlaw i, hroot]
    exact ae_iff.2 h
  -- deep cells have small probability; the strong law for every cell at once
  have hsmallP := ProveDog.DecisionTheory.VC.CorCoarsen.cell_prob_small ν P hf hP hνsmall
  have hSL := ProveDog.DecisionTheory.VC.EmpiricalSLLN.cnt_div_tendsto_all P μ
    (fun q : List Bool => cell (d := d) q) (fun q => measurableSet_cell (d := d) q) hξ hind hlaw
  -- (M2)
  have hM2 : ∀ᵐ ω ∂μ, ∀ k, Tendsto (fun n => cnt (nodeUnion ocell (shallowNodes odep
      (plab (mbar n) (T n ω)) k)) (firstN ξ n ω) / n) atTop (𝓝 0) := by
    filter_upwards [hin, hSL] with ω hω hsl k
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    -- the resolution `1 / M`, with `2^k / M < ε / 2`
    obtain ⟨M, hM⟩ := exists_nat_gt (2 * 2 ^ k / ε)
    have hMpos : (0 : ℝ) < M := lt_trans (div_pos (by positivity) hε) hM
    have hM1 : 0 < M := by exact_mod_cast hMpos
    have hAM : (2 : ℝ) ^ k * (1 / M) < ε / 2 := by
      rw [div_lt_iff₀ hε] at hM
      first
      | (rw [mul_one_div, div_lt_div_iff₀ hMpos (by norm_num : (0 : ℝ) < 2)]
         linarith)
      | (have e : (2 : ℝ) ^ k * (1 / M) = 2 ^ k / M := by ring
         rw [e, div_lt_iff₀ hMpos]
         linarith)
    obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = 1 / M := ⟨_, rfl⟩
    have hδ2 : 0 < δ / 2 := by
      rw [hδdef]
      exact half_pos (div_pos one_pos hMpos)
    -- the depth `H` whose cells have probability below `δ / 2`
    obtain ⟨H, hH⟩ := hsmallP (δ / 2) hδ2
    have hF : ∀ᶠ n in atTop, ∀ w ∈ upTo H,
        dist (cnt (cell (d := d) w) (firstN ξ n ω) / n) (P (cell (d := d) w)).toReal < δ / 2 :=
      (Filter.eventually_all_finset _).mpr (fun w _ => (Metric.tendsto_nhds.mp (hsl w)) (δ / 2) hδ2)
    have hC : ∀ᶠ n in atTop, (2 : ℝ) ^ k * ((cap n : ℝ) / n) < ε / 2 := by
      have hc2 : Tendsto (fun n : ℕ => (2 : ℝ) ^ k * ((cap n : ℝ) / n)) atTop (𝓝 0) := by
        simpa using hcap.const_mul ((2 : ℝ) ^ k)
      filter_upwards [(Metric.tendsto_nhds.mp hc2) (ε / 2) hε2] with n hn
      rw [Real.dist_eq, sub_zero] at hn
      exact lt_of_le_of_lt (le_abs_self _) hn
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hF.and (hC.and ((hD.eventually_ge_atTop H).and
      ((hD.eventually_ge_atTop k).and ((hmbar.eventually_ge_atTop (H * M + 1)).and
        (eventually_ge_atTop 1))))))
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨hFn, hCn, hHD, hkD, hmn, hn1⟩ := hN n hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn1
    have hc := atDepth_cmap (D n) (firstN ξ n ω)
    -- every node of depth `>= H` holds at most `n / M` points
    have hdeep : ∀ u : List Bool, H ≤ u.length → mass (cmap (D n) (firstN ξ n ω)) u ≤ n / M := by
      intro u hu
      have hw : (truncate H u).length = H := by
        rw [truncate_length]
        omega
      have h1 := hFn (truncate H u) ((mem_upTo H _).2 (Nat.le_of_eq hw))
      have h2 := hH (truncate H u) (Nat.le_of_eq hw.symm)
      rw [Real.dist_eq] at h1
      have h3 := (abs_lt.mp h1).2
      have h4 : cnt (cell (d := d) (truncate H u)) (firstN ξ n ω) / n < 1 / M := by
        rw [← hδdef]
        linarith
      have h5 : mass (cmap (D n) (firstN ξ n ω)) (truncate H u) * M < n := by
        first
        | (rw [div_lt_div_iff₀ hn' hMpos, one_mul,
             ← mass_cmap (firstN ξ n ω) (fun j => hω j) (by omega : (truncate H u).length ≤ D n)] at h4
           exact_mod_cast h4)
        | (rw [div_lt_iff₀ hn'] at h4
           have e : (1 : ℝ) / M * n = n / M := by ring
           rw [e, lt_div_iff₀ hMpos,
             ← mass_cmap (firstN ξ n ω) (fun j => hω j) (by omega : (truncate H u).length ≤ D n)] at h4
           exact_mod_cast h4)
      exact Nat.le_trans (mass_le_mass_truncate hc H u) ((Nat.le_div_iff_mul_le hM1).2 (Nat.le_of_lt h5))
    -- at most `H * M` nodes hold more than `n / M` points, fewer than the leaf cap
    have hcount : H * (total (cmap (D n) (firstN ξ n ω)) / (n / M + 1)) < mbar n := by
      rw [total_cmap]
      have e1 : M * (n / M) + n % M = n := by
        first
        | exact Nat.div_add_mod n M
        | (have h := Nat.mod_add_div n M
           omega)
      have e2 := Nat.mod_lt n hM1
      have e3 : n ≤ (n / M + 1) * M := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (n / M) M]
        omega
      have e4 : n / (n / M + 1) ≤ M := by
        first
        | exact Nat.div_le_of_le_mul e3
        | (rcases Nat.lt_or_ge M (n / (n / M + 1)) with hlt | hle
           · exfalso
             have h1 := (Nat.le_div_iff_mul_le (show 0 < n / M + 1 by omega)).1
               (show M + 1 ≤ n / (n / M + 1) by omega)
             have h2 := Nat.add_mul M 1 (n / M + 1)
             have h3 := Nat.mul_comm M (n / M + 1)
             omega
           · exact hle)
      have e5 := Nat.mul_le_mul_left H e4
      omega
    have hgood : Good (mbar n) (T n ω) := sebTerminal_good hc (hmbar1 n) (hT n ω)
    -- every shallow leaf holds at most `cap n + n / M` points
    have hleaf : ∀ u ∈ leavesOf (T n ω), u.length < k →
        ((mass (cmap (D n) (firstN ξ n ω)) u : ℕ) : ℝ) ≤ (cap n : ℝ) + (n : ℝ) / M := by
      intro u hu hlen
      have hM0 : (0 : ℝ) ≤ (n : ℝ) / M := by positivity
      have hcap0 : (0 : ℝ) ≤ cap n := Nat.cast_nonneg _
      rcases sebTerminal_leaf_le hc (hmbar1 n) (hT n ω) hHD hdeep hcount hu (by omega) with h | h
      · have h1 : ((mass (cmap (D n) (firstN ξ n ω)) u : ℕ) : ℝ) ≤ cap n := Nat.cast_le.mpr h
        linarith
      · have h1 : ((mass (cmap (D n) (firstN ξ n ω)) u : ℕ) : ℝ) ≤ ((n / M : ℕ) : ℝ) := Nat.cast_le.mpr h
        have h2 : ((n / M : ℕ) : ℝ) ≤ (n : ℝ) / M := by
          first
          | exact Nat.cast_div_le
          | (rw [le_div_iff₀ hMpos]
             have h3 : n / M * M ≤ n := (Nat.le_div_iff_mul_le hM1).1 (Nat.le_refl (n / M))
             exact_mod_cast h3)
        linarith
    have hcnt := shallow_cnt_le_of_bound (firstN ξ n ω) (fun j => hω j) hkD hgood
      (by positivity : (0 : ℝ) ≤ (cap n : ℝ) + (n : ℝ) / M) hleaf
    have hnn : 0 ≤ cnt (nodeUnion ocell (shallowNodes odep (plab (mbar n) (T n ω)) k)) (firstN ξ n ω) / n :=
      div_nonneg (cnt_nonneg_rp _ _) hn'.le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    calc cnt (nodeUnion ocell (shallowNodes odep (plab (mbar n) (T n ω)) k)) (firstN ξ n ω) / n
        ≤ (2 : ℝ) ^ k * ((cap n : ℝ) + (n : ℝ) / M) / n := by
          first
          | exact div_le_div_of_nonneg_right hcnt hn'.le
          | (gcongr
             all_goals exact hcnt)
      _ = (2 : ℝ) ^ k * ((cap n : ℝ) / n) + (2 : ℝ) ^ k * (1 / M) := by
          first
          | (rw [mul_add, add_div, mul_div_assoc, mul_div_assoc, div_right_comm, div_self hn'.ne']
             done)
          | (have e : (2 : ℝ) ^ k * ((cap n : ℝ) + (n : ℝ) / M) / n
                 = (2 : ℝ) ^ k * ((cap n : ℝ) / n) + (2 : ℝ) ^ k * (1 / M) * ((n : ℝ) / n) := by ring
             rw [e, div_self hn'.ne', mul_one])
      _ < ε / 2 + ε / 2 := by
          first
          | exact add_lt_add hCn hAM
          | linarith
      _ = ε := by ring
  exact consistency_of_coarsening ν ocell measurableSet_ocell odep oshallow mem_oshallow osmall
    (fun n I => ppt (mbar n) I) (fun n I => plab (mbar n) I) (fun _ _ _ => rfl)
    (fun _ _ _ => measurableSet_ocell _) (fun n I => disjoint_ppt (hmbar1 n) I)
    (fun _ _ _ => ocell_ne_top ν hcellfin _) P hf hf0 hP
    (fun n I => measure_mono_null (Set.compl_subset_compl.2 (cover_ppt (hmbar1 n) I)) hroot)
    (fun n => 8 ^ mbar n) (fun n x => card_cellTraces_le (hmbar1 n) x)
    (fun n => by
      first
      | exact Nat.one_le_pow _ _ (by norm_num)
      | (show 1 ≤ 8 ^ mbar n
         have h8 : 0 < 8 ^ mbar n := by positivity
         omega))
    hmbarn hb hξ hind hlaw T hM2

/-- **Thm-Consistency for Lebesgue measure**, the monograph's setting: `hνsmall` and the finite cells are discharged
(the geometric cell's `volume_cell_small`, `volume_cell_ne_top`, in `ProveDog.RegularPaving.Cube`). -/
theorem thm_consistency_volume
    (P : Measure (Fin d → ℝ)) [IsProbabilityMeasure P] {f : (Fin d → ℝ) → ℝ} (hf : Integrable f volume)
    (hf0 : ∀ y, 0 ≤ f y) (hP : ∀ s, MeasurableSet s → (P s).toReal = ∫ y in s, f y)
    (hroot : P (cell (d := d) [])ᶜ = 0)
    (cap mbar D : ℕ → ℕ) (hmbar1 : ∀ n, 1 ≤ mbar n)
    (hcap : Tendsto (fun n => (cap n : ℝ) / n) atTop (𝓝 0))
    (hmbar : Tendsto mbar atTop atTop) (hmbarn : Tendsto (fun n => (mbar n : ℝ) / n) atTop (𝓝 0))
    (hD : Tendsto D atTop atTop)
    {ξ : ℕ → Ω → Fin d → ℝ} (hξ : ∀ i, Measurable (ξ i)) (hind : iIndepFun ξ μ)
    (hlaw : ∀ i, μ.map (ξ i) = P)
    (T : ℕ → Ω → Finset (List Bool))
    (hT : ∀ n ω, SEBTerminal (D n) (cap n) (mbar n) (cmap (D n) (firstN ξ n ω)) (T n ω)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => ∫ y, |f y - histo volume (ppt (mbar n) (T n ω))
        (fun k => cnt (ppt (d := d) (mbar n) (T n ω) k) (firstN ξ n ω) / n) y|)
      atTop (𝓝 0) :=
  thm_consistency volume ProveDog.RegularPaving.Cube.volume_cell_ne_top
    ProveDog.RegularPaving.Cube.volume_cell_small P hf hf0 hP hroot
    cap mbar D hmbar1 hcap hmbar hmbarn hD hξ hind hlaw T hT

end Main

end ProveDog.DecisionTheory.L1MDE.Consistency

#print axioms ProveDog.DecisionTheory.L1MDE.Consistency.prioMono_psiD
#print axioms ProveDog.DecisionTheory.L1MDE.Consistency.sebRun_lt_mbar
#print axioms ProveDog.DecisionTheory.L1MDE.Consistency.sebTerminal_good
#print axioms ProveDog.DecisionTheory.L1MDE.Consistency.sebTerminal_leaf
#print axioms ProveDog.DecisionTheory.L1MDE.Consistency.mem_internalSet_of_lt
#print axioms ProveDog.DecisionTheory.L1MDE.Consistency.sebTerminal_leaf_le
#print axioms ProveDog.DecisionTheory.L1MDE.Consistency.exists_maxLeaf_psiD
#print axioms ProveDog.DecisionTheory.L1MDE.Consistency.sebRun_exists_aux
#print axioms ProveDog.DecisionTheory.L1MDE.Consistency.exists_sebTerminal
#print axioms ProveDog.DecisionTheory.L1MDE.Consistency.shallow_cnt_le_of_bound
#print axioms ProveDog.DecisionTheory.L1MDE.Consistency.thm_consistency
#print axioms ProveDog.DecisionTheory.L1MDE.Consistency.thm_consistency_volume
