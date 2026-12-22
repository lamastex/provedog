/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.VC.LugosiNobel
public import ProveDogDefs.ProveDog.DecisionTheory.VC.Trace
public import ProveDogDefs.ProveDog.DecisionTheory.VC.EmpiricalHoeffding
public import ProveDogDefs.ProveDog.DecisionTheory.VC.Inequality
public import ProveDog.ProveDog.DecisionTheory.VC.Trace
public import ProveDog.ProveDog.DecisionTheory.VC.Inequality
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Basic.ENNReal.BigOperators
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Indicator
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.MeasureTheory.Measure.MeasureSpace
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Tactic.Linarith

/-!
# Lemma 1 of Lugosi and Nobel (1996): the proofs (the proof layer)

Map home: ProveDog.ProveDog.DecisionTheory.VC.LugosiNobel. Of the three layers (definitions, statements,
proofs), this is the proof layer. The definitions (`partDev`, `unionCell`, `cellTraces`) live in the Defs layer,
`ProveDogDefs.ProveDog.DecisionTheory.VC.LugosiNobel`, and each theorem below is stated, with the same name, the same
statement and an unproved body, in the Statements layer, `ProveDogStatements.ProveDog.DecisionTheory.VC.LugosiNobel`,
which this module never imports. It imports the Defs layers the Statements import and Inequality's Defs layer (for
`devEvent`), the proof modules of VC.Trace and VC.Inequality, for their frozen theorems `mem_traceOf` and
`vc_inequality` (cited, never re-proved), and narrow Mathlib.

The result is Lemma 1 of G. Lugosi and A. Nobel, Consistency of data-driven histogram methods for density estimation
and classification, Ann. Statist. 24(2):687-706, 1996, p.690: the
Vapnik-Chervonenkis inequality for a countable family of partitions `pt i`, each with at most `m` measurable, pairwise
disjoint cells `pt i k` (`k : Fin m`, empty cells allowed, so the cells need not cover). The proof is the paper's,
suggested by A. Barron: on one partition, with `d k` the count deviation of cell `k` and `T` the cells where
`d k ≥ 0`, `∑ k |d k| = d(⋃ T) - d(⋃ Tᶜ) ≤ |d(⋃ T)| + |d(⋃ Tᶜ)|` (`partDev_le`), so the partition's deviation exceeds
`n ε` only if some union of its cells deviates by more than `n ε / 2`. The VC inequality (`vc_inequality`, Devroye,
Gyorfi and Lugosi 1996, Theorem 12.5) then applies to the class of unions of cells, whose traces on `n` points number
at most `2^m` times the labelled cell traces (`card_traces_unionCell_le`, the paper's `S(B(A)) ≤ 2^m Δ*(A)`). As in
the source: the bound reads `8 · 2^m D · exp(-n (ε/2)^2 / 32)`, where the paper has `4 Δ*_{2n} 2^m exp(-n ε^2 / 32)`
from the `S_{2n}` form of the inequality; `D` bounds the LABELLED cell traces (the paper's `Δ(A, x)` counts unlabelled
partitions of the sample, at most our count and at least our count divided by `m!`); deviations are in counts.

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module
`ProveDog/DecisionTheory/VC/LugosiNobel.lean` (namespace `ProveDog.DecisionTheory.VC`, shared there with Inequality,
Trace, EmpiricalHoeffding and the rest of the VC trunk) into the release's own namespace,
`ProveDog.DecisionTheory.VC.LugosiNobel` (the source's three definitions sit in the Defs
layer, which this module imports and never redefines). The Statements' `variable` and `open` lines are kept unchanged,
so `cnt` (`ProveDog.DecisionTheory.VC.EmpiricalHoeffding`), `traceOf`, `traces` and `mem_traceOf`
(`ProveDog.DecisionTheory.VC.Trace`) are read in their release homes under the source's own names. Every hypothesis
is the statement's own; no statement's text changes; no bound variable is renamed, no named argument is dropped and
no private helper is added. Where a proof differs from the source's:
- The Statements open no Inequality namespace, so the two names `lugosi_nobel_lemma1` takes from VC.Inequality are
  written in full: `ProveDog.DecisionTheory.VC.Inequality.devEvent` (in `hsub`'s type and in its `simp only`) and
  `ProveDog.DecisionTheory.VC.Inequality.vc_inequality` (the closing step). No `open` line is added, so every
  statement elaborates in the Statements' own context.
- `measure_biUnion_toReal` is marked `@[deprecated MeasureTheory.measureReal_biUnion_finset (since := "2026-12-12")]`,
  as the Statements layer records (map section 5: the same fact as Mathlib's lemma, by the compiled transfer of 4.1a's
  Decision.VC.LugosiNobelLemma1 row, run 3's Q2b); it is kept with its statement, never deleted. Its one use, in
  `partDev_le`'s `hU`, is the source's own step, and it compiles with a deprecation warning only.
- `first` keeps the source's step first and a direct proof after it, each closing its goal on its own (PORT LESSON
  6), in: `traceOf_unionCell` (`simp [traceOf, unionCell, Finset.mem_biUnion]` against a two-way proof by
  `Finset.mem_biUnion`, Trace's `mem_traceOf` and `Set.mem_iUnion₂`); the first branch of `cnt_biUnion` (`simp [hx0]`
  against `rw [if_pos hx0]`); `measure_biUnion_toReal` (the source's `rw` by `measure_biUnion_finset` and
  `ENNReal.toReal_sum` against the map's compiled transfer: `measureReal_biUnion_finset` at `μ := P`, `s := T`,
  `f := pt i`, with `measure_ne_top` for its finiteness autoParam, closed by `exact` or by
  `simpa only [measureReal_def]`, as run 3's Q2b compiled it at the pin); and `partDev_le`'s `h3` (`lt_of_not_ge`
  against `not_le.mp`).
- Not applied: the map's rule-5 rewrite of `cnt_biUnion` (its 4.1a row: Mathlib's `Finset.indicator_biUnion_apply`
  summed with `Finset.sum_comm`). The source's proof is kept, unchanged but for the `first` above: the recorded search
  gives that lemma's name at the pin (by `exact?`), not its arguments, and the source's proof compiles at the pin.
- Every other step is the source's own proof, unchanged. The source compiled unchanged at Lean and Mathlib v4.36.0
  in the JRSSB measurement run p9, so every name the source relies on is
  kept. The names the port adds are used by green release proof modules (`mem_traceOf`, `Set.mem_iUnion₂`,
  `Finset.mem_biUnion`, `not_le`, `measureReal_def`, `if_pos`), except `measureReal_biUnion_finset`, which compiled
  at the pin in the map's run 3 (Q2b) and stands only as a later `first` alternative and as the deprecation target.
- The source's `#print axioms` lines, inside its namespace, follow `end` here, each fully qualified.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.VC.LugosiNobel

open MeasureTheory Finset Real Function
open scoped Classical ENNReal
open ProveDog.DecisionTheory.VC.Trace ProveDog.DecisionTheory.VC.EmpiricalHoeffding

variable {X : Type*} [MeasurableSpace X] (P : Measure X) [IsProbabilityMeasure P]
variable {ι : Type*} [Countable ι] {m : ℕ} (pt : ι → Fin m → Set X)

lemma traceOf_unionCell {n : ℕ} (p : ι × Finset (Fin m)) (x : Fin n → X) :
    traceOf (unionCell pt p) x = p.2.biUnion (fun k => traceOf (pt p.1 k) x) := by
  ext j
  first
  | (simp [traceOf, unionCell, Finset.mem_biUnion]; done)
  | (rw [Finset.mem_biUnion]
     constructor
     · intro hj
       have hx : x j ∈ ⋃ k ∈ p.2, pt p.1 k := mem_traceOf.1 hj
       obtain ⟨k, hk, hjk⟩ := Set.mem_iUnion₂.1 hx
       exact ⟨k, hk, mem_traceOf.2 hjk⟩
     · rintro ⟨k, hk, hjk⟩
       have hx : x j ∈ ⋃ k ∈ p.2, pt p.1 k := Set.mem_iUnion₂.2 ⟨k, hk, mem_traceOf.1 hjk⟩
       exact mem_traceOf.2 hx)

/-- **The traces of the unions of cells** are at most `2^m` times the labelled cell traces. -/
lemma card_traces_unionCell_le {n : ℕ} (x : Fin n → X) :
    (traces (Set.range (unionCell pt)) x).card ≤ 2 ^ m * (cellTraces pt x).card := by
  let g : (Fin m → Finset (Fin n)) × Finset (Fin m) → Finset (Fin n) := fun q => q.2.biUnion q.1
  have hsub : traces (Set.range (unionCell pt)) x
      ⊆ ((cellTraces pt x) ×ˢ (univ : Finset (Finset (Fin m)))).image g := by
    intro t ht
    simp only [traces, mem_filter, mem_univ, true_and] at ht
    obtain ⟨C, ⟨p, rfl⟩, hCt⟩ := ht
    rw [Finset.mem_image]
    refine ⟨((fun k => traceOf (pt p.1 k) x), p.2), ?_, ?_⟩
    · simp only [Finset.mem_product, mem_univ, and_true, cellTraces, mem_filter, true_and]
      exact ⟨p.1, rfl⟩
    · show p.2.biUnion (fun k => traceOf (pt p.1 k) x) = t
      rw [← hCt, traceOf_unionCell]
  calc (traces (Set.range (unionCell pt)) x).card
      ≤ (((cellTraces pt x) ×ˢ (univ : Finset (Finset (Fin m)))).image g).card := card_le_card hsub
    _ ≤ ((cellTraces pt x) ×ˢ (univ : Finset (Finset (Fin m)))).card := card_image_le
    _ = (cellTraces pt x).card * 2 ^ m := by
        rw [card_product, card_univ, Fintype.card_finset, Fintype.card_fin]
    _ = 2 ^ m * (cellTraces pt x).card := mul_comm _ _

/-- Counts are additive over disjoint cells. -/
lemma cnt_biUnion {n : ℕ} {i : ι} (hdisj : Pairwise (Disjoint on pt i)) (T : Finset (Fin m))
    (x : Fin n → X) : cnt (⋃ k ∈ T, pt i k) x = ∑ k ∈ T, cnt (pt i k) x := by
  unfold cnt
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [Set.indicator_apply, Pi.one_apply, Set.mem_iUnion, exists_prop]
  by_cases hy : ∃ k ∈ T, x j ∈ pt i k
  · obtain ⟨k0, hk0, hx0⟩ := hy
    rw [if_pos ⟨k0, hk0, hx0⟩, Finset.sum_eq_single k0]
    · first
      | (simp [hx0]; done)
      | rw [if_pos hx0]
    · intro k _ hne
      rw [if_neg]
      intro hxk
      exact Set.disjoint_left.mp (hdisj hne) hxk hx0
    · intro h
      exact absurd hk0 h
  · rw [if_neg hy]
    symm
    refine Finset.sum_eq_zero (fun k hk => ?_)
    rw [if_neg]
    intro hxk
    exact hy ⟨k, hk, hxk⟩

/-- Probabilities are additive over disjoint measurable cells. -/
@[deprecated MeasureTheory.measureReal_biUnion_finset (since := "2026-12-12")]
lemma measure_biUnion_toReal {i : ι} (hm : ∀ k, MeasurableSet (pt i k))
    (hdisj : Pairwise (Disjoint on pt i)) (T : Finset (Fin m)) :
    (P (⋃ k ∈ T, pt i k)).toReal = ∑ k ∈ T, (P (pt i k)).toReal := by
  first
  | (rw [measure_biUnion_finset (hdisj.set_pairwise _) (fun k _ => hm k),
       ENNReal.toReal_sum (fun k _ => measure_ne_top P _)]
     done)
  | (have h := measureReal_biUnion_finset (μ := P) (s := T) (f := pt i) (hdisj.set_pairwise _)
       (fun k _ => hm k) (fun k _ => measure_ne_top P _)
     first
     | exact h
     | simpa only [measureReal_def] using h)

/-- **Barron's step.** A partition's deviation is at most the deviations of two unions of its cells. -/
lemma partDev_le {n : ℕ} {i : ι} (hm : ∀ k, MeasurableSet (pt i k)) (hdisj : Pairwise (Disjoint on pt i))
    (x : Fin n → X) :
    ∃ T : Finset (Fin m), partDev P pt i x
      ≤ |cnt (unionCell pt (i, T)) x - n * (P (unionCell pt (i, T))).toReal|
        + |cnt (unionCell pt (i, Tᶜ)) x - n * (P (unionCell pt (i, Tᶜ))).toReal| := by
  let d : Fin m → ℝ := fun k => cnt (pt i k) x - n * (P (pt i k)).toReal
  let T : Finset (Fin m) := univ.filter fun k => 0 ≤ d k
  refine ⟨T, ?_⟩
  have hU : ∀ S : Finset (Fin m),
      cnt (unionCell pt (i, S)) x - n * (P (unionCell pt (i, S))).toReal = ∑ k ∈ S, d k := by
    intro S
    show cnt (⋃ k ∈ S, pt i k) x - n * (P (⋃ k ∈ S, pt i k)).toReal = ∑ k ∈ S, d k
    rw [cnt_biUnion pt hdisj S x, measure_biUnion_toReal P pt hm hdisj S, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
  rw [hU, hU]
  have h1 : partDev P pt i x = ∑ k, |d k| := rfl
  have h2 : ∑ k ∈ T, |d k| = ∑ k ∈ T, d k :=
    Finset.sum_congr rfl (fun k hk => abs_of_nonneg (Finset.mem_filter.mp hk).2)
  have h3 : ∑ k ∈ Tᶜ, |d k| = -∑ k ∈ Tᶜ, d k := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun k hk => abs_of_neg ?_)
    have hk' : ¬ (0 ≤ d k) := by
      intro h0
      exact (Finset.mem_compl.mp hk) (Finset.mem_filter.mpr ⟨mem_univ k, h0⟩)
    first
    | exact lt_of_not_ge hk'
    | exact not_le.mp hk'
  rw [h1, ← Finset.sum_add_sum_compl T (fun k => |d k|), h2, h3]
  linarith [le_abs_self (∑ k ∈ T, d k), neg_le_abs (∑ k ∈ Tᶜ, d k)]

/-- **Lemma 1 of Lugosi and Nobel (1996)**, the VC inequality for a countable family of partitions with at most
`m` measurable, pairwise disjoint cells: if every sample of `n` points has at most `D` labelled cell traces, then
`P^n{∃ i, n ε < ∑ k |cnt (pt i k) - n P(pt i k)|} ≤ 8 · 2^m D · exp(-n (ε/2)^2 / 32)`. -/
theorem lugosi_nobel_lemma1 (hm : ∀ i k, MeasurableSet (pt i k)) (hdisj : ∀ i, Pairwise (Disjoint on pt i))
    (n : ℕ) (D : ℕ) (hD : ∀ x : Fin n → X, (cellTraces pt x).card ≤ D) {ε : ℝ} (hε : 0 < ε) :
    (Measure.pi fun _ : Fin n => P) (⋃ i, {x | (n : ℝ) * ε < partDev P pt i x})
      ≤ ENNReal.ofReal (8 * ((2 ^ m * D : ℕ) : ℝ) * exp (-(n * (ε / 2) ^ 2) / 32)) := by
  have hsub : (⋃ i, {x : Fin n → X | (n : ℝ) * ε < partDev P pt i x})
      ⊆ ProveDog.DecisionTheory.VC.Inequality.devEvent P (unionCell pt) n (ε / 2) := by
    intro x hx
    simp only [Set.mem_iUnion, Set.mem_setOf_eq] at hx
    obtain ⟨i, hi⟩ := hx
    obtain ⟨T, hT⟩ := partDev_le P pt (hm i) (hdisj i) x
    simp only [ProveDog.DecisionTheory.VC.Inequality.devEvent, Set.mem_iUnion, Set.mem_setOf_eq]
    by_cases h : (n : ℝ) * (ε / 2)
        < |cnt (unionCell pt (i, T)) x - n * (P (unionCell pt (i, T))).toReal|
    · exact ⟨(i, T), h⟩
    · refine ⟨(i, Tᶜ), ?_⟩
      have h' := not_lt.mp h
      linarith
  have hU : ∀ p : ι × Finset (Fin m), MeasurableSet (unionCell pt p) :=
    fun p => Finset.measurableSet_biUnion _ (fun k _ => hm p.1 k)
  have hS : ∀ x : Fin n → X, (traces (Set.range (unionCell pt)) x).card ≤ 2 ^ m * D := fun x =>
    (card_traces_unionCell_le pt x).trans (Nat.mul_le_mul_left _ (hD x))
  exact (measure_mono hsub).trans
    (ProveDog.DecisionTheory.VC.Inequality.vc_inequality P (unionCell pt) hU n (2 ^ m * D) hS (half_pos hε))

end ProveDog.DecisionTheory.VC.LugosiNobel

#print axioms ProveDog.DecisionTheory.VC.LugosiNobel.traceOf_unionCell
#print axioms ProveDog.DecisionTheory.VC.LugosiNobel.card_traces_unionCell_le
#print axioms ProveDog.DecisionTheory.VC.LugosiNobel.cnt_biUnion
#print axioms ProveDog.DecisionTheory.VC.LugosiNobel.measure_biUnion_toReal
#print axioms ProveDog.DecisionTheory.VC.LugosiNobel.partDev_le
#print axioms ProveDog.DecisionTheory.VC.LugosiNobel.lugosi_nobel_lemma1
