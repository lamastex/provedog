/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.ScheffeFinite
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# The finite Scheffe identity and TV = (1/2) L1: the proofs (the proof layer)

Map home: ProveDog.ProveDog.DecisionTheory.ScheffeFinite. Of the three layers (definitions, statements, proofs), this is the proof layer. The
definitions (`tv`, `scheffeSet`) live in the Defs layer, `ProveDogDefs.ProveDog.DecisionTheory.ScheffeFinite`, and
each theorem below is stated, with the same name, the same statement and an unproved body, in the Statements
layer, `ProveDogStatements.ProveDog.DecisionTheory.ScheffeFinite`, which this module never imports. It imports the
Defs layer and narrow Mathlib (the Statements' own three Mathlib imports, plus the tactic files the Statements
need not import: `Linarith`, `Ring`, `NormNum`).

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module
`provedog/ProveDog/DecisionTheory/ScheffeFinite.lean` (namespace `ProveDog.DecisionTheory`); the three theorems
and the private helper move to the per-module namespace `ProveDog.DecisionTheory.ScheffeFinite` (the Statements'
split; `tv` and `scheffeSet` are the Defs layer's, carried over verbatim). Every hypothesis is the statement's own.
Where a proof differs from the source's:
- `rw [scheffeSet, ...]` and `rw [tv, key]` (unfolding a plain `def` as the first item of an `rw` list) become
  `unfold scheffeSet` / `unfold tv` before the remaining `rw`, the idiom the style model
  (`ProveDog.RegularPaving.ThresholdPaving`) uses throughout for its own defs (`unfold mass`, `unfold total`,
  `unfold Internal`), in `sum_posPart_eq_scheffe` and at the close of `scheffe_eq_half_L1`.
- `first` keeps the source's step first and a direct proof second, each closing its goal on its own, at every use
  of `max_eq_left` / `max_eq_right` (`sum_posPart_eq_scheffe`, twice in `scheffe_eq_half_L1`'s `habs`): the sibling
  ports `ProveDog.DecisionTheory.L1MDE.Raise` and `.Stream` dropped exactly these two names for `omega` over `ℕ`;
  here, over `ℝ`, where `omega` does not apply, each is paired with a direct proof from `le_antisymm`, `max_le`
  and `le_max_left` / `le_max_right` (all four confirmed in other green release modules, e.g.
  `ProveDog.RegularPaving.Numbers`, `ProveDog.RegularPaving.CountTables`).
- The old names `ProveDog.DecisionTheory.scheffe_argmax`, `ProveDog.DecisionTheory.scheffe_eq_half_L1` and
  `ProveDog.DecisionTheory.tv_eq_zero_iff_eq` (the Statements' docstring) are kept as `@[deprecated]` aliases in
  their old namespace, after this module's `end` and before the `#print axioms` lines (the pattern of
  `ProveDog.Mathlib.LinearAlgebra.Matrix.Stochastic` l.225-268). The private helper `sum_posPart_eq_scheffe` had
  no old public name (it was already `private` in the source), so it gets no alias.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.ScheffeFinite

open Finset

variable {α : Type*} [Fintype α]

/-- Helper: the sum of the positive part of `p - q` over the whole space equals
the signed gap `∑_{A*}(p-q)` on the Scheffe set (the negative part contributes 0). -/
private theorem sum_posPart_eq_scheffe (p q : α → ℝ) :
    ∑ x, max (p x - q x) 0 = ∑ x ∈ scheffeSet p q, (p x - q x) := by
  unfold scheffeSet
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset α)
        (fun x => q x < p x) (fun x => max (p x - q x) 0)]
  have hpos : ∑ x ∈ Finset.univ.filter (fun x => q x < p x), max (p x - q x) 0
            = ∑ x ∈ Finset.univ.filter (fun x => q x < p x), (p x - q x) := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [Finset.mem_filter] at hx
    have h0 : (0 : ℝ) ≤ p x - q x := by linarith [hx.2]
    first
    | exact max_eq_left h0
    | exact le_antisymm (max_le (le_refl _) h0) (le_max_left _ _)
  have hneg : ∑ x ∈ Finset.univ.filter (fun x => ¬ q x < p x), max (p x - q x) 0 = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    rw [Finset.mem_filter] at hx
    have h0 : p x - q x ≤ (0 : ℝ) := by linarith [not_lt.mp hx.2]
    first
    | exact max_eq_right h0
    | exact le_antisymm (max_le h0 (le_refl _)) (le_max_right _ _)
  rw [hpos, hneg, add_zero]

/-- **Scheffe, sup half.** The Scheffe set `A*` maximises the signed measure
gap: for every `A`, `∑_{A}(p-q) ≤ ∑_{A*}(p-q)`. -/
theorem scheffe_argmax (p q : α → ℝ) (A : Finset α) :
    ∑ x ∈ A, (p x - q x) ≤ ∑ x ∈ scheffeSet p q, (p x - q x) := by
  calc ∑ x ∈ A, (p x - q x)
      ≤ ∑ x ∈ A, max (p x - q x) 0 := Finset.sum_le_sum (fun x _ => le_max_left _ _)
    _ ≤ ∑ x, max (p x - q x) 0 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ A)
            (fun x _ _ => le_max_right _ _)
    _ = ∑ x ∈ scheffeSet p q, (p x - q x) := sum_posPart_eq_scheffe p q

/-- **Scheffe, identity half.** For mass functions of equal total mass, the
signed gap at the Scheffe set equals total variation:
`∑_{A*}(p-q) = tv p q = (1/2) ∑_x |p x - q x|`. -/
theorem scheffe_eq_half_L1 (p q : α → ℝ) (h : ∑ x, p x = ∑ x, q x) :
    ∑ x ∈ scheffeSet p q, (p x - q x) = tv p q := by
  have habs : ∀ a : ℝ, |a| = 2 * max a 0 - a := by
    intro a
    rcases le_total 0 a with ha | ha
    · first
      | (rw [max_eq_left ha, abs_of_nonneg ha]; ring)
      | (have hm : max a 0 = a := le_antisymm (max_le (le_refl a) ha) (le_max_left a 0)
         rw [hm, abs_of_nonneg ha]
         ring)
    · first
      | (rw [max_eq_right ha, abs_of_nonpos ha]; ring)
      | (have hm : max a 0 = 0 := le_antisymm (max_le ha (le_refl 0)) (le_max_right a 0)
         rw [hm, abs_of_nonpos ha]
         ring)
  have htot : ∑ x, (p x - q x) = 0 := by
    rw [Finset.sum_sub_distrib, h, sub_self]
  have key : ∑ x, |p x - q x| = 2 * ∑ x ∈ scheffeSet p q, (p x - q x) := by
    calc ∑ x, |p x - q x|
        = ∑ x, (2 * max (p x - q x) 0 - (p x - q x)) :=
          Finset.sum_congr rfl (fun x _ => habs _)
      _ = 2 * (∑ x, max (p x - q x) 0) - ∑ x, (p x - q x) := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = 2 * ∑ x ∈ scheffeSet p q, (p x - q x) - 0 := by
            rw [sum_posPart_eq_scheffe, htot]
      _ = 2 * ∑ x ∈ scheffeSet p q, (p x - q x) := by ring
  unfold tv
  rw [key]
  ring

/-- **Total variation zero iff equal.** `tv p q = 0` iff `p = q` pointwise. -/
theorem tv_eq_zero_iff_eq (p q : α → ℝ) : tv p q = 0 ↔ ∀ x, p x = q x := by
  have hnn : ∀ x ∈ (Finset.univ : Finset α), 0 ≤ |p x - q x| := fun x _ => abs_nonneg _
  unfold tv
  rw [mul_eq_zero, or_iff_right (by norm_num : (1 : ℝ) / 2 ≠ 0),
      Finset.sum_eq_zero_iff_of_nonneg hnn]
  constructor
  · intro hzero x
    have hx := abs_eq_zero.mp (hzero x (Finset.mem_univ x))
    linarith
  · intro heq x _
    rw [heq x, sub_self, abs_zero]

end ProveDog.DecisionTheory.ScheffeFinite

/-! ### Deprecated names

The names of `ProveDog.DecisionTheory` before the per-module split (the Statements' docstring), kept in their old
namespace as deprecated aliases of their replacements above. -/

namespace ProveDog.DecisionTheory

@[deprecated ProveDog.DecisionTheory.ScheffeFinite.scheffe_argmax (since := "2026-12-11")]
alias scheffe_argmax := ProveDog.DecisionTheory.ScheffeFinite.scheffe_argmax

@[deprecated ProveDog.DecisionTheory.ScheffeFinite.scheffe_eq_half_L1 (since := "2026-12-11")]
alias scheffe_eq_half_L1 := ProveDog.DecisionTheory.ScheffeFinite.scheffe_eq_half_L1

@[deprecated ProveDog.DecisionTheory.ScheffeFinite.tv_eq_zero_iff_eq (since := "2026-12-11")]
alias tv_eq_zero_iff_eq := ProveDog.DecisionTheory.ScheffeFinite.tv_eq_zero_iff_eq

end ProveDog.DecisionTheory

#print axioms ProveDog.DecisionTheory.ScheffeFinite.scheffe_argmax
#print axioms ProveDog.DecisionTheory.ScheffeFinite.scheffe_eq_half_L1
#print axioms ProveDog.DecisionTheory.ScheffeFinite.tv_eq_zero_iff_eq
