/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Exchangeability of a sample and its ghost: the proofs (the proof layer)

Map home: ProveDog.Mathlib.MeasureTheory.Constructions.Pi. Of the three layers (definitions, statements, proofs), this is the proof layer. The
definition `swapAt` lives in the Defs layer, `ProveDogDefs.Mathlib.MeasureTheory.Constructions.Pi`,
and the theorem below is stated, with the same name, the same statement and an unproved body, in the
Statements layer, `ProveDogStatements.Mathlib.MeasureTheory.Constructions.Pi`, which this module never
imports. It imports the Defs layer of this module and narrow Mathlib.

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module
`ProveDog.DecisionTheory.VC.GhostSwap` (namespace `ProveDog.DecisionTheory.VC`, `open MeasureTheory`),
split so that `swapAt` and `measurePreserving_swapAt` move to Mathlib's `MeasureTheory` namespace (the
PR's home; the companion lemmas `prod_preimage_fst` and `prod_preimage_snd` move instead to
`ProveDog.Mathlib.MeasureTheory.Measure.Prod` and are not repeated here). Every hypothesis is the
statement's own, and the proof is the source's own, unchanged, with one departure:
- `hf`'s two branches no longer go through the term-mode lemmas `if_pos` / `if_neg` to get
  `f j = Prod.swap` / `f j = id` (deprecated, compiling only with a warning, at the v4.36 pin per the
  release's PORT LESSON 8): each branch instead proves that equation by `simp [f, h]`, the very tactic
  the source's own closing steps (`by_cases h : σ j <;> simp [f, h]`, kept below unchanged) already use
  to unfold this same local `f` against `h : σ j` / `h : ¬ σ j`.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X]

/-- **Exchangeability.** Every coordinate swap preserves the law of the sample and its ghost. -/
theorem measurePreserving_swapAt (P : Measure X) [IsProbabilityMeasure P] {n : ℕ}
    (σ : Fin n → Bool) :
    MeasurePreserving (swapAt σ)
      ((Measure.pi fun _ : Fin n => P).prod (Measure.pi fun _ : Fin n => P))
      ((Measure.pi fun _ : Fin n => P).prod (Measure.pi fun _ : Fin n => P)) := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow X X (Fin n)
  have he : MeasurePreserving e (Measure.pi fun _ : Fin n => P.prod P)
      ((Measure.pi fun _ : Fin n => P).prod (Measure.pi fun _ : Fin n => P)) :=
    measurePreserving_arrowProdEquivProdArrow X X (Fin n) (fun _ => P) (fun _ => P)
  let f : Fin n → X × X → X × X := fun j => if σ j then Prod.swap else id
  have hf : ∀ j, MeasurePreserving (f j) (P.prod P) (P.prod P) := by
    intro j
    by_cases h : σ j
    · have hfj : f j = Prod.swap := by simp [f, h]
      rw [hfj]
      exact Measure.measurePreserving_swap
    · have hfj : f j = id := by simp [f, h]
      rw [hfj]
      exact MeasurePreserving.id _
  have hpi : MeasurePreserving (fun a j => f j (a j)) (Measure.pi fun _ : Fin n => P.prod P)
      (Measure.pi fun _ : Fin n => P.prod P) :=
    measurePreserving_pi _ _ hf
  have hcomp := he.comp (hpi.comp (MeasurePreserving.symm e he))
  convert hcomp using 1
  funext z
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_)
  · change (if σ j then z.2 j else z.1 j) = (f j (z.1 j, z.2 j)).1
    by_cases h : σ j <;> simp [f, h]
  · change (if σ j then z.1 j else z.2 j) = (f j (z.1 j, z.2 j)).2
    by_cases h : σ j <;> simp [f, h]

end MeasureTheory

#print axioms MeasureTheory.measurePreserving_swapAt
