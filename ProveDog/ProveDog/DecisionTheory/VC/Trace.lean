/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.VC.Trace
public import Mathlib.Combinatorics.SetFamily.Shatter
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Traces of a class of sets on a sample, and the shatter coefficient: the proofs (the proof layer)

Map home: ProveDog.ProveDog.DecisionTheory.VC.Trace (three layers: definitions, statements, proofs; in ProveDog
until CSLib joins the lakefile). Of the three layers, this is the proof layer. The definitions (`traceOf`, `traces`,
`shatterCoeff`, `ShattersSet`, `VCDimLE`) live in the Defs layer, `ProveDogDefs.ProveDog.DecisionTheory.VC.Trace`, and
each theorem below is stated, with the same name, the same statement and an unproved body, in the Statements layer,
`ProveDogStatements.ProveDog.DecisionTheory.VC.Trace`, which this module never imports. It imports the Defs layer and
narrow Mathlib only.

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module
`ProveDog/DecisionTheory/VC/Trace.lean` (namespace `ProveDog.DecisionTheory.VC`) into the release's own namespace,
`ProveDog.DecisionTheory.VC.Trace` (the source's five definitions move verbatim into the
Defs layer, which this module imports and never redefines). Every hypothesis is the statement's own; no statement's
text changes. Where this proof differs from the source's:
- `injOn_of_shatters`'s `by_contra hne` becomes a case split, `by_cases hne : i = j`: the `i = j` branch closes by
  `hne` itself, and the `exfalso` branch keeps the source's argument unchanged (PORT LESSON 2; here `i j : Fin n`,
  so the split needs no `Classical` instance beyond the module's own `open scoped Classical`).
- The source's import `Mathlib.Data.Nat.Lattice` (for `ℕ`'s conditionally complete lattice structure, hence
  `le_ciSup` and `ciSup_le'`) is `deprecated_module` to `Mathlib.Order.Lattice.Nat` at both the v4.32 and the v4.36.0
  pin; this module imports the live path directly, the Statements layer's own import.
- Every other step (`mem_traceOf`, `traceOf_mem_traces`, `card_traces_le_two_pow`, `card_traces_le_shatterCoeff`,
  `shatterCoeff_le_two_pow`, `shattersSet_image_of_shatters`, `vcDim_traces_le`, `card_traces_le_sum_choose`,
  `shatterCoeff_le_sum_choose`) is the source's own proof, unchanged: every Mathlib name it relies on
  (`Finset.Shatters`, `.shatterer`, `.vcDim`, `mem_shatterer`, `card_le_card_shatterer`,
  `card_shatterer_le_sum_vcDim`, `sum_le_sum_of_subset_of_nonneg`, `Iic_subset_Iic`, `le_ciSup`, `ciSup_le'`,
  `card_image_of_injOn`, `sup_le`) is one the v4.32 source itself already used for this same step, and for the
  Sauer-Shelah step, `Finset.card_shatterer_le_sum_vcDim` is confirmed to stay; no step here needs a `first` fallback.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.VC.Trace

open Finset
open scoped Classical

variable {X : Type*}

/-- An index `j` lies in the trace of `C` on the sample `x` exactly when the point `x j` lies in `C`:
`j ∈ traceOf C x ↔ x j ∈ C`. -/
lemma mem_traceOf {n : ℕ} {C : Set X} {x : Fin n → X} {j : Fin n} : j ∈ traceOf C x ↔ x j ∈ C := by
  simp [traceOf]

/-- The trace of a member `C` of the class `𝒞` on a sample `x` is one of the traces of `𝒞` on `x`:
`traceOf C x ∈ traces 𝒞 x`. -/
lemma traceOf_mem_traces {n : ℕ} {𝒞 : Set (Set X)} {C : Set X} (hC : C ∈ 𝒞) (x : Fin n → X) :
    traceOf C x ∈ traces 𝒞 x := by
  simp only [traces, mem_filter, mem_univ, true_and]
  exact ⟨C, hC, rfl⟩

/-- A class `𝒞` has at most `2^n` traces on every sample `x` of `n` points: `(traces 𝒞 x).card ≤ 2 ^ n`. -/
lemma card_traces_le_two_pow {n : ℕ} (𝒞 : Set (Set X)) (x : Fin n → X) :
    (traces 𝒞 x).card ≤ 2 ^ n := by
  calc (traces 𝒞 x).card ≤ (univ : Finset (Finset (Fin n))).card := card_le_univ _
    _ = 2 ^ n := by rw [card_univ, Fintype.card_finset, Fintype.card_fin]

lemma card_traces_le_shatterCoeff {n : ℕ} (𝒞 : Set (Set X)) (x : Fin n → X) :
    (traces 𝒞 x).card ≤ shatterCoeff 𝒞 n := by
  refine le_ciSup (f := fun y : Fin n → X => (traces 𝒞 y).card) ⟨2 ^ n, ?_⟩ x
  rintro _ ⟨y, rfl⟩
  exact card_traces_le_two_pow 𝒞 y

lemma shatterCoeff_le_two_pow (𝒞 : Set (Set X)) (n : ℕ) : shatterCoeff 𝒞 n ≤ 2 ^ n :=
  ciSup_le' fun x => card_traces_le_two_pow 𝒞 x

/-- If the traces shatter a set `u` of indices, the sample is injective on `u`. -/
lemma injOn_of_shatters {n : ℕ} {𝒞 : Set (Set X)} {x : Fin n → X} {u : Finset (Fin n)}
    (hu : (traces 𝒞 x).Shatters u) : Set.InjOn x u := by
  intro i hi j hj hij
  by_cases hne : i = j
  · exact hne
  · exfalso
    obtain ⟨v, hv, hvi⟩ := hu (Finset.singleton_subset_iff.mpr (Finset.mem_coe.mp hi))
    simp only [traces, mem_filter, mem_univ, true_and] at hv
    obtain ⟨C, _, rfl⟩ := hv
    have hi' : i ∈ u ∩ traceOf C x := by rw [hvi]; exact Finset.mem_singleton_self i
    have hxi : x i ∈ C := mem_traceOf.mp (Finset.mem_inter.mp hi').2
    have hj' : j ∈ u ∩ traceOf C x :=
      Finset.mem_inter.mpr ⟨Finset.mem_coe.mp hj, mem_traceOf.mpr (hij ▸ hxi)⟩
    rw [hvi, Finset.mem_singleton] at hj'
    exact hne hj'.symm

/-- If the traces shatter `u`, the class shatters the image of `u` under the sample. -/
lemma shattersSet_image_of_shatters {n : ℕ} {𝒞 : Set (Set X)} {x : Fin n → X}
    {u : Finset (Fin n)} (hu : (traces 𝒞 x).Shatters u) : ShattersSet 𝒞 (u.image x) := by
  intro t' ht'
  obtain ⟨v, hv, huv⟩ := hu (Finset.filter_subset (fun i => x i ∈ t') u)
  simp only [traces, mem_filter, mem_univ, true_and] at hv
  obtain ⟨C, hC, rfl⟩ := hv
  refine ⟨C, hC, fun a ha => ?_⟩
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
  have key : i ∈ u ∩ traceOf C x ↔ i ∈ u.filter (fun i => x i ∈ t') := by rw [huv]
  simp only [Finset.mem_inter, Finset.mem_filter, mem_traceOf] at key
  constructor
  · intro h; exact (key.mp ⟨hi, h⟩).2
  · intro h; exact (key.mpr ⟨hi, h⟩).2

/-- Under `VCDimLE 𝒞 d`, the traces on any sample have VC dimension at most `d`. -/
lemma vcDim_traces_le {n : ℕ} {𝒞 : Set (Set X)} {d : ℕ} (h𝒞 : VCDimLE 𝒞 d) (x : Fin n → X) :
    (traces 𝒞 x).vcDim ≤ d := by
  unfold Finset.vcDim
  refine Finset.sup_le fun u hu => ?_
  have hsh := Finset.mem_shatterer.mp hu
  have hinj := injOn_of_shatters hsh
  calc u.card = (u.image x).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ d := h𝒞 _ (shattersSet_image_of_shatters hsh)

/-- **Sauer-Shelah for traces.** Under `VCDimLE 𝒞 d`, a sample of `n` points has at most
`∑ k ≤ d, n choose k` traces. -/
theorem card_traces_le_sum_choose {n : ℕ} {𝒞 : Set (Set X)} {d : ℕ} (h𝒞 : VCDimLE 𝒞 d)
    (x : Fin n → X) : (traces 𝒞 x).card ≤ ∑ k ∈ Finset.Iic d, n.choose k := by
  calc (traces 𝒞 x).card ≤ (traces 𝒞 x).shatterer.card := Finset.card_le_card_shatterer _
    _ ≤ ∑ k ∈ Finset.Iic (traces 𝒞 x).vcDim, (Fintype.card (Fin n)).choose k :=
        Finset.card_shatterer_le_sum_vcDim
    _ ≤ ∑ k ∈ Finset.Iic d, n.choose k := by
        rw [Fintype.card_fin]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Iic_subset_Iic.mpr (vcDim_traces_le h𝒞 x)) (fun _ _ _ => Nat.zero_le _)

/-- **The shatter coefficient of a class of VC dimension at most `d`.** -/
theorem shatterCoeff_le_sum_choose {𝒞 : Set (Set X)} {d : ℕ} (h𝒞 : VCDimLE 𝒞 d) (n : ℕ) :
    shatterCoeff 𝒞 n ≤ ∑ k ∈ Finset.Iic d, n.choose k :=
  ciSup_le' fun x => card_traces_le_sum_choose h𝒞 x

end ProveDog.DecisionTheory.VC.Trace

#print axioms ProveDog.DecisionTheory.VC.Trace.mem_traceOf
#print axioms ProveDog.DecisionTheory.VC.Trace.traceOf_mem_traces
#print axioms ProveDog.DecisionTheory.VC.Trace.card_traces_le_two_pow
#print axioms ProveDog.DecisionTheory.VC.Trace.card_traces_le_shatterCoeff
#print axioms ProveDog.DecisionTheory.VC.Trace.shatterCoeff_le_two_pow
#print axioms ProveDog.DecisionTheory.VC.Trace.injOn_of_shatters
#print axioms ProveDog.DecisionTheory.VC.Trace.shattersSet_image_of_shatters
#print axioms ProveDog.DecisionTheory.VC.Trace.vcDim_traces_le
#print axioms ProveDog.DecisionTheory.VC.Trace.card_traces_le_sum_choose
#print axioms ProveDog.DecisionTheory.VC.Trace.shatterCoeff_le_sum_choose
