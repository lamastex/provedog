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
# Traces of a class of sets on a sample, and the shatter coefficient: the statements (the Statements layer)

Map home: ProveDog.ProveDog.DecisionTheory.VC.Trace (three layers: definitions, statements, proofs; in ProveDog
until CSLib joins the lakefile). This is the `ProveDogStatements` layer: every theorem of the proof module, with the
SAME name and statement and a `sorry` body. It imports only the Defs layer and Mathlib, never the proof module, and it
is never imported together with the proof module. It is built outside `lake check` (`sorryAx` is not a standard axiom),
through the non-default library `ProveDogStatementsJRSSB`: comparator's challenge side, the proof module its solution
side. Its imports are the proof module's, so both sides elaborate the statements in the same environment. The `open
scoped Classical` line is part of the statements and is kept: `shattersSet_image_of_shatters` states `u.image x`, whose
`DecidableEq X` comes from it.

Split after the fact from `ProveDog.DecisionTheory.VC.Trace` (in the v4.32 development). The declarations move from the
shared namespace `ProveDog.DecisionTheory.VC` to the module's own, `ProveDog.DecisionTheory.VC.Trace`; no statement's
text changes.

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
  sorry

/-- The trace of a member `C` of the class `𝒞` on a sample `x` is one of the traces of `𝒞` on `x`:
`traceOf C x ∈ traces 𝒞 x`. -/
lemma traceOf_mem_traces {n : ℕ} {𝒞 : Set (Set X)} {C : Set X} (hC : C ∈ 𝒞) (x : Fin n → X) :
    traceOf C x ∈ traces 𝒞 x := by
  sorry

/-- A class `𝒞` has at most `2^n` traces on every sample `x` of `n` points: `(traces 𝒞 x).card ≤ 2 ^ n`. -/
lemma card_traces_le_two_pow {n : ℕ} (𝒞 : Set (Set X)) (x : Fin n → X) :
    (traces 𝒞 x).card ≤ 2 ^ n := by
  sorry

lemma card_traces_le_shatterCoeff {n : ℕ} (𝒞 : Set (Set X)) (x : Fin n → X) :
    (traces 𝒞 x).card ≤ shatterCoeff 𝒞 n := by
  sorry

lemma shatterCoeff_le_two_pow (𝒞 : Set (Set X)) (n : ℕ) : shatterCoeff 𝒞 n ≤ 2 ^ n := by
  sorry

/-- If the traces shatter a set `u` of indices, the sample is injective on `u`. -/
lemma injOn_of_shatters {n : ℕ} {𝒞 : Set (Set X)} {x : Fin n → X} {u : Finset (Fin n)}
    (hu : (traces 𝒞 x).Shatters u) : Set.InjOn x u := by
  sorry

/-- If the traces shatter `u`, the class shatters the image of `u` under the sample. -/
lemma shattersSet_image_of_shatters {n : ℕ} {𝒞 : Set (Set X)} {x : Fin n → X}
    {u : Finset (Fin n)} (hu : (traces 𝒞 x).Shatters u) : ShattersSet 𝒞 (u.image x) := by
  sorry

/-- Under `VCDimLE 𝒞 d`, the traces on any sample have VC dimension at most `d`. -/
lemma vcDim_traces_le {n : ℕ} {𝒞 : Set (Set X)} {d : ℕ} (h𝒞 : VCDimLE 𝒞 d) (x : Fin n → X) :
    (traces 𝒞 x).vcDim ≤ d := by
  sorry

/-- **Sauer-Shelah for traces.** Under `VCDimLE 𝒞 d`, a sample of `n` points has at most
`∑ k ≤ d, n choose k` traces. -/
theorem card_traces_le_sum_choose {n : ℕ} {𝒞 : Set (Set X)} {d : ℕ} (h𝒞 : VCDimLE 𝒞 d)
    (x : Fin n → X) : (traces 𝒞 x).card ≤ ∑ k ∈ Finset.Iic d, n.choose k := by
  sorry

/-- **The shatter coefficient of a class of VC dimension at most `d`.** -/
theorem shatterCoeff_le_sum_choose {𝒞 : Set (Set X)} {d : ℕ} (h𝒞 : VCDimLE 𝒞 d) (n : ℕ) :
    shatterCoeff 𝒞 n ≤ ∑ k ∈ Finset.Iic d, n.choose k := by
  sorry

end ProveDog.DecisionTheory.VC.Trace
