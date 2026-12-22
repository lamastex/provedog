/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.Lattice.Nat

/-!
# Traces of a class of sets on a sample, and the shatter coefficient: the definitions (the Defs layer)

Map home: ProveDog.ProveDog.DecisionTheory.VC.Trace (three layers: definitions, statements, proofs; in ProveDog
until CSLib joins the lakefile). This is the `ProveDogDefs` layer: the definitions only, trusted, imported by both the
Statements layer (`ProveDogStatements.ProveDog.DecisionTheory.VC.Trace`) and the proof layer
(`ProveDog.ProveDog.DecisionTheory.VC.Trace`). It holds no theorem.

Split after the fact from `ProveDog.DecisionTheory.VC.Trace` (in the v4.32 development). The five definitions
(`traceOf`, `traces`, `shatterCoeff`, `ShattersSet`, `VCDimLE`) are moved here verbatim, in source order,
`noncomputable` exactly as the source marks them, from the shared namespace `ProveDog.DecisionTheory.VC` to the module's
own, `ProveDog.DecisionTheory.VC.Trace`. `open scoped Classical` is kept: the filters of `traceOf` and `traces` take
their decidability from it.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

@[expose] public section

namespace ProveDog.DecisionTheory.VC.Trace

open Finset
open scoped Classical

variable {X : Type*}

/-- The trace of a set `C` on a sample `x`: the indices of the sample points in `C`. -/
noncomputable def traceOf {n : ℕ} (C : Set X) (x : Fin n → X) : Finset (Fin n) :=
  univ.filter fun j => x j ∈ C

/-- The traces of a class `𝒞` on a sample `x`. -/
noncomputable def traces {n : ℕ} (𝒞 : Set (Set X)) (x : Fin n → X) : Finset (Finset (Fin n)) :=
  univ.filter fun t => ∃ C ∈ 𝒞, traceOf C x = t

/-- The shatter coefficient (growth function) of `𝒞` at `n`: the most traces on `n` points. -/
noncomputable def shatterCoeff (𝒞 : Set (Set X)) (n : ℕ) : ℕ :=
  ⨆ x : Fin n → X, (traces 𝒞 x).card

/-- `𝒞` shatters the finite set `s`: every subset of `s` is cut out of `s` by a member of `𝒞`. -/
def ShattersSet (𝒞 : Set (Set X)) (s : Finset X) : Prop :=
  ∀ t ⊆ s, ∃ C ∈ 𝒞, ∀ a ∈ s, (a ∈ C ↔ a ∈ t)

/-- `𝒞` has VC dimension at most `d`: it shatters no finite set of more than `d` points. -/
def VCDimLE (𝒞 : Set (Set X)) (d : ℕ) : Prop :=
  ∀ s : Finset X, ShattersSet 𝒞 s → s.card ≤ d

end ProveDog.DecisionTheory.VC.Trace
