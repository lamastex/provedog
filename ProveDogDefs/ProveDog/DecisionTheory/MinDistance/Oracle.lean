/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.ScheffeFinite
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.BooleanAlgebra
public import Mathlib.Data.Fintype.Prod

/-!
# The deterministic oracle inequality on a common refinement: the definitions (the Defs layer)

Map home: ProveDog.ProveDog.DecisionTheory.MinDistance.Oracle. Of the three layers (definitions, statements,
proofs), this is the `ProveDogDefs` layer: the definitions only, trusted, imported by both the Statements layer
(`ProveDogStatements.ProveDog.DecisionTheory.MinDistance.Oracle`) and the proof layer
(`ProveDog.ProveDog.DecisionTheory.MinDistance.Oracle`). It holds no theorem.

Split after the fact from ProveDog's v4.32 development module `L1MDE.OracleInequality`. The two definitions,
`yatracosSet` (the Yatracos set of an ordered pair of candidates) and `dev` (a candidate's Yatracos deviation from the
validation mass), are moved here verbatim, from the shared `L1MDE` namespace to the per-module namespace
`ProveDog.DecisionTheory.MinDistance.Oracle`. Neither body uses a theorem of the closure (`dev`'s body uses Mathlib's
`Finset.univ_nonempty` only). `yatracosSet` is by definition ScheffeFinite's `scheffeSet`, now in the namespace
`ProveDog.DecisionTheory.ScheffeFinite`, which this file opens where the source relied on the shared namespace
`ProveDog.DecisionTheory`. It is kept as the source defines it: the unification of the three total variations
(ScheffeFinite's `tv`, `L1 = 2 * tv`, `yatracosSet` = `scheffeSet`) is deferred. Neither definition uses
MinDistance's `L1`, so this layer does not import MinDistance's Defs layer; the Mathlib files are the ones `dev` uses.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

@[expose] public section

namespace ProveDog.DecisionTheory.MinDistance.Oracle

open Finset
open ProveDog.DecisionTheory.ScheffeFinite

variable {X : Type*} [Fintype X]
variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The Yatracos set of an ordered pair of candidates, `{x : q x < p x}`, where `p` exceeds `q`: a selection
set of the minimum-distance estimate. By definition it is the DecisionTheory layer's `scheffeSet`. -/
noncomputable abbrev yatracosSet (p q : X → ℝ) : Finset X := scheffeSet p q

/-- The Yatracos deviation of candidate `k` from the validation (empirical) mass `mu`: the largest gap
`|p_k(A) - mu(A)|` over the Yatracos class, the Yatracos sets `A_ij = {x : p_j x < p_i x}` of all ordered
pairs of candidates. -/
noncomputable def dev (p : ι → X → ℝ) (mu : X → ℝ) (k : ι) : ℝ :=
  (Finset.univ : Finset (ι × ι)).sup' Finset.univ_nonempty (fun ij =>
    |∑ x ∈ yatracosSet (p ij.1) (p ij.2), p k x - ∑ x ∈ yatracosSet (p ij.1) (p ij.2), mu x|)

end ProveDog.DecisionTheory.MinDistance.Oracle
