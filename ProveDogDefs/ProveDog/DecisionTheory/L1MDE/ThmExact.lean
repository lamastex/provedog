/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Scan
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.DSSC
public import ProveDogDefs.ProveDog.RegularPaving.CountMap
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finsupp.Single
public import Mathlib.Data.Set.Defs

/-!
# Thm-Exact, exactness under distribution, the capstone: the definitions (the Defs layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.ThmExact (the three layers: definitions, statements, proofs). This
is the `ProveDogDefs` layer: the definitions only, trusted, imported by both the Statements layer
(`ProveDogStatements.ProveDog.DecisionTheory.L1MDE.ThmExact`) and the proof layer
(`ProveDog.ProveDog.DecisionTheory.L1MDE.ThmExact`). It holds no theorem.

Split from ProveDog's v4.32 development module `L1MDE.ThmExact` (namespace `ProveDog.L1MDE.ThmExact`). The four
definitions are moved here verbatim, in source order, into the namespace `ProveDog.DecisionTheory.L1MDE.ThmExact`: the
count oracles of a round, `distCount` (each partition's scan, added on the driver) and `seqCount` (one machine, all
the records); the driver's count map `driverCounts` (its records as a count map); and `records` (a histogram as its
records). No definition body uses a theorem of the module; all four keep the source's `noncomputable` mark. The bodies
name Scan's `scanCount`, DSSC's `yCount`, CountMap's `CountMap` and `mass`, and Labels' `Label`, whose Defs layers
(`ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Scan`, `...DSSC`, `ProveDogDefs.ProveDog.RegularPaving.CountMap`,
`...Labels`) it imports and whose namespaces it opens in place of the v4.32 development's `L1MDE.Scan`, `L1MDE.DSSC`,
`L1MDE.CountMap` and `L1MDE.Labels`; no definition here uses ThresholdPaving, MergeWalk, Exact or Pipeline, so this
layer neither imports them nor opens their namespaces. Mathlib: `ℝ` (the states' values on the cells),
`Finsupp.single` (a record as a count map) and `Set` with its set-builder notation.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

@[expose] public section

namespace ProveDog.DecisionTheory.L1MDE.ThmExact

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.CountMap ProveDog.DecisionTheory.L1MDE.DSSC
  ProveDog.DecisionTheory.L1MDE.Scan

variable {R ι : Type*}

/-! ### The count half, over every round -/

/-- The distributed count of the pair `(θ, ϑ)` in round `Θ`: each partition's scan over the round's cells, added on the
driver. -/
noncomputable def distCount (cells : R → List Label) (f : R → ι → Label → ℝ) (parts : R → List (List (Label × ℕ)))
    (Θ : R) (θ ϑ : ι) : ℕ :=
  ((parts Θ).map (scanCount (cells Θ) (f Θ) θ ϑ 0)).sum

/-- The sequential count `N_{θ,ϑ}` of round `Θ`: one machine, all the records. -/
noncomputable def seqCount (cells : R → List Label) (f : R → ι → Label → ℝ) (recs : List (Label × ℕ))
    (Θ : R) (θ ϑ : ι) : ℕ :=
  yCount (cells Θ) (f Θ) θ ϑ recs

/-! ### The driver walk over the counts its records carry -/

/-- The driver's count map: its records `(y, cnt y)`, one for each listed atom `y`, added label by label. -/
noncomputable def driverCounts (cnt : Label → ℕ) (as : List Label) : CountMap :=
  (as.map fun y => Finsupp.single y (cnt y)).sum

/-- A histogram as its records: the leaves `H`, each with its count in `v`. -/
noncomputable def records (v : CountMap) (H : Set Label) : Set (Label × ℕ) := {r | r.1 ∈ H ∧ r.2 = mass v r.1}

end ProveDog.DecisionTheory.L1MDE.ThmExact
