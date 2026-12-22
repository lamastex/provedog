/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.RegularPaving.ThresholdPaving
public import ProveDogDefs.ProveDog.RegularPaving.CountMap
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Set.Defs

/-!
# Lem-Depth, the depth chosen by (G) does not change the estimate: the definitions (the Defs layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.Depth. This is the `ProveDogDefs` layer: the definitions only,
trusted, imported by both the Statements layer (`ProveDogStatements.ProveDog.DecisionTheory.L1MDE.Depth`) and the proof
layer (`ProveDog.ProveDog.DecisionTheory.L1MDE.Depth`). It holds no theorem.

Split from ProveDog's v4.32 development module `L1MDE.Depth` (namespace `ProveDog.L1MDE.Depth`). The definitions are
moved here verbatim, in source order, into the namespace `ProveDog.DecisionTheory.L1MDE.Depth`: the (G)-depth `gDepth`
(Lem-Depth (iv): computed from the depth-`M` count map alone) and the sequential merged histogram `seqHist` (the
point-holding leaves of a split set, each with its count). No definition body uses a theorem of the module; both keep
the source's `noncomputable` mark. The labels, count maps and threshold paving are Labels', CountMap's and
ThresholdPaving's (`ProveDogDefs.ProveDog.RegularPaving.Labels`, `...CountMap`, `...ThresholdPaving`: `Label`,
`CountMap`, `mass`, `internalSet`, `leavesOf`), whose namespaces are opened in place of the v4.32 development modules
`L1MDE.Labels`, `L1MDE.CountMap` and `L1MDE.ThresholdPaving`; neither definition uses Exact or DSSC, so this layer
neither imports nor opens them. Mathlib: `Finset.sup` (`Mathlib.Data.Finset.Lattice.Fold`) and `Set` with its
set-builder notation (`Mathlib.Data.Set.Defs`).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

@[expose] public section

namespace ProveDog.DecisionTheory.L1MDE.Depth

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.CountMap ProveDog.RegularPaving.ThresholdPaving

/-! ### The (G)-depth -/

/-- The (G)-depth computed from the count map at depth `M`: `1 + max {|u| : |u| < M, #(u) > cap}`, `0` for none. -/
noncomputable def gDepth (cap : ℕ) (c : CountMap) (M : ℕ) : ℕ :=
  (internalSet cap c M).sup fun u => u.length + 1

/-! ### Lem-Depth (iii): the sequential merged histogram -/

/-- The sequential merged histogram of a terminal state `S` of SEBTreeMC on the count map `c`, as its records: the
leaves of `S` that hold points, each with its count. -/
noncomputable def seqHist (c : CountMap) (S : Finset Label) : Set (Label × ℕ) :=
  {r | r.1 ∈ leavesOf S ∧ 0 < mass c r.1 ∧ r.2 = mass c r.1}

end ProveDog.DecisionTheory.L1MDE.Depth
