/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Finset.Range

/-!
# Cor-Safe (a), (b) and (c), the safe depth limits of range partitioning: the definitions (the Defs layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.RangeSafe (the three layers: definitions, statements, proofs). This
is the `ProveDogDefs` layer: the definitions only, trusted, imported by both the Statements layer
(`ProveDogStatements.ProveDog.DecisionTheory.L1MDE.RangeSafe`) and the proof layer
(`ProveDog.ProveDog.DecisionTheory.L1MDE.RangeSafe`). It holds no theorem.

Split from ProveDog's v4.32 development module `L1MDE.RangeSafe` (namespace `ProveDog.L1MDE.RangeSafe`). The module's
one definition, `cutDepth` (the deepest boundary of a partitioner read along a sorted label list:
`max (|join ls[i] ls[i+1]| + 1)` over the positions where the partitioner changes, `0` for none), is moved here
verbatim into the namespace `ProveDog.DecisionTheory.L1MDE.RangeSafe`. Its body uses no theorem of the module. `Label`
and `join` are Labels' (`ProveDogDefs.ProveDog.RegularPaving.Labels`), whose namespace `ProveDog.RegularPaving.Labels`
is opened in place of the v4.32 development's `L1MDE.Labels`; the definition uses neither CountMap nor MergeWalk, so
this layer neither imports them nor opens their namespaces.

Mathlib: the files the body uses: `Finset.range`, `Finset.filter` and `Finset.sup` (with
`OrderBot ℕ`, which `Mathlib.Data.Finset.Lattice.Fold` brings through `Mathlib.Order.Nat`).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

@[expose] public section

namespace ProveDog.DecisionTheory.L1MDE.RangeSafe

open ProveDog.RegularPaving.Labels

/-- The deepest boundary: `max (|join ls[i] ls[i+1]| + 1)` over the positions where the partitioner changes, `0` for
none. -/
def cutDepth (part : Label → ℕ) (ls : List Label) : ℕ :=
  ((Finset.range (ls.length - 1)).filter fun i => part (ls.getD i []) ≠ part (ls.getD (i + 1) [])).sup
    fun i => (join (ls.getD i []) (ls.getD (i + 1) [])).length + 1

end ProveDog.DecisionTheory.L1MDE.RangeSafe
