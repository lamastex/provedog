/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.RegularPaving.Labels

/-!
# Thm-Exact, as written (exactness under distribution): the definitions (the Defs layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.ExactTheorem. This is the `ProveDogDefs` layer: the definitions
only, trusted, imported by both the Statements layer (`ProveDogStatements.ProveDog.DecisionTheory.L1MDE.ExactTheorem`)
and the proof layer (`ProveDog.ProveDog.DecisionTheory.L1MDE.ExactTheorem`). It holds no theorem.

Split from the module `ProveDog.ProveDog.DecisionTheory.L1MDE.ExactTheorem` of the v4.32 development (namespace
unchanged, `ProveDog.DecisionTheory.L1MDE.ExactTheorem`). The two definitions are moved here verbatim, in source
order, computable as in the source: `optOf` (one partition's stored labels in Pipeline's `Option` form) and
`optListing` (the partitions' stored labels as Pipeline's `Option` listing, the argument `L` of
`Pipeline.localEmitted`). No body uses a theorem. The bodies name only Labels' `Label`, whose Defs layer
(`ProveDogDefs.ProveDog.RegularPaving.Labels`) this layer imports and whose namespace it opens in place of ProveDog's
v4.32 development module `L1MDE.Labels`. The source's `variable` line (`D`, `cap`, `c`) is used by no definition, so
it is not here (it is kept in the Statements and proof layers), and no Mathlib file is imported beyond what Labels'
Defs layer brings: `List`, `Option` and the product are Lean core's.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

@[expose] public section

namespace ProveDog.DecisionTheory.L1MDE.ExactTheorem

open ProveDog.RegularPaving.Labels

/-- One partition's stored labels in Pipeline's `Option` form: `none` for none, else the first label and the rest. -/
def optOf : List Label → Option (Label × List Label)
  | [] => none
  | x0 :: rest => some (x0, rest)

/-- The partitions' stored labels as Pipeline's `Option` listing (the argument `L` of `Pipeline.localEmitted`): `none`
for an empty partition, else its first label and the rest. -/
def optListing (xs : ℕ → List Label) (p : ℕ) : Option (Label × List Label) := optOf (xs p)

end ProveDog.DecisionTheory.L1MDE.ExactTheorem
