/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Consistency
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.SEB
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.PQThreshold
public import ProveDogDefs.ProveDog.RegularPaving.ThresholdPaving
public import ProveDogDefs.ProveDog.RegularPaving.CountMap
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import Mathlib.Data.Finset.Empty
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.Order.Basic

/-!
# Lem-SEB, for a finite depth cap: the statements (the Statements layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.SEBLemma (the three layers: definitions, statements, proofs).
This is the `ProveDogStatements` layer: every theorem of the proof module, with the SAME name and statement
and a `sorry` body. The module has no definition, so it has no Defs layer of its own: this file imports only the Defs
layers of Consistency (`SEBTerminal`), SEB (`CountCrit`, `psiD`), PQThreshold (`SplitRun`), ThresholdPaving
(`internalSet`, `Internal`, `CondG`), CountMap (`CountMap`, `AtDepth`, `total`) and Labels (`Label`), and Mathlib,
never a proof module, and it is never imported together with the proof module. It is its own Lake target, outside
`lake check` (`sorryAx` is not a standard axiom): comparator's challenge side, the proof module its solution side. Its
Mathlib imports are the proof module's (which imports no tactic file), so that the statement (`Finset`, its empty set
and `Finset.card`, and the linear order on `ℤ` at which `SplitRun` reads the priority `psiD`) elaborates with the same
instances on both sides. The `variable` line and the `open` lines are part of the statement and are kept.

Split from the module `ProveDog.ProveDog.DecisionTheory.L1MDE.SEBLemma` of ProveDog's v4.32 development (namespace
unchanged, `ProveDog.DecisionTheory.L1MDE.SEBLemma`), after the proof. No theorem sits in a Defs layer. The statement's
text is the v4.32 text, unchanged: it writes no declaration of the closure in full. The namespaces opened move from
`L1MDE.Labels`, `L1MDE.CountMap` and `L1MDE.ThresholdPaving` to `ProveDog.RegularPaving.Labels`,
`ProveDog.RegularPaving.CountMap` and `ProveDog.RegularPaving.ThresholdPaving`, and the selective `open` of `SplitRun`
from PQThreshold's old namespace `ProveDog.L1MDE.PQThreshold` (where the definition has no alias) to
`ProveDog.DecisionTheory.L1MDE.PQThreshold`. The selective `open`s of SEB and Consistency (namespaces unchanged) name
only their definitions (`CountCrit`, `psiD`; `SEBTerminal`): the theorems the source also opened (SEB's
`sebRun_card_le`, `lem_seb_noG`, `lem_seb_noG_bound`, `lem_seb_noG_threshold_bound`; Consistency's `exists_sebTerminal`)
live in proof modules, which this layer never imports, and the statement does not name them.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.SEBLemma

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.CountMap ProveDog.RegularPaving.ThresholdPaving
open ProveDog.DecisionTheory.L1MDE.PQThreshold (SplitRun)
open ProveDog.DecisionTheory.L1MDE.SEB (CountCrit psiD)
open ProveDog.DecisionTheory.L1MDE.Consistency (SEBTerminal)

variable {D cap mbar : ℕ} {c : CountMap}

/-- **Lem-SEB, for a finite depth cap `D`** (SEBTreeMC reaches the threshold paving). With the count map at the depth
cap and leaf cap `mbar ≥ 1`: a run of SEBTreeMC stops (a terminal state exists), and every run makes at most
`|S_{cap,D}|` splits. Every terminal state `S`, whatever the tie-breaking, stops by its count criterion exactly when
`mbar > |S_{cap,D}|`, and is then `s*_D`; in particular this happens when `mbar > D * floor(n / (cap + 1))`, and under
(G) at `D` the terminal state is then the threshold paving `s*`. -/
theorem lem_seb_fin (hc : AtDepth D c) (hmbar : 0 < mbar) :
    (∃ S : Finset Label, SEBTerminal D cap mbar c S) ∧
      (∀ (k : ℕ) (θ : ℕ → Finset Label) (x : ℕ → Label), SplitRun (psiD D c) ∅ k θ x →
        (∀ j < k, ¬ CountCrit D cap c (θ j)) → k ≤ (internalSet cap c D).card) ∧
      ∀ S : Finset Label, SEBTerminal D cap mbar c S →
        (CountCrit D cap c S ↔ (internalSet cap c D).card < mbar) ∧
        (CountCrit D cap c S → S = internalSet cap c D) ∧
        (D * (total c / (cap + 1)) < mbar → CountCrit D cap c S ∧ S = internalSet cap c D) ∧
        (CondG D cap c → D * (total c / (cap + 1)) < mbar → ∀ u : Label, u ∈ S ↔ Internal cap c u) := by
  sorry

end ProveDog.DecisionTheory.L1MDE.SEBLemma
