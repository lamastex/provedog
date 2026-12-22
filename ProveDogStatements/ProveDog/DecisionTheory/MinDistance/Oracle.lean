/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.MinDistance.Oracle
public import ProveDogDefs.ProveDog.DecisionTheory.MinDistance
public import Mathlib.Data.Finset.Max

/-!
# The deterministic oracle inequality on a common refinement: the statements (the Statements layer)

Map home: ProveDog.ProveDog.DecisionTheory.MinDistance.Oracle. Of the three layers (definitions, statements,
proofs), this is the `ProveDogStatements` layer: every theorem of the proof module, with the SAME name and
statement and a `sorry` body. It imports only Defs layers (its own, for `yatracosSet` and `dev`, which re-exports
ScheffeFinite's, for `scheffeSet`; and MinDistance's, for `L1`) and Mathlib, never a proof module, and it is never
imported together with the proof module. It is its own Lake target, outside `lake check` (`sorryAx` is not a standard
axiom): comparator's challenge side, the proof module its solution side. Its one Mathlib import is the proof module's
one non-tactic Mathlib import (`Mathlib.Data.Finset.Max`), so each statement elaborates here as it does there.

Split after the fact from ProveDog's v4.32 development module `L1MDE.OracleInequality`, written after the proofs.
The five theorems move from the shared `L1MDE` namespace to the per-module namespace
`ProveDog.DecisionTheory.MinDistance.Oracle`; their statements are otherwise the source's.
`scheffeSet` (ScheffeFinite's) and `L1` (MinDistance's) now sit in the namespaces
`ProveDog.DecisionTheory.ScheffeFinite` and `ProveDog.DecisionTheory.MinDistance`, which this file opens where the
source relied on the shared namespace `ProveDog.DecisionTheory`. `L1` and `yatracosSet` are kept as the source has
them (the unification of the total variations is deferred).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.MinDistance.Oracle

open Finset
open ProveDog.DecisionTheory.MinDistance ProveDog.DecisionTheory.ScheffeFinite

variable {X : Type*} [Fintype X]
variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The Yatracos set is the DecisionTheory layer's Scheffe set, by definition. -/
theorem yatracosSet_eq_scheffeSet (p q : X → ℝ) : yatracosSet p q = scheffeSet p q := by
  sorry

/-- The gap of candidate `k` on ONE Yatracos set `A_ij` is at most its Yatracos deviation. -/
theorem gap_le_dev (p : ι → X → ℝ) (mu : X → ℝ) (i j k : ι) :
    |∑ x ∈ yatracosSet (p i) (p j), p k x - ∑ x ∈ yatracosSet (p i) (p j), mu x| ≤ dev p mu k := by
  sorry

/-- **The Yatracos pair step, proved (not assumed).** For candidates of equal total mass, their `L1`
distance is at most twice the sum of their Yatracos deviations: `L1(p_i, p_j) <= 2 dev_i + 2 dev_j`. -/
theorem pair_step (p : ι → X → ℝ) (mu : X → ℝ) (i j : ι) (h : ∑ x, p i x = ∑ x, p j x) :
    L1 (p i) (p j) ≤ 2 * dev p mu i + 2 * dev p mu j := by
  sorry

/-- **The selection step, proved.** Over finitely many candidates a minimiser of the Yatracos
deviation exists: the minimum-distance estimate is well defined. -/
theorem exists_min_dev (p : ι → X → ℝ) (mu : X → ℝ) :
    ∃ iHat : ι, ∀ k, dev p mu iHat ≤ dev p mu k := by
  sorry

/-- **The deterministic oracle inequality on a common refinement.** Let the candidates be mass
functions of equal total mass on a finite leaf set, `mu` the validation mass, and `iHat` a minimiser of
the Yatracos deviation. Given the two truth-side steps (`hdev`: each candidate's deviation is at most half
its `L1` error plus the truth's deviation `Delta`; `htri`: the `L1` triangle through the truth), the
minimum-distance estimate is 3-competitive up to `4 Delta`. Selection and the pair step are proved above. -/
theorem oracle_finite (p : ι → X → ℝ) (mu : X → ℝ) (err : ι → ℝ) (Δ : ℝ)
    (hmass : ∀ i j, ∑ x, p i x = ∑ x, p j x)
    (iHat : ι) (hsel : ∀ k, dev p mu iHat ≤ dev p mu k)
    (hdev : ∀ k, dev p mu k ≤ (1 / 2) * err k + Δ)
    (htri : ∀ j, err iHat ≤ err j + L1 (p iHat) (p j)) :
    ∀ j, err iHat ≤ 3 * err j + 4 * Δ := by
  sorry

end ProveDog.DecisionTheory.MinDistance.Oracle
