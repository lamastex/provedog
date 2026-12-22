/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.ScheffeFinite
public import ProveDogDefs.ProveDog.DecisionTheory.MinDistance

/-!
# The minimum-distance estimate is 3-competitive up to 4*Delta: the statements (the Statements layer)

Map home: ProveDog.ProveDog.DecisionTheory.MinDistance. Of the three layers (definitions, statements, proofs),
this is the `ProveDogStatements` layer: every theorem of the proof module, with the SAME name and statement
and a `sorry` body. It imports only Defs layers (its own, for `L1`, and ScheffeFinite's, for `scheffeSet`) and
Mathlib, never a proof module, and it is never imported together with the proof module. It is its own Lake target,
outside `lake check` (`sorryAx` is not a standard axiom): comparator's challenge side, the proof module its solution
side. The proof module's own Mathlib imports are tactic files only (`Mathlib.Tactic.Linarith`,
`Mathlib.Tactic.Ring`), so, less its tactic files, this file adds no Mathlib import to those of the two Defs layers.

Split after the fact from `ProveDog.DecisionTheory.MinDistance` of the v4.32 development, written after the proofs.
The two theorems move from the shared namespace `ProveDog.DecisionTheory` to the per-module namespace
`ProveDog.DecisionTheory.MinDistance`; their statements are otherwise the source's. Their old names were
`ProveDog.DecisionTheory.yatracos_pair_dist` and `ProveDog.DecisionTheory.min_distance_oracle`; the proof module
keeps each old name, which the texts cite, as a deprecated alias. `scheffeSet` is ScheffeFinite's, now in the
namespace `ProveDog.DecisionTheory.ScheffeFinite`, which this file opens where the source relied on the shared
namespace. `L1` is kept as the source has it (the unification of the total variations is deferred).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.MinDistance

open Finset
open ProveDog.DecisionTheory.ScheffeFinite

variable {X : Type*} [Fintype X]

/-- **Yatracos-Scheffe identity (grounds the pair step in `ScheffeFinite`).** For candidates of
equal total mass, the `L1` distance is realized on their Yatracos set
`A = scheffeSet p q = {x : q x < p x}`: `L1 p q = 2 * (p(A) - q(A))`. Direct
corollary of the certified `scheffe_eq_half_L1`. -/
theorem yatracos_pair_dist (p q : X → ℝ) (h : ∑ x, p x = ∑ x, q x) :
    L1 p q = 2 * ∑ x ∈ scheffeSet p q, (p x - q x) := by
  sorry

/-- **Devroye-Lugosi (2001) Theorem 6.3 (min-distance oracle inequality), its deterministic core.**
With the four proof-step hypotheses (min-distance selection;
Scheffe-pair + empirical-measure triangle; Scheffe candidate-vs-truth; L1
triangle), the minimum-distance estimate `iHat` is 3-competitive up to `4*Delta`
against every candidate `j` -- in particular against the oracle `argmin err`. -/
theorem min_distance_oracle {ι : Type*} (err dev : ι → ℝ) (L : ι → ι → ℝ) (Δ : ℝ)
    (iHat : ι)
    (hsel  : ∀ k, dev iHat ≤ dev k)
    (hpair : ∀ j, L iHat j ≤ 2 * dev iHat + 2 * dev j)
    (hdev  : ∀ k, dev k ≤ (1 / 2) * err k + Δ)
    (htri  : ∀ j, err iHat ≤ err j + L iHat j) :
    ∀ j, err iHat ≤ 3 * err j + 4 * Δ := by
  sorry

end ProveDog.DecisionTheory.MinDistance
