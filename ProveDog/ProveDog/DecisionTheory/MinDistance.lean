/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.ScheffeFinite
public import ProveDogDefs.ProveDog.DecisionTheory.MinDistance
public import ProveDog.ProveDog.DecisionTheory.ScheffeFinite
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# The minimum-distance estimate is 3-competitive up to 4*Delta: the proofs (the proof layer)

Map home: ProveDog.ProveDog.DecisionTheory.MinDistance. Of the three layers (definitions, statements, proofs), this
is the proof layer. The one definition, `L1`, lives in the Defs layer,
`ProveDogDefs.ProveDog.DecisionTheory.MinDistance`, and each theorem below is stated, with the same name, the same
statement and an unproved body, in the Statements layer, `ProveDogStatements.ProveDog.DecisionTheory.MinDistance`,
which this module never imports. It imports the Defs layers of MinDistance (for `L1`) and ScheffeFinite (for `tv`
and `scheffeSet`), the proof module of ScheffeFinite (for its frozen theorem `scheffe_eq_half_L1`, cited, never
re-proved), and two Mathlib tactic files (`Linarith`, `Ring`), narrower than the source's single
`Mathlib.Analysis.Normed.Field.Basic` (inherited transitively through its one import of ScheffeFinite).

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module
`ProveDog/DecisionTheory/MinDistance.lean` (namespace `ProveDog.DecisionTheory`; `L1` and both theorems move to the
per-module namespace `ProveDog.DecisionTheory.MinDistance`), with
`ProveDog.DecisionTheory.scheffeSet`, `ProveDog.DecisionTheory.tv` and `ProveDog.DecisionTheory.scheffe_eq_half_L1`
read as the release's `ProveDog.DecisionTheory.ScheffeFinite.scheffeSet`, `.tv` and `.scheffe_eq_half_L1` (its proof
module, ported in PARALLEL and cited here only by its frozen Statements name, never re-proved). `L1`, `tv` and
`scheffeSet` are each moved verbatim by the Defs layers, so neither statement nor proof changes: every tactic the
source uses (`rw`, `unfold`, `ring`, `intro`, `linarith`) is confirmed at the v4.36 pin (`Mathlib.Tactic.Ring` and
`Mathlib.Tactic.Linarith`, already used together by the release's `ProveDog.RegularPaving.Numbers`), and neither
proof cites a Mathlib lemma by name, so no step needed a `first` fallback. Every hypothesis is the statement's own.

The source's old flat names, `ProveDog.DecisionTheory.yatracos_pair_dist` and
`ProveDog.DecisionTheory.min_distance_oracle`, which the texts cite, are kept as deprecated aliases after the
namespace's `end`, as the Statements layer's docstring says (the pattern of the release's
`ProveDog.Mathlib.LinearAlgebra.Matrix.Stochastic`). This module needs no helper.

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
  rw [ScheffeFinite.scheffe_eq_half_L1 p q h]
  unfold L1 tv
  ring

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
  intro j
  linarith [hsel j, hpair j, hdev j, htri j]

end ProveDog.DecisionTheory.MinDistance

/-! The source's old flat names, which the texts cite, kept as deprecated aliases of the theorems above. -/

namespace ProveDog.DecisionTheory

@[deprecated MinDistance.yatracos_pair_dist (since := "2026-12-11")]
alias yatracos_pair_dist := MinDistance.yatracos_pair_dist

@[deprecated MinDistance.min_distance_oracle (since := "2026-12-11")]
alias min_distance_oracle := MinDistance.min_distance_oracle

end ProveDog.DecisionTheory

#print axioms ProveDog.DecisionTheory.MinDistance.yatracos_pair_dist
#print axioms ProveDog.DecisionTheory.MinDistance.min_distance_oracle
