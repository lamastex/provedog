/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.DSSC
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# Thm-DSSC (i), the distributed Yatracos-set count: the statements (the Statements layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.DSSC. This is the `ProveDogStatements` layer: every theorem of the
proof module, with the SAME name and statement and a `sorry` body. It imports only Defs layers (its own and Labels') and
Mathlib, never a proof module, and it is never imported together with the proof module. It is its own Lake target,
outside `lake check` (`sorryAx` is not a standard axiom): comparator's challenge side, the proof module its solution
side. Its Mathlib imports are the proof module's, so that each statement elaborates with the same instances on both
sides.

Split from ProveDog's v4.32 development module `L1MDE.DSSC`, after the proofs. The names move from `L1MDE.DSSC` to
`ProveDog.DecisionTheory.L1MDE.DSSC`, and the namespace opened for the labels from ProveDog's v4.32 development module
`L1MDE.Labels` to `ProveDog.RegularPaving.Labels`; the statements are otherwise unchanged.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.DSSC

open ProveDog.RegularPaving.Labels

variable {ι : Type*}

/-- The count `yCount leaves f θ ϑ` of the empty list of records is `0`. -/
theorem yCount_nil (leaves : List Label) (f : ι → Label → ℝ) (θ ϑ : ι) : yCount leaves f θ ϑ [] = 0 := by
  sorry

theorem yCount_append (leaves : List Label) (f : ι → Label → ℝ) (θ ϑ : ι) (a b : List (Label × ℕ)) :
    yCount leaves f θ ϑ (a ++ b) = yCount leaves f θ ϑ a + yCount leaves f θ ϑ b := by
  sorry

/-- **Over partitions.** The count of the concatenated partitions is the sum of the partitions' counts. -/
theorem yCount_flatten (leaves : List Label) (f : ι → Label → ℝ) (θ ϑ : ι) :
    ∀ parts : List (List (Label × ℕ)),
      yCount leaves f θ ϑ parts.flatten = (parts.map (yCount leaves f θ ϑ)).sum := by
  sorry

/-- **Order does not matter.** -/
theorem yCount_perm (leaves : List Label) (f : ι → Label → ℝ) (θ ϑ : ι) {a b : List (Label × ℕ)} (h : a.Perm b) :
    yCount leaves f θ ϑ a = yCount leaves f θ ϑ b := by
  sorry

/-- **Thm-DSSC (i).** However the records are spread over partitions (`parts`, whose concatenation is a reordering of
`recs`), the summed partition counts of every ordered pair equal the count over all records. -/
theorem dssc_partition_invariant (leaves : List Label) (f : ι → Label → ℝ) (θ ϑ : ι)
    (recs : List (Label × ℕ)) (parts : List (List (Label × ℕ))) (h : parts.flatten.Perm recs) :
    (parts.map (yCount leaves f θ ϑ)).sum = yCount leaves f θ ϑ recs := by
  sorry

/-- **Thm-DSSC (ii), in exact arithmetic.** Any deviation computed from the counts (`dev` is a function of the count
map `N` and the validation size; Thm-Oracle's `Δ_τ` is one) is the same for every partitioning. -/
theorem dssc_deviation_invariant (leaves : List Label) (f : ι → Label → ℝ) (recs : List (Label × ℕ))
    (parts : List (List (Label × ℕ))) (h : parts.flatten.Perm recs) {β : Type*} (dev : (ι → ι → ℕ) → β) :
    dev (fun θ ϑ => (parts.map (yCount leaves f θ ϑ)).sum) = dev (fun θ ϑ => yCount leaves f θ ϑ recs) := by
  sorry

end ProveDog.DecisionTheory.L1MDE.DSSC
