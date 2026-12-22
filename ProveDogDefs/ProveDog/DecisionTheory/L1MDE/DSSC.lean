/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import Mathlib.Basic.Real.Basic

/-!
# Thm-DSSC (i), the distributed Yatracos-set count: the definitions (the Defs layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.DSSC. This is the `ProveDogDefs` layer: the definitions only,
trusted, imported by both the Statements layer (`ProveDogStatements.ProveDog.DecisionTheory.L1MDE.DSSC`) and the proof
layer (`ProveDog.ProveDog.DecisionTheory.L1MDE.DSSC`). It holds no theorem.

Split from ProveDog's v4.32 development module `L1MDE.DSSC`. The definitions are moved here verbatim, in source order,
into the namespace `ProveDog.DecisionTheory.L1MDE.DSSC`: `InSet` (a record's label lies in the Yatracos set
`A_{θ,ϑ}`) and `yCount` (`N_{θ,ϑ}` of a list of validation records). No definition body uses a theorem of the module.
The labels and `AncOrSelf` are Labels' (`ProveDogDefs.ProveDog.RegularPaving.Labels`), whose namespace
`ProveDog.RegularPaving.Labels` is opened in place of ProveDog's v4.32 development module `L1MDE.Labels`.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

@[expose] public section

namespace ProveDog.DecisionTheory.L1MDE.DSSC

open ProveDog.RegularPaving.Labels

variable {ι : Type*}

/-- A record's label lies in the Yatracos set `A_{θ,ϑ}`: below a leaf where `f_θ` exceeds `f_ϑ`. -/
def InSet (leaves : List Label) (f : ι → Label → ℝ) (θ ϑ : ι) (v : Label) : Prop :=
  ∃ c ∈ leaves, AncOrSelf c v ∧ f ϑ c < f θ c

/-- `N_{θ,ϑ}` of a list of validation records `(label, count)`. -/
noncomputable def yCount (leaves : List Label) (f : ι → Label → ℝ) (θ ϑ : ι) (recs : List (Label × ℕ)) : ℕ := by
  classical
  exact (recs.map fun r => if InSet leaves f θ ϑ r.1 then r.2 else 0).sum

end ProveDog.DecisionTheory.L1MDE.DSSC
