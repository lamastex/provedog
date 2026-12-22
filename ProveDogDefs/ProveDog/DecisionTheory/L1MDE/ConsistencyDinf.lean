/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Consistency
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.SEBInfinite
public import ProveDogDefs.ProveDog.DecisionTheory.VC.CorCoarsen
public import ProveDogDefs.ProveDog.RegularPaving.Labels

/-!
# Thm-Consistency with the depth cap `D_n ≤ ∞`: the definitions (the Defs layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.ConsistencyDinf. This is the `ProveDogDefs` layer: the definitions
only, trusted, imported by both the Statements layer
(`ProveDogStatements.ProveDog.DecisionTheory.L1MDE.ConsistencyDinf`) and the proof layer
(`ProveDog.ProveDog.DecisionTheory.L1MDE.ConsistencyDinf`). It holds no theorem.

Split from the module `ProveDog.ProveDog.DecisionTheory.L1MDE.ConsistencyDinf` of the v4.32 development (already at its
home; the namespace `ProveDog.DecisionTheory.L1MDE.ConsistencyDinf` is unchanged). Its three definitions are moved
here verbatim, in source order, with the source's `noncomputable` marks and its `variable {d : ℕ} [NeZero d]` line:
`nodeCnt` (`#(u)` for the points of the cube: the count at `u` of CorCoarsen's count map at `u`'s own depth, defined at
every depth; `noncomputable`, as `cmap` is), `capD` (the finite cap `min(D, mbar)`, and `mbar` when there is no depth
cap; computable, as in the source) and `SEBTerminalD` (a terminal state of SEBTreeMC with depth cap `D ≤ ∞`:
Consistency's `SEBTerminal` on the depth-`D` count map for a finite cap `some D`, SEBInfinite's `SEBTerminalInf` on
`nodeCnt` for no cap `none`; a `Prop`, marked `noncomputable` as in the source). No body uses a theorem, so no theorem
sits in this layer.

The bodies name CorCoarsen's `cmap`, Labels' `Label`, Consistency's `SEBTerminal` and SEBInfinite's `SEBTerminalInf`,
from their Defs layers, which this file imports directly (the source reached CorCoarsen only through Consistency's old
import of CorMergeNoG, which Consistency's module no longer has). It opens `ProveDog.DecisionTheory.VC.CorCoarsen` in
place of the source's shared `ProveDog.DecisionTheory.VC.RP` (which is not opened: it holds only deprecated aliases of
old theorem names), `ProveDog.RegularPaving.Labels` in place of ProveDog's v4.32 development module `L1MDE.Labels`, and
Consistency and SEBInfinite selectively, for their definitions `SEBTerminal` and `SEBTerminalInf` only. GDepthFinite's
`cmap` (a different definition of the same spelling) is not opened in any layer of this module. No other name of the
source's `open` lines is used by a body, so those lines are not repeated here; the reals, `Finset` and `Option` come
through the Defs layers imported.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

@[expose] public section

namespace ProveDog.DecisionTheory.L1MDE.ConsistencyDinf

open ProveDog.DecisionTheory.VC.CorCoarsen ProveDog.RegularPaving.Labels
open ProveDog.DecisionTheory.L1MDE.Consistency (SEBTerminal)
open ProveDog.DecisionTheory.L1MDE.SEBInfinite (SEBTerminalInf)

variable {d : ℕ} [NeZero d]

/-! ### The counts of the cube's points at every depth -/

/-- `#(u)` for the points `x` of the cube: the number of points whose depth-`|u|` label is `u` (CorCoarsen's `locate`),
defined at every depth. -/
noncomputable def nodeCnt {n : ℕ} (x : Fin n → Fin d → ℝ) (u : Label) : ℕ :=
  cmap u.length x u

/-! ### The depth cap `D ≤ ∞`, and the finite cap `min(D, mbar)` -/

/-- The finite cap `D' = min(D, mbar)` (`D' = mbar` when there is no depth cap, `D = ∞`). -/
def capD (mbar : ℕ) : Option ℕ → ℕ
  | none => mbar
  | some D => min D mbar

/-- **A terminal state of SEBTreeMC with depth cap `D ≤ ∞`** (Dfn-SEB) on the points `x`: for a finite cap `some D`,
Consistency's `SEBTerminal` on the depth-`D` count map; for no cap (`none`, `D = ∞`), SEBInfinite's `SEBTerminalInf` on
the all-depth counts `nodeCnt x`. Any tie-breaking, either stop. -/
noncomputable def SEBTerminalD {n : ℕ} (Dopt : Option ℕ) (cap mbar : ℕ) (x : Fin n → Fin d → ℝ)
    (S : Finset Label) : Prop :=
  match Dopt with
  | none => SEBTerminalInf (nodeCnt x) cap mbar S
  | some D => SEBTerminal D cap mbar (cmap D x) S

end ProveDog.DecisionTheory.L1MDE.ConsistencyDinf
