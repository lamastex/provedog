/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.IAS.Dormayadie
public import Mathlib.Logic.Function.Basic

/-!
# DORMAYADIE, `\clear` is a loss-free control action under Sigma-retention: the statements (the Statements layer)

Map home: ProveDog.ProveDog.IAS.Dormayadie (the three layers: definitions, statements, proofs). This is the
`ProveDogStatements` layer: every theorem of the proof module, with the SAME name and statement and a `sorry` body.
It imports only the Defs layer and Mathlib, never the proof module, and it is never imported together with the proof
module. It is its own Lake target, outside `lake check` (`sorryAx` is not a standard axiom): comparator's challenge
side, the proof module its solution side. Its Mathlib import is the proof module's.

Split from ProveDog's v4.32 development module `IasCert/Paper/Dormayadie.lean` (the ledger row Paper.Dormayadie),
after the proofs. The names move from `IasCert.Paper` to `ProveDog.IAS.Dormayadie`; the statements are otherwise
unchanged, in the source's order. The six certified theorems, with the Haskell properties of ias-core's
`test/IasClearSpec.hs` they mirror:

  `clear_recover_externalise_lossless` (prop_externaliseLossless), `dormayadie_lossfree` (prop_reachableLossless,
  DORMAYADIE), `retention_proviso_nonvacuous` (prop_notReachableLoses), `externalise_establishes_reachable`
  (prop_externaliseEstablishes), `clear_never_resurrects` and `recover_never_resurrects` (the structural
  never-resurrect invariant).

The three frame lemmas `externalise_ctx`, `clear_snap` and `recover_snap` are the row's helpers (its
`cert.helpers`): the first states a fact of `clear_recover_externalise_lossless`'s setting, the other two serve
Paper.JointClear's proofs.

Labels such as Prp-Dormayadie refer to the IAS Book (the canon).
-/

public section

namespace ProveDog.IAS.Dormayadie

variable {Pid Context : Type*} [DecidableEq Pid] [Zero Context]

/-- `externalise` leaves the working-context store untouched. -/
theorem externalise_ctx (i : Pid) (s : St Pid Context) :
    (externalise i s).ctx = s.ctx := by
  sorry

/-- `clear` and `recover` leave the Sigma-snapshot store untouched. -/
theorem clear_snap (i : Pid) (s : St Pid Context) :
    (clear i s).snap = s.snap := by
  sorry

theorem recover_snap (i : Pid) (s : St Pid Context) :
    (recover i s).snap = s.snap := by
  sorry

/-- **prop_externaliseLossless.** Externalise-then-clear is recoverable: applying the Sigma-before-clear discipline
makes `\clear` lossless for a present context. -/
theorem clear_recover_externalise_lossless (i : Pid) (s : St Pid Context)
    (h : s.ctx i ≠ none) :
    (recover i (clear i (externalise i s))).ctx i = s.ctx i := by
  sorry

/-- **prop_reachableLossless -- DORMAYADIE.** If i's context is Sigma-reachable, then `recover` undoes `clear`: the
`\clear` control action is loss-free. Continuity is artifact-mediated -- the retained Sigma-snapshot is the sole
guarantor. -/
theorem dormayadie_lossfree (i : Pid) (s : St Pid Context)
    (h : sigmaReachable i s) :
    (recover i (clear i s)).ctx i = s.ctx i := by
  sorry

/-- **prop_notReachableLoses -- the retention proviso (non-vacuity).** If i's context is NOT Sigma-reachable and is
a nonzero cell, then `clear` genuinely loses it: `recover` cannot restore it. So the losslessness above is
load-bearing on the discipline, not vacuous. (`h0` rules out the degenerate case where the cell was already the zero
the clear installs.) -/
theorem retention_proviso_nonvacuous (i : Pid) (s : St Pid Context)
    (h : ¬ sigmaReachable i s) (h0 : s.ctx i ≠ some (0 : Context)) :
    (recover i (clear i s)).ctx i ≠ s.ctx i := by
  sorry

/-- **prop_externaliseEstablishes.** `externalise` establishes the DORMAYADIE precondition for a present context. -/
theorem externalise_establishes_reachable (i : Pid) (s : St Pid Context)
    (h : s.ctx i ≠ none) :
    sigmaReachable i (externalise i s) := by
  sorry

/-- **Structural (never resurrect), `clear`.** `clear` never brings an absent context into being (`M.adjust`, not
`M.insert`). -/
theorem clear_never_resurrects (i : Pid) (s : St Pid Context)
    (h : s.ctx i = none) :
    (clear i s).ctx i = none := by
  sorry

/-- **Structural (never resurrect), `recover`.** `recover` never resurrects an absent context, even when a stale
snapshot exists on Sigma. -/
theorem recover_never_resurrects (i : Pid) (s : St Pid Context)
    (h : s.ctx i = none) :
    (recover i s).ctx i = none := by
  sorry

end ProveDog.IAS.Dormayadie
