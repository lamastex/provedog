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
# DORMAYADIE, `\clear` is a loss-free control action under Sigma-retention: the proofs (the proof layer)

Map home: ProveDog.ProveDog.IAS.Dormayadie (the three layers: definitions, statements, proofs). Of the three layers,
this is the proof layer. The definitions (the state `St`, the helpers `externaliseVal` and `recoverVal`, the control
actions `externalise`, `clear` and `recover`, the precondition `sigmaReachable`) live in the Defs layer,
`ProveDogDefs.ProveDog.IAS.Dormayadie`, and each theorem below is stated, with the same name, the same statement and an
unproved body, in the Statements layer, `ProveDogStatements.ProveDog.IAS.Dormayadie`, which this module never imports.
It imports the Defs layer and the Statements layer's one Mathlib file. No earlier release module is cited.

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module `IasCert/Paper/Dormayadie.lean`
(namespace `IasCert.Paper`; the ledger row Paper.Dormayadie), read in the release namespace `ProveDog.IAS.Dormayadie`.
The source's definitions are in the Defs layer, verbatim. The statements and the proofs are the source's, verbatim and
in its order; nothing is re-proved. The source's `#print axioms` lines move after `end`, with full names.

It is the Lean twin of ias-core's `Ias.Clear` (iplikidi/src/Ias/Clear.hs; its laws in test/IasClearSpec.hs, 500
QuickCheck cases each): prop_externaliseLossless is `clear_recover_externalise_lossless`, prop_reachableLossless
(DORMAYADIE) is `dormayadie_lossfree`, prop_notReachableLoses is `retention_proviso_nonvacuous`,
prop_externaliseEstablishes is `externalise_establishes_reachable`, and the structural never-resurrect invariant is
`clear_never_resurrects` and `recover_never_resurrects`.

Labels such as Prp-Dormayadie refer to the IAS Book (the canon).
-/

public section

namespace ProveDog.IAS.Dormayadie

variable {Pid Context : Type*} [DecidableEq Pid] [Zero Context]

/-- `externalise` leaves the working-context store untouched. -/
theorem externalise_ctx (i : Pid) (s : St Pid Context) :
    (externalise i s).ctx = s.ctx := rfl

/-- `clear` and `recover` leave the Sigma-snapshot store untouched. -/
theorem clear_snap (i : Pid) (s : St Pid Context) :
    (clear i s).snap = s.snap := rfl

theorem recover_snap (i : Pid) (s : St Pid Context) :
    (recover i s).snap = s.snap := rfl

/-- **prop_externaliseLossless.** Externalise-then-clear is recoverable: applying the Sigma-before-clear discipline
makes `\clear` lossless for a present context. -/
theorem clear_recover_externalise_lossless (i : Pid) (s : St Pid Context)
    (h : s.ctx i ≠ none) :
    (recover i (clear i (externalise i s))).ctx i = s.ctx i := by
  rcases hc : s.ctx i with _ | c
  · exact absurd hc h
  · simp [recover, recoverVal, clear, externalise, externaliseVal, hc]

/-- **prop_reachableLossless -- DORMAYADIE.** If i's context is Sigma-reachable, then `recover` undoes `clear`: the
`\clear` control action is loss-free. Continuity is artifact-mediated -- the retained Sigma-snapshot is the sole
guarantor. -/
theorem dormayadie_lossfree (i : Pid) (s : St Pid Context)
    (h : sigmaReachable i s) :
    (recover i (clear i s)).ctx i = s.ctx i := by
  rcases hc : s.ctx i with _ | c
  · -- absent context: clear keeps it absent, recover cannot resurrect it.
    cases hs : s.snap i with
    | none   => simp [recover, recoverVal, clear, hc, hs]
    | some d => simp [recover, recoverVal, clear, hc, hs]
  · -- present + reachable: snapshot is exactly the current context.
    have hsnap : s.snap i = some c := by simpa [sigmaReachable, hc] using h
    simp [recover, recoverVal, clear, hc, hsnap]

/-- **prop_notReachableLoses -- the retention proviso (non-vacuity).** If i's context is NOT Sigma-reachable and is
a nonzero cell, then `clear` genuinely loses it: `recover` cannot restore it. So the losslessness above is
load-bearing on the discipline, not vacuous. (`h0` rules out the degenerate case where the cell was already the zero
the clear installs.) -/
theorem retention_proviso_nonvacuous (i : Pid) (s : St Pid Context)
    (h : ¬ sigmaReachable i s) (h0 : s.ctx i ≠ some (0 : Context)) :
    (recover i (clear i s)).ctx i ≠ s.ctx i := by
  -- ¬reachable forces a PRESENT context whose snapshot disagrees with it.
  rcases hc : s.ctx i with _ | c
  · exact absurd (by simp [sigmaReachable, hc]) h
  · have hsnap : s.snap i ≠ some c := by
      intro hEq; exact h (by simp [sigmaReachable, hc, hEq])
    have hc0 : c ≠ (0 : Context) := fun hz => h0 (by simp [hc, hz])
    cases hs : s.snap i with
    | none =>
        -- recover no-ops; cell is the installed zero, ≠ some c since c ≠ 0.
        have hL : (recover i (clear i s)).ctx i = some (0 : Context) := by
          simp [recover, recoverVal, clear, hc, hs]
        rw [hL]
        simp only [ne_eq, Option.some.injEq]
        exact fun hEq => hc0 hEq.symm
    | some d =>
        -- recover restores d ≠ c; still ≠ some c.
        have hdc : d ≠ c := fun hz => hsnap (by rw [hs, hz])
        have hL : (recover i (clear i s)).ctx i = some d := by
          simp [recover, recoverVal, clear, hc, hs]
        rw [hL]
        simp only [ne_eq, Option.some.injEq]
        exact hdc

/-- **prop_externaliseEstablishes.** `externalise` establishes the DORMAYADIE precondition for a present context. -/
theorem externalise_establishes_reachable (i : Pid) (s : St Pid Context)
    (h : s.ctx i ≠ none) :
    sigmaReachable i (externalise i s) := by
  rcases hc : s.ctx i with _ | c
  · exact absurd hc h
  · simp [sigmaReachable, externalise, externaliseVal, hc]

/-- **Structural (never resurrect), `clear`.** `clear` never brings an absent context into being (`M.adjust`, not
`M.insert`). -/
theorem clear_never_resurrects (i : Pid) (s : St Pid Context)
    (h : s.ctx i = none) :
    (clear i s).ctx i = none := by
  simp [clear, h]

/-- **Structural (never resurrect), `recover`.** `recover` never resurrects an absent context, even when a stale
snapshot exists on Sigma. -/
theorem recover_never_resurrects (i : Pid) (s : St Pid Context)
    (h : s.ctx i = none) :
    (recover i s).ctx i = none := by
  cases hs : s.snap i with
  | none   => simp [recover, recoverVal, h, hs]
  | some d => simp [recover, recoverVal, h, hs]

end ProveDog.IAS.Dormayadie

#print axioms ProveDog.IAS.Dormayadie.externalise_ctx
#print axioms ProveDog.IAS.Dormayadie.clear_snap
#print axioms ProveDog.IAS.Dormayadie.recover_snap
#print axioms ProveDog.IAS.Dormayadie.clear_recover_externalise_lossless
#print axioms ProveDog.IAS.Dormayadie.dormayadie_lossfree
#print axioms ProveDog.IAS.Dormayadie.retention_proviso_nonvacuous
#print axioms ProveDog.IAS.Dormayadie.externalise_establishes_reachable
#print axioms ProveDog.IAS.Dormayadie.clear_never_resurrects
#print axioms ProveDog.IAS.Dormayadie.recover_never_resurrects
