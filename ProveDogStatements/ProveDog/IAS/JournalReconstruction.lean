/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.IAS.JournalReconstruction
public import Mathlib.Algebra.Group.Nat.Defs

/-!
# Sigma-discipline from an append-only journal: the statements (the Statements layer)

Map home: ProveDog.ProveDog.IAS.JournalReconstruction (the three layers: definitions, statements, proofs). This is
the `ProveDogStatements` layer: every theorem of the proof module, with the SAME name and statement and a `sorry`
body. It imports only the Defs layer and Mathlib, never the proof module, and it is never imported together with the
proof module. It is its own Lake target, outside `lake check` (`sorryAx` is not a standard axiom).

Split from ProveDog's v4.32 development module `IasCert/Paper/JournalReconstruction.lean` (the ledger row
Paper.JournalReconstruction), after the proofs. The names move from `IasCert.Paper.JournalReconstruction` to
`ProveDog.IAS.JournalReconstruction`; the statements are otherwise unchanged, in the source's order:
`step_preserves_inv`, `run_preserves_inv`, `record_precedes_emitted_effect`, `record_index_lt_effect_index`,
`disciplined_append`, `gstep_preserves`, `grun_preserves`, `grun_disciplined` (sigma-discipline over every gated run),
`disciplined_recordExists` and `recordExists_not_disciplined` (record existence does not give the order).

Labels such as Prp-SigmaDiscipline refer to the IAS Book (the canon).
-/

public section

namespace ProveDog.IAS.JournalReconstruction

theorem step_preserves_inv (s : List Nat × List Entry) (o : Op) (h : Inv s) : Inv (step s o) := by
  sorry

theorem run_preserves_inv (ops : List Op) (s : List Nat × List Entry) (h : Inv s) :
    Inv (run ops s) := by
  sorry

/-- **THE ORDERING, DERIVED (record precedes the emitted effect).** -/
theorem record_precedes_emitted_effect (s : List Nat × List Entry) (a : Nat)
    (h : Inv s) (hdec : a ∈ s.1) :
    (∃ e ∈ s.2, e.isRecord = true ∧ e.action = a)
    ∧ (step s (Op.emit a)).2 = s.2 ++ [⟨a, false⟩]
    ∧ ((step s (Op.emit a)).2).length = s.2.length + 1 := by
  sorry

/-- **Positional restatement (tr < te).** -/
theorem record_index_lt_effect_index (s : List Nat × List Entry) (a : Nat)
    (h : Inv s) (hdec : a ∈ s.1) :
    ∃ tr, tr < s.2.length ∧ ∃ e, s.2[tr]? = some e ∧ e.isRecord = true ∧ e.action = a := by
  sorry

/-- Appending one entry keeps a journal disciplined when the entry, if it is an effect, has its record
already in the journal. -/
theorem disciplined_append (j : List Entry) (x : Entry) (hd : Disciplined j)
    (hx : x.isRecord = false →
      ∃ k < j.length, ∃ r : Entry, j[k]? = some r ∧ r.isRecord = true ∧ r.action = x.action) :
    Disciplined (j ++ [x]) := by
  sorry

theorem gstep_preserves (s : List Nat × List Entry) (o : Op) (h : GInv s) : GInv (gstep s o) := by
  sorry

theorem grun_preserves (ops : List Op) (s : List Nat × List Entry) (h : GInv s) : GInv (grun ops s) := by
  sorry

/-- **sigma-discipline over every run.** -/
theorem grun_disciplined (ops : List Op) : Disciplined (grun ops ([], [])).2 := by
  sorry

/-- Order implies existence. -/
theorem disciplined_recordExists (j : List Entry) (h : Disciplined j) : RecordExists j := by
  sorry

/-- Existence does not imply order: a journal with a record for every effect, after the effect. -/
theorem recordExists_not_disciplined :
    ∃ j : List Entry, RecordExists j ∧ ¬ Disciplined j := by
  sorry

end ProveDog.IAS.JournalReconstruction
