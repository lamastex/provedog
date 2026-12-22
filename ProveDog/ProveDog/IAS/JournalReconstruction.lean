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
# Sigma-discipline from an append-only journal: the proofs (the proof layer)

Map home: ProveDog.ProveDog.IAS.JournalReconstruction (the three layers: definitions, statements, proofs). Of the
three layers, this is the proof layer. The definitions live in the Defs layer,
`ProveDogDefs.ProveDog.IAS.JournalReconstruction`, and each theorem below is stated, with the same name, the same
statement and an unproved body, in the Statements layer, `ProveDogStatements.ProveDog.IAS.JournalReconstruction`,
which this module never imports. It imports the Defs layer and the Statements layer's one Mathlib file. No earlier
release module is cited.

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module
`IasCert/Paper/JournalReconstruction.lean` (namespace `IasCert.Paper.JournalReconstruction`; the ledger row
Paper.JournalReconstruction), read in the release namespace `ProveDog.IAS.JournalReconstruction`. The source's
definitions are in the Defs layer, verbatim (the source interleaves them with its theorems; the Defs layer keeps
their order). The statements and the proofs are the source's, verbatim and in its order; nothing is re-proved. The
source's `#print axioms` lines move after `end`, with full names.

The model, from the source's header: an append-only journal built by `decide a` (a's decision record) and `emit a`
(a's observable effect); the ordering record-before-effect is DERIVED from append-only causality
(`record_precedes_emitted_effect`), and over the gated substrate EVERY run is sigma-disciplined
(`grun_disciplined`); record existence alone does not give the order (`recordExists_not_disciplined`).

Labels such as Prp-SigmaDiscipline refer to the IAS Book (the canon).
-/

public section

namespace ProveDog.IAS.JournalReconstruction

/-- `step` preserves `Inv`: `decide a` adds a AND its record; `emit` adds neither a decided nor removes a
record (the journal only grows). -/
theorem step_preserves_inv (s : List Nat × List Entry) (o : Op) (h : Inv s) : Inv (step s o) := by
  cases o with
  | decide a =>
    intro b hb
    simp only [step] at hb ⊢
    rw [List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact ⟨⟨b, true⟩, List.mem_append_right _ (List.mem_singleton.mpr rfl), rfl, rfl⟩
    · obtain ⟨e, he, hr, ha⟩ := h b hb
      exact ⟨e, List.mem_append_left _ he, hr, ha⟩
  | emit a =>
    intro b hb
    simp only [step] at hb ⊢
    obtain ⟨e, he, hr, ha⟩ := h b hb
    exact ⟨e, List.mem_append_left _ he, hr, ha⟩

/-- `run` preserves `Inv` (induction over the op sequence). -/
theorem run_preserves_inv (ops : List Op) (s : List Nat × List Entry) (h : Inv s) :
    Inv (run ops s) := by
  induction ops generalizing s with
  | nil => simpa [run] using h
  | cons o os ih =>
    have hstep : run (o :: os) s = run os (step s o) := by simp [run, List.foldl]
    rw [hstep]
    exact ih (step s o) (step_preserves_inv s o h)

/-- **THE ORDERING, DERIVED (record precedes the emitted effect).** When a reconstructible `emit a`
runs on a state `s` maintaining `Inv` with `a` already decided, then: (1) a RECORD for a already sits in
the current journal `s.2` (whose indices are all < `s.2.length`), and (2) the emit appends the effect at
index `s.2.length` (the new last entry). Hence the record's index is strictly less than the effect's
index -- `record_captures_prestate` (tr < te) DERIVED from append-only causality, not posited. -/
theorem record_precedes_emitted_effect (s : List Nat × List Entry) (a : Nat)
    (h : Inv s) (hdec : a ∈ s.1) :
    (∃ e ∈ s.2, e.isRecord = true ∧ e.action = a)
    ∧ (step s (Op.emit a)).2 = s.2 ++ [⟨a, false⟩]
    ∧ ((step s (Op.emit a)).2).length = s.2.length + 1 := by
  refine ⟨h a hdec, ?_, ?_⟩
  · simp [step]
  · simp [step]

/-- **Positional restatement (tr < te).** The record for a decided action sits at an index strictly less
than `s.2.length` = the index at which the next emitted effect lands. -/
theorem record_index_lt_effect_index (s : List Nat × List Entry) (a : Nat)
    (h : Inv s) (hdec : a ∈ s.1) :
    ∃ tr, tr < s.2.length ∧ ∃ e, s.2[tr]? = some e ∧ e.isRecord = true ∧ e.action = a := by
  obtain ⟨e, he, hr, ha⟩ := h a hdec
  obtain ⟨tr, htr⟩ := List.mem_iff_getElem?.mp he
  obtain ⟨hlt, _hget⟩ := List.getElem?_eq_some_iff.mp htr
  exact ⟨tr, hlt, e, htr, hr, ha⟩

/-- Appending one entry keeps a journal disciplined when the entry, if it is an effect, has its record
already in the journal. -/
theorem disciplined_append (j : List Entry) (x : Entry) (hd : Disciplined j)
    (hx : x.isRecord = false →
      ∃ k < j.length, ∃ r : Entry, j[k]? = some r ∧ r.isRecord = true ∧ r.action = x.action) :
    Disciplined (j ++ [x]) := by
  unfold Disciplined at hd ⊢
  intro i e hi he
  by_cases hlt : i < j.length
  · rw [List.getElem?_append_left hlt] at hi
    obtain ⟨k, hk, r, hr, h1, h2⟩ := hd i e hi he
    exact ⟨k, hk, r, by rw [List.getElem?_append_left (by omega)]; exact hr, h1, h2⟩
  · have hle : j.length ≤ i := by omega
    rw [List.getElem?_append_right hle] at hi
    rcases hn : i - j.length with _ | n
    · rw [hn] at hi
      have hxe : x = e := by simpa using hi
      subst hxe
      obtain ⟨k, hk, r, hr, h1, h2⟩ := hx he
      exact ⟨k, by omega, r, by rw [List.getElem?_append_left hk]; exact hr, h1, h2⟩
    · rw [hn] at hi
      simp at hi

theorem gstep_preserves (s : List Nat × List Entry) (o : Op) (h : GInv s) : GInv (gstep s o) := by
  obtain ⟨hinv, hd⟩ := h
  rcases s with ⟨dec, j⟩
  cases o with
  | decide a =>
    refine ⟨step_preserves_inv (dec, j) (Op.decide a) hinv, ?_⟩
    exact disciplined_append j ⟨a, true⟩ hd (by simp)
  | emit a =>
    by_cases ha : a ∈ dec
    · simp only [gstep, if_pos ha]
      refine ⟨step_preserves_inv (dec, j) (Op.emit a) hinv, ?_⟩
      refine disciplined_append j ⟨a, false⟩ hd (fun _ => ?_)
      obtain ⟨r, hr, h1, h2⟩ := hinv a ha
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hr
      exact ⟨k, (List.getElem?_eq_some_iff.mp hk).1, r, hk, h1, h2⟩
    · simp only [gstep, if_neg ha]
      exact ⟨hinv, hd⟩

theorem grun_preserves (ops : List Op) (s : List Nat × List Entry) (h : GInv s) : GInv (grun ops s) := by
  induction ops generalizing s with
  | nil => simpa [grun] using h
  | cons o os ih =>
    have hs : grun (o :: os) s = grun os (gstep s o) := by simp [grun, List.foldl]
    rw [hs]
    exact ih (gstep s o) (gstep_preserves s o h)

/-- **sigma-discipline over every run.** Every journal the gated substrate builds from the empty state is
disciplined: each effect is preceded, at a strictly smaller index, by a record of the same action. -/
theorem grun_disciplined (ops : List Op) : Disciplined (grun ops ([], [])).2 :=
  (grun_preserves ops ([], []) ⟨fun _ h => by simp at h, fun _ _ h _ => by simp at h⟩).2

/-- Order implies existence. -/
theorem disciplined_recordExists (j : List Entry) (h : Disciplined j) : RecordExists j := by
  intro i e hi he
  obtain ⟨k, _, r, hr, h1, h2⟩ := h i e hi he
  exact ⟨k, r, hr, h1, h2⟩

/-- Existence does not imply order: a journal with a record for every effect, after the effect. -/
theorem recordExists_not_disciplined :
    ∃ j : List Entry, RecordExists j ∧ ¬ Disciplined j := by
  refine ⟨[⟨0, false⟩, ⟨0, true⟩], ?_, ?_⟩
  · intro i e hi _
    have ha : e.action = 0 := by
      rcases i with _ | _ | i
      · simp at hi; rw [← hi]
      · simp at hi; rw [← hi]
      · simp at hi
    exact ⟨1, ⟨0, true⟩, rfl, rfl, ha.symm⟩
  · intro hd
    obtain ⟨k, hk, _⟩ := hd 0 ⟨0, false⟩ rfl rfl
    omega

end ProveDog.IAS.JournalReconstruction

#print axioms ProveDog.IAS.JournalReconstruction.step_preserves_inv
#print axioms ProveDog.IAS.JournalReconstruction.run_preserves_inv
#print axioms ProveDog.IAS.JournalReconstruction.record_precedes_emitted_effect
#print axioms ProveDog.IAS.JournalReconstruction.record_index_lt_effect_index
#print axioms ProveDog.IAS.JournalReconstruction.disciplined_append
#print axioms ProveDog.IAS.JournalReconstruction.gstep_preserves
#print axioms ProveDog.IAS.JournalReconstruction.grun_preserves
#print axioms ProveDog.IAS.JournalReconstruction.grun_disciplined
#print axioms ProveDog.IAS.JournalReconstruction.disciplined_recordExists
#print axioms ProveDog.IAS.JournalReconstruction.recordExists_not_disciplined
