/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import Mathlib.Algebra.Group.Nat.Defs

/-!
# Sigma-discipline from an append-only journal: the definitions (the Defs layer)

Map home: ProveDog.ProveDog.IAS.JournalReconstruction (the three layers: definitions, statements, proofs). This is
the `ProveDogDefs` layer: the definitions only, trusted, imported by both the Statements layer
(`ProveDogStatements.ProveDog.IAS.JournalReconstruction`) and the proof layer
(`ProveDog.ProveDog.IAS.JournalReconstruction`). It holds no theorem.

Split from ProveDog's v4.32 development module `IasCert/Paper/JournalReconstruction.lean` (namespace
`IasCert.Paper.JournalReconstruction`; the ledger row Paper.JournalReconstruction, Prp-SigmaDiscipline). The
definitions are moved here verbatim, in source order, into the namespace `ProveDog.IAS.JournalReconstruction`: a
journal entry `Entry` (an action, and whether it is a sigma-record or an observable effect), the substrate ops `Op`
(`decide`, `emit`), the append-only `step` and `run`, the invariant `Inv` (every decided action has a record), the
gated step `gstep` and `grun` (the gate refuses to emit an undecided action), `Disciplined` (each effect is preceded,
at a strictly smaller index, by a record of its action), `GInv`, and `RecordExists` (each effect has a record
somewhere). No definition body uses a theorem of the module.

Labels such as Prp-SigmaDiscipline refer to the IAS Book (the canon).
-/

@[expose] public section

namespace ProveDog.IAS.JournalReconstruction

/-- A journal entry: which action, and whether it is a sigma-RECORD (decision) or an observable effect. -/
structure Entry where
  action   : Nat
  isRecord : Bool
  deriving DecidableEq, Repr

/-- Substrate ops building the append-only journal: `decide a` writes a's decision record;
`emit a` produces a's observable effect. -/
inductive Op
  | decide (a : Nat)
  | emit   (a : Nat)
  deriving Repr

/-- One step: carry `(decided, journal)`. `decide a` records a (adds to `decided`, appends a RECORD
entry); `emit a` appends an EFFECT entry (decided unchanged). Append-only: the journal only grows,
newest at the end -- so list index = causal time. -/
def step : (List Nat × List Entry) → Op → (List Nat × List Entry)
  | (dec, j), Op.decide a => (a :: dec, j ++ [⟨a, true⟩])
  | (dec, j), Op.emit a   => (dec, j ++ [⟨a, false⟩])

/-- Run a sequence of ops from an initial `(decided, journal)`. -/
def run (ops : List Op) (s : List Nat × List Entry) : List Nat × List Entry :=
  ops.foldl step s

/-- **The load-bearing invariant.** Every decided action has a RECORD entry in the journal. -/
def Inv (s : List Nat × List Entry) : Prop :=
  ∀ a ∈ s.1, ∃ e ∈ s.2, e.isRecord = true ∧ e.action = a

/-- The gated step: `decide a` as in `step`; `emit a` appends the effect only when `a` is decided, and is
refused (no entry) otherwise. -/
def gstep : (List Nat × List Entry) → Op → (List Nat × List Entry)
  | (dec, j), Op.decide a => (a :: dec, j ++ [⟨a, true⟩])
  | (dec, j), Op.emit a   => if a ∈ dec then (dec, j ++ [⟨a, false⟩]) else (dec, j)

/-- Run the gated step. -/
def grun (ops : List Op) (s : List Nat × List Entry) : List Nat × List Entry :=
  ops.foldl gstep s

/-- A journal is sigma-disciplined when each effect entry has a record entry for the same action at a
strictly smaller index. -/
def Disciplined (j : List Entry) : Prop :=
  ∀ (i : Nat) (e : Entry), j[i]? = some e → e.isRecord = false →
    ∃ k < i, ∃ r : Entry, j[k]? = some r ∧ r.isRecord = true ∧ r.action = e.action

/-- The gated invariant: every decided action has a record, and the journal is disciplined. -/
def GInv (s : List Nat × List Entry) : Prop := Inv s ∧ Disciplined s.2

/-- Each effect entry has a record entry for the same action somewhere in the journal. -/
def RecordExists (j : List Entry) : Prop :=
  ∀ (i : Nat) (e : Entry), j[i]? = some e → e.isRecord = false →
    ∃ (k : Nat) (r : Entry), j[k]? = some r ∧ r.isRecord = true ∧ r.action = e.action

end ProveDog.IAS.JournalReconstruction
