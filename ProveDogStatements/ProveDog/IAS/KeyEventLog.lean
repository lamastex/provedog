/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.IAS.KeyEventLog

/-!
# The self-certifying commons identity (Dfn-CommonsIdentity): the statements (the Statements layer)

Map home: ProveDog.ProveDog.IAS.KeyEventLog (the three layers: definitions, statements, proofs). This is the
`ProveDogStatements` layer: every theorem of the proof module, with the SAME name and statement and a `sorry` body.
It imports only the Defs layer (and, through it, Mathlib), never the proof module, and it is never imported together
with the proof module. It is its own Lake target, outside `lake check` (`sorryAx` is not a standard axiom).

NEW in the release: the two laws that check Dfn-CommonsIdentity's definition. A key event log
grows by an event that reveals the key its last event committed to and is signed with its own key; and as it grows,
its identity (the digest of its genesis event) stays fixed while its current key becomes the new event's key. NEW
theorems: stated here.

Labels such as Dfn-CommonsIdentity refer to the IAS Book (the canon).
-/

public section

namespace ProveDog.IAS.KeyEventLog

open ProveDog.IAS.CommonsIdentity

variable {Key Dig Id : Type*}

/-- **A key event log grows by a revealing, self-signed event (Dfn-CommonsIdentity).** Appending an event that reveals
the key the last event committed to, and is signed with its own key, gives a key event log with the same founders. -/
theorem keyEventLog_append (H : Key → Dig) (signedBy : KEvent Key Dig → Key → Prop) (founders : List Key)
    (L : List (KEvent Key Dig)) (f : KEvent Key Dig) (h : L ≠ [])
    (hL : IsLog H signedBy founders L) (hstep : H f.key = (L.getLast h).next)
    (hsig : signedBy f f.key) :
    IsLog H signedBy founders (L ++ [f]) := by
  sorry

/-- **The identity stays, the current key moves (Dfn-CommonsIdentity).** Appending an event keeps the identity, the
digest of the genesis event, and makes the appended event's key the current key. -/
theorem ident_stable_currentKey_moves (G : KEvent Key Dig → Id) (L : List (KEvent Key Dig)) (f : KEvent Key Dig)
    (h : L ≠ []) (h' : L ++ [f] ≠ []) :
    ident G (L ++ [f]) h' = ident G L h ∧ currentKey (L ++ [f]) h' = f.key := by
  sorry

end ProveDog.IAS.KeyEventLog
