/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.IAS.CommonsIdentity
public import Mathlib.Data.List.Infix
public import Mathlib.Data.List.Chain

/-!
# Self-certifying commons identity: the statements (the Statements layer)

Map home: ProveDog.ProveDog.IAS.CommonsIdentity (the three layers: definitions, statements, proofs). This is the
`ProveDogStatements` layer: every theorem of the proof module, with the SAME name and statement and a `sorry` body.
It imports only the Defs layer and Mathlib, never the proof module, and it is never imported together with the proof
module. It is its own Lake target, outside `lake check` (`sorryAx` is not a standard axiom).

Split from ProveDog's v4.32 development module `IasCert/Paper/CommonsIdentity.lean` (the ledger row
Paper.CommonsIdentity), after the proofs. The names move from `IasCert.Paper.CommonsIdentity` to
`ProveDog.IAS.CommonsIdentity`; the statements are otherwise unchanged, in the source's order: `id_binds_genesis`,
`next_key_forced`, `prerotation_blocks_thief`, `thief_cannot_extend`, `duplicity_commits_differ`, `first_difference`
(the list lemma) and `fork_is_duplicity`.

Labels such as Prp-SelfCertifyingIdentity refer to the IAS Book (the canon).
-/

public section

namespace ProveDog.IAS.CommonsIdentity

variable {Key Dig Id : Type*}

theorem id_binds_genesis {G : KEvent Key Dig → Id} (hG : Function.Injective G)
    {L₁ L₂ : List (KEvent Key Dig)} (h₁ : L₁ ≠ []) (h₂ : L₂ ≠ [])
    (he : ident G L₁ h₁ = ident G L₂ h₂) : L₁.head h₁ = L₂.head h₂ := by
  sorry

theorem next_key_forced {H : Key → Dig} (hH : Function.Injective H) {L : List (KEvent Key Dig)}
    (hL : L ≠ []) {e : KEvent Key Dig} {kstar : Key} (hcommit : H kstar = (L.getLast hL).next)
    (hv : ValidLog H (L ++ [e])) : e.key = kstar := by
  sorry

/-- Pre-rotation: without the committed next key's secret, no one can extend the log, whatever earlier
keys (the current one included) they hold. `Holds k` = the party holds `k`'s secret; an event with key
`k` can be signed only by a holder of `k`. -/
theorem prerotation_blocks_thief {H : Key → Dig} (hH : Function.Injective H) (Holds : Key → Prop)
    {L : List (KEvent Key Dig)} (hL : L ≠ []) {kstar : Key} (hcommit : H kstar = (L.getLast hL).next)
    (hlack : ¬ Holds kstar) :
    ∀ e : KEvent Key Dig, ValidLog H (L ++ [e]) → ¬ Holds e.key := by
  sorry

/-- The same, with unforgeability used rather than read in: if every event a party can produce carries a key
it holds (signing needs the secret), then no event it can produce validly extends the log. -/
theorem thief_cannot_extend {H : Key → Dig} (hH : Function.Injective H) (Holds : Key → Prop)
    (Producible : KEvent Key Dig → Prop) (hunf : ∀ e, Producible e → Holds e.key)
    {L : List (KEvent Key Dig)} (hL : L ≠ []) {kstar : Key} (hcommit : H kstar = (L.getLast hL).next)
    (hlack : ¬ Holds kstar) :
    ∀ e, Producible e → ¬ ValidLog H (L ++ [e]) := by
  sorry

/-- Two different events with the same key commit to different next keys. -/
theorem duplicity_commits_differ {a b : KEvent Key Dig} (hab : a ≠ b) (hk : a.key = b.key) :
    a.next ≠ b.next := by
  sorry

/-- Two lists neither of which is a prefix of the other first differ after a common prefix. -/
theorem first_difference {α : Type*} :
    ∀ l₁ l₂ : List α, ¬ l₁ <+: l₂ → ¬ l₂ <+: l₁ →
      ∃ p a b r₁ r₂, a ≠ b ∧ l₁ = p ++ a :: r₁ ∧ l₂ = p ++ b :: r₂ := by
  sorry

/-- **Forks are duplicity.** Two valid logs with the same genesis either agree up to the shorter one, or
first differ at a position where both events carry the same key: that key signed two different events. -/
theorem fork_is_duplicity {H : Key → Dig} (hH : Function.Injective H) {L₁ L₂ : List (KEvent Key Dig)}
    (hv₁ : ValidLog H L₁) (hv₂ : ValidLog H L₂) (hg : L₁.head hv₁.1 = L₂.head hv₂.1) :
    L₁ <+: L₂ ∨ L₂ <+: L₁ ∨
      ∃ p a b r₁ r₂, a ≠ b ∧ a.key = b.key ∧ L₁ = p ++ a :: r₁ ∧ L₂ = p ++ b :: r₂ := by
  sorry

end ProveDog.IAS.CommonsIdentity
