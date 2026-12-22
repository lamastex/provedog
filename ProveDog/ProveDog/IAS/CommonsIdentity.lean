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
# Self-certifying commons identity: the proofs (the proof layer)

Map home: ProveDog.ProveDog.IAS.CommonsIdentity (the three layers: definitions, statements, proofs). Of the three
layers, this is the proof layer. The definitions (`KEvent`, `Step`, `ValidLog`, `ident`) live in the Defs layer,
`ProveDogDefs.ProveDog.IAS.CommonsIdentity`, and each theorem below is stated, with the same name, the same statement
and an unproved body, in the Statements layer, `ProveDogStatements.ProveDog.IAS.CommonsIdentity`, which this module
never imports. It imports the Defs layer and the Statements layer's two Mathlib files. No earlier release module is
cited.

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module `IasCert/Paper/CommonsIdentity.lean`
(namespace `IasCert.Paper.CommonsIdentity`; the ledger row Paper.CommonsIdentity), read in the release namespace
`ProveDog.IAS.CommonsIdentity`. The source's definitions are in the Defs layer, verbatim. The statements and the
proofs are the source's, verbatim and in its order; nothing is re-proved. The source has no `#print axioms` lines;
they are added after `end`, with full names, so the build prints each theorem's footprint.

Labels such as Prp-SelfCertifyingIdentity refer to the IAS Book (the canon).
-/

public section

namespace ProveDog.IAS.CommonsIdentity

variable {Key Dig Id : Type*}

theorem id_binds_genesis {G : KEvent Key Dig → Id} (hG : Function.Injective G)
    {L₁ L₂ : List (KEvent Key Dig)} (h₁ : L₁ ≠ []) (h₂ : L₂ ≠ [])
    (he : ident G L₁ h₁ = ident G L₂ h₂) : L₁.head h₁ = L₂.head h₂ :=
  hG he

theorem next_key_forced {H : Key → Dig} (hH : Function.Injective H) {L : List (KEvent Key Dig)}
    (hL : L ≠ []) {e : KEvent Key Dig} {kstar : Key} (hcommit : H kstar = (L.getLast hL).next)
    (hv : ValidLog H (L ++ [e])) : e.key = kstar := by
  have hc := (List.isChain_append.mp hv.2).2.2
  have hstep : Step H (L.getLast hL) e :=
    hc _ (by simp [List.getLast?_eq_some_getLast hL]) e (by simp)
  exact hH (hstep.trans hcommit.symm)

/-- Pre-rotation: without the committed next key's secret, no one can extend the log, whatever earlier
keys (the current one included) they hold. `Holds k` = the party holds `k`'s secret; an event with key
`k` can be signed only by a holder of `k`. -/
theorem prerotation_blocks_thief {H : Key → Dig} (hH : Function.Injective H) (Holds : Key → Prop)
    {L : List (KEvent Key Dig)} (hL : L ≠ []) {kstar : Key} (hcommit : H kstar = (L.getLast hL).next)
    (hlack : ¬ Holds kstar) :
    ∀ e : KEvent Key Dig, ValidLog H (L ++ [e]) → ¬ Holds e.key := by
  intro e hv
  rw [next_key_forced hH hL hcommit hv]
  exact hlack

/-- The same, with unforgeability used rather than read in: if every event a party can produce carries a key
it holds (signing needs the secret), then no event it can produce validly extends the log. -/
theorem thief_cannot_extend {H : Key → Dig} (hH : Function.Injective H) (Holds : Key → Prop)
    (Producible : KEvent Key Dig → Prop) (hunf : ∀ e, Producible e → Holds e.key)
    {L : List (KEvent Key Dig)} (hL : L ≠ []) {kstar : Key} (hcommit : H kstar = (L.getLast hL).next)
    (hlack : ¬ Holds kstar) :
    ∀ e, Producible e → ¬ ValidLog H (L ++ [e]) :=
  fun e hp hv => prerotation_blocks_thief hH Holds hL hcommit hlack e hv (hunf e hp)

/-- Two different events with the same key commit to different next keys. -/
theorem duplicity_commits_differ {a b : KEvent Key Dig} (hab : a ≠ b) (hk : a.key = b.key) :
    a.next ≠ b.next := by
  intro hn
  apply hab
  cases a; cases b
  simp only at hk hn
  rw [hk, hn]

/-- Two lists neither of which is a prefix of the other first differ after a common prefix. -/
theorem first_difference {α : Type*} :
    ∀ l₁ l₂ : List α, ¬ l₁ <+: l₂ → ¬ l₂ <+: l₁ →
      ∃ p a b r₁ r₂, a ≠ b ∧ l₁ = p ++ a :: r₁ ∧ l₂ = p ++ b :: r₂
  | [], _, h, _ => absurd (List.nil_prefix) h
  | _ :: _, [], _, h => absurd (List.nil_prefix) h
  | x :: xs, y :: ys, h₁, h₂ => by
    by_cases hxy : x = y
    · subst hxy
      have h₁' : ¬ xs <+: ys := fun h => h₁ ((List.cons_prefix_cons).mpr ⟨rfl, h⟩)
      have h₂' : ¬ ys <+: xs := fun h => h₂ ((List.cons_prefix_cons).mpr ⟨rfl, h⟩)
      obtain ⟨p, a, b, r₁, r₂, hab, e₁, e₂⟩ := first_difference xs ys h₁' h₂'
      exact ⟨x :: p, a, b, r₁, r₂, hab, by simp [e₁], by simp [e₂]⟩
    · exact ⟨[], x, y, xs, ys, hxy, rfl, rfl⟩

/-- **Forks are duplicity.** Two valid logs with the same genesis either agree up to the shorter one, or
first differ at a position where both events carry the same key: that key signed two different events. -/
theorem fork_is_duplicity {H : Key → Dig} (hH : Function.Injective H) {L₁ L₂ : List (KEvent Key Dig)}
    (hv₁ : ValidLog H L₁) (hv₂ : ValidLog H L₂) (hg : L₁.head hv₁.1 = L₂.head hv₂.1) :
    L₁ <+: L₂ ∨ L₂ <+: L₁ ∨
      ∃ p a b r₁ r₂, a ≠ b ∧ a.key = b.key ∧ L₁ = p ++ a :: r₁ ∧ L₂ = p ++ b :: r₂ := by
  by_cases h₁ : L₁ <+: L₂
  · exact Or.inl h₁
  by_cases h₂ : L₂ <+: L₁
  · exact Or.inr (Or.inl h₂)
  obtain ⟨p, a, b, r₁, r₂, hab, e₁, e₂⟩ := first_difference L₁ L₂ h₁ h₂
  refine Or.inr (Or.inr ⟨p, a, b, r₁, r₂, hab, ?_, e₁, e₂⟩)
  cases p with
  | nil =>
    exfalso
    apply hab
    have := hg
    simp only [e₁, e₂, List.nil_append, List.head_cons] at this
    exact this
  | cons q qs =>
    have c₁ := (List.isChain_append.mp (e₁ ▸ hv₁.2)).2.2
    have c₂ := (List.isChain_append.mp (e₂ ▸ hv₂.2)).2.2
    have hne : q :: qs ≠ [] := List.cons_ne_nil q qs
    have s₁ : Step H ((q :: qs).getLast hne) a :=
      c₁ _ (by simp [List.getLast?_eq_some_getLast hne]) a (by simp)
    have s₂ : Step H ((q :: qs).getLast hne) b :=
      c₂ _ (by simp [List.getLast?_eq_some_getLast hne]) b (by simp)
    exact hH (s₁.trans s₂.symm)

end ProveDog.IAS.CommonsIdentity

#print axioms ProveDog.IAS.CommonsIdentity.id_binds_genesis
#print axioms ProveDog.IAS.CommonsIdentity.next_key_forced
#print axioms ProveDog.IAS.CommonsIdentity.prerotation_blocks_thief
#print axioms ProveDog.IAS.CommonsIdentity.thief_cannot_extend
#print axioms ProveDog.IAS.CommonsIdentity.duplicity_commits_differ
#print axioms ProveDog.IAS.CommonsIdentity.first_difference
#print axioms ProveDog.IAS.CommonsIdentity.fork_is_duplicity
