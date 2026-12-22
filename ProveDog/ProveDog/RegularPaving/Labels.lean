/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.PNat.Defs
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Algebra.Group.Monoid
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Order.Ring.Nat

/-!
# The node labels of the infinite binary tree: the proofs (the proof layer)

Map home: ProveDog.ProveDog.RegularPaving.Labels. Of the three
layers (definitions, statements, proofs), this is the proof layer. The definitions (`Label`, `bit`, `enc`, `left`,
`right`, `parent`, `depth`, `ancestor`, `truncate`, `dec`, `encPNat`, `IsAncestorOf`, `IsStrictLeftOf`,
`leftRightCompare`, `lo`, `hi`, `lcp`, `join`, `AncOrSelf`, `sibling`) and the theorem `enc_pos` live in the Defs layer,
`ProveDogDefs.ProveDog.RegularPaving.Labels`, and each theorem below is stated, with the same name, the same statement
and an unproved body, in the Statements layer, `ProveDogStatements.ProveDog.RegularPaving.Labels`, which this module
never imports. It imports the Defs layer of Labels and exactly the Mathlib files the Statements layer imports, so that
each statement elaborates to the same term on both sides; it needs no tactic file (every tactic used is Lean core's).

Ported from ProveDog's v4.32 development module `IasCert/L1MDE/Labels.lean` (`IasCert.L1MDE.Labels`), together with
the generic label lemmas the Statements layer moved in from the v4.32 `IasCert/L1MDE/MergeWalk.lean` and
`truncate_of_common` from the v4.32 `IasCert/L1MDE/ThresholdPaving.lean`, in the Statements layer's order; `bit_eq_toNat`
(the bridge of `bit` to core's `Bool.toNat`) is new. It discharges the claim `L1MDE.Labels`: the node labels of the binary
tree read off NodeLabel.scala (the L1-MDE satellite). The v4.32 module's `labelEquivPNat` is a definition, not a theorem
of the Statements layer, and is not here.

The private helpers (suffix `_aux`) re-prove the list and power facts the v4.32 proofs took from Lean core and Mathlib
by name (`List.length_drop`, `List.drop_drop`, `List.take_append_drop`, `pow_add`, `Nat.div_le_div_right`, membership
in a cons), so that the outside names used here are ones a built release module already uses. The v4.32 proofs'
`norm_num`, `ring`, `push_neg`, `by_contra`, `split_ifs` and most `simp` calls are replaced by `omega`, `by_cases`,
`show` and explicit rewriting. Every hypothesis is the statement's own.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.RegularPaving.Labels

/-! ### Helpers: list and power facts (private, re-proved) -/

private theorem drop_nil_aux {α : Type} : ∀ k : ℕ, ([] : List α).drop k = []
  | 0 => rfl
  | _ + 1 => rfl

/-- `drop k` shortens a list by `k` (core's `List.length_drop`, re-proved). -/
private theorem length_drop_aux {α : Type} : ∀ (k : ℕ) (l : List α), (l.drop k).length = l.length - k
  | 0, l => by
    show l.length = l.length - 0
    omega
  | k + 1, [] => by
    show 0 = 0 - (k + 1)
    omega
  | k + 1, x :: l => by
    show (l.drop k).length = l.length + 1 - (k + 1)
    rw [length_drop_aux k l]
    omega

/-- Dropping twice is dropping once (core's `List.drop_drop`, re-proved). -/
private theorem drop_drop_aux {α : Type} (m : ℕ) : ∀ (n : ℕ) (l : List α), (l.drop n).drop m = l.drop (n + m)
  | 0, l => by
    show l.drop m = l.drop (0 + m)
    rw [Nat.zero_add]
  | n + 1, [] => by
    show ([] : List α).drop m = ([] : List α).drop (n + 1 + m)
    rw [drop_nil_aux m, drop_nil_aux (n + 1 + m)]
  | n + 1, x :: l => by
    show (l.drop n).drop m = (x :: l).drop (n + 1 + m)
    rw [show n + 1 + m = (n + m) + 1 by omega]
    exact drop_drop_aux m n l

private theorem drop_congr_aux {α : Type} (l : List α) {m n : ℕ} (h : m = n) : l.drop m = l.drop n := by
  rw [h]

/-- `take n l ++ drop n l = l` (core's `List.take_append_drop`, re-proved). -/
private theorem take_append_drop_aux {α : Type} : ∀ (n : ℕ) (l : List α), l.take n ++ l.drop n = l
  | 0, _ => rfl
  | _ + 1, [] => rfl
  | n + 1, x :: l => by
    show x :: (l.take n ++ l.drop n) = x :: l
    rw [take_append_drop_aux n l]

/-- Membership in a cons. -/
private theorem mem_cons_aux {α : Type} {x y : α} {l : List α} (h : x ∈ y :: l) : x = y ∨ x ∈ l := by
  cases h with
  | head => exact Or.inl rfl
  | tail _ h' => exact Or.inr h'

private theorem two_pow_pos_aux (k : ℕ) : 0 < 2 ^ k := by
  have h : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  omega

private theorem two_pow_zero_aux : (2 : ℕ) ^ 0 = 1 := by
  first
  | rfl
  | exact pow_zero 2

private theorem two_pow_succ_aux (n : ℕ) : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by
  first
  | (rw [pow_succ]
     omega)
  | (show 2 ^ n * 2 = 2 ^ n + 2 ^ n
     omega)

/-- `2 ^ (a + b) = 2 ^ a * 2 ^ b` (Mathlib's `pow_add` at base `2`, re-proved). -/
private theorem two_pow_add_aux (a : ℕ) : ∀ b : ℕ, 2 ^ (a + b) = 2 ^ a * 2 ^ b
  | 0 => by
    rw [Nat.add_zero, two_pow_zero_aux, Nat.mul_one]
  | b + 1 => by
    rw [show a + (b + 1) = (a + b) + 1 by omega, two_pow_succ_aux (a + b), two_pow_succ_aux b,
      two_pow_add_aux a b, Nat.mul_add]

/-- Division by a positive number is monotone (Mathlib's `Nat.div_le_div_right`, re-proved). -/
private theorem div_le_div_aux {a b c : ℕ} (hc : 0 < c) (h : a ≤ b) : a / c ≤ b / c := by
  have h0 : a / c ≤ a / c := Nat.le_refl _
  rw [Nat.le_div_iff_mul_le hc] at h0
  rw [Nat.le_div_iff_mul_le hc]
  exact Nat.le_trans h0 h

/-! ### `bit` -/

/-- `bit b` is at most `1`, for every turn `b`. -/
theorem bit_le_one (b : Bool) : bit b ≤ 1 := by
  cases b
  · show 0 ≤ 1
    omega
  · show 1 ≤ 1
    omega

/-- `bit` is core's `Bool.toNat` (`bit` is kept, with this bridge). -/
theorem bit_eq_toNat (b : Bool) : bit b = b.toNat := by
  cases b
  · first
    | rfl
    | (show 0 = Bool.toNat false
       rw [Bool.toNat_false])
    | simp [bit]
  · first
    | rfl
    | (show 1 = Bool.toNat true
       rw [Bool.toNat_true])
    | simp [bit]

/-! ### `enc` is the Scala encoding -/

/-- The left child is `lab << 1`. -/
theorem enc_left (p : Label) : enc (left p) = 2 * enc p := by
  show 2 * enc p + bit false = 2 * enc p
  have h : bit false = 0 := rfl
  omega

/-- The right child is `(lab << 1).flipBit(0)` = `2 lab + 1`. -/
theorem enc_right (p : Label) : enc (right p) = 2 * enc p + 1 := by
  show 2 * enc p + bit true = 2 * enc p + 1
  have h : bit true = 1 := rfl
  omega

/-- The parent of a node below the root is `lab >> 1`. -/
theorem enc_parent (b : Bool) (p : Label) : enc (parent (b :: p)) = enc (b :: p) / 2 := by
  show enc p = (2 * enc p + bit b) / 2
  have hb := bit_le_one b
  omega

/-- `ancestor(k)` is `lab >> k`, for `k <= depth`. -/
theorem enc_ancestor : ∀ (k : ℕ) (p : Label), k ≤ p.length → enc (ancestor k p) = enc p / 2 ^ k
  | 0, p, _ => by
    show enc p = enc p / 2 ^ 0
    rw [two_pow_zero_aux]
    all_goals omega
  | k + 1, [], h => by
    have h' : k + 1 ≤ 0 := h
    omega
  | k + 1, b :: p, h => by
    have hk : k ≤ p.length := by
      have h' : k + 1 ≤ p.length + 1 := h
      omega
    have ih := enc_ancestor k p hk
    have e1 : enc (ancestor (k + 1) (b :: p)) = enc (ancestor k p) := rfl
    have e2 : enc (b :: p) / 2 = enc p := by
      show (2 * enc p + bit b) / 2 = enc p
      have hb := bit_le_one b
      omega
    rw [e1, ih, pow_succ', ← Nat.div_div_eq_div_mul, e2]

/-- `2^depth <= lab < 2^(depth+1)`: a label of depth `n` has bit length `n + 1`. -/
theorem enc_bounds (p : Label) : 2 ^ p.length ≤ enc p ∧ enc p < 2 ^ (p.length + 1) := by
  induction p with
  | nil =>
    show 2 ^ 0 ≤ 1 ∧ 1 < 2 ^ (0 + 1)
    rw [two_pow_succ_aux 0, two_pow_zero_aux]
    constructor <;> omega
  | cons b p ih =>
    obtain ⟨h1, h2⟩ := ih
    have hb := bit_le_one b
    have e1 : 2 ^ (p.length + 1) = 2 ^ p.length + 2 ^ p.length := two_pow_succ_aux p.length
    have e2 : 2 ^ (p.length + 1 + 1) = 2 ^ (p.length + 1) + 2 ^ (p.length + 1) :=
      two_pow_succ_aux (p.length + 1)
    show 2 ^ (p.length + 1) ≤ 2 * enc p + bit b ∧ 2 * enc p + bit b < 2 ^ (p.length + 1 + 1)
    rw [e2, e1]
    rw [e1] at h2
    constructor <;> omega

/-- Scala `depth()` = `lab.bitLength - 1` = `log2 lab`. -/
theorem depth_eq_log (p : Label) : Nat.log 2 (enc p) = depth p := by
  have h1 : 2 ^ depth p ≤ enc p := (enc_bounds p).1
  have h2 : enc p < 2 ^ (depth p + 1) := (enc_bounds p).2
  have hp := enc_pos p
  first
  | exact Nat.log_eq_of_pow_le_of_lt_pow h1 h2
  | exact (Nat.log_eq_iff (Or.inr ⟨by omega, by omega⟩)).2 ⟨h1, h2⟩

/-- One label, one integer: the encoding is injective. -/
theorem enc_injective : Function.Injective enc := by
  intro p
  induction p with
  | nil =>
    intro q h
    cases q with
    | nil => rfl
    | cons c q =>
      have hq := enc_pos q
      have hc := bit_le_one c
      change 1 = 2 * enc q + bit c at h
      omega
  | cons b p ih =>
    intro q h
    cases q with
    | nil =>
      have hp := enc_pos p
      have hb := bit_le_one b
      change 2 * enc p + bit b = 1 at h
      omega
    | cons c q =>
      change 2 * enc p + bit b = 2 * enc q + bit c at h
      have hb := bit_le_one b
      have hc := bit_le_one c
      have h2 : bit b = bit c := by omega
      have hbc : b = c := by
        cases b <;> cases c
        · rfl
        · have h3 : (0 : ℕ) = 1 := h2
          exact absurd h3 (by omega)
        · have h3 : (1 : ℕ) = 0 := h2
          exact absurd h3 (by omega)
        · rfl
      subst hbc
      have hpq : enc p = enc q := by omega
      rw [ih hpq]

/-! ### The decoder: `Label` is the positive integers -/

/-- `dec` inverts `enc`: decoding the encoding of a label gives the label back (with `enc_dec`, `Label` is the
positive integers). -/
theorem dec_enc (p : Label) : dec (enc p) = p := by
  induction p with
  | nil =>
    first
    | (rw [dec, dif_pos (show enc [] ≤ 1 from Nat.le_refl 1)]; done)
    | (rw [dec]; simp [enc])
  | cons b p ih =>
    have hp := enc_pos p
    have hb := bit_le_one b
    have hn : ¬ (enc (b :: p) ≤ 1) := by
      show ¬ (2 * enc p + bit b ≤ 1)
      omega
    rw [dec, dif_neg hn]
    have h1 : enc (b :: p) / 2 = enc p := by
      show (2 * enc p + bit b) / 2 = enc p
      omega
    have h2 : enc (b :: p) % 2 = bit b := by
      show (2 * enc p + bit b) % 2 = bit b
      omega
    have h3 : (bit b == 1) = b := by cases b <;> rfl
    rw [h1, h2, h3, ih]

/-- `enc` inverts `dec` on the positive integers: `enc (dec n) = n` for every `n >= 1` (every valid Scala `lab`). -/
theorem enc_dec : ∀ n : ℕ, 1 ≤ n → enc (dec n) = n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rw [dec]
    by_cases h : n ≤ 1
    · rw [dif_pos h]
      show 1 = n
      omega
    · rw [dif_neg h]
      have h2 : 1 ≤ n / 2 := by omega
      have e := ih (n / 2) (by omega) h2
      have hb : bit (n % 2 == 1) = n % 2 := by
        have h0 : n % 2 = 0 ∨ n % 2 = 1 := by omega
        rcases h0 with h0 | h0 <;> rw [h0] <;> rfl
      show 2 * enc (dec (n / 2)) + bit (n % 2 == 1) = n
      rw [e, hb]
      omega

/-! ### `truncate` and the ancestor test -/

/-- A label of length at most `d` is unchanged by `truncate d`. -/
theorem truncate_of_le {d : ℕ} {p : Label} (h : p.length ≤ d) : truncate d p = p := by
  show p.drop (p.length - d) = p
  have e : p.length - d = 0 := by omega
  rw [e]
  all_goals rfl

/-- `truncate d p` has length `min d p.length`. -/
theorem truncate_length (d : ℕ) (p : Label) : (truncate d p).length = min d p.length := by
  show (p.drop (p.length - d)).length = min d p.length
  rw [length_drop_aux]
  omega

/-- Truncating below the node's own depth is the identity: only `min d (depth p)` matters. -/
theorem truncate_eq_truncate_min (d : ℕ) (p : Label) : truncate d p = truncate (min d p.length) p := by
  show p.drop (p.length - d) = p.drop (p.length - min d p.length)
  exact drop_congr_aux p (by omega)

/-- Scala `truncate(toDepth)` on the integer: `lab` itself when not deeper, else `lab >> (depth - toDepth)`. -/
theorem enc_truncate (d : ℕ) (p : Label) :
    enc (truncate d p) = if p.length ≤ d then enc p else enc p / 2 ^ (p.length - d) := by
  by_cases h : p.length ≤ d
  · rw [if_pos h, truncate_of_le h]
  · rw [if_neg h]
    exact enc_ancestor (p.length - d) p (Nat.sub_le _ _)

/-- Truncating twice is truncating once, to the shallower depth. -/
theorem truncate_truncate (d e : ℕ) (p : Label) : truncate d (truncate e p) = truncate (min d e) p := by
  show (p.drop (p.length - e)).drop ((p.drop (p.length - e)).length - d) = p.drop (p.length - min d e)
  rw [length_drop_aux, drop_drop_aux]
  exact drop_congr_aux p (by omega)

/-- For `k < l.length`, dropping the first `k` entries of `l` leaves some turn `b` followed by `l.drop (k + 1)`. -/
theorem drop_cons_of_lt : ∀ (l : Label) (k : ℕ), k < l.length → ∃ b, l.drop k = b :: l.drop (k + 1)
  | [], k, h => absurd h (Nat.not_lt_zero k)
  | x :: _, 0, _ => ⟨x, rfl⟩
  | _ :: t, k + 1, h => drop_cons_of_lt t k (by have h' : k + 1 < t.length + 1 := h; omega)

/-- Below its own depth, the ancestor at depth `d + 1` is a child of the ancestor at depth `d`. -/
theorem truncate_succ_of_lt {d : ℕ} {l : Label} (h : d < l.length) :
    ∃ b, truncate (d + 1) l = b :: truncate d l := by
  show ∃ b, l.drop (l.length - (d + 1)) = b :: l.drop (l.length - d)
  obtain ⟨b, hb⟩ := drop_cons_of_lt l (l.length - (d + 1)) (by omega)
  have hk : l.length - (d + 1) + 1 = l.length - d := by omega
  rw [hk] at hb
  exact ⟨b, hb⟩

/-- Equal-depth labels are never ancestor-related. -/
theorem antichain_of_same_depth {a b : Label} (h : a.length = b.length) : ¬ IsAncestorOf a b := by
  rintro ⟨hlt, _⟩
  omega

/-- **Faithfulness of the ancestor test.** Scala `isAncestorOf(a, b) = a.lab < b.lab && b.truncate(a.depth) == a`
holds exactly when `a` is a strict ancestor of `b`. -/
theorem scala_isAncestorOf_iff (a b : Label) :
    (enc a < enc b ∧ truncate a.length b = a) ↔ IsAncestorOf a b := by
  constructor
  · rintro ⟨hlt, ht⟩
    refine ⟨?_, ht⟩
    by_cases hle : b.length ≤ a.length
    · exfalso
      rw [truncate_of_le hle] at ht
      rw [ht] at hlt
      exact Nat.lt_irrefl _ hlt
    · omega
  · rintro ⟨hlen, ht⟩
    refine ⟨?_, ht⟩
    have ha := (enc_bounds a).2
    have hb := (enc_bounds b).1
    have hp : 2 ^ (a.length + 1) ≤ 2 ^ b.length := Nat.pow_le_pow_right (by omega) (by omega)
    exact Nat.lt_of_lt_of_le ha (Nat.le_trans hp hb)

/-! ### `leftRightOrd` -/

/-- **`leftRightOrd` is not a lawful `Ordering`.** On a strict ancestor pair, `compare` returns `+1` in both
directions (a lawful ordering needs `compare(a, b) = -compare(b, a)`). -/
theorem leftRight_not_antisymmetric {a b : Label} (h : IsAncestorOf a b) :
    leftRightCompare a b = 1 ∧ leftRightCompare b a = 1 := by
  obtain ⟨hlt, ht⟩ := h
  have hne : a ≠ b := fun e => by
    rw [e] at hlt
    exact Nat.lt_irrefl _ hlt
  have hne' : b ≠ a := fun e => hne e.symm
  have t1 : truncate b.length a = a := truncate_of_le (by omega)
  have hn1 : ¬ IsStrictLeftOf a b := by
    intro hs
    have hs' : enc (truncate b.length a) < enc (truncate a.length b) := hs
    rw [t1, ht] at hs'
    exact Nat.lt_irrefl _ hs'
  have hn2 : ¬ IsStrictLeftOf b a := by
    intro hs
    have hs' : enc (truncate a.length b) < enc (truncate b.length a) := hs
    rw [t1, ht] at hs'
    exact Nat.lt_irrefl _ hs'
  unfold leftRightCompare
  rw [if_neg hne, if_neg hn1, if_neg hne', if_neg hn2]
  exact ⟨rfl, rfl⟩

/-- **`leftRightOrd` is total on an antichain.** For two distinct labels neither of which is an ancestor of the
other, exactly one is strictly left of the other (this lemma: at least one; `leftRight_asymm`: not both). -/
theorem leftRight_total_on_antichain {a b : Label} (hab : a ≠ b) (h1 : ¬ IsAncestorOf a b)
    (h2 : ¬ IsAncestorOf b a) : IsStrictLeftOf a b ∨ IsStrictLeftOf b a := by
  show enc (truncate b.length a) < enc (truncate a.length b) ∨
    enc (truncate a.length b) < enc (truncate b.length a)
  rcases lt_trichotomy (enc (truncate b.length a)) (enc (truncate a.length b)) with h | h | h
  · exact Or.inl h
  · exfalso
    have he := enc_injective h
    by_cases hle : a.length ≤ b.length
    · rw [truncate_of_le hle] at he
      by_cases heq : a.length = b.length
      · rw [heq, truncate_of_le (Nat.le_refl b.length)] at he
        exact hab he
      · exact h1 ⟨by omega, he.symm⟩
    · rw [truncate_of_le (show b.length ≤ a.length by omega)] at he
      exact h2 ⟨by omega, he⟩
  · exact Or.inr h

/-- `leftRightOrd` is asymmetric: no two labels are each strictly left of the other. -/
theorem leftRight_asymm {a b : Label} (h : IsStrictLeftOf a b) : ¬ IsStrictLeftOf b a := by
  have h' : enc (truncate b.length a) < enc (truncate a.length b) := h
  intro h2
  have h2' : enc (truncate a.length b) < enc (truncate b.length a) := h2
  omega

/-- `leftRightOrd` is irreflexive: no label is strictly left of itself. -/
theorem leftRight_irrefl (a : Label) : ¬ IsStrictLeftOf a a := by
  intro h
  have h' : enc (truncate a.length a) < enc (truncate a.length a) := h
  exact Nat.lt_irrefl _ h'

/-- **The common case.** At one common depth, `isStrictLeftOf` is the integer order on `lab`. -/
theorem strictLeft_same_depth {a b : Label} (h : a.length = b.length) :
    IsStrictLeftOf a b ↔ enc a < enc b := by
  show enc (truncate b.length a) < enc (truncate a.length b) ↔ enc a < enc b
  rw [truncate_of_le (p := a) (Nat.le_of_eq h), truncate_of_le (p := b) (Nat.le_of_eq h.symm)]

/-- `isStrictLeftOf` compares the two labels truncated to their common depth `min (depth a) (depth b)`. -/
theorem strictLeft_iff_trunc_min (a b : Label) :
    IsStrictLeftOf a b ↔
      enc (truncate (min a.length b.length) a) < enc (truncate (min a.length b.length) b) := by
  show enc (truncate b.length a) < enc (truncate a.length b) ↔
    enc (truncate (min a.length b.length) a) < enc (truncate (min a.length b.length) b)
  rw [truncate_eq_truncate_min b.length a, truncate_eq_truncate_min a.length b,
    show min b.length a.length = min a.length b.length by omega]

/-! ### Dyadic blocks: `isStrictLeftOf` is a strict order -/

/-- The dyadic block of `p` at depth `D` is nonempty: `lo D p < hi D p`. -/
theorem lo_lt_hi (D : ℕ) (p : Label) : lo D p < hi D p := by
  have hk : 1 ≤ 2 ^ (D - p.length) := Nat.one_le_two_pow
  show enc p * 2 ^ (D - p.length) < (enc p + 1) * 2 ^ (D - p.length)
  rw [Nat.add_mul, Nat.one_mul]
  generalize 2 ^ (D - p.length) = q at *
  generalize enc p * q = A
  omega

/-- Integer division as a block: `x / q = n` iff `x` lies in `[n q, (n + 1) q)`. -/
theorem div_eq_iff_bounds {x q n : ℕ} (hq : 0 < q) : x / q = n ↔ n * q ≤ x ∧ x < (n + 1) * q := by
  have e1 : n ≤ x / q ↔ n * q ≤ x := by
    first
    | exact Nat.le_div_iff_mul_le hq
    | rw [Nat.le_div_iff_mul_le hq]
  have e2 : n + 1 ≤ x / q ↔ (n + 1) * q ≤ x := by
    first
    | exact Nat.le_div_iff_mul_le hq
    | rw [Nat.le_div_iff_mul_le hq]
  constructor
  · intro h
    have h1 : n ≤ x / q := by omega
    have h2 : ¬ (n + 1 ≤ x / q) := by omega
    refine ⟨e1.1 h1, ?_⟩
    have h3 : ¬ ((n + 1) * q ≤ x) := fun h' => h2 (e2.2 h')
    omega
  · rintro ⟨h1, h2⟩
    have ha := e1.2 h1
    have hb : ¬ (n + 1 ≤ x / q) := fun h' => by
      have h3 := e2.1 h'
      omega
    omega

/-- Every integer of the block of `p` at depth `D`, divided down to a depth `m <= depth p`, is the encoding of
the ancestor of `p` at depth `m`. -/
theorem block_div {D m : ℕ} {p : Label} {x : ℕ} (hpD : p.length ≤ D) (hm : m ≤ p.length)
    (h1 : lo D p ≤ x) (h2 : x < hi D p) : x / 2 ^ (D - m) = enc (truncate m p) := by
  have hk : 0 < 2 ^ (D - p.length) := two_pow_pos_aux (D - p.length)
  have hx : x / 2 ^ (D - p.length) = enc p := (div_eq_iff_bounds hk).2 ⟨h1, h2⟩
  have hsplit : 2 ^ (D - m) = 2 ^ (D - p.length) * 2 ^ (p.length - m) := by
    rw [show D - m = (D - p.length) + (p.length - m) by omega]
    exact two_pow_add_aux (D - p.length) (p.length - m)
  have ht : enc (truncate m p) = enc p / 2 ^ (p.length - m) :=
    enc_ancestor (p.length - m) p (Nat.sub_le _ _)
  rw [hsplit, ← Nat.div_div_eq_div_mul, hx, ht]

/-- **`isStrictLeftOf` is "block entirely to the left".** At any depth `D` at or below both labels, `a` is
strictly left of `b` exactly when the dyadic block of `a` ends where or before that of `b` begins. No antichain
hypothesis: on an ancestor pair the blocks are nested, so neither inequality holds, matching
`leftRight_not_antisymmetric`. -/
theorem strictLeft_iff_block {D : ℕ} {a b : Label} (ha : a.length ≤ D) (hb : b.length ≤ D) :
    IsStrictLeftOf a b ↔ hi D a ≤ lo D b := by
  rw [strictLeft_iff_trunc_min]
  generalize hm : min a.length b.length = m
  have hma : m ≤ a.length := by omega
  have hmb : m ≤ b.length := by omega
  have hq : 0 < 2 ^ (D - m) := two_pow_pos_aux (D - m)
  have hla := lo_lt_hi D a
  have hlb := lo_lt_hi D b
  have fa : ∀ x, lo D a ≤ x → x < hi D a → x / 2 ^ (D - m) = enc (truncate m a) :=
    fun x h1 h2 => block_div ha hma h1 h2
  have fb : ∀ x, lo D b ≤ x → x < hi D b → x / 2 ^ (D - m) = enc (truncate m b) :=
    fun x h1 h2 => block_div hb hmb h1 h2
  constructor
  · intro h
    -- the last integer of a's block divides down strictly below the first of b's block
    have e1 := fa (hi D a - 1) (by omega) (by omega)
    have e2 := fb (lo D b) (Nat.le_refl _) hlb
    by_cases hcon : hi D a ≤ lo D b
    · exact hcon
    · exfalso
      have hle : lo D b ≤ hi D a - 1 := by omega
      have hdiv : lo D b / 2 ^ (D - m) ≤ (hi D a - 1) / 2 ^ (D - m) := div_le_div_aux hq hle
      rw [e1, e2] at hdiv
      omega
  · intro h
    have e1 := fa (lo D a) (Nat.le_refl _) hla
    have e2 := fb (lo D b) (Nat.le_refl _) hlb
    have hab : lo D a / 2 ^ (D - m) ≤ lo D b / 2 ^ (D - m) := div_le_div_aux hq (by omega)
    rw [e1, e2] at hab
    by_cases hne : enc (truncate m a) = enc (truncate m b)
    · exfalso
      have ht := enc_injective hne
      by_cases hab' : a.length ≤ b.length
      · -- `a` is the ancestor-or-self of `b`, so b's block starts inside a's block
        have hmA : m = a.length := by omega
        subst hmA
        rw [truncate_of_le (p := a) (Nat.le_refl _)] at ht
        have e3 : lo D b / 2 ^ (D - a.length) = enc a := by
          rw [e2, ← ht]
        have hbd := (div_eq_iff_bounds hq).1 e3
        have h4 : hi D a = (enc a + 1) * 2 ^ (D - a.length) := rfl
        omega
      · -- `b` is the ancestor-or-self of `a`, so a's block starts inside b's block
        have hmB : m = b.length := by omega
        subst hmB
        rw [truncate_of_le (p := b) (Nat.le_refl _)] at ht
        have e3 : lo D a / 2 ^ (D - b.length) = enc b := by
          rw [e1, ht]
        have hbd := (div_eq_iff_bounds hq).1 e3
        have h4 : lo D b = enc b * 2 ^ (D - b.length) := rfl
        omega
    · omega

/-- **`leftRightOrd` is transitive (M1), on ALL labels.** With `leftRight_irrefl` and `leftRight_asymm`,
`isStrictLeftOf` is a strict partial order; with `leftRight_total_on_antichain` it is a strict total order on
every antichain, which is what sorting and binary search over the leaves of a paving require. -/
theorem leftRight_trans {a b c : Label} (hab : IsStrictLeftOf a b) (hbc : IsStrictLeftOf b c) :
    IsStrictLeftOf a c := by
  have ha : a.length ≤ a.length + b.length + c.length := by omega
  have hb : b.length ≤ a.length + b.length + c.length := by omega
  have hc : c.length ≤ a.length + b.length + c.length := by omega
  rw [strictLeft_iff_block ha hb] at hab
  rw [strictLeft_iff_block hb hc] at hbc
  rw [strictLeft_iff_block ha hc]
  have := lo_lt_hi (a.length + b.length + c.length) b
  omega

/-! ### Ancestry as a list suffix, and `join` -/

/-- Dropping `t.length` entries from `t ++ a` leaves `a`. -/
theorem drop_length_append' : ∀ (t a : Label), (t ++ a).drop t.length = a
  | [], _ => rfl
  | _ :: t, a => drop_length_append' t a

/-- Ancestor-or-self is the list-suffix relation: `a <:+ b` iff `b` truncated to `a`'s depth is `a`. -/
theorem suffix_iff_truncate (a b : Label) : a <:+ b ↔ truncate a.length b = a := by
  constructor
  · rintro ⟨t, rfl⟩
    show (t ++ a).drop ((t ++ a).length - a.length) = a
    rw [List.length_append, Nat.add_sub_cancel]
    exact drop_length_append' t a
  · intro h
    have h' : b.drop (b.length - a.length) = a := h
    refine ⟨b.take (b.length - a.length), ?_⟩
    calc b.take (b.length - a.length) ++ a
        = b.take (b.length - a.length) ++ b.drop (b.length - a.length) := by rw [h']
      _ = b := take_append_drop_aux _ _

/-- `lcp xs ys` is a prefix of `xs`. -/
theorem lcp_prefix_left : ∀ xs ys : List Bool, lcp xs ys <+: xs
  | [], _ => ⟨[], rfl⟩
  | x :: xs, [] => ⟨x :: xs, rfl⟩
  | x :: xs, y :: ys => by
    show (if x = y then x :: lcp xs ys else []) <+: x :: xs
    by_cases h : x = y
    · rw [if_pos h]
      obtain ⟨t, ht⟩ := lcp_prefix_left xs ys
      exact ⟨t, by rw [List.cons_append, ht]⟩
    · rw [if_neg h]
      exact ⟨x :: xs, rfl⟩

/-- `lcp xs ys` is a prefix of `ys`. -/
theorem lcp_prefix_right : ∀ xs ys : List Bool, lcp xs ys <+: ys
  | [], ys => ⟨ys, rfl⟩
  | _ :: _, [] => ⟨[], rfl⟩
  | x :: xs, y :: ys => by
    show (if x = y then x :: lcp xs ys else []) <+: y :: ys
    by_cases h : x = y
    · rw [if_pos h]
      obtain ⟨t, ht⟩ := lcp_prefix_right xs ys
      exact ⟨t, by rw [List.cons_append, ht, h]⟩
    · rw [if_neg h]
      exact ⟨y :: ys, rfl⟩

/-- Every common prefix `zs` of `xs` and `ys` is a prefix of `lcp xs ys`. -/
theorem lcp_greatest : ∀ zs xs ys : List Bool, zs <+: xs → zs <+: ys → zs <+: lcp xs ys
  | [], xs, ys, _, _ => ⟨lcp xs ys, rfl⟩
  | z :: zs, [], _, h, _ => by
    obtain ⟨t, ht⟩ := h
    have e : z :: (zs ++ t) = [] := ht
    cases e
  | z :: zs, _ :: _, [], _, h => by
    obtain ⟨t, ht⟩ := h
    have e : z :: (zs ++ t) = [] := ht
    cases e
  | z :: zs, x :: xs, y :: ys, h1, h2 => by
    obtain ⟨t1, ht1⟩ := h1
    obtain ⟨t2, ht2⟩ := h2
    have e1 : z :: (zs ++ t1) = x :: xs := ht1
    have e2 : z :: (zs ++ t2) = y :: ys := ht2
    obtain ⟨hzx, hzsx⟩ : z = x ∧ zs ++ t1 = xs := by
      cases e1
      exact ⟨rfl, rfl⟩
    obtain ⟨hzy, hzsy⟩ : z = y ∧ zs ++ t2 = ys := by
      cases e2
      exact ⟨rfl, rfl⟩
    obtain ⟨s, hs⟩ := lcp_greatest zs xs ys ⟨t1, hzsx⟩ ⟨t2, hzsy⟩
    have hxy : x = y := hzx.symm.trans hzy
    show z :: zs <+: (if x = y then x :: lcp xs ys else [])
    rw [if_pos hxy]
    exact ⟨s, by rw [List.cons_append, hs, hzx]⟩

/-- `join a b` is a list suffix of `a`: `join a b <:+ a`. -/
theorem join_suffix_left (a b : Label) : join a b <:+ a := by
  obtain ⟨t, ht⟩ := lcp_prefix_left a.reverse b.reverse
  refine ⟨t.reverse, ?_⟩
  show t.reverse ++ (lcp a.reverse b.reverse).reverse = a
  rw [← List.reverse_append, ht, List.reverse_reverse]

/-- `join a b` is a list suffix of `b`: `join a b <:+ b`. -/
theorem join_suffix_right (a b : Label) : join a b <:+ b := by
  obtain ⟨t, ht⟩ := lcp_prefix_right a.reverse b.reverse
  refine ⟨t.reverse, ?_⟩
  show t.reverse ++ (lcp a.reverse b.reverse).reverse = b
  rw [← List.reverse_append, ht, List.reverse_reverse]

/-- `join` is the DEEPEST common ancestor-or-self: every common ancestor-or-self is an ancestor-or-self of it. -/
theorem suffix_join {a b c : Label} (ha : c <:+ a) (hb : c <:+ b) : c <:+ join a b := by
  obtain ⟨ta, hta⟩ := ha
  obtain ⟨tb, htb⟩ := hb
  have pa : c.reverse <+: a.reverse := ⟨ta.reverse, by rw [← List.reverse_append, hta]⟩
  have pb : c.reverse <+: b.reverse := ⟨tb.reverse, by rw [← List.reverse_append, htb]⟩
  obtain ⟨s, hs⟩ := lcp_greatest c.reverse a.reverse b.reverse pa pb
  refine ⟨s.reverse, ?_⟩
  show s.reverse ++ c = (lcp a.reverse b.reverse).reverse
  rw [← hs, List.reverse_append, List.reverse_reverse]

/-! ### Ancestor-or-self, as block containment -/

/-- Every label is an ancestor-or-self of itself. -/
theorem ancOrSelf_refl (a : Label) : AncOrSelf a a := ⟨Nat.le_refl _, truncate_of_le (Nat.le_refl _)⟩

/-- `AncOrSelf a x` holds exactly when `a = x` or `a` is a strict ancestor of `x` (`IsAncestorOf a x`). -/
theorem ancOrSelf_iff (a x : Label) : AncOrSelf a x ↔ a = x ∨ IsAncestorOf a x := by
  constructor
  · rintro ⟨hle, ht⟩
    by_cases heq : a.length = x.length
    · refine Or.inl ?_
      rw [heq, truncate_of_le (p := x) (Nat.le_refl _)] at ht
      exact ht.symm
    · exact Or.inr ⟨by omega, ht⟩
  · rintro (rfl | ⟨hlt, ht⟩)
    · exact ancOrSelf_refl _
    · exact ⟨by omega, ht⟩

/-- An ancestor-or-self that is not shallower is the node itself. -/
theorem eq_of_ancOrSelf_of_length_le {a x : Label} (h : AncOrSelf a x) (hl : x.length ≤ a.length) : a = x := by
  obtain ⟨hle, ht⟩ := h
  have heq : a.length = x.length := Nat.le_antisymm hle hl
  rw [heq, truncate_of_le (p := x) (Nat.le_refl _)] at ht
  exact ht.symm

/-- The end of the dyadic block of `p` at depth `D` is its start plus `2 ^ (D - p.length)`:
`hi D p = lo D p + 2 ^ (D - p.length)`. -/
theorem hi_eq (D : ℕ) (p : Label) : hi D p = lo D p + 2 ^ (D - p.length) := by
  show (enc p + 1) * 2 ^ (D - p.length) = enc p * 2 ^ (D - p.length) + 2 ^ (D - p.length)
  rw [Nat.add_mul, Nat.one_mul]
  all_goals omega

/-- The block of a descendant lies inside the block of its ancestor. -/
theorem block_subset_of_ancOrSelf {D : ℕ} {a x : Label} (hxD : x.length ≤ D) (h : AncOrSelf a x) :
    lo D a ≤ lo D x ∧ hi D x ≤ hi D a := by
  obtain ⟨hle, ht⟩ := h
  have hq : 0 < 2 ^ (D - a.length) := two_pow_pos_aux (D - a.length)
  have hlx := lo_lt_hi D x
  have e1 := block_div hxD hle (Nat.le_refl (lo D x)) hlx
  have e2 := block_div hxD hle (show lo D x ≤ hi D x - 1 by omega) (show hi D x - 1 < hi D x by omega)
  rw [ht] at e1 e2
  have b1 := (div_eq_iff_bounds hq).1 e1
  have b2 := (div_eq_iff_bounds hq).1 e2
  have ha1 : lo D a = enc a * 2 ^ (D - a.length) := rfl
  have ha2 : hi D a = (enc a + 1) * 2 ^ (D - a.length) := rfl
  constructor <;> omega

/-- A block inside another block is the block of a descendant. -/
theorem ancOrSelf_of_block_subset {D : ℕ} {a x : Label} (haD : a.length ≤ D) (hxD : x.length ≤ D)
    (h1 : lo D a ≤ lo D x) (h2 : hi D x ≤ hi D a) : AncOrSelf a x := by
  have hq : 0 < 2 ^ (D - a.length) := two_pow_pos_aux (D - a.length)
  have hlx := lo_lt_hi D x
  have hax : a.length ≤ x.length := by
    by_cases hle : a.length ≤ x.length
    · exact hle
    · -- a shallower block `x` is at least twice as long as the block of `a`, so it cannot fit inside it
      exfalso
      obtain ⟨s, hs⟩ : ∃ s, D - x.length = (D - a.length) + (s + 1) :=
        ⟨a.length - x.length - 1, by omega⟩
      have hP : 2 ^ (D - x.length) = 2 ^ (D - a.length) * (2 ^ s + 2 ^ s) := by
        rw [hs, two_pow_add_aux, two_pow_succ_aux]
      have hs1 : 1 ≤ 2 ^ s := Nat.one_le_two_pow
      obtain ⟨t, ht⟩ : ∃ t, 2 ^ s = t + 1 := ⟨2 ^ s - 1, by omega⟩
      rw [ht, Nat.mul_add, Nat.mul_add, Nat.mul_one] at hP
      have hxs := hi_eq D x
      have has := hi_eq D a
      omega
  refine ⟨hax, ?_⟩
  have e1 := block_div hxD hax (Nat.le_refl (lo D x)) hlx
  have e2 := block_div haD (Nat.le_refl a.length) h1 (show lo D x < hi D a by omega)
  rw [truncate_of_le (p := a) (Nat.le_refl _)] at e2
  exact enc_injective (e1.symm.trans e2)

/-- A label strictly between two descendants of `a` in the left-right order is itself a descendant of `a`. -/
theorem ancOrSelf_between {a x y z : Label} (hxy : IsStrictLeftOf x y) (hyz : IsStrictLeftOf y z)
    (hx : AncOrSelf a x) (hz : AncOrSelf a z) : AncOrSelf a y := by
  obtain ⟨D, hD⟩ : ∃ D, D = a.length + x.length + y.length + z.length := ⟨_, rfl⟩
  have haD : a.length ≤ D := by omega
  have hxD : x.length ≤ D := by omega
  have hyD : y.length ≤ D := by omega
  have hzD : z.length ≤ D := by omega
  rw [strictLeft_iff_block hxD hyD] at hxy
  rw [strictLeft_iff_block hyD hzD] at hyz
  have bx := block_subset_of_ancOrSelf hxD hx
  have bz := block_subset_of_ancOrSelf hzD hz
  have lx := lo_lt_hi D x
  have ly := lo_lt_hi D y
  have lz := lo_lt_hi D z
  exact ancOrSelf_of_block_subset haD hyD (by omega) (by omega)

/-- **S1: the subtree is one index interval.** In a list of labels sorted strictly by `isStrictLeftOf` (the
leaves of a Scala `Truncation`), the labels at or below any node `a` are contiguous. So `Truncation.subtree(at)`,
which binary-searches for the range `[lower, upper)` and replaces it by `at` (`LeafMap.mergeSubtreeWithIdx`),
finds exactly the leaves at or below `at`. -/
theorem subtree_contiguous {ls : List Label}
    (hs : ∀ (i j : ℕ) (hil : i < ls.length) (hjl : j < ls.length), i < j → IsStrictLeftOf ls[i] ls[j])
    {a : Label} {i j k : ℕ} (hij : i < j) (hjk : j < k) (hk : k < ls.length)
    (hai : AncOrSelf a (ls[i]'(by omega))) (hak : AncOrSelf a ls[k]) : AncOrSelf a (ls[j]'(by omega)) :=
  ancOrSelf_between (hs i j (by omega) (by omega) hij) (hs j k (by omega) hk hjk) hai hak

/-! ### Siblings: the family `rpUnion` emits is an antichain -/

/-- The sibling of a label has the same length as the label. -/
theorem length_sibling (p : Label) : (sibling p).length = p.length := by
  cases p <;> rfl

/-- The sibling of `n.drop j` has length `n.length - j`. -/
theorem length_sibling_drop (n : Label) (j : ℕ) : (sibling (n.drop j)).length = n.length - j := by
  rw [length_sibling, length_drop_aux]

/-- The sibling of an ancestor-or-self of `n` is not an ancestor-or-self of `n`. -/
theorem not_ancOrSelf_sibling_self {n : Label} {j : ℕ} (hj : j < n.length) :
    ¬ AncOrSelf (sibling (n.drop j)) n := by
  obtain ⟨b, hb⟩ := drop_cons_of_lt n j hj
  rintro ⟨_, ht⟩
  rw [length_sibling_drop] at ht
  have ht' : n.drop (n.length - (n.length - j)) = sibling (n.drop j) := ht
  rw [show n.length - (n.length - j) = j by omega, hb] at ht'
  have ht'' : b :: n.drop (j + 1) = (!b) :: n.drop (j + 1) := ht'
  cases b
  · have e : false :: n.drop (j + 1) = true :: n.drop (j + 1) := ht''
    cases e
  · have e : true :: n.drop (j + 1) = false :: n.drop (j + 1) := ht''
    cases e

/-- Two siblings of ancestors-or-self of `n` are not nested. -/
theorem not_ancOrSelf_sibling_sibling {n : Label} {i j : ℕ} (hij : i < j) (hj : j < n.length) :
    ¬ AncOrSelf (sibling (n.drop j)) (sibling (n.drop i)) := by
  obtain ⟨b, hb⟩ := drop_cons_of_lt n j hj
  obtain ⟨b', hb'⟩ := drop_cons_of_lt n i (by omega)
  rintro ⟨_, ht⟩
  rw [length_sibling_drop] at ht
  have ht1 : (sibling (n.drop i)).drop ((sibling (n.drop i)).length - (n.length - j)) = sibling (n.drop j) := ht
  rw [length_sibling_drop, show n.length - i - (n.length - j) = (j - i - 1) + 1 by omega, hb'] at ht1
  have e : List.drop (j - i - 1 + 1) (sibling (b' :: List.drop (i + 1) n)) = List.drop j n := by
    show List.drop (j - i - 1) (List.drop (i + 1) n) = List.drop j n
    rw [drop_drop_aux]
    exact drop_congr_aux n (by omega)
  rw [e, hb] at ht1
  have ht2 : b :: n.drop (j + 1) = (!b) :: n.drop (j + 1) := ht1
  cases b
  · have e2 : false :: n.drop (j + 1) = true :: n.drop (j + 1) := ht2
    cases e2
  · have e2 : true :: n.drop (j + 1) = false :: n.drop (j + 1) := ht2
    cases e2

/-- **`rpUnion`'s emitted family is an antichain** (`TruncationFunctions.rpUnion`, `getDrop`, Truncation.scala
L437/L439 at c0a1837): `n` and the siblings of `n` and of its first `k` ancestors (`k < depth n`) are pairwise
non-nested, so sorting them by `leftRightOrd` is sorting an antichain. -/
theorem sibling_chain_antichain {n : Label} {k : ℕ} (hk : k < n.length) :
    (∀ j ≤ k, ¬ AncOrSelf (sibling (n.drop j)) n ∧ ¬ AncOrSelf n (sibling (n.drop j))) ∧
    (∀ i j, i < j → j ≤ k →
      ¬ AncOrSelf (sibling (n.drop j)) (sibling (n.drop i)) ∧
      ¬ AncOrSelf (sibling (n.drop i)) (sibling (n.drop j))) := by
  constructor
  · intro j hj
    have h1 := not_ancOrSelf_sibling_self (n := n) (j := j) (by omega)
    refine ⟨h1, fun h => ?_⟩
    have he := eq_of_ancOrSelf_of_length_le h (by rw [length_sibling_drop]; omega)
    apply h1
    rw [← he]
    exact ancOrSelf_refl n
  · intro i j hij hj
    refine ⟨not_ancOrSelf_sibling_sibling hij (by omega), fun h => ?_⟩
    obtain ⟨hl, _⟩ := h
    rw [length_sibling_drop, length_sibling_drop] at hl
    omega

/-! ### The generic label lemmas, moved from `MergeWalk` -/

/-- Ancestor-or-self is transitive: `AncOrSelf a b` and `AncOrSelf b x` give `AncOrSelf a x`. -/
theorem ancOrSelf_trans {a b x : Label} (hab : AncOrSelf a b) (hbx : AncOrSelf b x) : AncOrSelf a x := by
  obtain ⟨h1, h2⟩ := hab
  obtain ⟨h3, h4⟩ := hbx
  refine ⟨Nat.le_trans h1 h3, ?_⟩
  have e := truncate_truncate a.length b.length x
  rw [h4, show min a.length b.length = a.length by omega, h2] at e
  exact e.symm

/-- If `l` truncated to the depth of `u` is `u`, then `u` is an ancestor-or-self of `l`. -/
theorem ancOrSelf_of_truncate_eq {u l : Label} (h : truncate u.length l = u) : AncOrSelf u l := by
  refine ⟨?_, h⟩
  have e := truncate_length u.length l
  rw [h] at e
  omega

/-- For every `k`, `truncate k e` is an ancestor-or-self of `e`. -/
theorem ancOrSelf_truncate (k : ℕ) (e : Label) : AncOrSelf (truncate k e) e := by
  refine ⟨?_, ?_⟩
  · rw [truncate_length]
    omega
  · rw [truncate_length, ← truncate_eq_truncate_min]

/-- Ancestor-or-self is the list-suffix relation `List.IsSuffix` (the bridge of `AncOrSelf`). -/
theorem ancOrSelf_iff_suffix (a b : Label) : AncOrSelf a b ↔ a <:+ b := by
  constructor
  · rintro ⟨_, ht⟩
    exact (suffix_iff_truncate a b).2 ht
  · intro h
    exact ancOrSelf_of_truncate_eq ((suffix_iff_truncate a b).1 h)

/-- `join w x` is an ancestor-or-self of `w`. -/
theorem join_ancOrSelf_left (w x : Label) : AncOrSelf (join w x) w :=
  (ancOrSelf_iff_suffix _ _).2 (join_suffix_left w x)

/-- `join w x` is an ancestor-or-self of `x`. -/
theorem join_ancOrSelf_right (w x : Label) : AncOrSelf (join w x) x :=
  (ancOrSelf_iff_suffix _ _).2 (join_suffix_right w x)

/-- `join` is the deepest common ancestor-or-self. -/
theorem join_greatest {u w x : Label} (hw : AncOrSelf u w) (hx : AncOrSelf u x) : AncOrSelf u (join w x) :=
  (ancOrSelf_iff_suffix _ _).2 (suffix_join ((ancOrSelf_iff_suffix _ _).1 hw) ((ancOrSelf_iff_suffix _ _).1 hx))

/-- If `w` is an ancestor-or-self of `x`, then `join w x = w`. -/
theorem join_eq_of_ancOrSelf {w x : Label} (h : AncOrSelf w x) : join w x = w := by
  obtain ⟨hl, _⟩ := join_greatest (ancOrSelf_refl w) h
  exact eq_of_ancOrSelf_of_length_le (join_ancOrSelf_left w x) hl

/-- Strictly left-right ordered labels are not nested. -/
theorem strictLeft_not_nested {a b : Label} (h : IsStrictLeftOf a b) : ¬ AncOrSelf a b ∧ ¬ AncOrSelf b a := by
  obtain ⟨D, hD⟩ : ∃ D, D = a.length + b.length := ⟨_, rfl⟩
  have haD : a.length ≤ D := by omega
  have hbD : b.length ≤ D := by omega
  rw [strictLeft_iff_block haD hbD] at h
  have la := lo_lt_hi D a
  have lb := lo_lt_hi D b
  constructor
  · intro hab
    have hs := block_subset_of_ancOrSelf hbD hab
    omega
  · intro hba
    have hs := block_subset_of_ancOrSelf haD hba
    omega

/-- Non-nested labels are ordered one way or the other. -/
theorem not_nested_total {a b : Label} (hab : ¬ AncOrSelf a b) (hba : ¬ AncOrSelf b a) :
    IsStrictLeftOf a b ∨ IsStrictLeftOf b a := by
  have hne : a ≠ b := fun h => hab (by rw [h]; exact ancOrSelf_refl b)
  have h1 : ¬ IsAncestorOf a b := fun h => hab ((ancOrSelf_iff a b).2 (Or.inr h))
  have h2 : ¬ IsAncestorOf b a := fun h => hba ((ancOrSelf_iff b a).2 (Or.inr h))
  exact leftRight_total_on_antichain hne h1 h2

/-- Extending to the right: if `A` contains `x`, `y` is right of `x`, and `y` is not below `A`, then `A` is
strictly left of `y`. -/
theorem strictLeft_of_ext_right {A x y : Label} (hAx : AncOrSelf A x) (hxy : IsStrictLeftOf x y)
    (hAy : ¬ AncOrSelf A y) : IsStrictLeftOf A y := by
  have hyA : ¬ AncOrSelf y A := fun h => (strictLeft_not_nested hxy).2 (ancOrSelf_trans h hAx)
  rcases not_nested_total hAy hyA with h | h
  · exact h
  · exfalso
    obtain ⟨D, hD⟩ : ∃ D, D = A.length + x.length + y.length := ⟨_, rfl⟩
    have hAD : A.length ≤ D := by omega
    have hxD : x.length ≤ D := by omega
    have hyD : y.length ≤ D := by omega
    rw [strictLeft_iff_block hyD hAD] at h
    rw [strictLeft_iff_block hxD hyD] at hxy
    have bx := block_subset_of_ancOrSelf hxD hAx
    have lx := lo_lt_hi D x
    have ly := lo_lt_hi D y
    omega

/-- Extending to the left of nothing: if `e0` is left of `w`, `A` contains `w` and not `e0`, then `e0` is
strictly left of `A`. -/
theorem strictLeft_of_ext_left {e0 w A : Label} (hew : IsStrictLeftOf e0 w) (hAw : AncOrSelf A w)
    (hAe : ¬ AncOrSelf A e0) : IsStrictLeftOf e0 A := by
  have heA : ¬ AncOrSelf e0 A := fun h => (strictLeft_not_nested hew).1 (ancOrSelf_trans h hAw)
  rcases not_nested_total heA hAe with h | h
  · exact h
  · exfalso
    obtain ⟨D, hD⟩ : ∃ D, D = e0.length + w.length + A.length := ⟨_, rfl⟩
    have heD : e0.length ≤ D := by omega
    have hwD : w.length ≤ D := by omega
    have hAD : A.length ≤ D := by omega
    rw [strictLeft_iff_block hAD heD] at h
    rw [strictLeft_iff_block heD hwD] at hew
    have bw := block_subset_of_ancOrSelf hwD hAw
    have le0 := lo_lt_hi D e0
    have lw := lo_lt_hi D w
    omega

/-- In a pairwise-related list, two distinct members are related one way or the other. -/
theorem pairwise_or_of_mem {R : Label → Label → Prop} : ∀ (l : List Label), l.Pairwise R →
    ∀ (a b : Label), a ∈ l → b ∈ l → a ≠ b → R a b ∨ R b a
  | [], _, _, _, ha, _, _ => by cases ha
  | h :: t, hp, a, b, ha, hb, hab => by
    have hp' : (∀ a' ∈ t, R h a') ∧ t.Pairwise R := by
      cases hp with
      | cons h1 h2 =>
        first
        | exact ⟨h1, h2⟩
        | exact ⟨h2, h1⟩
    rcases mem_cons_aux ha with hah | ha'
    · rcases mem_cons_aux hb with hbh | hb'
      · exact absurd (hah.trans hbh.symm) hab
      · rw [hah]
        exact Or.inl (hp'.1 b hb')
    · rcases mem_cons_aux hb with hbh | hb'
      · rw [hbh]
        exact Or.inr (hp'.1 a ha')
      · exact pairwise_or_of_mem t hp'.2 a b ha' hb' hab

/-! ### Two ancestors-or-self of one label, moved from `ThresholdPaving` and `MergeWalk` -/

/-- Two ancestors-or-self of one label: the shallower is an ancestor-or-self of the deeper. -/
theorem truncate_of_common {l u w : Label} (hu : truncate u.length l = u) (hw : truncate w.length l = w)
    (h : u.length ≤ w.length) : truncate u.length w = u := by
  have e := truncate_truncate u.length w.length l
  rw [hw, show min u.length w.length = u.length by omega, hu] at e
  exact e

/-- Two ancestors-or-self of one label are nested. -/
theorem ancOrSelf_comparable {w w' l : Label} (h : AncOrSelf w l) (h' : AncOrSelf w' l) :
    AncOrSelf w w' ∨ AncOrSelf w' w := by
  obtain ⟨_, hw⟩ := h
  obtain ⟨_, hw'⟩ := h'
  by_cases hle : w.length ≤ w'.length
  · exact Or.inl ⟨hle, truncate_of_common hw hw' hle⟩
  · exact Or.inr ⟨by omega, truncate_of_common hw' hw (by omega)⟩

end ProveDog.RegularPaving.Labels

#print axioms ProveDog.RegularPaving.Labels.bit_le_one
#print axioms ProveDog.RegularPaving.Labels.bit_eq_toNat
#print axioms ProveDog.RegularPaving.Labels.enc_left
#print axioms ProveDog.RegularPaving.Labels.enc_right
#print axioms ProveDog.RegularPaving.Labels.enc_parent
#print axioms ProveDog.RegularPaving.Labels.enc_ancestor
#print axioms ProveDog.RegularPaving.Labels.enc_bounds
#print axioms ProveDog.RegularPaving.Labels.depth_eq_log
#print axioms ProveDog.RegularPaving.Labels.enc_injective
#print axioms ProveDog.RegularPaving.Labels.dec_enc
#print axioms ProveDog.RegularPaving.Labels.enc_dec
#print axioms ProveDog.RegularPaving.Labels.truncate_of_le
#print axioms ProveDog.RegularPaving.Labels.truncate_length
#print axioms ProveDog.RegularPaving.Labels.truncate_eq_truncate_min
#print axioms ProveDog.RegularPaving.Labels.enc_truncate
#print axioms ProveDog.RegularPaving.Labels.truncate_truncate
#print axioms ProveDog.RegularPaving.Labels.drop_cons_of_lt
#print axioms ProveDog.RegularPaving.Labels.truncate_succ_of_lt
#print axioms ProveDog.RegularPaving.Labels.antichain_of_same_depth
#print axioms ProveDog.RegularPaving.Labels.scala_isAncestorOf_iff
#print axioms ProveDog.RegularPaving.Labels.leftRight_not_antisymmetric
#print axioms ProveDog.RegularPaving.Labels.leftRight_total_on_antichain
#print axioms ProveDog.RegularPaving.Labels.leftRight_asymm
#print axioms ProveDog.RegularPaving.Labels.leftRight_irrefl
#print axioms ProveDog.RegularPaving.Labels.strictLeft_same_depth
#print axioms ProveDog.RegularPaving.Labels.strictLeft_iff_trunc_min
#print axioms ProveDog.RegularPaving.Labels.lo_lt_hi
#print axioms ProveDog.RegularPaving.Labels.div_eq_iff_bounds
#print axioms ProveDog.RegularPaving.Labels.block_div
#print axioms ProveDog.RegularPaving.Labels.strictLeft_iff_block
#print axioms ProveDog.RegularPaving.Labels.leftRight_trans
#print axioms ProveDog.RegularPaving.Labels.drop_length_append'
#print axioms ProveDog.RegularPaving.Labels.suffix_iff_truncate
#print axioms ProveDog.RegularPaving.Labels.lcp_prefix_left
#print axioms ProveDog.RegularPaving.Labels.lcp_prefix_right
#print axioms ProveDog.RegularPaving.Labels.lcp_greatest
#print axioms ProveDog.RegularPaving.Labels.join_suffix_left
#print axioms ProveDog.RegularPaving.Labels.join_suffix_right
#print axioms ProveDog.RegularPaving.Labels.suffix_join
#print axioms ProveDog.RegularPaving.Labels.ancOrSelf_refl
#print axioms ProveDog.RegularPaving.Labels.ancOrSelf_iff
#print axioms ProveDog.RegularPaving.Labels.eq_of_ancOrSelf_of_length_le
#print axioms ProveDog.RegularPaving.Labels.hi_eq
#print axioms ProveDog.RegularPaving.Labels.block_subset_of_ancOrSelf
#print axioms ProveDog.RegularPaving.Labels.ancOrSelf_of_block_subset
#print axioms ProveDog.RegularPaving.Labels.ancOrSelf_between
#print axioms ProveDog.RegularPaving.Labels.subtree_contiguous
#print axioms ProveDog.RegularPaving.Labels.length_sibling
#print axioms ProveDog.RegularPaving.Labels.length_sibling_drop
#print axioms ProveDog.RegularPaving.Labels.not_ancOrSelf_sibling_self
#print axioms ProveDog.RegularPaving.Labels.not_ancOrSelf_sibling_sibling
#print axioms ProveDog.RegularPaving.Labels.sibling_chain_antichain
#print axioms ProveDog.RegularPaving.Labels.ancOrSelf_trans
#print axioms ProveDog.RegularPaving.Labels.ancOrSelf_of_truncate_eq
#print axioms ProveDog.RegularPaving.Labels.ancOrSelf_truncate
#print axioms ProveDog.RegularPaving.Labels.ancOrSelf_iff_suffix
#print axioms ProveDog.RegularPaving.Labels.join_ancOrSelf_left
#print axioms ProveDog.RegularPaving.Labels.join_ancOrSelf_right
#print axioms ProveDog.RegularPaving.Labels.join_greatest
#print axioms ProveDog.RegularPaving.Labels.join_eq_of_ancOrSelf
#print axioms ProveDog.RegularPaving.Labels.strictLeft_not_nested
#print axioms ProveDog.RegularPaving.Labels.not_nested_total
#print axioms ProveDog.RegularPaving.Labels.strictLeft_of_ext_right
#print axioms ProveDog.RegularPaving.Labels.strictLeft_of_ext_left
#print axioms ProveDog.RegularPaving.Labels.pairwise_or_of_mem
#print axioms ProveDog.RegularPaving.Labels.truncate_of_common
#print axioms ProveDog.RegularPaving.Labels.ancOrSelf_comparable
