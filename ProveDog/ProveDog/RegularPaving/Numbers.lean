/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.RegularPaving.Numbers
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import ProveDogDefs.ProveDog.RegularPaving.Aspect
public import ProveDogDefs.ProveDog.RegularPaving.Locate
public import Mathlib.Data.Rat.Floor
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.SplitIfs
public import Mathlib.Tactic.NormNum

/-!
# L0 of the L1MDE spines, numbers and addresses: the proofs (the proof layer)

Map home: ProveDog.ProveDog.RegularPaving.Numbers. Of the three layers (definitions, statements, proofs), this is the
proof layer. The computable twin of `spark/l1mde-reference/L1mdeNumbers.hs` lives in the Defs layer,
`ProveDogDefs.ProveDog.RegularPaving.Numbers`, and each theorem below is stated, with the same name, the same statement
and an unproved body, in the Statements layer, `ProveDogStatements.ProveDog.RegularPaving.Numbers` (newest freeze at 91895a04d),
which this module never imports. It imports the Defs layers of Numbers, Labels, Aspect and Locate, and Mathlib.

Fifteen of the frozen statements here are proved, adding Lem-CellIndex
(`lem_cellIndex`), Lem-RootBoxC (i), (ii), (iv) (`lem_rootBoxC_i`, `_ii`, `_iv`) and ten frozen dyadic laws exposed under their public names; the others stay stated and frozen.
- The `enc` bridge (S5): `valid_enc`, `mkHeapCode_enc`, `rootCode_eq_enc`, `childCode_enc`, `codeDepth_enc`,
  `codeTurns_enc`, `isAncestorOrSelf_enc`, `commonAncestor_enc`.
- C = F on a root box read in `ℝ`: `inRoot_iff_cell` (Aspect's `cell`), `splitAxes_eq_splitAxis` (Aspect's
  `splitAxis`), `cellBox_eq_box` (Aspect's `box`), `labelAt_eq_locate` (Locate's `locate`).
- Lem-RootBoxR (iii) (`lem_cellIndex_rootBoxR`), Lem-CellIndex on `R⁺` of Rmk-Bursts (`lem_cellIndex_rootBoxRPlus`),
  and Lem-RootBoxC (ii), the cells (`lem_rootBoxC_ii_cells`).

The private helpers (suffix `_aux` where they re-prove a frozen statement of the Statements layer, which stays frozen
there and does not count here) carry the arithmetic of the dyadic twin (`mkDyadic`, `addD`, `subD`, `mulPow2`,
`floorD` read in `ℚ`; the canonical form of `mulPow2`, so that `cellIndexMod`'s guard `isIntegralD` passes on an
integer `a 2^(p - k)`), the label lemmas of the v4.32 `IasCert.L1MDE.Labels` (re-proved, as the release has no Labels
proof module), the box lemmas of the v4.32 Aspect and Locate proof modules (re-proved, likewise), and the bookkeeping
of the regular scheme on a root box: the exponents after `t` cuts (`expsAt`), the `t`-th split axis (`axisAt`), the
fold of `cellBox`, and the integer cell indices of `labelAt`. Every hypothesis is the statement's own.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.RegularPaving.Numbers

/-! ### Small list facts -/

private theorem getD_cons_zero_aux {α : Type} (x : α) (xs : List α) (d₀ : α) : (x :: xs).getD 0 d₀ = x := by
  first
  | rfl
  | simp

private theorem getD_cons_succ_aux {α : Type} (x : α) (xs : List α) (n : ℕ) (d₀ : α) :
    (x :: xs).getD (n + 1) d₀ = xs.getD n d₀ := by
  first
  | rfl
  | simp

private theorem getElem?_cons_zero_aux {α : Type} (x : α) (xs : List α) : (x :: xs)[0]? = some x := by
  first
  | rfl
  | simp

private theorem getElem?_cons_succ_aux {α : Type} (x : α) (xs : List α) (n : ℕ) :
    (x :: xs)[n + 1]? = xs[n]? := by
  first
  | rfl
  | simp

/-- In range, `l[i]?` is the `getD` value. -/
private theorem getElem?_eq_some_getD_aux {α : Type} (d₀ : α) :
    ∀ (l : List α) (i : ℕ), i < l.length → l[i]? = some (l.getD i d₀)
  | [], i, h => absurd h (Nat.not_lt_zero i)
  | x :: xs, 0, _ => by rw [getElem?_cons_zero_aux, getD_cons_zero_aux]
  | x :: xs, i + 1, h => by
    rw [getElem?_cons_succ_aux, getD_cons_succ_aux]
    exact getElem?_eq_some_getD_aux d₀ xs i (by simp only [List.length_cons] at h; omega)

/-- `getD` of a constant map. -/
private theorem getD_map_const_aux {α β : Type} (c d₀ : β) :
    ∀ (l : List α) (i : ℕ), i < l.length → (l.map fun _ => c).getD i d₀ = c
  | [], i, h => absurd h (Nat.not_lt_zero i)
  | x :: xs, 0, _ => by rw [List.map_cons, getD_cons_zero_aux]
  | x :: xs, i + 1, h => by
    rw [List.map_cons, getD_cons_succ_aux]
    exact getD_map_const_aux c d₀ xs i (by simp only [List.length_cons] at h; omega)

/-- `zip` on two lists of one length, each with one more entry. -/
private theorem zip_snoc_aux {α β : Type} (a : α) (b : β) :
    ∀ (l₁ : List α) (l₂ : List β), l₁.length = l₂.length → List.zip (l₁ ++ [a]) (l₂ ++ [b]) = List.zip l₁ l₂ ++ [(a, b)]
  | [], [], _ => rfl
  | [], _ :: _, h => absurd h (Nat.succ_ne_zero _).symm
  | _ :: _, [], h => absurd h (Nat.succ_ne_zero _)
  | x :: xs, y :: ys, h => by
    have hl : xs.length = ys.length := by simp only [List.length_cons] at h; omega
    show (x, y) :: List.zip (xs ++ [a]) (ys ++ [b]) = (x, y) :: (List.zip xs ys ++ [(a, b)])
    rw [zip_snoc_aux a b xs ys hl]

/-- A Boolean equation from the two `= true` statements. -/
private theorem bool_eq_of_iff_aux {b c : Bool} (h : b = true ↔ c = true) : b = c := by
  cases b <;> cases c
  · rfl
  · exact absurd (h.2 rfl) (by decide)
  · exact absurd (h.1 rfl) (by decide)
  · rfl

/-- Inverting a successful `Except` bind. -/
private theorem except_bind_ok_aux {ε α β : Type} {m : Except ε α} {f : α → Except ε β} {b : β}
    (h : m >>= f = Except.ok b) : ∃ a, m = Except.ok a ∧ f a = Except.ok b := by
  cases m with
  | error e =>
    change Except.error e = Except.ok b at h
    cases h
  | ok a => exact ⟨a, rfl, h⟩

/-! ### Labels' encoding and decoding (re-proved from the v4.32 `IasCert.L1MDE.Labels`) -/

private theorem bit_le_one_aux (b : Bool) : Labels.bit b ≤ 1 := by
  cases b <;> decide

private theorem enc_cons_aux (b : Bool) (p : Labels.Label) :
    Labels.enc (b :: p) = 2 * Labels.enc p + Labels.bit b := rfl

private theorem enc_div_two_aux (b : Bool) (p : Labels.Label) : Labels.enc (b :: p) / 2 = Labels.enc p := by
  rw [enc_cons_aux]
  have hb := bit_le_one_aux b
  omega

private theorem enc_injective_aux : Function.Injective Labels.enc := by
  intro p
  induction p with
  | nil =>
    intro q h
    cases q with
    | nil => rfl
    | cons c q =>
      have hq := Labels.enc_pos q
      have hc := bit_le_one_aux c
      change 1 = 2 * Labels.enc q + Labels.bit c at h
      omega
  | cons b p ih =>
    intro q h
    cases q with
    | nil =>
      have hp := Labels.enc_pos p
      have hb := bit_le_one_aux b
      change 2 * Labels.enc p + Labels.bit b = 1 at h
      omega
    | cons c q =>
      change 2 * Labels.enc p + Labels.bit b = 2 * Labels.enc q + Labels.bit c at h
      have hb := bit_le_one_aux b
      have hc := bit_le_one_aux c
      have h2 : Labels.bit b = Labels.bit c := by omega
      have hbc : b = c := by
        cases b <;> cases c
        · rfl
        · exact absurd h2 (by decide)
        · exact absurd h2 (by decide)
        · rfl
      subst hbc
      have hpq : Labels.enc p = Labels.enc q := by omega
      rw [ih hpq]

private theorem dec_enc_aux (p : Labels.Label) : Labels.dec (Labels.enc p) = p := by
  induction p with
  | nil =>
    rw [Labels.dec]
    simp [Labels.enc]
  | cons b p ih =>
    have hp := Labels.enc_pos p
    have hb := bit_le_one_aux b
    have hn : ¬ (Labels.enc (b :: p) ≤ 1) := by
      rw [enc_cons_aux]
      omega
    rw [Labels.dec, dif_neg hn]
    have h1 : Labels.enc (b :: p) / 2 = Labels.enc p := enc_div_two_aux b p
    have h2 : Labels.enc (b :: p) % 2 = Labels.bit b := by
      rw [enc_cons_aux]
      omega
    have h3 : (Labels.bit b == 1) = b := by cases b <;> rfl
    rw [h1, h2, h3, ih]

/-- `drop k` is the shift `lab >> k` (`enc_ancestor` of the v4.32 Labels). -/
private theorem enc_drop_aux : ∀ (k : ℕ) (p : Labels.Label), k ≤ p.length →
    Labels.enc (p.drop k) = Labels.enc p / 2 ^ k
  | 0, p, _ => by simp
  | k + 1, [], h => by
    simp only [List.length_nil] at h
    omega
  | k + 1, b :: p, h => by
    have hk : k ≤ p.length := by
      simp only [List.length_cons] at h
      omega
    have ih := enc_drop_aux k p hk
    have e1 : (b :: p).drop (k + 1) = p.drop k := rfl
    rw [e1, ih, pow_succ', ← Nat.div_div_eq_div_mul, enc_div_two_aux]

private theorem lcp_self_aux : ∀ xs : List Bool, Labels.lcp xs xs = xs
  | [] => rfl
  | x :: xs => by
    show (if x = x then x :: Labels.lcp xs xs else []) = x :: xs
    rw [if_pos rfl, lcp_self_aux xs]

private theorem lcp_snoc_ne_aux : ∀ (xs ys : List Bool) (c c' : Bool), xs.length = ys.length →
    xs ++ [c] ≠ ys ++ [c'] → Labels.lcp (xs ++ [c]) (ys ++ [c']) = Labels.lcp xs ys
  | [], [], c, c', _, hne => by
    have hc : c ≠ c' := fun h => hne (by rw [h])
    show (if c = c' then c :: Labels.lcp [] [] else []) = Labels.lcp [] []
    rw [if_neg hc]
    all_goals rfl
  | [], _ :: _, _, _, h, _ => absurd h (Nat.succ_ne_zero _).symm
  | _ :: _, [], _, _, h, _ => absurd h (Nat.succ_ne_zero _)
  | x :: xs, y :: ys, c, c', h, hne => by
    have hl : xs.length = ys.length := by simp only [List.length_cons] at h; omega
    show (if x = y then x :: Labels.lcp (xs ++ [c]) (ys ++ [c']) else []) =
      (if x = y then x :: Labels.lcp xs ys else [])
    by_cases hxy : x = y
    · have hne' : xs ++ [c] ≠ ys ++ [c'] := fun h' =>
        hne (by rw [List.cons_append, List.cons_append, hxy, h'])
      rw [if_pos hxy, if_pos hxy, lcp_snoc_ne_aux xs ys c c' hl hne']
    · rw [if_neg hxy, if_neg hxy]

private theorem join_self_aux (a : Labels.Label) : Labels.join a a = a := by
  unfold Labels.join
  rw [lcp_self_aux, List.reverse_reverse]

private theorem join_cons_ne_aux {c c' : Bool} {a b : Labels.Label} (hl : a.length = b.length)
    (hne : c :: a ≠ c' :: b) : Labels.join (c :: a) (c' :: b) = Labels.join a b := by
  unfold Labels.join
  have hl' : a.reverse.length = b.reverse.length := by
    rw [List.length_reverse, List.length_reverse, hl]
  have hne' : a.reverse ++ [c] ≠ b.reverse ++ [c'] := fun h => hne (by simpa using congrArg List.reverse h)
  rw [List.reverse_cons, List.reverse_cons, lcp_snoc_ne_aux a.reverse b.reverse c c' hl' hne']

/-! ### Heap codes read through `Labels.dec` -/

private theorem codeDepthGo_dec_aux (v : ℕ) : codeDepthGo v = (Labels.dec v).length := by
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    rw [codeDepthGo, Labels.dec]
    split_ifs with h
    · rfl
    · rw [List.length_cons, ih (v / 2) (by omega)]
      omega

private theorem codeTurnsGo_dec_aux (v : ℕ) : ∀ acc : List Bool,
    codeTurnsGo v acc = (Labels.dec v).reverse ++ acc := by
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    intro acc
    rw [codeTurnsGo, Labels.dec]
    split_ifs with h
    · rfl
    · rw [ih (v / 2) (by omega), List.reverse_cons, List.append_assoc, List.singleton_append]

private theorem codeDepth_mk_aux (n : ℕ) : codeDepth (HeapCode.mk n) = (Labels.dec n).length :=
  codeDepthGo_dec_aux n

private theorem codeTurns_mk_aux (n : ℕ) : codeTurns (HeapCode.mk n) = (Labels.dec n).reverse := by
  show codeTurnsGo n [] = _
  rw [codeTurnsGo_dec_aux, List.append_nil]

/-- `commonAncestor`'s loop on two encodings of one depth is the encoding of their `join`. -/
private theorem commonAncestorGo_enc_aux : ∀ (a b : Labels.Label), a.length = b.length →
    commonAncestorGo (Labels.enc a) (Labels.enc b) = Labels.enc (Labels.join a b)
  | [], [], _ => by
    rw [commonAncestorGo, dif_pos rfl]
    all_goals rfl
  | [], _ :: _, h => absurd h (Nat.succ_ne_zero _).symm
  | _ :: _, [], h => absurd h (Nat.succ_ne_zero _)
  | c :: a', c' :: b', h => by
    have hl : a'.length = b'.length := by simp only [List.length_cons] at h; omega
    rw [commonAncestorGo]
    by_cases he : Labels.enc (c :: a') = Labels.enc (c' :: b')
    · rw [dif_pos he]
      have hab : c :: a' = c' :: b' := enc_injective_aux he
      rw [← hab, join_self_aux]
    · rw [dif_neg he]
      have hne : c :: a' ≠ c' :: b' := fun h' => he (by rw [h'])
      rw [enc_div_two_aux, enc_div_two_aux, join_cons_ne_aux hl hne]
      exact commonAncestorGo_enc_aux a' b' hl

/-! ### Heap codes: the `enc` bridge to Labels (C = F) -/

/-- Every label's encoding is a valid heap code. -/
theorem valid_enc (p : Labels.Label) : (HeapCode.mk (Labels.enc p)).Valid := by
  show 1 ≤ Labels.enc p
  have h := Labels.enc_pos p
  omega

/-- `mkHeapCode` accepts every label's encoding. -/
theorem mkHeapCode_enc (p : Labels.Label) :
    mkHeapCode (Labels.enc p : ℤ) = Except.ok (HeapCode.mk (Labels.enc p)) := by
  have h := Labels.enc_pos p
  have h1 : (1 : ℤ) ≤ (Labels.enc p : ℤ) := by omega
  unfold mkHeapCode
  rw [if_pos h1, Int.toNat_natCast]

/-- **C = F: the root.** `rootCode` is the encoding of the root label `[]`. -/
theorem rootCode_eq_enc : rootCode = HeapCode.mk (Labels.enc []) := rfl

/-- **C = F: the children.** `childCode` of the encoding of `p` is the encoding of the child `b :: p` (`false`:
Labels' `left`, `true`: Labels' `right`). -/
theorem childCode_enc (p : Labels.Label) (b : Bool) :
    childCode (HeapCode.mk (Labels.enc p)) b = HeapCode.mk (Labels.enc (b :: p)) := by
  cases b <;> rfl

/-- **C = F: the depth.** `codeDepth` of the encoding of `p` is Labels' `depth p`. -/
theorem codeDepth_enc (p : Labels.Label) : codeDepth (HeapCode.mk (Labels.enc p)) = Labels.depth p :=
  (codeDepth_mk_aux (Labels.enc p)).trans (congrArg List.length (dec_enc_aux p))

/-- **C = F: the turns.** `codeTurns` (root first) of the encoding of `p` is `p` (deepest first) reversed. -/
theorem codeTurns_enc (p : Labels.Label) : codeTurns (HeapCode.mk (Labels.enc p)) = p.reverse :=
  (codeTurns_mk_aux (Labels.enc p)).trans (congrArg List.reverse (dec_enc_aux p))

/-- **C = F: ancestry.** `isAncestorOrSelf` of two encodings decides Labels' `AncOrSelf`. -/
theorem isAncestorOrSelf_enc (a x : Labels.Label) :
    isAncestorOrSelf (HeapCode.mk (Labels.enc a)) (HeapCode.mk (Labels.enc x)) = decide (Labels.AncOrSelf a x) := by
  have hda := codeDepth_enc a
  have hdx := codeDepth_enc x
  apply bool_eq_of_iff_aux
  unfold isAncestorOrSelf
  rw [hda, hdx]
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  show (a.length ≤ x.length ∧ Labels.enc x / 2 ^ (x.length - a.length) = Labels.enc a) ↔
    (a.length ≤ x.length ∧ x.drop (x.length - a.length) = a)
  constructor
  · rintro ⟨h, he⟩
    refine ⟨h, enc_injective_aux ?_⟩
    rw [enc_drop_aux _ _ (Nat.sub_le _ _)]
    exact he
  · rintro ⟨h, ht⟩
    refine ⟨h, ?_⟩
    rw [← enc_drop_aux _ _ (Nat.sub_le _ _), ht]

/-- **C = F: the common ancestor.** On two labels of one depth, `commonAncestor` of their encodings is the encoding of
Labels' `join`, the deepest common ancestor-or-self. -/
theorem commonAncestor_enc {a b : Labels.Label} (h : a.length = b.length) :
    commonAncestor (HeapCode.mk (Labels.enc a)) (HeapCode.mk (Labels.enc b)) =
      Except.ok (HeapCode.mk (Labels.enc (Labels.join a b))) := by
  have hd : codeDepth (HeapCode.mk (Labels.enc a)) = codeDepth (HeapCode.mk (Labels.enc b)) := by
    rw [codeDepth_enc, codeDepth_enc]
    exact h
  unfold commonAncestor
  split
  · next hne => exact absurd hd hne
  · show Except.ok (HeapCode.mk (commonAncestorGo (Labels.enc a) (Labels.enc b))) =
      Except.ok (HeapCode.mk (Labels.enc (Labels.join a b)))
    rw [commonAncestorGo_enc_aux a b h]

/-! ### The dyadic twin read in `ℚ` -/

/-- `2^k` in `ℚ`, read in `ℝ`. -/
private theorem cast_two_zpow_aux (k : ℤ) : (((2 : ℚ) ^ k : ℚ) : ℝ) = (2 : ℝ) ^ k := by
  first
  | rw [Rat.cast_zpow, Rat.cast_ofNat]
  | (push_cast; rfl)
  | simp

/-- A strict upper bound `b + 2^k`, read in `ℝ` or in `ℚ`. -/
private theorem cast_lt_add_aux (a b : ℚ) (k : ℤ) :
    ((a : ℝ) < (b : ℝ) + (2 : ℝ) ^ k) ↔ a < b + (2 : ℚ) ^ k := by
  rw [← cast_two_zpow_aux, ← Rat.cast_add, Rat.cast_lt]

private theorem two_pos_aux : (0 : ℚ) < 2 := by norm_num

private theorem two_ne_zero_aux : (2 : ℚ) ≠ 0 := by norm_num

private theorem dyadicToRat_mk_aux (m k : ℤ) : dyadicToRat (Dyadic.mk m k) = (m : ℚ) * (2 : ℚ) ^ k := by
  show (if 0 ≤ k then ((m * 2 ^ k.toNat : ℤ) : ℚ) else (m : ℚ) / ((2 ^ (-k).toNat : ℕ) : ℚ)) = _
  split_ifs with hk
  · obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = (n : ℤ) := ⟨k.toNat, (Int.toNat_of_nonneg hk).symm⟩
    rw [Int.toNat_natCast, zpow_natCast, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, -k = (n : ℤ) := ⟨(-k).toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
    have hk' : k = -(n : ℤ) := by omega
    rw [hn, Int.toNat_natCast, hk', zpow_neg, zpow_natCast, Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv]

private theorem dyadicToRat_mkDyadicGo_aux : ∀ (f : ℕ) (m k : ℤ),
    dyadicToRat (mkDyadicGo f m k) = (m : ℚ) * (2 : ℚ) ^ k
  | 0, m, k => by
    show dyadicToRat (if m = 0 then Dyadic.mk 0 0 else Dyadic.mk m k) = _
    split_ifs with hm
    · rw [dyadicToRat_mk_aux, hm]
      simp
    · exact dyadicToRat_mk_aux m k
  | f + 1, m, k => by
    show dyadicToRat (if m = 0 then Dyadic.mk 0 0 else
      if m % 2 = 0 then mkDyadicGo f (m / 2) (k + 1) else Dyadic.mk m k) = _
    split_ifs with hm h2
    · rw [dyadicToRat_mk_aux, hm]
      simp
    · have hm2 : m = 2 * (m / 2) := by omega
      have hq : (m : ℚ) = 2 * ((m / 2 : ℤ) : ℚ) := by exact_mod_cast hm2
      rw [dyadicToRat_mkDyadicGo_aux f (m / 2) (k + 1), zpow_add_one₀ two_ne_zero_aux, hq]
      ring
    · exact dyadicToRat_mk_aux m k

private theorem dyadicToRat_mkDyadic_aux (m k : ℤ) : dyadicToRat (mkDyadic m k) = (m : ℚ) * (2 : ℚ) ^ k :=
  dyadicToRat_mkDyadicGo_aux m.natAbs m k

private theorem dyadicToRat_pow2D_aux (e : ℤ) : dyadicToRat (pow2D e) = (2 : ℚ) ^ e := by
  show dyadicToRat (Dyadic.mk 1 e) = _
  rw [dyadicToRat_mk_aux, Int.cast_one, one_mul]

private theorem two_zpow_toNat_aux {a b : ℤ} (h : b ≤ a) :
    (2 : ℚ) ^ (a - b).toNat * (2 : ℚ) ^ b = (2 : ℚ) ^ a := by
  have e : (((a - b).toNat : ℕ) : ℤ) = a - b := Int.toNat_of_nonneg (by omega)
  rw [← zpow_natCast, e, ← zpow_add₀ two_ne_zero_aux, sub_add_cancel]

private theorem dyadicToRat_addD_aux (a b : Dyadic) :
    dyadicToRat (addD a b) = dyadicToRat a + dyadicToRat b := by
  obtain ⟨m1, k1⟩ := a
  obtain ⟨m2, k2⟩ := b
  show dyadicToRat (mkDyadic (m1 * 2 ^ (k1 - min k1 k2).toNat + m2 * 2 ^ (k2 - min k1 k2).toNat) (min k1 k2)) =
    dyadicToRat (Dyadic.mk m1 k1) + dyadicToRat (Dyadic.mk m2 k2)
  rw [dyadicToRat_mkDyadic_aux, dyadicToRat_mk_aux, dyadicToRat_mk_aux,
    ← two_zpow_toNat_aux (min_le_left k1 k2), ← two_zpow_toNat_aux (min_le_right k1 k2)]
  push_cast
  ring

private theorem dyadicToRat_negD_aux (a : Dyadic) : dyadicToRat (negD a) = -dyadicToRat a := by
  obtain ⟨m, k⟩ := a
  show dyadicToRat (Dyadic.mk (-m) k) = -dyadicToRat (Dyadic.mk m k)
  rw [dyadicToRat_mk_aux, dyadicToRat_mk_aux, Int.cast_neg, neg_mul]

private theorem dyadicToRat_subD_aux (a b : Dyadic) :
    dyadicToRat (subD a b) = dyadicToRat a - dyadicToRat b := by
  show dyadicToRat (addD a (negD b)) = _
  rw [dyadicToRat_addD_aux, dyadicToRat_negD_aux, sub_eq_add_neg]

private theorem dyadicToRat_mulPow2_aux (a : Dyadic) (e : ℤ) :
    dyadicToRat (mulPow2 a e) = dyadicToRat a * (2 : ℚ) ^ e := by
  obtain ⟨m, k⟩ := a
  show dyadicToRat (mkDyadic m (k + e)) = dyadicToRat (Dyadic.mk m k) * (2 : ℚ) ^ e
  rw [dyadicToRat_mkDyadic_aux, dyadicToRat_mk_aux, zpow_add₀ two_ne_zero_aux, mul_assoc]

private theorem floorD_eq_floor_aux (d : Dyadic) : floorD d = ⌊dyadicToRat d⌋ := by
  obtain ⟨m, k⟩ := d
  show (if 0 ≤ k then m * 2 ^ k.toNat else m / 2 ^ (-k).toNat) =
    ⌊(if 0 ≤ k then ((m * 2 ^ k.toNat : ℤ) : ℚ) else (m : ℚ) / ((2 ^ (-k).toNat : ℕ) : ℚ))⌋
  split_ifs with hk
  · exact (Int.floor_intCast _).symm
  · exact_mod_cast (Rat.floor_intCast_div_natCast m (2 ^ (-k).toNat)).symm

/-! ### The canonical form of `mulPow2` and `isIntegralD` -/

/-- `|m|` read in `ℤ` is `m` or `-m`. -/
private theorem natAbs_cast_aux : ∀ m : ℤ, ((m.natAbs : ℕ) : ℤ) = m ∨ ((m.natAbs : ℕ) : ℤ) = -m
  | Int.ofNat _ => Or.inl (by first | rfl | omega)
  | Int.negSucc _ => Or.inr (by first | rfl | omega)

/-- `mkDyadic`'s loop returns a canonical dyadic when its fuel is at least `|m|`: each halving of an even `m ≠ 0`
lowers `|m|` by at least one. -/
private theorem mkDyadicGo_canonical_aux : ∀ (f : ℕ) (m k : ℤ), m.natAbs ≤ f → (mkDyadicGo f m k).Canonical
  | 0, m, k, hf => by
    have hm : m = 0 := by
      rcases natAbs_cast_aux m with ha | ha <;> omega
    show (if m = 0 then Dyadic.mk 0 0 else Dyadic.mk m k).Canonical
    rw [if_pos hm]
    first
    | exact Or.inl ⟨rfl, rfl⟩
    | (unfold Dyadic.Canonical; exact Or.inl ⟨rfl, rfl⟩)
    | decide
  | f + 1, m, k, hf => by
    show (if m = 0 then Dyadic.mk 0 0 else
      if m % 2 = 0 then mkDyadicGo f (m / 2) (k + 1) else Dyadic.mk m k).Canonical
    split_ifs with hm h2
    · first
      | exact Or.inl ⟨rfl, rfl⟩
      | (unfold Dyadic.Canonical; exact Or.inl ⟨rfl, rfl⟩)
      | decide
    · apply mkDyadicGo_canonical_aux f (m / 2) (k + 1)
      rcases natAbs_cast_aux m with ha | ha <;> rcases natAbs_cast_aux (m / 2) with hb | hb <;> omega
    · first
      | exact Or.inr (show m % 2 = 1 by omega)
      | (unfold Dyadic.Canonical; exact Or.inr (show m % 2 = 1 by omega))

/-- `mulPow2` returns a canonical dyadic (the frozen `mulPow2_canonical` of the Statements layer). -/
private theorem mulPow2_canonical_aux (a : Dyadic) (e : ℤ) : (mulPow2 a e).Canonical := by
  obtain ⟨m, k⟩ := a
  show (mkDyadicGo m.natAbs m (k + e)).Canonical
  exact mkDyadicGo_canonical_aux m.natAbs m (k + e) (Nat.le_refl _)

/-- A canonical dyadic whose value is an integer has `k ≥ 0` (so `isIntegralD` holds on it): for `k < 0` its odd `m`
would be `z 2^(-k)`, an even number. -/
private theorem canonical_int_k_nonneg_aux {d : Dyadic} (hd : d.Canonical) {z : ℤ}
    (hz : dyadicToRat d = (z : ℚ)) : 0 ≤ d.k := by
  obtain ⟨m, k⟩ := d
  show 0 ≤ k
  by_cases hk : 0 ≤ k
  · exact hk
  · obtain ⟨n, hn⟩ : ∃ n : ℕ, -k - 1 = (n : ℤ) := ⟨(-k - 1).toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
    have hd' : (m = 0 ∧ k = 0) ∨ m % 2 = 1 := hd
    have hodd : m % 2 = 1 := by
      rcases hd' with ⟨-, h0⟩ | h1
      · omega
      · exact h1
    have h1 : (2 : ℚ) ^ k * (2 : ℚ) ^ (((n + 1 : ℕ) : ℤ)) = 1 := by
      rw [← zpow_add₀ two_ne_zero_aux, show k + ((n + 1 : ℕ) : ℤ) = ((0 : ℕ) : ℤ) by omega, zpow_natCast,
        pow_zero]
    rw [dyadicToRat_mk_aux] at hz
    have hq : (m : ℚ) = (z : ℚ) * (2 : ℚ) ^ (((n + 1 : ℕ) : ℤ)) := by
      rw [← hz, mul_assoc, h1, mul_one]
    rw [zpow_natCast] at hq
    have hzi : m = z * 2 ^ (n + 1) := by exact_mod_cast hq
    have he : m = 2 * (z * 2 ^ n) := by
      rw [hzi, pow_succ']
      ring
    omega

/-! ### Cell indices (Lem-CellIndex's arithmetic) -/

/-- `cellIndex` on a point of the axis is the index `⌊(x - a) 2^(p - k)⌋`. -/
private theorem cellIndex_ok_aux {a x : Dyadic} {k : ℤ} (p : ℕ) (h1 : dyadicToRat a ≤ dyadicToRat x)
    (h2 : dyadicToRat x < dyadicToRat a + (2 : ℚ) ^ k) :
    cellIndex a k p x = Except.ok ⌊(dyadicToRat x - dyadicToRat a) * (2 : ℚ) ^ ((p : ℤ) - k)⌋ := by
  have hn : ¬ (x < a ∨ addD a (pow2D k) ≤ x) := by
    rintro (h | h)
    · have h' : dyadicToRat x < dyadicToRat a := h
      linarith
    · have h' : dyadicToRat (addD a (pow2D k)) ≤ dyadicToRat x := h
      rw [dyadicToRat_addD_aux, dyadicToRat_pow2D_aux] at h'
      linarith
  unfold cellIndex
  rw [if_neg hn, floorD_eq_floor_aux, dyadicToRat_mulPow2_aux, dyadicToRat_subD_aux]

/-- Lem-CellIndex's index part (the frozen `lem_cellIndex` without its last conjunct), on any axis `[a, a + 2^k)`
whose `a 2^(p - k)` is an integer `z`. -/
private theorem cellIndex_core_aux {a x : Dyadic} {k : ℤ} {p : ℕ} (hp : 1 ≤ p) {z : ℤ}
    (hz : dyadicToRat a * (2 : ℚ) ^ ((p : ℤ) - k) = (z : ℚ)) (hx : a ≤ x ∧ x < addD a (pow2D k)) :
    ∃ i : ℤ, cellIndex a k p x = Except.ok i ∧ cellIndexMod a k p x = Except.ok i ∧ 0 ≤ i ∧ i < 2 ^ p ∧
      i = ⌊(dyadicToRat x - dyadicToRat a) * (2 : ℚ) ^ ((p : ℤ) - k)⌋ := by
  have h1 : dyadicToRat a ≤ dyadicToRat x := hx.1
  have h2 : dyadicToRat x < dyadicToRat a + (2 : ℚ) ^ k := by
    have h : dyadicToRat x < dyadicToRat (addD a (pow2D k)) := hx.2
    rwa [dyadicToRat_addD_aux, dyadicToRat_pow2D_aux] at h
  have hs0 : (0 : ℚ) < (2 : ℚ) ^ ((p : ℤ) - k) := zpow_pos two_pos_aux _
  have hks : (2 : ℚ) ^ k * (2 : ℚ) ^ ((p : ℤ) - k) = (2 : ℚ) ^ p := by
    rw [← zpow_add₀ two_ne_zero_aux, ← zpow_natCast]
    congr 1
    ring
  have hi0 : 0 ≤ ⌊(dyadicToRat x - dyadicToRat a) * (2 : ℚ) ^ ((p : ℤ) - k)⌋ :=
    Int.floor_nonneg.mpr (mul_nonneg (by linarith) hs0.le)
  have hi1 : ⌊(dyadicToRat x - dyadicToRat a) * (2 : ℚ) ^ ((p : ℤ) - k)⌋ < 2 ^ p := by
    rw [Int.floor_lt]
    have hlt : (dyadicToRat x - dyadicToRat a) * (2 : ℚ) ^ ((p : ℤ) - k) <
        (2 : ℚ) ^ k * (2 : ℚ) ^ ((p : ℤ) - k) := mul_lt_mul_of_pos_right (by linarith) hs0
    rw [hks] at hlt
    exact_mod_cast hlt
  refine ⟨_, cellIndex_ok_aux p h1 h2, ?_, hi0, hi1, rfl⟩
  have hp' : ¬ (p < 1) := by omega
  have hn : ¬ (x < a ∨ addD a (pow2D k) ≤ x) := by
    rintro (h | h)
    · have h' : dyadicToRat x < dyadicToRat a := h
      linarith
    · have h' : dyadicToRat (addD a (pow2D k)) ≤ dyadicToRat x := h
      rw [dyadicToRat_addD_aux, dyadicToRat_pow2D_aux] at h'
      linarith
  have hza : dyadicToRat (mulPow2 a ((p : ℤ) - k)) = (z : ℚ) := by
    rw [dyadicToRat_mulPow2_aux]
    exact hz
  have hk0 : 0 ≤ (mulPow2 a ((p : ℤ) - k)).k :=
    canonical_int_k_nonneg_aux (mulPow2_canonical_aux a ((p : ℤ) - k)) hza
  have hint : isIntegralD (mulPow2 a ((p : ℤ) - k)) = true := by
    unfold isIntegralD
    first
    | exact decide_eq_true hk0
    | (simp only [decide_eq_true_eq]; exact hk0)
  have hal : ¬ ((!(isIntegralD (mulPow2 a ((p : ℤ) - k)))) = true) := by
    rw [hint]
    decide
  unfold cellIndexMod
  rw [if_neg hp', if_neg hn]
  show (if !(isIntegralD (mulPow2 a ((p : ℤ) - k))) then Except.error NumRefusal.UnalignedCorner
    else Except.ok ((floorD (mulPow2 x ((p : ℤ) - k)) - floorD (mulPow2 a ((p : ℤ) - k))) % 2 ^ p)) = _
  rw [if_neg hal]
  rw [floorD_eq_floor_aux, floorD_eq_floor_aux, dyadicToRat_mulPow2_aux, dyadicToRat_mulPow2_aux, hz,
    Int.floor_intCast, ← Int.floor_sub_intCast, ← hz]
  have he : dyadicToRat x * (2 : ℚ) ^ ((p : ℤ) - k) - dyadicToRat a * (2 : ℚ) ^ ((p : ℤ) - k) =
      (dyadicToRat x - dyadicToRat a) * (2 : ℚ) ^ ((p : ℤ) - k) := by ring
  rw [he, Int.emod_eq_of_lt hi0 hi1]

/-- `(q 2^(p-1)) mod 2^p = (q mod 2) 2^(p-1)`, for `p ≥ 1`. -/
private theorem emod_two_pow_aux (q : ℤ) (p : ℕ) (hp : 1 ≤ p) :
    (2 ^ (p - 1) * q) % 2 ^ p = (q % 2) * 2 ^ (p - 1) := by
  have hP : (0 : ℤ) < 2 ^ (p - 1) := pow_pos (by norm_num) _
  have h2 : (2 : ℤ) ^ p = 2 * 2 ^ (p - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hq : q = 2 * (q / 2) + q % 2 := by omega
  have hr : q % 2 = 0 ∨ q % 2 = 1 := by omega
  have hdec : 2 ^ (p - 1) * q = (q % 2) * 2 ^ (p - 1) + 2 ^ p * (q / 2) := by
    rw [h2]
    conv => lhs; rw [hq]
    ring
  rw [hdec, Int.add_mul_emod_self_left]
  apply Int.emod_eq_of_lt
  · rcases hr with hr | hr <;> rw [hr] <;> omega
  · rw [h2]
    rcases hr with hr | hr <;> rw [hr] <;> omega

/-! ### `R` and `R⁺`: on each axis the corner is `q 2^e` and the exponent `e` or `e + 1` -/

private theorem mkRootBox_ok_aux {cs : List Dyadic} {ks : List ℤ} {rb : RootBox}
    (h : mkRootBox cs ks = Except.ok rb) : rb = RootBox.mk cs ks ∧ cs ≠ [] ∧ cs.length = ks.length := by
  unfold mkRootBox at h
  split at h
  · cases h
  · next h1 =>
    split at h
    · cases h
    · next h2 =>
      refine ⟨(Except.ok.inj h).symm, ?_, by omega⟩
      intro hc
      subst hc
      exact h1 rfl

private theorem hullAxis_ok_aux {uf : Bool} {j : ℕ} {lo hi : Dyadic} {ax : Dyadic × ℤ}
    (h : hullAxis uf j lo hi = Except.ok ax) :
    ∃ e q : ℤ, ax.1 = mkDyadic q e ∧ (ax.2 = e ∨ ax.2 = e + 1) ∧ (uf = true → 0 ≤ e) := by
  unfold hullAxis at h
  split at h
  · cases h
  · -- the two double checks (`ulpExp lo`, `ulpExp hi`), then the exponent `e0`
    obtain ⟨u1, -, h0⟩ := except_bind_ok_aux h
    obtain ⟨u2, -, h1⟩ := except_bind_ok_aux h0
    obtain ⟨e0, -, h2⟩ := except_bind_ok_aux h1
    have h3 := Except.ok.inj h2
    subst h3
    refine ⟨if uf = true then max e0 0 else e0, _, rfl, ?_, ?_⟩
    · split_ifs <;> first | exact Or.inl rfl | exact Or.inr rfl
    · intro huf
      subst huf
      exact le_max_right e0 0

private theorem hullAxes_ok_aux {uf : Bool} : ∀ (hull : List (Dyadic × Dyadic)) (j0 : ℕ)
    (axes : List (Dyadic × ℤ)), hullAxes uf j0 hull = Except.ok axes → ∀ (j : ℕ) (a : Dyadic) (k : ℤ),
      (axes.map Prod.fst)[j]? = some a → (axes.map Prod.snd)[j]? = some k →
      ∃ e q : ℤ, a = mkDyadic q e ∧ (k = e ∨ k = e + 1) ∧ (uf = true → 0 ≤ e)
  | [], j0, axes, h => by
    have h' : (Except.ok [] : Except NumRefusal (List (Dyadic × ℤ))) = Except.ok axes := h
    have hax := Except.ok.inj h'
    subst hax
    intro j a k ha
    simp at ha
  | (lo, hi) :: rest, j0, axes, h => by
    have h' : (hullAxis uf j0 lo hi >>= fun ax => hullAxes uf (j0 + 1) rest >>= fun axs =>
        (pure (ax :: axs) : Except NumRefusal (List (Dyadic × ℤ)))) = Except.ok axes := h
    obtain ⟨ax, hax, h2⟩ := except_bind_ok_aux h'
    obtain ⟨axs, haxs, h3⟩ := except_bind_ok_aux h2
    have h4 := Except.ok.inj h3
    subst h4
    intro j a k ha hk
    cases j with
    | zero =>
      rw [List.map_cons, getElem?_cons_zero_aux] at ha hk
      have ha' := Option.some.inj ha
      have hk' := Option.some.inj hk
      subst ha' hk'
      exact hullAxis_ok_aux hax
    | succ j =>
      rw [List.map_cons, getElem?_cons_succ_aux] at ha hk
      exact hullAxes_ok_aux rest (j0 + 1) axs haxs j a k ha hk

private theorem rootBoxHull_axis_aux {uf : Bool} {hull : List (Dyadic × Dyadic)} {rb : RootBox}
    (h : rootBoxHull uf hull = Except.ok rb) {j : ℕ} {a : Dyadic} {k : ℤ}
    (ha : rb.corners[j]? = some a) (hk : rb.exponents[j]? = some k) :
    ∃ e q : ℤ, a = mkDyadic q e ∧ (k = e ∨ k = e + 1) ∧ (uf = true → 0 ≤ e) := by
  have h' : (hullAxes uf 0 hull >>= fun axes => mkRootBox (axes.map Prod.fst) (axes.map Prod.snd)) =
      Except.ok rb := h
  obtain ⟨axes, hax, h2⟩ := except_bind_ok_aux h'
  obtain ⟨hrb, -, -⟩ := mkRootBox_ok_aux h2
  subst hrb
  exact hullAxes_ok_aux hull 0 axes hax j a k ha hk

/-- Lem-CellIndex on an axis whose corner is `q 2^e` and whose exponent is `e` or `e + 1`. -/
private theorem cellIndex_R_aux {a : Dyadic} {k e q : ℤ} (hae : a = mkDyadic q e) (hk : k = e ∨ k = e + 1)
    {p : ℕ} (hp : 1 ≤ p) {x : Dyadic} (hx : a ≤ x ∧ x < addD a (pow2D k)) :
    ∃ z : ℤ, dyadicToRat a = (q : ℚ) * (2 : ℚ) ^ e ∧
      dyadicToRat a * (2 : ℚ) ^ ((p : ℤ) - k) = (z : ℚ) ∧
      (k = e → z % 2 ^ p = 0) ∧ (k = e + 1 → z % 2 ^ p = (q % 2) * 2 ^ (p - 1)) ∧
      ∃ i : ℤ, cellIndex a k p x = Except.ok i ∧ cellIndexMod a k p x = Except.ok i ∧ 0 ≤ i ∧ i < 2 ^ p ∧
        i = ⌊(dyadicToRat x - dyadicToRat a) * (2 : ℚ) ^ ((p : ℤ) - k)⌋ := by
  have hva : dyadicToRat a = (q : ℚ) * (2 : ℚ) ^ e := by rw [hae, dyadicToRat_mkDyadic_aux]
  rcases hk with hk | hk
  · have hz : dyadicToRat a * (2 : ℚ) ^ ((p : ℤ) - k) = ((2 ^ p * q : ℤ) : ℚ) := by
      rw [hva, hk, mul_assoc, ← zpow_add₀ two_ne_zero_aux, show e + ((p : ℤ) - e) = (p : ℤ) by ring,
        zpow_natCast]
      push_cast
      ring
    refine ⟨2 ^ p * q, hva, hz, fun _ => ?_, fun h => absurd (hk.symm.trans h) (by omega),
      cellIndex_core_aux hp hz hx⟩
    first
    | exact Int.mul_emod_right _ _
    | exact Int.mul_emod_left _ _
    | simp
  · have hz : dyadicToRat a * (2 : ℚ) ^ ((p : ℤ) - k) = ((2 ^ (p - 1) * q : ℤ) : ℚ) := by
      rw [hva, hk, mul_assoc, ← zpow_add₀ two_ne_zero_aux,
        show e + ((p : ℤ) - (e + 1)) = ((p - 1 : ℕ) : ℤ) by omega, zpow_natCast]
      push_cast
      ring
    exact ⟨2 ^ (p - 1) * q, hva, hz, fun h => absurd (hk.symm.trans h) (by omega),
      fun _ => emod_two_pow_aux q p hp, cellIndex_core_aux hp hz hx⟩

/-! ### Lem-CellIndex on `R` and on `R⁺` -/

/-- **Lem-CellIndex on `R`** (Lem-RootBoxR (iii)): on every axis of `R` there are integers `e` and `q` with
`a_j = q 2^e` and `k_j = e` or `e + 1`; `z = a_j 2^(p - k_j)` is an integer, congruent modulo `2^p` to `0` when
`k_j = e` and to `(q mod 2) 2^(p - 1)` when `k_j = e + 1`; and the index is computed exactly, by `cellIndex` and by
`cellIndexMod`, in `{0, ..., 2^p - 1}`. -/
theorem lem_cellIndex_rootBoxR {hull : List (Dyadic × Dyadic)} {rb : RootBox} (hR : rootBoxR hull = Except.ok rb)
    {j : ℕ} {a : Dyadic} {k : ℤ} (ha : rb.corners[j]? = some a) (hk : rb.exponents[j]? = some k)
    {p : ℕ} (hp : 1 ≤ p) {x : Dyadic} (hx : a ≤ x ∧ x < addD a (pow2D k)) :
    ∃ (e q z : ℤ), dyadicToRat a = (q : ℚ) * (2 : ℚ) ^ e ∧ (k = e ∨ k = e + 1) ∧
      dyadicToRat a * (2 : ℚ) ^ ((p : ℤ) - k) = (z : ℚ) ∧
      (k = e → z % 2 ^ p = 0) ∧ (k = e + 1 → z % 2 ^ p = (q % 2) * 2 ^ (p - 1)) ∧
      ∃ i : ℤ, cellIndex a k p x = Except.ok i ∧ cellIndexMod a k p x = Except.ok i ∧ 0 ≤ i ∧ i < 2 ^ p ∧
        i = ⌊(dyadicToRat x - dyadicToRat a) * (2 : ℚ) ^ ((p : ℤ) - k)⌋ := by
  obtain ⟨e, q, hae, hke, -⟩ := rootBoxHull_axis_aux (uf := false) hR ha hk
  obtain ⟨z, hva, hz, hz0, hz1, hi⟩ := cellIndex_R_aux hae hke hp hx
  exact ⟨e, q, z, hva, hke, hz, hz0, hz1, hi⟩

/-- **Lem-CellIndex on `R⁺`** (Rmk-Bursts: "Lem-CellIndex ... hold for `R⁺` as for `R`", with `max(e_j, 0)` in place
of `e_j`): as `lem_cellIndex_rootBoxR`, with `e ≥ 0`. -/
theorem lem_cellIndex_rootBoxRPlus {hull : List (Dyadic × Dyadic)} {rp : RootBox}
    (hP : rootBoxRPlus hull = Except.ok rp) {j : ℕ} {a : Dyadic} {k : ℤ} (ha : rp.corners[j]? = some a)
    (hk : rp.exponents[j]? = some k) {p : ℕ} (hp : 1 ≤ p) {x : Dyadic} (hx : a ≤ x ∧ x < addD a (pow2D k)) :
    ∃ (e q z : ℤ), 0 ≤ e ∧ dyadicToRat a = (q : ℚ) * (2 : ℚ) ^ e ∧ (k = e ∨ k = e + 1) ∧
      dyadicToRat a * (2 : ℚ) ^ ((p : ℤ) - k) = (z : ℚ) ∧
      (k = e → z % 2 ^ p = 0) ∧ (k = e + 1 → z % 2 ^ p = (q % 2) * 2 ^ (p - 1)) ∧
      ∃ i : ℤ, cellIndex a k p x = Except.ok i ∧ cellIndexMod a k p x = Except.ok i ∧ 0 ≤ i ∧ i < 2 ^ p ∧
        i = ⌊(dyadicToRat x - dyadicToRat a) * (2 : ℚ) ^ ((p : ℤ) - k)⌋ := by
  obtain ⟨e, q, hae, hke, he⟩ := rootBoxHull_axis_aux (uf := true) hP ha hk
  obtain ⟨z, hva, hz, hz0, hz1, hi⟩ := cellIndex_R_aux hae hke hp hx
  exact ⟨e, q, z, he rfl, hva, hke, hz, hz0, hz1, hi⟩

/-! ### `inRoot` (C = F) -/

private theorem inAxes_iff_aux : ∀ (cs : List Dyadic) (ks : List ℤ) (xs : List Dyadic),
    cs.length = ks.length → cs.length = xs.length →
    (inAxes cs ks xs = true ↔ ∀ i < cs.length,
      dyadicToRat (cs.getD i (Dyadic.mk 0 0)) ≤ dyadicToRat (xs.getD i (Dyadic.mk 0 0)) ∧
      dyadicToRat (xs.getD i (Dyadic.mk 0 0)) < dyadicToRat (cs.getD i (Dyadic.mk 0 0)) + (2 : ℚ) ^ ks.getD i 0)
  | [], ks, xs, _, _ => by
    constructor
    · intro _ i hi
      exact absurd hi (Nat.not_lt_zero i)
    · intro _
      rfl
  | _ :: _, [], _, h, _ => absurd h (Nat.succ_ne_zero _)
  | _ :: _, _ :: _, [], _, h => absurd h (Nat.succ_ne_zero _)
  | c :: cs, k :: ks, x :: xs, h1, h2 => by
    have h1' : cs.length = ks.length := by simp only [List.length_cons] at h1; omega
    have h2' : cs.length = xs.length := by simp only [List.length_cons] at h2; omega
    have ih := inAxes_iff_aux cs ks xs h1' h2'
    show ((decide (c ≤ x) && decide (x < addD c (pow2D k))) && inAxes cs ks xs) = true ↔ _
    rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, ih]
    constructor
    · rintro ⟨⟨hc, hx⟩, hrest⟩ i hi
      cases i with
      | zero =>
        rw [getD_cons_zero_aux, getD_cons_zero_aux, getD_cons_zero_aux]
        have hx' : dyadicToRat x < dyadicToRat (addD c (pow2D k)) := hx
        rw [dyadicToRat_addD_aux, dyadicToRat_pow2D_aux] at hx'
        exact ⟨hc, hx'⟩
      | succ i =>
        rw [getD_cons_succ_aux, getD_cons_succ_aux, getD_cons_succ_aux]
        exact hrest i (by simp only [List.length_cons] at hi; omega)
    · intro hall
      have h0 := hall 0 (by simp)
      rw [getD_cons_zero_aux, getD_cons_zero_aux, getD_cons_zero_aux] at h0
      refine ⟨⟨h0.1, ?_⟩, fun i hi => ?_⟩
      · show dyadicToRat x < dyadicToRat (addD c (pow2D k))
        rw [dyadicToRat_addD_aux, dyadicToRat_pow2D_aux]
        exact h0.2
      · have h' := hall (i + 1) (by simp only [List.length_cons]; omega)
        rw [getD_cons_succ_aux, getD_cons_succ_aux, getD_cons_succ_aux] at h'
        exact h'

/-- **C = F: `inRoot` is Aspect's root cell.** On a root box of `d ≥ 1` axes, with lower corner `a_i` and widths
`2^(k_i)` read in `ℝ`, a point lies in the box exactly when it has `d` coordinates and, read in `ℝ`, lies in Aspect's
half-open root cell. -/
theorem inRoot_iff_cell {d : ℕ} [NeZero d] (rb : RootBox) (hc : rb.corners.length = d)
    (he : rb.exponents.length = d) (x : List Dyadic) :
    inRoot rb x = true ↔ x.length = d ∧
      (fun i : Fin d => ((dyadicToRat (x.getD (i : ℕ) (Dyadic.mk 0 0)) : ℚ) : ℝ)) ∈
        Aspect.cell (fun i : Fin d => ((dyadicToRat (rb.corners.getD (i : ℕ) (Dyadic.mk 0 0)) : ℚ) : ℝ))
          (fun i : Fin d => (2 : ℝ) ^ rb.exponents.getD (i : ℕ) 0) [] := by
  have hmem : (fun i : Fin d => ((dyadicToRat (x.getD (i : ℕ) (Dyadic.mk 0 0)) : ℚ) : ℝ)) ∈
        Aspect.cell (fun i : Fin d => ((dyadicToRat (rb.corners.getD (i : ℕ) (Dyadic.mk 0 0)) : ℚ) : ℝ))
          (fun i : Fin d => (2 : ℝ) ^ rb.exponents.getD (i : ℕ) 0) [] ↔
      ∀ i : Fin d, dyadicToRat (rb.corners.getD (i : ℕ) (Dyadic.mk 0 0)) ≤
          dyadicToRat (x.getD (i : ℕ) (Dyadic.mk 0 0)) ∧
        dyadicToRat (x.getD (i : ℕ) (Dyadic.mk 0 0)) <
          dyadicToRat (rb.corners.getD (i : ℕ) (Dyadic.mk 0 0)) + (2 : ℚ) ^ rb.exponents.getD (i : ℕ) 0 := by
    show (∀ i : Fin d, ((dyadicToRat (rb.corners.getD (i : ℕ) (Dyadic.mk 0 0)) : ℚ) : ℝ) ≤
        ((dyadicToRat (x.getD (i : ℕ) (Dyadic.mk 0 0)) : ℚ) : ℝ) ∧
        ((dyadicToRat (x.getD (i : ℕ) (Dyadic.mk 0 0)) : ℚ) : ℝ) <
          ((dyadicToRat (rb.corners.getD (i : ℕ) (Dyadic.mk 0 0)) : ℚ) : ℝ) +
            (2 : ℝ) ^ rb.exponents.getD (i : ℕ) 0) ↔ _
    constructor
    · intro h i
      obtain ⟨h1, h2⟩ := h i
      exact ⟨by exact_mod_cast h1, (cast_lt_add_aux _ _ _).mp h2⟩
    · intro h i
      obtain ⟨h1, h2⟩ := h i
      exact ⟨by exact_mod_cast h1, (cast_lt_add_aux _ _ _).mpr h2⟩
  rw [hmem]
  unfold inRoot
  rw [Bool.and_eq_true, beq_iff_eq, hc]
  constructor
  · rintro ⟨hx, hin⟩
    refine ⟨hx, fun i => ?_⟩
    exact (inAxes_iff_aux rb.corners rb.exponents x (by rw [hc, he]) (by rw [hc, hx])).1 hin i
      (by rw [hc]; exact i.isLt)
  · rintro ⟨hx, hall⟩
    refine ⟨hx, ?_⟩
    exact (inAxes_iff_aux rb.corners rb.exponents x (by rw [hc, he]) (by rw [hc, hx])).2
      (fun i hi => hall ⟨i, by rw [← hc]; exact hi⟩)

/-! ### The regular scheme's exponents and split axes, computed (C) -/

private theorem lowerAt_length_aux (j : ℕ) : ∀ (i : ℕ) (ks : List ℤ), (lowerAt j i ks).length = ks.length
  | _, [] => rfl
  | i, _ :: rest => by
    show (lowerAt j (i + 1) rest).length + 1 = rest.length + 1
    rw [lowerAt_length_aux j (i + 1) rest]

private theorem lowerAt_getD_aux (j : ℕ) : ∀ (i : ℕ) (ks : List ℤ) (t : ℕ), t < ks.length →
    (lowerAt j i ks).getD t 0 = if i + t = j then ks.getD t 0 - 1 else ks.getD t 0
  | _, [], t, h => absurd h (Nat.not_lt_zero t)
  | i, k :: rest, 0, _ => by
    show ((if i = j then k - 1 else k) :: lowerAt j (i + 1) rest).getD 0 0 = _
    rw [getD_cons_zero_aux, getD_cons_zero_aux, Nat.add_zero]
  | i, k :: rest, t + 1, h => by
    show ((if i = j then k - 1 else k) :: lowerAt j (i + 1) rest).getD (t + 1) 0 = _
    rw [getD_cons_succ_aux, getD_cons_succ_aux,
      lowerAt_getD_aux j (i + 1) rest t (by simp only [List.length_cons] at h; omega),
      show i + 1 + t = i + (t + 1) by omega]

/-- `widestFrom`'s invariant, the entries read through `f`: `best` is the first widest of those seen so far. -/
private theorem widestFrom_spec_aux (f : ℕ → ℤ) : ∀ (rest : List ℤ) (i : ℕ) (best : ℕ × ℤ),
    (∀ t < rest.length, rest.getD t 0 = f (i + t)) → best.1 < i → f best.1 = best.2 →
    (∀ l < i, f l ≤ best.2) → (∀ l < best.1, f l < best.2) →
    (widestFrom best i rest).1 < i + rest.length ∧ f (widestFrom best i rest).1 = (widestFrom best i rest).2 ∧
      (∀ l < i + rest.length, f l ≤ (widestFrom best i rest).2) ∧
      (∀ l < (widestFrom best i rest).1, f l < (widestFrom best i rest).2)
  | [], i, best, _, h1, h2, h3, h4 => by
    show best.1 < i + 0 ∧ f best.1 = best.2 ∧ (∀ l < i + 0, f l ≤ best.2) ∧ (∀ l < best.1, f l < best.2)
    exact ⟨by omega, h2, fun l hl => h3 l (by omega), h4⟩
  | k :: rest, i, best, hf, h1, h2, h3, h4 => by
    have hk : f i = k := by
      have h0 := hf 0 (by simp)
      rw [getD_cons_zero_aux, Nat.add_zero] at h0
      exact h0.symm
    have hf' : ∀ t < rest.length, rest.getD t 0 = f (i + 1 + t) := by
      intro t ht
      have h0 := hf (t + 1) (by simp only [List.length_cons]; omega)
      rw [getD_cons_succ_aux] at h0
      rw [h0, show i + (t + 1) = i + 1 + t by omega]
    have hlen : i + (k :: rest).length = i + 1 + rest.length := by
      simp only [List.length_cons]
      omega
    have hstep : widestFrom best i (k :: rest) =
        widestFrom (if k > best.2 then (i, k) else best) (i + 1) rest := rfl
    rw [hstep, hlen]
    by_cases hkb : k > best.2
    · rw [if_pos hkb]
      exact widestFrom_spec_aux f rest (i + 1) (i, k) hf' (by show i < i + 1; omega) hk
        (fun l hl => by
          show f l ≤ k
          by_cases hli : l < i
          · have h5 := h3 l hli
            omega
          · rw [show l = i by omega]
            omega)
        (fun l hl => by
          have h5 := h3 l hl
          show f l < k
          omega)
    · rw [if_neg hkb]
      exact widestFrom_spec_aux f rest (i + 1) best hf' (by omega) h2
        (fun l hl => by
          by_cases hli : l < i
          · exact h3 l hli
          · rw [show l = i by omega]
            omega)
        h4

/-- `widest` returns the first index of the largest exponent. -/
private theorem widest_spec_aux (ks : List ℤ) (hne : ks ≠ []) :
    ∃ j, widest ks = some j ∧ j < ks.length ∧ (∀ l < ks.length, ks.getD l 0 ≤ ks.getD j 0) ∧
      (∀ l < j, ks.getD l 0 < ks.getD j 0) := by
  cases ks with
  | nil => exact absurd rfl hne
  | cons k0 rest =>
    have hf : ∀ t < rest.length, rest.getD t 0 = (k0 :: rest).getD (1 + t) 0 := by
      intro t _
      rw [show 1 + t = t + 1 by omega, getD_cons_succ_aux]
    obtain ⟨h1, h2, h3, h4⟩ := widestFrom_spec_aux (fun l => (k0 :: rest).getD l 0) rest 1 (0, k0) hf
      (by show 0 < 1; omega)
      (by show (k0 :: rest).getD 0 0 = k0; exact getD_cons_zero_aux _ _ _)
      (fun l hl => le_of_eq (by show (k0 :: rest).getD l 0 = k0; rw [show l = 0 by omega, getD_cons_zero_aux]))
      (fun l hl => absurd hl (Nat.not_lt_zero l))
    have h2' : (k0 :: rest).getD (widestFrom (0, k0) 1 rest).1 0 = (widestFrom (0, k0) 1 rest).2 := h2
    refine ⟨(widestFrom (0, k0) 1 rest).1, rfl, ?_, ?_, ?_⟩
    · simp only [List.length_cons]
      omega
    · intro l hl
      rw [h2']
      exact h3 l (by simp only [List.length_cons] at hl; omega)
    · intro l hl
      rw [h2']
      exact h4 l hl

/-- The exponents after `t` cuts of the regular scheme: each cut lowers the first widest exponent by one. -/
private def expsAt (ks : List ℤ) : ℕ → List ℤ
  | 0 => ks
  | t + 1 => lowerAt ((widest (expsAt ks t)).getD 0) 0 (expsAt ks t)

/-- The `t`-th split axis of the regular scheme. -/
private def axisAt (ks : List ℤ) (t : ℕ) : ℕ := (widest (expsAt ks t)).getD 0

private theorem expsAt_length_aux (ks : List ℤ) : ∀ t, (expsAt ks t).length = ks.length
  | 0 => rfl
  | t + 1 => by
    show (lowerAt _ 0 (expsAt ks t)).length = _
    rw [lowerAt_length_aux, expsAt_length_aux ks t]

private theorem expsAt_shift_aux (ks : List ℤ) : ∀ t, expsAt ks (t + 1) = expsAt (expsAt ks 1) t
  | 0 => rfl
  | t + 1 => by
    show lowerAt ((widest (expsAt ks (t + 1))).getD 0) 0 (expsAt ks (t + 1)) =
      lowerAt ((widest (expsAt (expsAt ks 1) t)).getD 0) 0 (expsAt (expsAt ks 1) t)
    rw [expsAt_shift_aux ks t]

private theorem countAxis_snoc_aux (j : ℕ) : ∀ (l : List ℕ) (a : ℕ),
    countAxis j (l ++ [a]) = countAxis j l + (if a = j then 1 else 0)
  | [], a => by
    show (if a = j then 1 else 0) + countAxis j [] = countAxis j [] + (if a = j then 1 else 0)
    omega
  | x :: l, a => by
    show (if x = j then 1 else 0) + countAxis j (l ++ [a]) =
      ((if x = j then 1 else 0) + countAxis j l) + (if a = j then 1 else 0)
    rw [countAxis_snoc_aux j l a]
    omega

/-- On the exponents after `t` cuts, the exponent of axis `i` is the root's less the cuts of `i` so far. -/
private theorem expsAt_getD_aux (ks : List ℤ) : ∀ (t i : ℕ), i < ks.length →
    (expsAt ks t).getD i 0 = ks.getD i 0 - (countAxis i ((List.range t).map (axisAt ks)) : ℤ)
  | 0, i, _ => by
    show ks.getD i 0 = ks.getD i 0 - ((0 : ℕ) : ℤ)
    omega
  | t + 1, i, hi => by
    have ih := expsAt_getD_aux ks t i hi
    have hlow := lowerAt_getD_aux (axisAt ks t) 0 (expsAt ks t) i (by rw [expsAt_length_aux]; exact hi)
    have hc := countAxis_snoc_aux i ((List.range t).map (axisAt ks)) (axisAt ks t)
    show (lowerAt (axisAt ks t) 0 (expsAt ks t)).getD i 0 = _
    rw [hlow, List.range_succ, List.map_append, List.map_cons, List.map_nil, hc, ih]
    split_ifs <;> omega

private theorem splitAxesGo_succ_aux {ks : List ℤ} {j : ℕ} (hw : widest ks = some j) (n : ℕ) :
    splitAxesGo (n + 1) ks = j :: splitAxesGo n (lowerAt j 0 ks) := by
  simp only [splitAxesGo, hw]

private theorem splitAxesGo_snoc_aux : ∀ (n : ℕ) (ks : List ℤ), ks ≠ [] →
    splitAxesGo (n + 1) ks = splitAxesGo n ks ++ [axisAt ks n]
  | 0, ks, hne => by
    obtain ⟨j, hw, -⟩ := widest_spec_aux ks hne
    have hax : axisAt ks 0 = j := by
      show (widest ks).getD 0 = j
      rw [hw, Option.getD_some]
    rw [splitAxesGo_succ_aux hw, hax]
    all_goals rfl
  | n + 1, ks, hne => by
    obtain ⟨j, hw, -⟩ := widest_spec_aux ks hne
    have hne' : lowerAt j 0 ks ≠ [] := by
      intro h
      have hl := lowerAt_length_aux j 0 ks
      rw [h] at hl
      cases ks with
      | nil => exact hne rfl
      | cons a l =>
        simp only [List.length_nil, List.length_cons] at hl
        omega
    have hL : expsAt ks 1 = lowerAt j 0 ks := by
      show lowerAt ((widest ks).getD 0) 0 ks = lowerAt j 0 ks
      rw [hw, Option.getD_some]
    have hax : axisAt ks (n + 1) = axisAt (lowerAt j 0 ks) n := by
      show (widest (expsAt ks (n + 1))).getD 0 = (widest (expsAt (lowerAt j 0 ks) n)).getD 0
      rw [expsAt_shift_aux, hL]
    rw [splitAxesGo_succ_aux hw, splitAxesGo_succ_aux hw, splitAxesGo_snoc_aux n (lowerAt j 0 ks) hne', hax,
      List.cons_append]

/-- `splitAxes` is the list of the split axes `axisAt`. -/
private theorem splitAxes_eq_aux (rb : RootBox) (hne : rb.exponents ≠ []) :
    ∀ n, splitAxes rb n = (List.range n).map (axisAt rb.exponents)
  | 0 => rfl
  | n + 1 => by
    show splitAxesGo (n + 1) rb.exponents = _
    rw [splitAxesGo_snoc_aux n rb.exponents hne, List.range_succ, List.map_append]
    show splitAxes rb n ++ _ = _
    rw [splitAxes_eq_aux rb hne n, List.map_cons, List.map_nil]

/-! ### The split axes and the widths of Aspect's scheme, read on the exponents (C = F) -/

/-- Aspect's first widest coordinate of widths `2^(E_i)` is `widest E`. Its proof uses Mathlib's `Fin.find_spec` and
`Fin.find_le_of_pos`, as the v4.32 Aspect proof module's `le_firstWidest` and `firstWidest_le` did. -/
private theorem firstWidest_val_aux {d : ℕ} [NeZero d] (E : List ℤ) (hE : E.length = d) (v : Fin d → ℝ)
    (hv : ∀ i : Fin d, v i = (2 : ℝ) ^ E.getD (i : ℕ) 0) :
    ((Aspect.firstWidest v : Fin d) : ℕ) = (widest E).getD 0 := by
  have hne : E ≠ [] := by
    intro h
    rw [h] at hE
    exact NeZero.ne d hE.symm
  obtain ⟨j, hw, hj, hmax, hfirst⟩ := widest_spec_aux E hne
  rw [hw, Option.getD_some]
  have hjd : j < d := by omega
  have h12 : (1 : ℝ) < 2 := by norm_num
  have hspec : ∀ l : Fin d, v l ≤ v (Aspect.firstWidest v) :=
    Fin.find_spec (p := fun i : Fin d => ∀ l : Fin d, v l ≤ v i) (Aspect.exists_widest v)
  have hle : Aspect.firstWidest v ≤ ⟨j, hjd⟩ :=
    Fin.find_le_of_pos (p := fun i : Fin d => ∀ l : Fin d, v l ≤ v i) (Aspect.exists_widest v)
      (fun l => by
        rw [hv, hv]
        exact zpow_le_zpow_right₀ h12.le (hmax l (by have := l.isLt; omega)))
  have hle' : ((Aspect.firstWidest v : Fin d) : ℕ) ≤ j := hle
  have hge : j ≤ ((Aspect.firstWidest v : Fin d) : ℕ) := by
    by_cases hlt : ((Aspect.firstWidest v : Fin d) : ℕ) < j
    · exfalso
      have h1 := hfirst _ hlt
      have h2 := hspec ⟨j, hjd⟩
      rw [hv, hv] at h2
      have h3 := zpow_lt_zpow_right₀ h12 h1
      exact absurd h2 (not_le.mpr h3)
    · omega
  omega

/-- Aspect's widths after `t` cuts are `2^(e_i)`, `e` the exponents after `t` cuts. -/
private theorem widths_eq_aux {d : ℕ} [NeZero d] (ks : List ℤ) (hks : ks.length = d) (w0 : Fin d → ℝ)
    (hw0 : ∀ i : Fin d, w0 i = (2 : ℝ) ^ ks.getD (i : ℕ) 0) :
    ∀ (t : ℕ) (i : Fin d), Aspect.widths w0 t i = (2 : ℝ) ^ (expsAt ks t).getD (i : ℕ) 0
  | 0, i => hw0 i
  | t + 1, i => by
    have ih := widths_eq_aux ks hks w0 hw0 t
    have hlen : (expsAt ks t).length = d := by rw [expsAt_length_aux, hks]
    have hfw : ((Aspect.firstWidest (Aspect.widths w0 t) : Fin d) : ℕ) = axisAt ks t :=
      firstWidest_val_aux (expsAt ks t) hlen (Aspect.widths w0 t) ih
    have hi : (i : ℕ) < (expsAt ks t).length := by rw [hlen]; exact i.isLt
    have hlow := lowerAt_getD_aux (axisAt ks t) 0 (expsAt ks t) i hi
    show Function.update (Aspect.widths w0 t) (Aspect.firstWidest (Aspect.widths w0 t))
        (Aspect.widths w0 t (Aspect.firstWidest (Aspect.widths w0 t)) / 2) i =
      (2 : ℝ) ^ (lowerAt (axisAt ks t) 0 (expsAt ks t)).getD (i : ℕ) 0
    rw [hlow]
    by_cases hia : (i : ℕ) = axisAt ks t
    · have hc : 0 + (i : ℕ) = axisAt ks t := by omega
      have hieq : i = Aspect.firstWidest (Aspect.widths w0 t) := Fin.ext (by rw [hfw, hia])
      rw [if_pos hc, hieq, Function.update_self, ih, zpow_sub_one₀ (by norm_num : (2 : ℝ) ≠ 0), div_eq_mul_inv]
    · have hc : ¬ (0 + (i : ℕ) = axisAt ks t) := by omega
      have hine : i ≠ Aspect.firstWidest (Aspect.widths w0 t) := fun h => hia (by rw [h, hfw])
      rw [if_neg hc, Function.update_of_ne hine, ih]

/-- Aspect's split axis `ι_t` is `axisAt t`. -/
private theorem splitAxis_val_aux {d : ℕ} [NeZero d] (ks : List ℤ) (hks : ks.length = d) (w0 : Fin d → ℝ)
    (hw0 : ∀ i : Fin d, w0 i = (2 : ℝ) ^ ks.getD (i : ℕ) 0) (t : ℕ) :
    ((Aspect.splitAxis w0 t : Fin d) : ℕ) = axisAt ks t :=
  firstWidest_val_aux (expsAt ks t) (by rw [expsAt_length_aux, hks]) (Aspect.widths w0 t)
    (widths_eq_aux ks hks w0 hw0 t)

/-- **C = F: `splitAxes` is Aspect's `splitAxis`.** On a root box of `d ≥ 1` axes with widths `2^(k_i)`, the `t`-th
axis that `splitAxes` bisects is Aspect's split axis `ι_t` (the first widest side, ties to the least index). -/
theorem splitAxes_eq_splitAxis {d : ℕ} [NeZero d] (rb : RootBox) (he : rb.exponents.length = d) (n : ℕ) :
    splitAxes rb n = (List.range n).map fun t =>
      ((Aspect.splitAxis (fun i : Fin d => (2 : ℝ) ^ rb.exponents.getD (i : ℕ) 0) t : Fin d) : ℕ) := by
  have hne : rb.exponents ≠ [] := by
    intro h
    rw [h] at he
    exact NeZero.ne d he.symm
  rw [splitAxes_eq_aux rb hne n]
  congr 1
  funext t
  exact (splitAxis_val_aux rb.exponents he _ (fun _ => rfl) t).symm

/-! ### Aspect's boxes (re-proved from the v4.32 Aspect and Locate proof modules) -/

private theorem bisect_self_aux {d : ℕ} [NeZero d] (v : Fin d → ℝ) :
    Aspect.bisect v (Aspect.firstWidest v) = v (Aspect.firstWidest v) / 2 := by
  unfold Aspect.bisect
  exact Function.update_self _ _ _

private theorem bisect_ne_aux {d : ℕ} [NeZero d] (v : Fin d → ℝ) {i : Fin d} (h : i ≠ Aspect.firstWidest v) :
    Aspect.bisect v i = v i := by
  unfold Aspect.bisect
  exact Function.update_of_ne h _ _

private theorem widths_succ_axis_aux {d : ℕ} [NeZero d] (w0 : Fin d → ℝ) (t : ℕ) :
    Aspect.widths w0 (t + 1) (Aspect.splitAxis w0 t) = Aspect.widths w0 t (Aspect.splitAxis w0 t) / 2 :=
  bisect_self_aux (Aspect.widths w0 t)

private theorem widths_succ_ne_aux {d : ℕ} [NeZero d] (w0 : Fin d → ℝ) (t : ℕ) {i : Fin d}
    (h : i ≠ Aspect.splitAxis w0 t) : Aspect.widths w0 (t + 1) i = Aspect.widths w0 t i :=
  bisect_ne_aux (Aspect.widths w0 t) h

private theorem box_snd_aux {d : ℕ} [NeZero d] (xlo w0 : Fin d → ℝ) :
    ∀ q : List Bool, (Aspect.box xlo w0 q).2 = Aspect.widths w0 q.length
  | [] => rfl
  | _ :: q => by
    show Aspect.bisect (Aspect.box xlo w0 q).2 = Aspect.bisect (Aspect.widths w0 q.length)
    rw [box_snd_aux xlo w0 q]

/-- The child `b :: q` moves its corner along the split axis `ι_{|q|}` only (the v4.32 `box_cons`). -/
private theorem box_fst_cons_aux {d : ℕ} [NeZero d] (xlo w0 : Fin d → ℝ) (b : Bool) (q : List Bool) :
    (Aspect.box xlo w0 (b :: q)).1 = Function.update (Aspect.box xlo w0 q).1 (Aspect.splitAxis w0 q.length)
      (if b then (Aspect.box xlo w0 q).1 (Aspect.splitAxis w0 q.length) +
          Aspect.widths w0 q.length (Aspect.splitAxis w0 q.length) / 2
        else (Aspect.box xlo w0 q).1 (Aspect.splitAxis w0 q.length)) := by
  have h2 : (Aspect.box xlo w0 q).2 = Aspect.widths w0 q.length := box_snd_aux xlo w0 q
  show Function.update (Aspect.box xlo w0 q).1 (Aspect.firstWidest (Aspect.box xlo w0 q).2)
      (if b then (Aspect.box xlo w0 q).1 (Aspect.firstWidest (Aspect.box xlo w0 q).2) +
          (Aspect.box xlo w0 q).2 (Aspect.firstWidest (Aspect.box xlo w0 q).2) / 2
        else (Aspect.box xlo w0 q).1 (Aspect.firstWidest (Aspect.box xlo w0 q).2)) =
    Function.update (Aspect.box xlo w0 q).1 (Aspect.firstWidest (Aspect.widths w0 q.length))
      (if b then (Aspect.box xlo w0 q).1 (Aspect.firstWidest (Aspect.widths w0 q.length)) +
          Aspect.widths w0 q.length (Aspect.firstWidest (Aspect.widths w0 q.length)) / 2
        else (Aspect.box xlo w0 q).1 (Aspect.firstWidest (Aspect.widths w0 q.length)))
  rw [h2]

private theorem box_fst_axis_aux {d : ℕ} [NeZero d] (xlo w0 : Fin d → ℝ) (b : Bool) (q : List Bool) :
    (Aspect.box xlo w0 (b :: q)).1 (Aspect.splitAxis w0 q.length) =
      (Aspect.box xlo w0 q).1 (Aspect.splitAxis w0 q.length) +
        (if b then Aspect.widths w0 q.length (Aspect.splitAxis w0 q.length) / 2 else 0) := by
  rw [box_fst_cons_aux, Function.update_self]
  cases b <;> simp

private theorem box_fst_ne_aux {d : ℕ} [NeZero d] (xlo w0 : Fin d → ℝ) (b : Bool) (q : List Bool) {i : Fin d}
    (hi : i ≠ Aspect.splitAxis w0 q.length) : (Aspect.box xlo w0 (b :: q)).1 i = (Aspect.box xlo w0 q).1 i := by
  rw [box_fst_cons_aux]
  exact Function.update_of_ne hi _ _

private theorem box_snd_axis_aux {d : ℕ} [NeZero d] (xlo w0 : Fin d → ℝ) (b : Bool) (q : List Bool) :
    (Aspect.box xlo w0 (b :: q)).2 (Aspect.splitAxis w0 q.length) =
      (Aspect.box xlo w0 q).2 (Aspect.splitAxis w0 q.length) / 2 := by
  rw [box_snd_aux, box_snd_aux, List.length_cons]
  exact widths_succ_axis_aux w0 q.length

private theorem box_snd_ne_aux {d : ℕ} [NeZero d] (xlo w0 : Fin d → ℝ) (b : Bool) (q : List Bool) {i : Fin d}
    (hi : i ≠ Aspect.splitAxis w0 q.length) : (Aspect.box xlo w0 (b :: q)).2 i = (Aspect.box xlo w0 q).2 i := by
  rw [box_snd_aux, box_snd_aux, List.length_cons]
  exact widths_succ_ne_aux w0 q.length hi

/-- Every corner of the box of `q` is the root's corner plus an integer multiple of the box's width. -/
private theorem box_fst_int_aux {d : ℕ} [NeZero d] (xlo w0 : Fin d → ℝ) :
    ∀ (q : List Bool) (i : Fin d),
      ∃ n : ℤ, (Aspect.box xlo w0 q).1 i = xlo i + (n : ℝ) * Aspect.widths w0 q.length i
  | [], i => ⟨0, by
      show xlo i = xlo i + ((0 : ℤ) : ℝ) * w0 i
      simp⟩
  | b :: q, i => by
    obtain ⟨n, hn⟩ := box_fst_int_aux xlo w0 q i
    show ∃ m : ℤ, (Aspect.box xlo w0 (b :: q)).1 i = xlo i + (m : ℝ) * Aspect.widths w0 (q.length + 1) i
    by_cases hi : i = Aspect.splitAxis w0 q.length
    · rw [hi] at hn ⊢
      rw [box_fst_axis_aux, widths_succ_axis_aux, hn]
      cases b
      · refine ⟨2 * n, ?_⟩
        rw [if_neg (show ¬ (false = true) by decide)]
        push_cast
        ring
      · refine ⟨2 * n + 1, ?_⟩
        rw [if_pos rfl]
        push_cast
        ring
    · refine ⟨n, ?_⟩
      rw [box_fst_ne_aux xlo w0 b q hi, widths_succ_ne_aux w0 q.length hi, hn]

/-- The midpoint test keeps a point of the half-open cell of `q` in the half-open cell of the chosen child. -/
private theorem mem_cell_cons_aux {d : ℕ} [NeZero d] (xlo w0 X : Fin d → ℝ) (q : List Bool)
    (hq : X ∈ Aspect.cell xlo w0 q) :
    X ∈ Aspect.cell xlo w0 (decide (Locate.mid xlo w0 q ≤ X (Aspect.splitAxis w0 q.length)) :: q) := by
  have hq' : ∀ i : Fin d, (Aspect.box xlo w0 q).1 i ≤ X i ∧
      X i < (Aspect.box xlo w0 q).1 i + (Aspect.box xlo w0 q).2 i := hq
  have hmid : Locate.mid xlo w0 q = (Aspect.box xlo w0 q).1 (Aspect.splitAxis w0 q.length) +
      Aspect.widths w0 q.length (Aspect.splitAxis w0 q.length) / 2 := rfl
  show ∀ i : Fin d,
    (Aspect.box xlo w0 (decide (Locate.mid xlo w0 q ≤ X (Aspect.splitAxis w0 q.length)) :: q)).1 i ≤ X i ∧
    X i < (Aspect.box xlo w0 (decide (Locate.mid xlo w0 q ≤ X (Aspect.splitAxis w0 q.length)) :: q)).1 i +
      (Aspect.box xlo w0 (decide (Locate.mid xlo w0 q ≤ X (Aspect.splitAxis w0 q.length)) :: q)).2 i
  intro i
  by_cases hi : i = Aspect.splitAxis w0 q.length
  · rw [hi, box_fst_axis_aux, box_snd_axis_aux, box_snd_aux]
    have h1 := hq' (Aspect.splitAxis w0 q.length)
    rw [box_snd_aux] at h1
    by_cases hm : Locate.mid xlo w0 q ≤ X (Aspect.splitAxis w0 q.length)
    · rw [decide_eq_true hm, if_pos rfl]
      rw [hmid] at hm
      constructor <;> linarith [h1.1, h1.2]
    · rw [decide_eq_false hm, if_neg (show ¬ (false = true) by decide)]
      rw [hmid] at hm
      have hm' := not_le.mp hm
      constructor <;> linarith [h1.1, h1.2]
  · rw [box_fst_ne_aux xlo w0 _ q hi, box_snd_ne_aux xlo w0 _ q hi]
    exact hq' i

/-! ### `cellBox` as a fold over the label (C = F) -/

private theorem cellUpd_snd_aux (j : ℕ) (r : Bool) : ∀ (i : ℕ) (cs : List Dyadic) (ks : List ℤ),
    cs.length = ks.length → (cellUpdFrom j r i (List.zip cs ks)).map Prod.snd = lowerAt j i ks
  | _, [], [], _ => rfl
  | _, [], _ :: _, h => absurd h (Nat.succ_ne_zero _).symm
  | _, _ :: _, [], h => absurd h (Nat.succ_ne_zero _)
  | i, c :: cs, k :: ks, h => by
    have hl : cs.length = ks.length := by simp only [List.length_cons] at h; omega
    show (cellUpd j r i (c, k)).2 :: (cellUpdFrom j r (i + 1) (List.zip cs ks)).map Prod.snd =
      (if i = j then k - 1 else k) :: lowerAt j (i + 1) ks
    rw [cellUpd_snd_aux j r (i + 1) cs ks hl]
    congr 1
    unfold cellUpd
    split_ifs <;> rfl

private theorem cellUpd_length_aux (j : ℕ) (r : Bool) : ∀ (i : ℕ) (cs : List Dyadic) (ks : List ℤ),
    cs.length = ks.length → ((cellUpdFrom j r i (List.zip cs ks)).map Prod.fst).length = cs.length
  | _, [], [], _ => rfl
  | _, [], _ :: _, h => absurd h (Nat.succ_ne_zero _).symm
  | _, _ :: _, [], h => absurd h (Nat.succ_ne_zero _)
  | i, c :: cs, k :: ks, h => by
    have hl : cs.length = ks.length := by simp only [List.length_cons] at h; omega
    show ((cellUpdFrom j r (i + 1) (List.zip cs ks)).map Prod.fst).length + 1 = cs.length + 1
    rw [cellUpd_length_aux j r (i + 1) cs ks hl]

private theorem cellUpd_fst_getD_aux (j : ℕ) (r : Bool) : ∀ (i : ℕ) (cs : List Dyadic) (ks : List ℤ) (t : ℕ),
    cs.length = ks.length → t < cs.length →
    ((cellUpdFrom j r i (List.zip cs ks)).map Prod.fst).getD t (Dyadic.mk 0 0) =
      if i + t = j then (if r then addD (cs.getD t (Dyadic.mk 0 0)) (pow2D (ks.getD t 0 - 1))
        else cs.getD t (Dyadic.mk 0 0)) else cs.getD t (Dyadic.mk 0 0)
  | _, [], _, t, _, ht => absurd ht (Nat.not_lt_zero t)
  | _, _ :: _, [], _, h, _ => absurd h (Nat.succ_ne_zero _)
  | i, c :: cs, k :: ks, 0, _, _ => by
    show ((cellUpd j r i (c, k)).1 :: (cellUpdFrom j r (i + 1) (List.zip cs ks)).map Prod.fst).getD 0
      (Dyadic.mk 0 0) = _
    rw [getD_cons_zero_aux, getD_cons_zero_aux, getD_cons_zero_aux, Nat.add_zero]
    unfold cellUpd
    split_ifs <;> rfl
  | i, c :: cs, k :: ks, t + 1, h, ht => by
    have hl : cs.length = ks.length := by simp only [List.length_cons] at h; omega
    show ((cellUpd j r i (c, k)).1 :: (cellUpdFrom j r (i + 1) (List.zip cs ks)).map Prod.fst).getD (t + 1)
      (Dyadic.mk 0 0) = _
    rw [getD_cons_succ_aux, getD_cons_succ_aux, getD_cons_succ_aux,
      cellUpd_fst_getD_aux j r (i + 1) cs ks t hl (by simp only [List.length_cons] at ht; omega),
      show i + 1 + t = i + (t + 1) by omega]

/-- The fold of `cellBox` over the label `q` (deepest turn first), its turns read from the root. -/
private def cellFold (cs : List Dyadic) (ks : List ℤ) (q : List Bool) : List Dyadic × List ℤ :=
  (List.zip ((List.range q.length).map (axisAt ks)) q.reverse).foldl cellStep (cs, ks)

private theorem cellStep_eq_aux (st : List Dyadic × List ℤ) (j : ℕ) (r : Bool) :
    cellStep st (j, r) = ((cellUpdFrom j r 0 (List.zip st.1 st.2)).map Prod.fst,
      (cellUpdFrom j r 0 (List.zip st.1 st.2)).map Prod.snd) := rfl

private theorem cellFold_cons_aux (cs : List Dyadic) (ks : List ℤ) (b : Bool) (q : List Bool) :
    cellFold cs ks (b :: q) = cellStep (cellFold cs ks q) (axisAt ks q.length, b) := by
  have hl : ((List.range q.length).map (axisAt ks)).length = q.reverse.length := by
    rw [List.length_map, List.length_range, List.length_reverse]
  unfold cellFold
  rw [List.length_cons, List.range_succ, List.map_append, List.map_cons, List.map_nil, List.reverse_cons,
    zip_snoc_aux (axisAt ks q.length) b ((List.range q.length).map (axisAt ks)) q.reverse hl,
    List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- The fold's state after the label `q`: the exponents after `|q|` cuts, and corners that read in `ℝ` as Aspect's. -/
private theorem cellFold_spec_aux {d : ℕ} [NeZero d] (cs : List Dyadic) (ks : List ℤ) (hc : cs.length = d)
    (he : ks.length = d) (xlo w0 : Fin d → ℝ)
    (hx : ∀ i : Fin d, xlo i = ((dyadicToRat (cs.getD (i : ℕ) (Dyadic.mk 0 0)) : ℚ) : ℝ))
    (hw : ∀ i : Fin d, w0 i = (2 : ℝ) ^ ks.getD (i : ℕ) 0) : ∀ q : List Bool,
    (cellFold cs ks q).2 = expsAt ks q.length ∧ (cellFold cs ks q).1.length = d ∧
      ∀ i : Fin d, ((dyadicToRat ((cellFold cs ks q).1.getD (i : ℕ) (Dyadic.mk 0 0)) : ℚ) : ℝ) =
        (Aspect.box xlo w0 q).1 i
  | [] => ⟨rfl, hc, fun i => (hx i).symm⟩
  | b :: q => by
    obtain ⟨h2, h1, hbox⟩ := cellFold_spec_aux cs ks hc he xlo w0 hx hw q
    have hlen2 : (cellFold cs ks q).2.length = d := by rw [h2, expsAt_length_aux, he]
    have hl12 : (cellFold cs ks q).1.length = (cellFold cs ks q).2.length := by rw [h1, hlen2]
    have hj : ((Aspect.splitAxis w0 q.length : Fin d) : ℕ) = axisAt ks q.length :=
      splitAxis_val_aux ks he w0 hw q.length
    rw [cellFold_cons_aux, cellStep_eq_aux]
    refine ⟨?_, ?_, ?_⟩
    · show (cellUpdFrom (axisAt ks q.length) b 0 (List.zip (cellFold cs ks q).1 (cellFold cs ks q).2)).map
        Prod.snd = expsAt ks (q.length + 1)
      rw [cellUpd_snd_aux _ b 0 _ _ hl12, h2]
      all_goals rfl
    · show ((cellUpdFrom (axisAt ks q.length) b 0 (List.zip (cellFold cs ks q).1 (cellFold cs ks q).2)).map
        Prod.fst).length = d
      rw [cellUpd_length_aux _ b 0 _ _ hl12, h1]
    · intro i
      have hi1 : (i : ℕ) < (cellFold cs ks q).1.length := by rw [h1]; exact i.isLt
      show ((dyadicToRat (((cellUpdFrom (axisAt ks q.length) b 0
          (List.zip (cellFold cs ks q).1 (cellFold cs ks q).2)).map Prod.fst).getD (i : ℕ) (Dyadic.mk 0 0)) :
            ℚ) : ℝ) = _
      rw [cellUpd_fst_getD_aux _ b 0 _ _ _ hl12 hi1]
      by_cases hia : i = Aspect.splitAxis w0 q.length
      · have hc0 : 0 + (i : ℕ) = axisAt ks q.length := by
          have hi' : (i : ℕ) = (Aspect.splitAxis w0 q.length : ℕ) := congrArg Fin.val hia
          omega
        rw [if_pos hc0]
        have hb := hbox i
        rw [hia] at hb ⊢
        rw [box_fst_axis_aux, ← hb]
        cases b
        · simp
        · rw [if_pos rfl, if_pos rfl, dyadicToRat_addD_aux, dyadicToRat_pow2D_aux,
            widths_eq_aux ks he w0 hw q.length, ← h2]
          push_cast
          rw [zpow_sub_one₀ (by norm_num : (2 : ℝ) ≠ 0), div_eq_mul_inv]
      · have hc0 : ¬ (0 + (i : ℕ) = axisAt ks q.length) := by
          intro h
          apply hia
          apply Fin.ext
          rw [hj]
          omega
        rw [if_neg hc0, box_fst_ne_aux xlo w0 b q hia]
        exact hbox i

/-- `cellBox` is the fold over the decoded label. -/
private theorem cellBox_eq_fold_aux (rb : RootBox) (hne : rb.exponents ≠ []) (v : HeapCode) :
    cellBox rb v = RootBox.mk (cellFold rb.corners rb.exponents (Labels.dec v.val)).1
      (cellFold rb.corners rb.exponents (Labels.dec v.val)).2 := by
  have hd : codeDepth v = (Labels.dec v.val).length := codeDepth_mk_aux v.val
  have ht : codeTurns v = (Labels.dec v.val).reverse := codeTurns_mk_aux v.val
  show RootBox.mk ((List.zip (splitAxes rb (codeDepth v)) (codeTurns v)).foldl cellStep
        (rb.corners, rb.exponents)).1
      ((List.zip (splitAxes rb (codeDepth v)) (codeTurns v)).foldl cellStep (rb.corners, rb.exponents)).2 =
    RootBox.mk ((List.zip ((List.range (Labels.dec v.val).length).map (axisAt rb.exponents))
        (Labels.dec v.val).reverse).foldl cellStep (rb.corners, rb.exponents)).1
      ((List.zip ((List.range (Labels.dec v.val).length).map (axisAt rb.exponents))
        (Labels.dec v.val).reverse).foldl cellStep (rb.corners, rb.exponents)).2
  rw [hd, ht, splitAxes_eq_aux rb hne]

/-- **C = F: `cellBox` is Aspect's `box`.** On a root box of `d ≥ 1` axes, the cell box of the heap code `v`, read in
`ℝ`, is Aspect's box of the label `Labels.dec v` (the `enc` bridge): the same corner and the same width on every axis. -/
theorem cellBox_eq_box {d : ℕ} [NeZero d] (rb : RootBox) (hc : rb.corners.length = d)
    (he : rb.exponents.length = d) (v : HeapCode) (i : Fin d) :
    ((dyadicToRat ((cellBox rb v).corners.getD (i : ℕ) (Dyadic.mk 0 0)) : ℚ) : ℝ) =
        (Aspect.box (fun i : Fin d => ((dyadicToRat (rb.corners.getD (i : ℕ) (Dyadic.mk 0 0)) : ℚ) : ℝ))
          (fun i : Fin d => (2 : ℝ) ^ rb.exponents.getD (i : ℕ) 0) (Labels.dec v.val)).1 i ∧
      (2 : ℝ) ^ (cellBox rb v).exponents.getD (i : ℕ) 0 =
        (Aspect.box (fun i : Fin d => ((dyadicToRat (rb.corners.getD (i : ℕ) (Dyadic.mk 0 0)) : ℚ) : ℝ))
          (fun i : Fin d => (2 : ℝ) ^ rb.exponents.getD (i : ℕ) 0) (Labels.dec v.val)).2 i := by
  have hne : rb.exponents ≠ [] := by
    intro h
    rw [h] at he
    exact NeZero.ne d he.symm
  obtain ⟨h2, -, hbox⟩ := cellFold_spec_aux rb.corners rb.exponents hc he
    (fun i : Fin d => ((dyadicToRat (rb.corners.getD (i : ℕ) (Dyadic.mk 0 0)) : ℚ) : ℝ))
    (fun i : Fin d => (2 : ℝ) ^ rb.exponents.getD (i : ℕ) 0) (fun _ => rfl) (fun _ => rfl) (Labels.dec v.val)
  rw [cellBox_eq_fold_aux rb hne v]
  refine ⟨hbox i, ?_⟩
  show (2 : ℝ) ^ (cellFold rb.corners rb.exponents (Labels.dec v.val)).2.getD (i : ℕ) 0 = _
  rw [h2, box_snd_aux, widths_eq_aux rb.exponents he (fun i : Fin d => (2 : ℝ) ^ rb.exponents.getD (i : ℕ) 0)
    (fun _ => rfl)]

/-! ### Dfn-RootBoxC: the cube `C_K` and its round-robin cuts -/

private theorem rootBoxC_shape_aux {pts : List (List Dyadic)} {K : ℤ} {ck : RootBox}
    (hC : rootBoxC pts = Except.ok (K, ck)) :
    0 ≤ K ∧ ck.corners.length = ck.exponents.length ∧ ck.exponents ≠ [] ∧
      (∀ i < ck.exponents.length, ck.corners.getD i (Dyadic.mk 0 0) = negD (pow2D K)) ∧
      (∀ i < ck.exponents.length, ck.exponents.getD i 0 = K + 1) := by
  cases pts with
  | nil =>
    change Except.error NumRefusal.NoPoints = Except.ok (K, ck) at hC
    cases hC
  | cons p0 rest =>
    simp only [rootBoxC] at hC
    split at hC
    · cases hC
    · next h1 =>
      split at hC
      · cases hC
      · obtain ⟨rb, hmk, hpure⟩ := except_bind_ok_aux hC
        have h3 := Except.ok.inj hpure
        obtain ⟨hK, hrb⟩ := Prod.mk.inj h3
        obtain ⟨hrbeq, hne, hlen⟩ := mkRootBox_ok_aux hmk
        subst hK
        subst hrb
        subst hrbeq
        refine ⟨by omega, hlen, ?_, fun i hi => ?_, fun i hi => ?_⟩
        · intro h0
          cases p0 with
          | nil => exact h1 rfl
          | cons a l => simp at h0
        · exact getD_map_const_aux _ _ p0 i (by simpa using hi)
        · exact getD_map_const_aux _ _ p0 i (by simpa using hi)

/-- The claim at depth `d h + r` of the cube's scheme: every exponent is `c - h`, less one on the first `r` axes. -/
private def CubeClaim (ks : List ℤ) (c : ℤ) (d h r : ℕ) : Prop :=
  ∀ i < d, (expsAt ks (d * h + r)).getD i 0 = c - (h : ℤ) - (if i < r then 1 else 0)

/-- On exponents `c - h`, less one on the first `r < d` axes, the next cut is axis `r`. -/
private theorem cube_step_aux (E : List ℤ) (c : ℤ) (h r d : ℕ) (hlen : E.length = d) (hr : r < d)
    (hE : ∀ i < d, E.getD i 0 = c - (h : ℤ) - (if i < r then 1 else 0)) :
    (widest E).getD 0 = r ∧
      ∀ i < d, (lowerAt r 0 E).getD i 0 = c - (h : ℤ) - (if i < r + 1 then 1 else 0) := by
  have hne : E ≠ [] := by
    intro hE0
    rw [hE0] at hlen
    simp only [List.length_nil] at hlen
    omega
  obtain ⟨j, hw, hj, hmax, hfirst⟩ := widest_spec_aux E hne
  have hjr : j = r := by
    have h1 := hmax r (by omega)
    have h2 := hE r hr
    have h3 := hE j (by omega)
    by_cases hgt : r < j
    · have h4 := hfirst r hgt
      split_ifs at h2 h3 <;> omega
    · split_ifs at h2 h3 <;> omega
  refine ⟨by rw [hw, Option.getD_some, hjr], fun i hi => ?_⟩
  rw [lowerAt_getD_aux r 0 E i (by omega), hE i hi]
  split_ifs <;> omega

private theorem cube_inner_aux (ks : List ℤ) (c : ℤ) (d : ℕ) (hks : ks.length = d) (h r : ℕ) (hr : r + 1 < d)
    (hC : CubeClaim ks c d h r) : CubeClaim ks c d h (r + 1) := by
  have hlen : (expsAt ks (d * h + r)).length = d := by rw [expsAt_length_aux, hks]
  obtain ⟨hax, hlow⟩ := cube_step_aux (expsAt ks (d * h + r)) c h r d hlen (by omega) hC
  intro i hi
  show (lowerAt ((widest (expsAt ks (d * h + r))).getD 0) 0 (expsAt ks (d * h + r))).getD i 0 = _
  rw [hax, hlow i hi]

private theorem cube_outer_aux (ks : List ℤ) (c : ℤ) (d : ℕ) (hd : 0 < d) (hks : ks.length = d) (h : ℕ)
    (hC : CubeClaim ks c d h (d - 1)) : CubeClaim ks c d (h + 1) 0 := by
  have hlen : (expsAt ks (d * h + (d - 1))).length = d := by rw [expsAt_length_aux, hks]
  obtain ⟨hax, hlow⟩ := cube_step_aux (expsAt ks (d * h + (d - 1))) c h (d - 1) d hlen (by omega) hC
  intro i hi
  have hidx : d * (h + 1) + 0 = (d * h + (d - 1)) + 1 := by
    rw [mul_add_one]
    omega
  rw [hidx]
  show (lowerAt ((widest (expsAt ks (d * h + (d - 1)))).getD 0) 0 (expsAt ks (d * h + (d - 1)))).getD i 0 = _
  rw [hax, hlow i hi]
  split_ifs <;> omega

private theorem cube_exps_aux (ks : List ℤ) (c : ℤ) (d : ℕ) (hd : 0 < d) (hks : ks.length = d)
    (hc : ∀ i < d, ks.getD i 0 = c) : ∀ (h r : ℕ), r < d → CubeClaim ks c d h r := by
  have base : CubeClaim ks c d 0 0 := by
    intro i hi
    show ks.getD i 0 = _
    rw [hc i hi]
    simp
  have inner : ∀ h, CubeClaim ks c d h 0 → ∀ r, r < d → CubeClaim ks c d h r := by
    intro h h0 r
    induction r with
    | zero => intro _; exact h0
    | succ r ihr =>
      intro hr
      exact cube_inner_aux ks c d hks h r hr (ihr (by omega))
  intro h
  induction h with
  | zero => exact inner 0 base
  | succ h ih => exact inner (h + 1) (cube_outer_aux ks c d hd hks h (ih (d - 1) (by omega)))

/-- **Lem-RootBoxC (ii), the cells**: for `h ≥ 1` and `0 ≤ r < d`, a cell of depth `d h + r` of the scheme on `C_K` has
on axis `i` the side `2^(K + 1 - h)`, halved once more on the first `r` axes, and a corner that is an integer multiple of
that side. One direction only: each cell is such a cube; the converse is left out (the Statements' header). -/
theorem lem_rootBoxC_ii_cells {pts : List (List Dyadic)} {K : ℤ} {ck : RootBox}
    (hC : rootBoxC pts = Except.ok (K, ck)) {v : HeapCode} (hv : v.Valid) {h r : ℕ} (hh : 1 ≤ h)
    (hr : r < ck.exponents.length) (hn : codeDepth v = ck.exponents.length * h + r) :
    ∀ i < ck.exponents.length, ∃ (a : Dyadic) (c : ℤ),
      (cellBox ck v).corners[i]? = some a ∧
      (cellBox ck v).exponents[i]? = some (K + 1 - (h : ℤ) - (if i < r then 1 else 0)) ∧
      dyadicToRat a = (c : ℚ) * (2 : ℚ) ^ (K + 1 - (h : ℤ) - (if i < r then 1 else 0)) := by
  obtain ⟨-, hlen, hne, hcs, hks⟩ := rootBoxC_shape_aux hC
  intro i hi
  have hd : 0 < ck.exponents.length := by omega
  haveI : NeZero ck.exponents.length := ⟨by omega⟩
  obtain ⟨xlo, hxdef⟩ : ∃ f : Fin ck.exponents.length → ℝ,
      f = fun j : Fin ck.exponents.length => ((dyadicToRat (ck.corners.getD (j : ℕ) (Dyadic.mk 0 0)) : ℚ) : ℝ) :=
    ⟨_, rfl⟩
  obtain ⟨w0, hwdef⟩ : ∃ f : Fin ck.exponents.length → ℝ,
      f = fun j : Fin ck.exponents.length => (2 : ℝ) ^ ck.exponents.getD (j : ℕ) 0 := ⟨_, rfl⟩
  have hx : ∀ j : Fin ck.exponents.length, xlo j = ((dyadicToRat (ck.corners.getD (j : ℕ) (Dyadic.mk 0 0)) : ℚ) : ℝ) := by
    intro j
    rw [hxdef]
  have hw : ∀ j : Fin ck.exponents.length, w0 j = (2 : ℝ) ^ ck.exponents.getD (j : ℕ) 0 := by
    intro j
    rw [hwdef]
  obtain ⟨h2, h1, hbox⟩ := cellFold_spec_aux ck.corners ck.exponents hlen rfl xlo w0 hx hw (Labels.dec v.val)
  have hdepth : (Labels.dec v.val).length = ck.exponents.length * h + r := by
    rw [← codeDepth_mk_aux]
    exact hn
  have hexp : (cellFold ck.corners ck.exponents (Labels.dec v.val)).2.getD i 0 =
      K + 1 - (h : ℤ) - (if i < r then 1 else 0) := by
    rw [h2, hdepth]
    exact cube_exps_aux ck.exponents (K + 1) ck.exponents.length hd rfl hks h r hr i hi
  obtain ⟨e, he⟩ : ∃ e : ℤ, e = K + 1 - (h : ℤ) - (if i < r then 1 else 0) := ⟨_, rfl⟩
  have heK : e ≤ K := by
    rw [he]
    split_ifs <;> omega
  obtain ⟨m, hm⟩ := box_fst_int_aux xlo w0 (Labels.dec v.val) ⟨i, hi⟩
  have hW : Aspect.widths w0 (Labels.dec v.val).length ⟨i, hi⟩ = (2 : ℝ) ^ e := by
    rw [widths_eq_aux ck.exponents rfl w0 hw]
    show (2 : ℝ) ^ (expsAt ck.exponents (Labels.dec v.val).length).getD i 0 = _
    rw [← h2, hexp, he]
  have hxlo : xlo ⟨i, hi⟩ = -(2 : ℝ) ^ K := by
    rw [hx]
    show ((dyadicToRat (ck.corners.getD i (Dyadic.mk 0 0)) : ℚ) : ℝ) = _
    rw [hcs i hi, dyadicToRat_negD_aux, dyadicToRat_pow2D_aux]
    first
    | (push_cast; ring)
    | push_cast
  have hreal : ((dyadicToRat ((cellFold ck.corners ck.exponents (Labels.dec v.val)).1.getD i
      (Dyadic.mk 0 0)) : ℚ) : ℝ) = -(2 : ℝ) ^ K + (m : ℝ) * (2 : ℝ) ^ e := by
    have hb := hbox ⟨i, hi⟩
    rw [hm, hW, hxlo] at hb
    exact hb
  have hq : dyadicToRat ((cellFold ck.corners ck.exponents (Labels.dec v.val)).1.getD i (Dyadic.mk 0 0)) =
      -(2 : ℚ) ^ K + (m : ℚ) * (2 : ℚ) ^ e := by
    have h' : ((-(2 : ℚ) ^ K + (m : ℚ) * (2 : ℚ) ^ e : ℚ) : ℝ) = -(2 : ℝ) ^ K + (m : ℝ) * (2 : ℝ) ^ e := by
      first
      | rw [Rat.cast_add, Rat.cast_neg, Rat.cast_mul, cast_two_zpow_aux, cast_two_zpow_aux, Rat.cast_intCast]
      | (push_cast; ring)
    exact Rat.cast_injective (hreal.trans h'.symm)
  rw [cellBox_eq_fold_aux ck hne v]
  refine ⟨(cellFold ck.corners ck.exponents (Labels.dec v.val)).1.getD i (Dyadic.mk 0 0),
    m - 2 ^ (K - e).toNat, ?_, ?_, ?_⟩
  · exact getElem?_eq_some_getD_aux (Dyadic.mk 0 0) (cellFold ck.corners ck.exponents (Labels.dec v.val)).1 i
      (by rw [h1]; exact hi)
  · rw [← hexp]
    exact getElem?_eq_some_getD_aux (0 : ℤ) (cellFold ck.corners ck.exponents (Labels.dec v.val)).2 i
      (by rw [h2, expsAt_length_aux]; exact hi)
  · rw [← he]
    show dyadicToRat ((cellFold ck.corners ck.exponents (Labels.dec v.val)).1.getD i (Dyadic.mk 0 0)) = _
    rw [hq, ← two_zpow_toNat_aux heK]
    push_cast
    ring

/-! ### `labelAt` and Locate's midpoint descent (C = F) -/

/-- The turn that Locate's descent takes at depth `t`. -/
private noncomputable def locBit {d : ℕ} [NeZero d] (xlo w0 X : Fin d → ℝ) (t : ℕ) : Bool :=
  decide (Locate.mid xlo w0 (Locate.locate xlo w0 X t) ≤ X (Aspect.splitAxis w0 (Locate.locate xlo w0 X t).length))

private theorem locate_length_aux {d : ℕ} [NeZero d] (xlo w0 X : Fin d → ℝ) :
    ∀ t, (Locate.locate xlo w0 X t).length = t
  | 0 => rfl
  | t + 1 => by
    show (locBit xlo w0 X t :: Locate.locate xlo w0 X t).length = t + 1
    rw [List.length_cons, locate_length_aux xlo w0 X t]

private theorem mem_cell_locate_aux {d : ℕ} [NeZero d] (xlo w0 X : Fin d → ℝ) (hX : X ∈ Aspect.cell xlo w0 []) :
    ∀ t, X ∈ Aspect.cell xlo w0 (Locate.locate xlo w0 X t)
  | 0 => hX
  | t + 1 => mem_cell_cons_aux xlo w0 X (Locate.locate xlo w0 X t) (mem_cell_locate_aux xlo w0 X hX t)

private theorem locate_reverse_aux {d : ℕ} [NeZero d] (xlo w0 X : Fin d → ℝ) :
    ∀ D, ((List.range D).map (locBit xlo w0 X)).reverse = Locate.locate xlo w0 X D
  | 0 => rfl
  | D + 1 => by
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.reverse_append, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.singleton_append, locate_reverse_aux xlo w0 X D]
    all_goals rfl

/-- `labelAt`'s fold of the bits is Labels' encoding of the reversed turns. -/
private theorem foldl_bits_aux {d : ℕ} [NeZero d] (xlo w0 X : Fin d → ℝ) :
    ∀ (l : List ℕ) (p : Labels.Label),
      List.foldl (fun (u c : ℕ) => 2 * u + c) (Labels.enc p) (l.map fun t => Labels.bit (locBit xlo w0 X t)) =
        Labels.enc ((l.map (locBit xlo w0 X)).reverse ++ p)
  | [], _ => rfl
  | a :: l, p => by
    show List.foldl (fun (u c : ℕ) => 2 * u + c) (Labels.enc (locBit xlo w0 X a :: p))
      (l.map fun t => Labels.bit (locBit xlo w0 X t)) = _
    rw [foldl_bits_aux xlo w0 X l (locBit xlo w0 X a :: p), List.map_cons, List.reverse_cons, List.append_assoc,
      List.singleton_append]

private theorem countAxis_append_aux (j : ℕ) : ∀ (l₁ l₂ : List ℕ),
    countAxis j (l₁ ++ l₂) = countAxis j l₁ + countAxis j l₂
  | [], l₂ => by
    show countAxis j l₂ = 0 + countAxis j l₂
    omega
  | a :: l₁, l₂ => by
    show (if a = j then 1 else 0) + countAxis j (l₁ ++ l₂) =
      ((if a = j then 1 else 0) + countAxis j l₁) + countAxis j l₂
    rw [countAxis_append_aux j l₁ l₂]
    omega

private theorem countAxis_reverse_aux (j : ℕ) : ∀ l : List ℕ, countAxis j l.reverse = countAxis j l
  | [] => rfl
  | a :: l => by
    rw [List.reverse_cons, countAxis_append_aux, countAxis_reverse_aux j l]
    show countAxis j l + ((if a = j then 1 else 0) + 0) = (if a = j then 1 else 0) + countAxis j l
    omega

private theorem runningCountsGo_length_aux : ∀ (seen l : List ℕ), (runningCountsGo seen l).length = l.length
  | _, [] => rfl
  | seen, j :: js => by
    show (runningCountsGo (j :: seen) js).length + 1 = js.length + 1
    rw [runningCountsGo_length_aux (j :: seen) js]

private theorem runningCountsGo_snoc_aux : ∀ (seen l : List ℕ) (a : ℕ),
    runningCountsGo seen (l ++ [a]) = runningCountsGo seen l ++ [countAxis a (l.reverse ++ seen) + 1]
  | seen, [], a => rfl
  | seen, b :: l, a => by
    show (countAxis b seen + 1) :: runningCountsGo (b :: seen) (l ++ [a]) =
      ((countAxis b seen + 1) :: runningCountsGo (b :: seen) l) ++ [countAxis a ((b :: l).reverse ++ seen) + 1]
    rw [runningCountsGo_snoc_aux (b :: seen) l a, List.cons_append, List.reverse_cons, List.append_assoc,
      List.singleton_append]

/-- The pairs `(axis, its running count)` that `labelAt` reads, position by position. -/
private theorem zip_counts_aux (f : ℕ → ℕ) : ∀ D : ℕ,
    List.zip ((List.range D).map f) (runningCounts ((List.range D).map f)) =
      (List.range D).map (fun t => (f t, countAxis (f t) ((List.range t).map f) + 1))
  | 0 => rfl
  | D + 1 => by
    have hl : ((List.range D).map f).length = (runningCounts ((List.range D).map f)).length := by
      show _ = (runningCountsGo [] ((List.range D).map f)).length
      rw [runningCountsGo_length_aux]
    have hrc : runningCounts ((List.range D).map f ++ [f D]) =
        runningCounts ((List.range D).map f) ++ [countAxis (f D) ((List.range D).map f) + 1] := by
      show runningCountsGo [] ((List.range D).map f ++ [f D]) = runningCountsGo [] ((List.range D).map f) ++ _
      rw [runningCountsGo_snoc_aux, List.append_nil, countAxis_reverse_aux]
    simp only [List.range_succ, List.map_append, List.map_cons, List.map_nil]
    rw [hrc, zip_snoc_aux _ _ _ _ hl, zip_counts_aux f D]

private theorem bitsAt_map_aux (rb : RootBox) (x : List Dyadic) (H : ℕ → ℕ × ℕ) (G : ℕ → ℕ) :
    ∀ l : List ℕ, (∀ t ∈ l, bitAt rb x (H t) = Except.ok (G t)) → bitsAt rb x (l.map H) = Except.ok (l.map G)
  | [], _ => rfl
  | t :: l, h => by
    have hb := h t (by simp)
    have ih := bitsAt_map_aux rb x H G l (fun s hs => h s (by simp [hs]))
    show (bitAt rb x (H t) >>= fun b => bitsAt rb x (l.map H) >>= fun bs => pure (b :: bs)) =
      Except.ok (G t :: l.map G)
    rw [hb, ih]
    all_goals rfl

/-- The parity of a cell index is the midpoint test: on an axis cut `c` times, with the box `[L, L + W)` of corner
`L = xl + n W` and `W 2^(c - k) = 2`, the last bit of `⌊(x - xl) 2^(c - k)⌋` is `1` exactly when `L + W / 2 ≤ x`. -/
private theorem floor_parity_aux (r : ℚ) (L W xl Xs P : ℝ) (n : ℤ) (hu : ((r : ℚ) : ℝ) = (Xs - xl) * P)
    (hP : 0 < P) (hWP : W * P = 2) (hL : L = xl + (n : ℝ) * W) (h1 : L ≤ Xs) (h2 : Xs < L + W) :
    (⌊r⌋ % 2).toNat = Labels.bit (decide (L + W / 2 ≤ Xs)) := by
  have hA1 : (n : ℝ) * W ≤ Xs - xl := by linarith
  have hA2 : Xs - xl < ((n : ℝ) + 1) * W := by linarith
  have hu1 := mul_le_mul_of_nonneg_right hA1 hP.le
  have hu2 := mul_lt_mul_of_pos_right hA2 hP
  have he1 : (n : ℝ) * W * P = 2 * n := by rw [mul_assoc, hWP]; ring
  have he2 : ((n : ℝ) + 1) * W * P = 2 * n + 2 := by rw [mul_assoc, hWP]; ring
  have he3 : ((n : ℝ) + 1 / 2) * W * P = 2 * n + 1 := by rw [mul_assoc, hWP]; ring
  have hfc : ⌊((r : ℚ) : ℝ)⌋ = ⌊r⌋ := Rat.floor_cast r
  by_cases hm : L + W / 2 ≤ Xs
  · have hA3 : ((n : ℝ) + 1 / 2) * W ≤ Xs - xl := by linarith
    have hu3 := mul_le_mul_of_nonneg_right hA3 hP.le
    have hfl : ⌊r⌋ = 2 * n + 1 := by
      rw [← hfc, hu, Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    rw [hfl, decide_eq_true hm, show (2 * n + 1) % 2 = 1 by omega]
    all_goals rfl
  · have hA3 : Xs - xl < ((n : ℝ) + 1 / 2) * W := by linarith [not_le.mp hm]
    have hu3 := mul_lt_mul_of_pos_right hA3 hP
    have hfl : ⌊r⌋ = 2 * n := by
      rw [← hfc, hu, Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    rw [hfl, decide_eq_false hm, show (2 * n) % 2 = 0 by omega]
    all_goals rfl

/-- At depth `t`, `labelAt`'s bit (the last bit of the cell index of axis `ι_t` after its `c`-th cut) is the turn of
Locate's midpoint descent. -/
private theorem bit_step_aux {d : ℕ} [NeZero d] {rb : RootBox} (hc : rb.corners.length = d)
    (he : rb.exponents.length = d) {x : List Dyadic} (hxd : x.length = d)
    (hall : ∀ i < rb.corners.length, dyadicToRat (rb.corners.getD i (Dyadic.mk 0 0)) ≤
        dyadicToRat (x.getD i (Dyadic.mk 0 0)) ∧ dyadicToRat (x.getD i (Dyadic.mk 0 0)) <
        dyadicToRat (rb.corners.getD i (Dyadic.mk 0 0)) + (2 : ℚ) ^ rb.exponents.getD i 0)
    (xlo w0 X : Fin d → ℝ)
    (hx : ∀ i : Fin d, xlo i = ((dyadicToRat (rb.corners.getD (i : ℕ) (Dyadic.mk 0 0)) : ℚ) : ℝ))
    (hw : ∀ i : Fin d, w0 i = (2 : ℝ) ^ rb.exponents.getD (i : ℕ) 0)
    (hX : ∀ i : Fin d, X i = ((dyadicToRat (x.getD (i : ℕ) (Dyadic.mk 0 0)) : ℚ) : ℝ))
    (hcell : X ∈ Aspect.cell xlo w0 []) (t : ℕ) :
    bitAt rb x (axisAt rb.exponents t,
        countAxis (axisAt rb.exponents t) ((List.range t).map (axisAt rb.exponents)) + 1) =
      Except.ok (Labels.bit (locBit xlo w0 X t)) := by
  obtain ⟨s, hs⟩ : ∃ s : Fin d, s = Aspect.splitAxis w0 t := ⟨_, rfl⟩
  have hsJ : (s : ℕ) = axisAt rb.exponents t := by
    rw [hs]
    exact splitAxis_val_aux rb.exponents he w0 hw t
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = countAxis (s : ℕ) ((List.range t).map (axisAt rb.exponents)) := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : List Bool, q = Locate.locate xlo w0 X t := ⟨_, rfl⟩
  have hqlen : q.length = t := by
    rw [hq]
    exact locate_length_aux xlo w0 X t
  have hqcell : ∀ i : Fin d, (Aspect.box xlo w0 q).1 i ≤ X i ∧
      X i < (Aspect.box xlo w0 q).1 i + (Aspect.box xlo w0 q).2 i := by
    rw [hq]
    exact mem_cell_locate_aux xlo w0 X hcell t
  have hbit : locBit xlo w0 X t = decide (Locate.mid xlo w0 q ≤ X s) := by
    rw [hq, hs]
    show decide (Locate.mid xlo w0 (Locate.locate xlo w0 X t) ≤
      X (Aspect.splitAxis w0 (Locate.locate xlo w0 X t).length)) = _
    rw [locate_length_aux]
  rw [← hsJ, ← hm, hbit]
  have hsd : (s : ℕ) < d := s.isLt
  have hcs := getElem?_eq_some_getD_aux (Dyadic.mk 0 0) rb.corners s (by rw [hc]; exact hsd)
  have hks := getElem?_eq_some_getD_aux (0 : ℤ) rb.exponents s (by rw [he]; exact hsd)
  have hxs := getElem?_eq_some_getD_aux (Dyadic.mk 0 0) x s (by rw [hxd]; exact hsd)
  obtain ⟨ha1, ha2⟩ := hall s (by rw [hc]; exact hsd)
  have hci := cellIndex_ok_aux (m + 1) ha1 ha2
  simp only [bitAt, hcs, hks, hxs, hci]
  first
  | refine congrArg Except.ok ?_
  | skip
  -- the ℝ picture at `q`
  have hWw : Aspect.widths w0 t s = (Aspect.box xlo w0 q).2 s := by
    rw [box_snd_aux, hqlen]
  have hW : (Aspect.box xlo w0 q).2 s = (2 : ℝ) ^ (rb.exponents.getD s 0 - (m : ℤ)) := by
    rw [← hWw, widths_eq_aux rb.exponents he w0 hw t s,
      expsAt_getD_aux rb.exponents t s (by rw [he]; exact hsd), ← hm]
  obtain ⟨n, hn⟩ := box_fst_int_aux xlo w0 q s
  rw [hqlen, hWw] at hn
  have hmid : Locate.mid xlo w0 q = (Aspect.box xlo w0 q).1 s + (Aspect.box xlo w0 q).2 s / 2 := by
    show (Aspect.box xlo w0 q).1 (Aspect.splitAxis w0 q.length) +
      Aspect.widths w0 q.length (Aspect.splitAxis w0 q.length) / 2 = _
    rw [hqlen, ← hs, hWw]
  have hP : (0 : ℝ) < (2 : ℝ) ^ (((m + 1 : ℕ) : ℤ) - rb.exponents.getD s 0) := zpow_pos (by norm_num) _
  have hWP : (Aspect.box xlo w0 q).2 s * (2 : ℝ) ^ (((m + 1 : ℕ) : ℤ) - rb.exponents.getD s 0) = 2 := by
    rw [hW, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      show rb.exponents.getD s 0 - (m : ℤ) + (((m + 1 : ℕ) : ℤ) - rb.exponents.getD s 0) = 1 by omega]
    exact zpow_one 2
  rw [hmid]
  exact floor_parity_aux _ ((Aspect.box xlo w0 q).1 s) ((Aspect.box xlo w0 q).2 s) (xlo s) (X s)
    ((2 : ℝ) ^ (((m + 1 : ℕ) : ℤ) - rb.exponents.getD s 0)) n
    (by
      rw [hX, hx]
      first
      | (push_cast; ring)
      | push_cast)
    hP hWP hn (hqcell s).1 (hqcell s).2

/-- On a point of the box, `labelAt` returns the encoding of Locate's label. -/
private theorem labelAt_ok_aux {d : ℕ} [NeZero d] {rb : RootBox} (hc : rb.corners.length = d)
    (he : rb.exponents.length = d) (D : ℕ) {x : List Dyadic} (hin : inRoot rb x = true)
    (xlo w0 X : Fin d → ℝ)
    (hx : ∀ i : Fin d, xlo i = ((dyadicToRat (rb.corners.getD (i : ℕ) (Dyadic.mk 0 0)) : ℚ) : ℝ))
    (hw : ∀ i : Fin d, w0 i = (2 : ℝ) ^ rb.exponents.getD (i : ℕ) 0)
    (hX : ∀ i : Fin d, X i = ((dyadicToRat (x.getD (i : ℕ) (Dyadic.mk 0 0)) : ℚ) : ℝ)) :
    labelAt rb D x = Except.ok (HeapCode.mk (Labels.enc (Locate.locate xlo w0 X D))) := by
  have hin' : (x.length == rb.corners.length && inAxes rb.corners rb.exponents x) = true := hin
  rw [Bool.and_eq_true, beq_iff_eq] at hin'
  obtain ⟨hxl, hax⟩ := hin'
  have hxd : x.length = d := by rw [hxl, hc]
  have hall := (inAxes_iff_aux rb.corners rb.exponents x (by rw [hc, he]) (by rw [hc, hxd])).1 hax
  have hcell : X ∈ Aspect.cell xlo w0 [] := by
    show ∀ i : Fin d, xlo i ≤ X i ∧ X i < xlo i + w0 i
    intro i
    obtain ⟨h1, h2⟩ := hall i (by rw [hc]; exact i.isLt)
    rw [hx, hX, hw]
    exact ⟨by exact_mod_cast h1, (cast_lt_add_aux _ _ _).mpr h2⟩
  have hne : rb.exponents ≠ [] := by
    intro h
    rw [h] at he
    exact NeZero.ne d he.symm
  have hbits : bitsAt rb x (List.zip (splitAxes rb D) (runningCounts (splitAxes rb D))) =
      Except.ok ((List.range D).map fun t => Labels.bit (locBit xlo w0 X t)) := by
    rw [splitAxes_eq_aux rb hne D, zip_counts_aux]
    exact bitsAt_map_aux rb x _ _ (List.range D)
      (fun t _ => bit_step_aux hc he hxd hall xlo w0 X hx hw hX hcell t)
  have hfold : List.foldl (fun (u c : ℕ) => 2 * u + c) 1
      ((List.range D).map fun t => Labels.bit (locBit xlo w0 X t)) =
      Labels.enc (Locate.locate xlo w0 X D) := by
    have h1 := foldl_bits_aux xlo w0 X (List.range D) []
    rw [List.append_nil, locate_reverse_aux] at h1
    exact h1
  have hnot : ¬ ((!inRoot rb x) = true) := by
    rw [hin]
    decide
  have hlen : ¬ (x.length ≠ rb.corners.length) := fun h => h hxl
  unfold labelAt
  rw [if_neg hlen, if_neg hnot]
  show (bitsAt rb x (List.zip (splitAxes rb D) (runningCounts (splitAxes rb D))) >>= fun bits =>
    pure (HeapCode.mk (bits.foldl (fun (u c : ℕ) => 2 * u + c) 1))) = _
  rw [hbits]
  show Except.ok (HeapCode.mk (List.foldl (fun (u c : ℕ) => 2 * u + c) 1
    ((List.range D).map fun t => Labels.bit (locBit xlo w0 X t)))) = _
  rw [hfold]

/-- **C = F: `labelAt` is Locate's `locate`** (About R: "no floating-point midpoint is computed"; Spec.hs "labelAt
equals the exact midpoint descent"): the heap code that `labelAt` reads from the integer cell indices is, through the
`enc` bridge, the label that Locate's midpoint descent gives the point read in `ℝ`. -/
theorem labelAt_eq_locate {d : ℕ} [NeZero d] {rb : RootBox} (hc : rb.corners.length = d)
    (he : rb.exponents.length = d) {D : ℕ} {x : List Dyadic} {v : HeapCode} (hl : labelAt rb D x = Except.ok v) :
    Labels.dec v.val =
      Locate.locate (fun i : Fin d => ((dyadicToRat (rb.corners.getD (i : ℕ) (Dyadic.mk 0 0)) : ℚ) : ℝ))
        (fun i : Fin d => (2 : ℝ) ^ rb.exponents.getD (i : ℕ) 0)
        (fun i : Fin d => ((dyadicToRat (x.getD (i : ℕ) (Dyadic.mk 0 0)) : ℚ) : ℝ)) D := by
  have hin : inRoot rb x = true := by
    cases hb : inRoot rb x with
    | false =>
      exfalso
      have hcnd : ((!inRoot rb x) = true) := by simp [hb]
      unfold labelAt at hl
      by_cases hlen : x.length ≠ rb.corners.length
      · rw [if_pos hlen] at hl
        cases hl
      · rw [if_neg hlen, if_pos hcnd] at hl
        cases hl
    | true => rfl
  have hok := labelAt_ok_aux hc he D hin
    (fun i : Fin d => ((dyadicToRat (rb.corners.getD (i : ℕ) (Dyadic.mk 0 0)) : ℚ) : ℝ))
    (fun i : Fin d => (2 : ℝ) ^ rb.exponents.getD (i : ℕ) 0)
    (fun i : Fin d => ((dyadicToRat (x.getD (i : ℕ) (Dyadic.mk 0 0)) : ℚ) : ℝ))
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  rw [hok] at hl
  have hv := Except.ok.inj hl
  rw [← hv]
  exact dec_enc_aux _

/-! ### The dyadic laws proved above, under their frozen public names -/

/-- `mkDyadic` keeps the value: `mkDyadic m k` is `m 2^k`. -/
theorem dyadicToRat_mkDyadic (m k : ℤ) : dyadicToRat (mkDyadic m k) = (m : ℚ) * (2 : ℚ) ^ k :=
  dyadicToRat_mkDyadic_aux m k

/-- **One canonical form**: `mkDyadic` returns a
canonical dyadic, `m` odd or `(m, k) = (0, 0)`. -/
theorem mkDyadic_canonical (m k : ℤ) : (mkDyadic m k).Canonical :=
  mkDyadicGo_canonical_aux m.natAbs m k (Nat.le_refl _)

/-- The value of `m 2^k` is `m 2^k`, with Mathlib's integer power. -/
theorem dyadicToRat_eq_zpow (d : Dyadic) : dyadicToRat d = (d.m : ℚ) * (2 : ℚ) ^ d.k := by
  obtain ⟨m, k⟩ := d
  exact dyadicToRat_mk_aux m k

/-- `pow2D e` is `2^e`. -/
theorem dyadicToRat_pow2D (e : ℤ) : dyadicToRat (pow2D e) = (2 : ℚ) ^ e :=
  dyadicToRat_pow2D_aux e

/-- `addD` is the rationals' addition (Spec.hs: "+ ... agree with exact rationals"). -/
theorem dyadicToRat_addD (a b : Dyadic) : dyadicToRat (addD a b) = dyadicToRat a + dyadicToRat b :=
  dyadicToRat_addD_aux a b

/-- `negD` is the rationals' negation. -/
theorem dyadicToRat_negD (a : Dyadic) : dyadicToRat (negD a) = -dyadicToRat a :=
  dyadicToRat_negD_aux a

/-- `subD` is the rationals' subtraction. -/
theorem dyadicToRat_subD (a b : Dyadic) : dyadicToRat (subD a b) = dyadicToRat a - dyadicToRat b :=
  dyadicToRat_subD_aux a b

/-- `mulPow2 x e` is `x 2^e`. -/
theorem dyadicToRat_mulPow2 (a : Dyadic) (e : ℤ) : dyadicToRat (mulPow2 a e) = dyadicToRat a * (2 : ℚ) ^ e :=
  dyadicToRat_mulPow2_aux a e

/-- `mulPow2` returns a canonical dyadic. -/
theorem mulPow2_canonical (a : Dyadic) (e : ℤ) : (mulPow2 a e).Canonical :=
  mulPow2_canonical_aux a e

/-- `floorD` is the floor of the value (Spec.hs: "floorD x == floor (q x)"). -/
theorem floorD_eq_floor (d : Dyadic) : floorD d = ⌊dyadicToRat d⌋ :=
  floorD_eq_floor_aux d

/-! ### Lem-CellIndex -/

/-- **Lem-CellIndex**, on any axis `[a, a + 2^k)` whose `a 2^(p - k)` is an integer `z`: for `x` in it and `p ≥ 1`
bisections, the index `i = floor((x - a) 2^(p - k))` lies in `{0, ..., 2^p - 1}` and equals the display
`(floor(x 2^(p - k)) - z) mod 2^p`; `cellIndex` computes the first, `cellIndexMod` the second, and they agree. The
display is `floor(x 2^(p - k)) - z = i` itself (`z` an integer), reduced modulo `2^p`, where `i` already lies. -/
theorem lem_cellIndex {a x : Dyadic} {k : ℤ} {p : ℕ} (hp : 1 ≤ p) {z : ℤ}
    (hz : dyadicToRat a * (2 : ℚ) ^ ((p : ℤ) - k) = (z : ℚ)) (hx : a ≤ x ∧ x < addD a (pow2D k)) :
    ∃ i : ℤ, cellIndex a k p x = Except.ok i ∧ cellIndexMod a k p x = Except.ok i ∧ 0 ≤ i ∧ i < 2 ^ p ∧
      i = ⌊(dyadicToRat x - dyadicToRat a) * (2 : ℚ) ^ ((p : ℤ) - k)⌋ ∧
      i = (⌊dyadicToRat x * (2 : ℚ) ^ ((p : ℤ) - k)⌋ - z) % 2 ^ p := by
  obtain ⟨i, hc, hm, hi0, hi1, hi⟩ := cellIndex_core_aux hp hz hx
  have he : (dyadicToRat x - dyadicToRat a) * (2 : ℚ) ^ ((p : ℤ) - k) =
      dyadicToRat x * (2 : ℚ) ^ ((p : ℤ) - k) - (z : ℚ) := by
    rw [← hz]
    ring
  have hfl : i = ⌊dyadicToRat x * (2 : ℚ) ^ ((p : ℤ) - k)⌋ - z := by
    rw [hi, he, Int.floor_sub_intCast]
  refine ⟨i, hc, hm, hi0, hi1, hi, ?_⟩
  rw [← hfl]
  exact (Int.emod_eq_of_lt hi0 hi1).symm

/-! ### Dfn-RootBoxC: the columns of unit-cube coordinates, the least `K`, and the cube's cuts -/

/-- `l[i]? = some x` puts `i` in range, with `x` its `getD` value. -/
private theorem getElem?_some_inv_aux {α : Type} (d₀ : α) :
    ∀ (l : List α) (i : ℕ) (x : α), l[i]? = some x → i < l.length ∧ l.getD i d₀ = x
  | [], _, _, h => by simp at h
  | y :: ys, 0, x, h => by
    rw [getElem?_cons_zero_aux] at h
    refine ⟨by simp, ?_⟩
    rw [getD_cons_zero_aux]
    exact Option.some.inj h
  | y :: ys, i + 1, x, h => by
    rw [getElem?_cons_succ_aux] at h
    obtain ⟨h1, h2⟩ := getElem?_some_inv_aux d₀ ys i x h
    refine ⟨by simp only [List.length_cons]; omega, ?_⟩
    rw [getD_cons_succ_aux]
    exact h2

/-- In range, the `getD` value is an entry of the list. -/
private theorem getD_mem_aux {α : Type} (d₀ : α) : ∀ (l : List α) (i : ℕ), i < l.length → l.getD i d₀ ∈ l
  | [], i, h => absurd h (Nat.not_lt_zero i)
  | _ :: _, 0, _ => by
    rw [getD_cons_zero_aux]
    exact List.Mem.head _
  | _ :: xs, i + 1, h => by
    rw [getD_cons_succ_aux]
    exact List.Mem.tail _ (getD_mem_aux d₀ xs i (by simp only [List.length_cons] at h; omega))

/-- The map of a nonempty list is nonempty. -/
private theorem map_ne_nil_aux {α β : Type} (f : α → β) : ∀ l : List α, l ≠ [] → l.map f ≠ []
  | [], h => absurd rfl h
  | _ :: _, _ => by
    rw [List.map_cons]
    intro h
    cases h

/-- Every entry of a constant map is the constant. -/
private theorem mem_map_const_aux {α β : Type} (c : β) (l : List α) (b : β) (h : b ∈ l.map fun _ => c) :
    b = c := by
  obtain ⟨w, -, hw⟩ := List.mem_map.mp h
  exact hw.symm

/-- When `l.any f` fails, no entry of `l` passes the test `f`. -/
private theorem any_false_aux {α : Type} (f : α → Bool) :
    ∀ l : List α, ¬ (l.any f = true) → ∀ x ∈ l, f x = false
  | [], _, _, hx => by cases hx
  | a :: l, h, x, hx => by
    have hor : ¬ ((f a || l.any f) = true) := h
    cases hfa : f a with
    | true =>
      exfalso
      apply hor
      rw [hfa]
      all_goals rfl
    | false =>
      have hl : ¬ (l.any f = true) := by
        intro hl
        apply hor
        rw [hfa, hl]
        all_goals rfl
      cases hx with
      | head => exact hfa
      | tail _ hx' => exact any_false_aux f l hl x hx'

/-- `rootBoxC`'s step on the columns: the running minimum and maximum of each axis. -/
private def colStep (acc : List (ℤ × ℤ)) (u : List ℤ) : List (ℤ × ℤ) :=
  List.zipWith (fun (lh : ℤ × ℤ) (x : ℤ) => (min lh.1 x, max lh.2 x)) acc u

/-- `rootBoxC`'s `cols`: per axis, the least and the greatest unit-cube coordinate of the points. -/
private def colsOf (p0 : List Dyadic) (rest : List (List Dyadic)) : List (ℤ × ℤ) :=
  (rest.map fun (p : List Dyadic) => p.map floorD).foldl colStep ((p0.map floorD).map fun (u : ℤ) => (u, u))

/-- `rootBoxC`'s `t = max(0, max_j max(kmax_j + 1, -kmin_j))`. -/
private def tOf (cols : List (ℤ × ℤ)) : ℤ := (cols.map fun (lh : ℤ × ℤ) => max (lh.2 + 1) (-lh.1)).foldl max 0

/-- Each entry of `cs` brackets the entry of `us` at its position (to the shorter of the two lists). -/
private def Brackets : List (ℤ × ℤ) → List ℤ → Prop
  | lh :: cs, u :: us => (lh.1 ≤ u ∧ u ≤ lh.2) ∧ Brackets cs us
  | _, _ => True

private theorem brackets_self_aux : ∀ v : List ℤ, Brackets (v.map fun (w : ℤ) => (w, w)) v
  | [] => True.intro
  | u :: v => by
    show (u ≤ u ∧ u ≤ u) ∧ Brackets (v.map fun (w : ℤ) => (w, w)) v
    exact ⟨⟨le_refl u, le_refl u⟩, brackets_self_aux v⟩

/-- A column step keeps every bracket: the minimum only falls and the maximum only rises. -/
private theorem brackets_step_aux : ∀ (acc : List (ℤ × ℤ)) (u v : List ℤ), Brackets acc v →
    Brackets (colStep acc u) v
  | lh :: acc, x :: u, y :: v, h => by
    have h' : (lh.1 ≤ y ∧ y ≤ lh.2) ∧ Brackets acc v := h
    show (min lh.1 x ≤ y ∧ y ≤ max lh.2 x) ∧ Brackets (colStep acc u) v
    exact ⟨⟨le_trans (min_le_left _ _) h'.1.1, le_trans h'.1.2 (le_max_left _ _)⟩,
      brackets_step_aux acc u v h'.2⟩
  | [], _, _, _ => True.intro
  | _ :: _, [], _, _ => True.intro
  | _ :: _, _ :: _, [], _ => True.intro

/-- A column step brackets the point it reads. -/
private theorem brackets_step_new_aux : ∀ (acc : List (ℤ × ℤ)) (u : List ℤ), Brackets (colStep acc u) u
  | lh :: acc, x :: u => by
    show (min lh.1 x ≤ x ∧ x ≤ max lh.2 x) ∧ Brackets (colStep acc u) u
    exact ⟨⟨min_le_right _ _, le_max_right _ _⟩, brackets_step_new_aux acc u⟩
  | [], _ => True.intro
  | _ :: _, [] => True.intro

private theorem colStep_length_aux : ∀ (acc : List (ℤ × ℤ)) (u : List ℤ), acc.length = u.length →
    (colStep acc u).length = acc.length
  | [], _, _ => rfl
  | _ :: _, [], h => absurd h (Nat.succ_ne_zero _)
  | lh :: acc, x :: u, h => by
    have hl : acc.length = u.length := by simp only [List.length_cons] at h; omega
    show (colStep acc u).length + 1 = acc.length + 1
    rw [colStep_length_aux acc u hl]

/-- On two lists of one length, each entry of the bracketed list lies in a bracket. -/
private theorem brackets_mem_aux : ∀ (acc : List (ℤ × ℤ)) (v : List ℤ), acc.length = v.length → Brackets acc v →
    ∀ y ∈ v, ∃ lh ∈ acc, lh.1 ≤ y ∧ y ≤ lh.2
  | _, [], _, _, _, hy => by cases hy
  | [], _ :: _, h, _, _, _ => absurd h (Nat.succ_ne_zero _).symm
  | lh :: acc, x :: v, h, hb, y, hy => by
    have hb' : (lh.1 ≤ x ∧ x ≤ lh.2) ∧ Brackets acc v := hb
    have hl : acc.length = v.length := by simp only [List.length_cons] at h; omega
    cases hy with
    | head => exact ⟨lh, List.Mem.head _, hb'.1⟩
    | tail _ hy' =>
      obtain ⟨lh', hlh', h'⟩ := brackets_mem_aux acc v hl hb'.2 y hy'
      exact ⟨lh', List.Mem.tail _ hlh', h'⟩

/-- Columns and a point inside `[lo, hi]` give columns inside `[lo, hi]`. -/
private theorem colStep_bound_aux (lo hi : ℤ) : ∀ (acc : List (ℤ × ℤ)) (u : List ℤ),
    (∀ lh ∈ acc, lo ≤ lh.1 ∧ lh.2 ≤ hi) → (∀ x ∈ u, lo ≤ x ∧ x ≤ hi) →
    ∀ lh ∈ colStep acc u, lo ≤ lh.1 ∧ lh.2 ≤ hi
  | lh0 :: acc, x :: u, hacc, hu, lh, hlh => by
    have hlh' : lh ∈ (min lh0.1 x, max lh0.2 x) :: colStep acc u := hlh
    cases hlh' with
    | head =>
      have h1 := hacc lh0 (List.Mem.head _)
      have h2 := hu x (List.Mem.head _)
      exact ⟨le_min h1.1 h2.1, max_le h1.2 h2.2⟩
    | tail _ h' =>
      exact colStep_bound_aux lo hi acc u (fun l hl => hacc l (List.Mem.tail _ hl))
        (fun y hy => hu y (List.Mem.tail _ hy)) lh h'
  | [], _, _, _, lh, hlh => by
    have hlh' : lh ∈ ([] : List (ℤ × ℤ)) := hlh
    cases hlh'
  | _ :: _, [], _, _, lh, hlh => by
    have hlh' : lh ∈ ([] : List (ℤ × ℤ)) := hlh
    cases hlh'

/-- The fold of the column steps: one column per axis, bracketing the points read before and during the fold. -/
private theorem foldl_cols_aux : ∀ (U : List (List ℤ)) (acc : List (ℤ × ℤ)) (Vs : List (List ℤ)),
    (∀ u ∈ U, u.length = acc.length) → (∀ v ∈ Vs, Brackets acc v) →
    (U.foldl colStep acc).length = acc.length ∧ (∀ v ∈ Vs, Brackets (U.foldl colStep acc) v) ∧
      (∀ u ∈ U, Brackets (U.foldl colStep acc) u)
  | [], _, _, _, hV => ⟨rfl, hV, fun _ hu => by cases hu⟩
  | u :: U, acc, Vs, hU, hV => by
    have hu : u.length = acc.length := hU u (List.Mem.head _)
    have hlen : (colStep acc u).length = acc.length := colStep_length_aux acc u hu.symm
    have hU' : ∀ u' ∈ U, u'.length = (colStep acc u).length := by
      intro u' hu'
      rw [hlen]
      exact hU u' (List.Mem.tail _ hu')
    have hV' : ∀ v ∈ u :: Vs, Brackets (colStep acc u) v := by
      intro v hv
      cases hv with
      | head => exact brackets_step_new_aux acc _
      | tail _ hv' => exact brackets_step_aux acc u v (hV v hv')
    obtain ⟨h1, h2, h3⟩ := foldl_cols_aux U (colStep acc u) (u :: Vs) hU' hV'
    have hf : (u :: U).foldl colStep acc = U.foldl colStep (colStep acc u) := rfl
    rw [hf]
    refine ⟨h1.trans hlen, fun v hv => h2 v (List.Mem.tail _ hv), fun v hv => ?_⟩
    cases hv with
    | head => exact h2 _ (List.Mem.head _)
    | tail _ hv' => exact h3 v hv'

/-- Points inside `[lo, hi]` give columns inside `[lo, hi]`. -/
private theorem foldl_cols_bound_aux (lo hi : ℤ) : ∀ (U : List (List ℤ)) (acc : List (ℤ × ℤ)),
    (∀ lh ∈ acc, lo ≤ lh.1 ∧ lh.2 ≤ hi) → (∀ u ∈ U, ∀ x ∈ u, lo ≤ x ∧ x ≤ hi) →
    ∀ lh ∈ U.foldl colStep acc, lo ≤ lh.1 ∧ lh.2 ≤ hi
  | [], _, hacc, _ => hacc
  | u :: U, acc, hacc, hU =>
    foldl_cols_bound_aux lo hi U (colStep acc u)
      (colStep_bound_aux lo hi acc u hacc (hU u (List.Mem.head _)))
      (fun u' hu' => hU u' (List.Mem.tail _ hu'))

private theorem foldl_max_ge_aux : ∀ (l : List ℤ) (m : ℤ), m ≤ l.foldl max m ∧ ∀ y ∈ l, y ≤ l.foldl max m
  | [], m => ⟨le_refl m, fun _ hy => by cases hy⟩
  | x :: l, m => by
    obtain ⟨h1, h2⟩ := foldl_max_ge_aux l (max m x)
    have hf : (x :: l).foldl max m = l.foldl max (max m x) := rfl
    rw [hf]
    refine ⟨le_trans (le_max_left m x) h1, fun y hy => ?_⟩
    cases hy with
    | head => exact le_trans (le_max_right _ _) h1
    | tail _ hy' => exact h2 y hy'

private theorem foldl_max_le_aux (B : ℤ) : ∀ (l : List ℤ) (m : ℤ), m ≤ B → (∀ y ∈ l, y ≤ B) → l.foldl max m ≤ B
  | [], _, hm, _ => hm
  | x :: l, m, hm, hl =>
    foldl_max_le_aux B l (max m x) (max_le hm (hl x (List.Mem.head _))) (fun y hy => hl y (List.Mem.tail _ hy))

private theorem lt_two_pow_aux : ∀ n : ℕ, n < 2 ^ n
  | 0 => by norm_num
  | n + 1 => by
    have ih := lt_two_pow_aux n
    rw [pow_succ]
    omega

private theorem le_two_pow_toNat_aux (t : ℤ) : t ≤ (2 : ℤ) ^ t.toNat := by
  have h := lt_two_pow_aux t.toNat
  have h' : ((t.toNat : ℕ) : ℤ) < (2 : ℤ) ^ t.toNat := by exact_mod_cast h
  by_cases ht : 0 ≤ t
  · rw [Int.toNat_of_nonneg ht] at h'
    exact le_of_lt h'
  · have hp : (0 : ℤ) < (2 : ℤ) ^ t.toNat := pow_pos (by norm_num) _
    have ht' : t < 0 := not_le.mp ht
    linarith

/-- `leastPowGo` returns a `K` with `t ≤ 2^K` when its fuel reaches one. -/
private theorem leastPowGo_spec_aux (t : ℤ) : ∀ (fuel k : ℕ), t ≤ (2 : ℤ) ^ (k + fuel) →
    t ≤ (2 : ℤ) ^ leastPowGo fuel t k
  | 0, _, h => by
    first
    | exact h
    | (rw [Nat.add_zero] at h; exact h)
  | fuel + 1, k, h => by
    show t ≤ (2 : ℤ) ^ (if t ≤ (2 : ℤ) ^ k then k else leastPowGo fuel t (k + 1))
    split_ifs with hk
    · exact hk
    · exact leastPowGo_spec_aux t fuel (k + 1) (by rw [show k + 1 + fuel = k + (fuel + 1) by omega]; exact h)

/-- `leastPowGo` returns the least `K ≥ k` with `t ≤ 2^K` (or less). -/
private theorem leastPowGo_le_aux (t : ℤ) : ∀ (fuel k K' : ℕ), k ≤ K' → t ≤ (2 : ℤ) ^ K' →
    leastPowGo fuel t k ≤ K'
  | 0, _, _, hk, _ => hk
  | fuel + 1, k, K', hk, hK => by
    show (if t ≤ (2 : ℤ) ^ k then k else leastPowGo fuel t (k + 1)) ≤ K'
    split_ifs with h
    · exact hk
    · have hne : k ≠ K' := by
        intro he
        rw [he] at h
        exact h hK
      exact leastPowGo_le_aux t fuel (k + 1) K' (by omega) hK

private theorem cast_bounds_aux (v : ℤ) (n : ℕ) (h1 : -(2 : ℤ) ^ n ≤ v) (h2 : v + 1 ≤ (2 : ℤ) ^ n) :
    -(2 : ℚ) ^ (n : ℤ) ≤ (v : ℚ) ∧ (v : ℚ) + 1 ≤ (2 : ℚ) ^ (n : ℤ) := by
  rw [zpow_natCast]
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

private theorem cast_bounds_inv_aux (v : ℤ) (n : ℕ) (h1 : -(2 : ℚ) ^ (n : ℤ) ≤ (v : ℚ))
    (h2 : (v : ℚ) + 1 ≤ (2 : ℚ) ^ (n : ℤ)) : -(2 : ℤ) ^ n ≤ v ∧ v + 1 ≤ (2 : ℤ) ^ n := by
  rw [zpow_natCast] at h1 h2
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

/-- A successful `rootBoxC` on the points `p0 :: rest`: `p0` has an axis, every point has `p0`'s arity, `K` is the
least power of `t` (`tOf (colsOf p0 rest)`), and `C_K` is the cube of corners `-2^K` and exponents `K + 1`. -/
private theorem rootBoxC_ok_aux {p0 : List Dyadic} {rest : List (List Dyadic)} {K : ℤ} {ck : RootBox}
    (hC : rootBoxC (p0 :: rest) = Except.ok (K, ck)) :
    p0 ≠ [] ∧ (∀ p ∈ p0 :: rest, p.length = p0.length) ∧ K = (leastPow (tOf (colsOf p0 rest)) : ℤ) ∧
      ck = RootBox.mk (p0.map fun (_ : Dyadic) => negD (pow2D K)) (p0.map fun (_ : Dyadic) => K + 1) := by
  simp only [rootBoxC] at hC
  split at hC
  · cases hC
  · next h1 =>
    split at hC
    · cases hC
    · next h2 =>
      obtain ⟨rb, hmk, hpure⟩ := except_bind_ok_aux hC
      have h3 := Except.ok.inj hpure
      obtain ⟨hK, hrb⟩ := Prod.mk.inj h3
      obtain ⟨hrbeq, -, -⟩ := mkRootBox_ok_aux hmk
      have hKT : (leastPow (tOf (colsOf p0 rest)) : ℤ) = K := hK
      refine ⟨?_, ?_, hKT.symm, ?_⟩
      · intro h0
        apply h1
        subst h0
        rfl
      · intro p hp
        have hf : (p.length != p0.length) = false :=
          any_false_aux (fun (q : List Dyadic) => q.length != p0.length) (p0 :: rest) h2 p hp
        apply Classical.byContradiction
        intro hne
        have ht : (p.length != p0.length) = true := bne_iff_ne.mpr hne
        rw [hf] at ht
        cases ht
      · subst hK
        subst hrb
        exact hrbeq

/-- **Lem-RootBoxC (i)**, with Dfn-RootBoxC: `K ≥ 0`; `C_K` has every corner `-2^K` and every exponent `K + 1` (every
width `2^(K+1) ≥ 2`); every sample point lies in `C_K` (so `H_n ⊆ C_K`); every unit cube `∏_j [k_j, k_j + 1)`,
`k_j = floor(x_j)`, has `-2^K ≤ k_j` and `k_j + 1 ≤ 2^K`; and `K` is the least integer `K' ≥ 0` with this property.
The columns of `rootBoxC` bracket every unit-cube coordinate (so `t` bounds each), `leastPow t` is the least `K` with
`t ≤ 2^K`, and any `K'` with the property has every column, so `t`, within `2^K'`. -/
theorem lem_rootBoxC_i {pts : List (List Dyadic)} {K : ℤ} {ck : RootBox}
    (hC : rootBoxC pts = Except.ok (K, ck)) :
    0 ≤ K ∧ ck.corners ≠ [] ∧ ck.corners.length = ck.exponents.length ∧
      (∀ a ∈ ck.corners, dyadicToRat a = -(2 : ℚ) ^ K) ∧ (∀ k ∈ ck.exponents, k = K + 1) ∧
      (∀ x ∈ pts, x.length = ck.corners.length ∧ inRoot ck x = true) ∧
      (∀ x ∈ pts, ∀ xj ∈ x, -(2 : ℚ) ^ K ≤ (floorD xj : ℚ) ∧ (floorD xj : ℚ) + 1 ≤ (2 : ℚ) ^ K) ∧
      (∀ K' : ℤ, 0 ≤ K' →
        (∀ x ∈ pts, ∀ xj ∈ x, -(2 : ℚ) ^ K' ≤ (floorD xj : ℚ) ∧ (floorD xj : ℚ) + 1 ≤ (2 : ℚ) ^ K') →
        K ≤ K') := by
  cases pts with
  | nil =>
    change Except.error NumRefusal.NoPoints = Except.ok (K, ck) at hC
    cases hC
  | cons p0 rest =>
    obtain ⟨hp0, hplen, hKT, hck⟩ := rootBoxC_ok_aux hC
    obtain ⟨n, hn⟩ : ∃ n : ℕ, n = leastPow (tOf (colsOf p0 rest)) := ⟨_, rfl⟩
    rw [← hn] at hKT
    subst hKT
    subst hck
    -- the columns bracket every point, axis by axis
    have hU : ∀ u ∈ rest.map (fun (p : List Dyadic) => p.map floorD),
        u.length = ((p0.map floorD).map fun (w : ℤ) => (w, w)).length := by
      intro u hu
      obtain ⟨p, hp, hpu⟩ := List.mem_map.mp hu
      subst hpu
      simp only [List.length_map]
      exact hplen p (List.Mem.tail _ hp)
    have hcols := foldl_cols_aux (rest.map fun (p : List Dyadic) => p.map floorD)
      ((p0.map floorD).map fun (w : ℤ) => (w, w)) [p0.map floorD] hU
      (fun v hv => by
        cases hv with
        | head => exact brackets_self_aux _
        | tail _ hv' => cases hv')
    have hclen : (colsOf p0 rest).length = p0.length := by
      have h := hcols.1
      simp only [List.length_map] at h
      exact h
    have hcV : ∀ v ∈ [p0.map floorD], Brackets (colsOf p0 rest) v := hcols.2.1
    have hcU : ∀ u ∈ rest.map (fun (p : List Dyadic) => p.map floorD), Brackets (colsOf p0 rest) u :=
      hcols.2.2
    have hcover : ∀ x ∈ p0 :: rest, ∀ xj ∈ x,
        ∃ lh ∈ colsOf p0 rest, lh.1 ≤ floorD xj ∧ floorD xj ≤ lh.2 := by
      intro x hx xj hxj
      have hl : (colsOf p0 rest).length = (x.map floorD).length := by
        rw [hclen, List.length_map]
        exact (hplen x hx).symm
      have hb : Brackets (colsOf p0 rest) (x.map floorD) := by
        cases hx with
        | head => exact hcV _ (List.Mem.head _)
        | tail _ hx' => exact hcU _ (List.mem_map.mpr ⟨_, hx', rfl⟩)
      exact brackets_mem_aux _ _ hl hb (floorD xj) (List.mem_map.mpr ⟨xj, hxj, rfl⟩)
    -- `t` bounds every column, and `t ≤ 2^K`
    have hTge : ∀ lh ∈ colsOf p0 rest, max (lh.2 + 1) (-lh.1) ≤ tOf (colsOf p0 rest) := by
      intro lh hlh
      exact (foldl_max_ge_aux ((colsOf p0 rest).map fun (lh : ℤ × ℤ) => max (lh.2 + 1) (-lh.1)) 0).2 _
        (List.mem_map.mpr ⟨lh, hlh, rfl⟩)
    have hTle : tOf (colsOf p0 rest) ≤ (2 : ℤ) ^ n := by
      rw [hn]
      exact leastPowGo_spec_aux (tOf (colsOf p0 rest)) (tOf (colsOf p0 rest)).toNat 0
        (by rw [Nat.zero_add]; exact le_two_pow_toNat_aux _)
    have hint : ∀ x ∈ p0 :: rest, ∀ xj ∈ x, -(2 : ℤ) ^ n ≤ floorD xj ∧ floorD xj + 1 ≤ (2 : ℤ) ^ n := by
      intro x hx xj hxj
      obtain ⟨lh, hlh, h1, h2⟩ := hcover x hx xj hxj
      have h3 := hTge lh hlh
      have h4 : lh.2 + 1 ≤ max (lh.2 + 1) (-lh.1) := le_max_left _ _
      have h5 : -lh.1 ≤ max (lh.2 + 1) (-lh.1) := le_max_right _ _
      exact ⟨by omega, by omega⟩
    have hrat : ∀ x ∈ p0 :: rest, ∀ xj ∈ x,
        -(2 : ℚ) ^ (n : ℤ) ≤ (floorD xj : ℚ) ∧ (floorD xj : ℚ) + 1 ≤ (2 : ℚ) ^ (n : ℤ) := by
      intro x hx xj hxj
      obtain ⟨h1, h2⟩ := hint x hx xj hxj
      exact cast_bounds_aux (floorD xj) n h1 h2
    -- every point lies in `C_K`
    have hinroot : ∀ x ∈ p0 :: rest, x.length = (p0.map fun (_ : Dyadic) => negD (pow2D (n : ℤ))).length ∧
        inRoot (RootBox.mk (p0.map fun (_ : Dyadic) => negD (pow2D (n : ℤ)))
          (p0.map fun (_ : Dyadic) => (n : ℤ) + 1)) x = true := by
      intro x hx
      have hxl : x.length = p0.length := hplen x hx
      have hcl : (p0.map fun (_ : Dyadic) => negD (pow2D (n : ℤ))).length = p0.length := by
        rw [List.length_map]
      have hkl : (p0.map fun (_ : Dyadic) => (n : ℤ) + 1).length = p0.length := by
        rw [List.length_map]
      refine ⟨by rw [hcl]; exact hxl, ?_⟩
      show (x.length == (p0.map fun (_ : Dyadic) => negD (pow2D (n : ℤ))).length &&
        inAxes (p0.map fun (_ : Dyadic) => negD (pow2D (n : ℤ))) (p0.map fun (_ : Dyadic) => (n : ℤ) + 1) x) = true
      rw [Bool.and_eq_true, beq_iff_eq]
      refine ⟨by rw [hcl]; exact hxl, ?_⟩
      refine (inAxes_iff_aux (p0.map fun (_ : Dyadic) => negD (pow2D (n : ℤ)))
        (p0.map fun (_ : Dyadic) => (n : ℤ) + 1) x (by rw [hcl, hkl]) (by rw [hcl, hxl])).2 (fun i hi => ?_)
      rw [hcl] at hi
      rw [getD_map_const_aux (negD (pow2D (n : ℤ))) (Dyadic.mk 0 0) p0 i hi,
        getD_map_const_aux ((n : ℤ) + 1) (0 : ℤ) p0 i hi, dyadicToRat_negD_aux, dyadicToRat_pow2D_aux]
      have hxi : x.getD i (Dyadic.mk 0 0) ∈ x := getD_mem_aux (Dyadic.mk 0 0) x i (by rw [hxl]; exact hi)
      obtain ⟨h1, h2⟩ := hrat x hx _ hxi
      have h3 : ((floorD (x.getD i (Dyadic.mk 0 0)) : ℤ) : ℚ) ≤ dyadicToRat (x.getD i (Dyadic.mk 0 0)) := by
        rw [floorD_eq_floor_aux]
        exact Int.floor_le _
      have h4 : dyadicToRat (x.getD i (Dyadic.mk 0 0)) < ((floorD (x.getD i (Dyadic.mk 0 0)) : ℤ) : ℚ) + 1 := by
        rw [floorD_eq_floor_aux]
        exact Int.lt_floor_add_one _
      have h5 : (2 : ℚ) ^ ((n : ℤ) + 1) = (2 : ℚ) ^ (n : ℤ) * 2 := zpow_add_one₀ two_ne_zero_aux _
      rw [h5]
      constructor <;> linarith
    -- `K` is the least such exponent
    have hmin : ∀ K' : ℤ, 0 ≤ K' →
        (∀ x ∈ p0 :: rest, ∀ xj ∈ x, -(2 : ℚ) ^ K' ≤ (floorD xj : ℚ) ∧ (floorD xj : ℚ) + 1 ≤ (2 : ℚ) ^ K') →
        (n : ℤ) ≤ K' := by
      intro K' hK' hall
      obtain ⟨m, rfl⟩ : ∃ m : ℕ, K' = (m : ℤ) := ⟨K'.toNat, (Int.toNat_of_nonneg hK').symm⟩
      have hallZ : ∀ x ∈ p0 :: rest, ∀ xj ∈ x, -(2 : ℤ) ^ m ≤ floorD xj ∧ floorD xj ≤ (2 : ℤ) ^ m - 1 := by
        intro x hx xj hxj
        obtain ⟨h1, h2⟩ := hall x hx xj hxj
        obtain ⟨h3, h4⟩ := cast_bounds_inv_aux (floorD xj) m h1 h2
        exact ⟨h3, by omega⟩
      have h0 : ∀ lh ∈ (p0.map floorD).map (fun (w : ℤ) => (w, w)),
          -(2 : ℤ) ^ m ≤ lh.1 ∧ lh.2 ≤ (2 : ℤ) ^ m - 1 := by
        intro lh hlh
        obtain ⟨u, hu, hlu⟩ := List.mem_map.mp hlh
        subst hlu
        obtain ⟨xj, hxj, hxu⟩ := List.mem_map.mp hu
        subst hxu
        exact hallZ p0 (List.Mem.head _) xj hxj
      have hUb : ∀ u ∈ rest.map (fun (p : List Dyadic) => p.map floorD), ∀ y ∈ u,
          -(2 : ℤ) ^ m ≤ y ∧ y ≤ (2 : ℤ) ^ m - 1 := by
        intro u hu y hy
        obtain ⟨p, hp, hpu⟩ := List.mem_map.mp hu
        subst hpu
        have hy' : y ∈ p.map floorD := hy
        obtain ⟨xj, hxj, hxy⟩ := List.mem_map.mp hy'
        subst hxy
        exact hallZ p (List.Mem.tail _ hp) xj hxj
      have hcb : ∀ lh ∈ colsOf p0 rest, -(2 : ℤ) ^ m ≤ lh.1 ∧ lh.2 ≤ (2 : ℤ) ^ m - 1 :=
        foldl_cols_bound_aux (-(2 : ℤ) ^ m) ((2 : ℤ) ^ m - 1) (rest.map fun (p : List Dyadic) => p.map floorD)
          ((p0.map floorD).map fun (w : ℤ) => (w, w)) h0 hUb
      have h2m : (0 : ℤ) < (2 : ℤ) ^ m := pow_pos (by norm_num) m
      have hT : tOf (colsOf p0 rest) ≤ (2 : ℤ) ^ m := by
        show List.foldl max 0 ((colsOf p0 rest).map fun (lh : ℤ × ℤ) => max (lh.2 + 1) (-lh.1)) ≤ (2 : ℤ) ^ m
        refine foldl_max_le_aux _ _ _ h2m.le (fun y hy => ?_)
        obtain ⟨lh, hlh, hly⟩ := List.mem_map.mp hy
        subst hly
        obtain ⟨h1, h2⟩ := hcb lh hlh
        show max (lh.2 + 1) (-lh.1) ≤ (2 : ℤ) ^ m
        exact max_le (by omega) (by omega)
      have hnm : n ≤ m := by
        rw [hn]
        exact leastPowGo_le_aux (tOf (colsOf p0 rest)) (tOf (colsOf p0 rest)).toNat 0 m (Nat.zero_le m) hT
      exact_mod_cast hnm
    refine ⟨by omega, ?_, ?_, ?_, ?_, hinroot, hrat, hmin⟩
    · show (p0.map fun (_ : Dyadic) => negD (pow2D (n : ℤ))) ≠ []
      exact map_ne_nil_aux _ p0 hp0
    · show (p0.map fun (_ : Dyadic) => negD (pow2D (n : ℤ))).length =
        (p0.map fun (_ : Dyadic) => (n : ℤ) + 1).length
      simp only [List.length_map]
    · intro a ha
      rw [mem_map_const_aux (negD (pow2D (n : ℤ))) p0 a ha, dyadicToRat_negD_aux, dyadicToRat_pow2D_aux]
    · intro k hk
      exact mem_map_const_aux ((n : ℤ) + 1) p0 k hk

/-- **Lem-RootBoxC (ii), the order of the cuts**: the regular scheme on `C_K` bisects the axes in turn, `1` to `d`
(here `0` to `d - 1`): its `t`-th split axis is `t mod d`. At depth `t = d h + r` the exponents are `K + 1 - h`, less
one on the first `r` axes (`cube_exps_aux`), so the first widest axis is `r` (`cube_step_aux`). -/
theorem lem_rootBoxC_ii {pts : List (List Dyadic)} {K : ℤ} {ck : RootBox}
    (hC : rootBoxC pts = Except.ok (K, ck)) (n : ℕ) :
    splitAxes ck n = (List.range n).map (fun t => t % ck.exponents.length) := by
  obtain ⟨-, -, hne, -, hks⟩ := rootBoxC_shape_aux hC
  have hd : 0 < ck.exponents.length := by
    cases hE : ck.exponents with
    | nil => exact absurd hE hne
    | cons a l => simp
  have hax : ∀ t : ℕ, axisAt ck.exponents t = t % ck.exponents.length := by
    intro t
    have hr : t % ck.exponents.length < ck.exponents.length := Nat.mod_lt t hd
    have hclaim : CubeClaim ck.exponents (K + 1) ck.exponents.length (t / ck.exponents.length)
        (t % ck.exponents.length) :=
      cube_exps_aux ck.exponents (K + 1) ck.exponents.length hd rfl hks _ _ hr
    have hlen : (expsAt ck.exponents (ck.exponents.length * (t / ck.exponents.length) +
        t % ck.exponents.length)).length = ck.exponents.length := expsAt_length_aux _ _
    obtain ⟨hw, -⟩ := cube_step_aux (expsAt ck.exponents (ck.exponents.length * (t / ck.exponents.length) +
        t % ck.exponents.length)) (K + 1) (t / ck.exponents.length) (t % ck.exponents.length)
        ck.exponents.length hlen hr hclaim
    have ht : ck.exponents.length * (t / ck.exponents.length) + t % ck.exponents.length = t :=
      (Nat.add_comm _ _).trans (Nat.mod_add_div t ck.exponents.length)
    rw [ht] at hw
    exact hw
  have hfun : axisAt ck.exponents = fun t => t % ck.exponents.length := funext hax
  rw [splitAxes_eq_aux ck hne n, hfun]

/-- **Lem-RootBoxC (iv)**: Lem-CellIndex holds for `C_K`, with `s_j = 2^(K+1)` and `a_j = -2^K`, as for a power-of-two
box after a doubling: `a_j 2^(p - k_j) = -2^(p-1)`, congruent to `2^(p-1)` modulo `2^p`, and the index is computed
exactly, by `cellIndex` and by `cellIndexMod`, in `{0, ..., 2^p - 1}`. -/
theorem lem_rootBoxC_iv {pts : List (List Dyadic)} {K : ℤ} {ck : RootBox}
    (hC : rootBoxC pts = Except.ok (K, ck)) {j : ℕ} {a : Dyadic} {k : ℤ} (ha : ck.corners[j]? = some a)
    (hk : ck.exponents[j]? = some k) {p : ℕ} (hp : 1 ≤ p) {x : Dyadic} (hx : a ≤ x ∧ x < addD a (pow2D k)) :
    k = K + 1 ∧ dyadicToRat a = -(2 : ℚ) ^ K ∧
      dyadicToRat a * (2 : ℚ) ^ ((p : ℤ) - k) = -(2 : ℚ) ^ ((p : ℤ) - 1) ∧
      (-((2 : ℤ) ^ (p - 1))) % 2 ^ p = 2 ^ (p - 1) ∧
      ∃ i : ℤ, cellIndex a k p x = Except.ok i ∧ cellIndexMod a k p x = Except.ok i ∧ 0 ≤ i ∧ i < 2 ^ p ∧
        i = ⌊(dyadicToRat x - dyadicToRat a) * (2 : ℚ) ^ ((p : ℤ) - k)⌋ := by
  obtain ⟨-, -, -, hcs, hks⟩ := rootBoxC_shape_aux hC
  obtain ⟨hjk, hkv⟩ := getElem?_some_inv_aux (0 : ℤ) ck.exponents j k hk
  obtain ⟨-, hav⟩ := getElem?_some_inv_aux (Dyadic.mk 0 0) ck.corners j a ha
  have hkK : k = K + 1 := by
    rw [← hkv]
    exact hks j hjk
  have haK : a = negD (pow2D K) := by
    rw [← hav]
    exact hcs j hjk
  have hva : dyadicToRat a = -(2 : ℚ) ^ K := by
    rw [haK, dyadicToRat_negD_aux, dyadicToRat_pow2D_aux]
  have hz : dyadicToRat a * (2 : ℚ) ^ ((p : ℤ) - k) = -(2 : ℚ) ^ ((p : ℤ) - 1) := by
    rw [hva, hkK, neg_mul, ← zpow_add₀ two_ne_zero_aux, show K + ((p : ℤ) - (K + 1)) = (p : ℤ) - 1 by ring]
  have hmod : (-((2 : ℤ) ^ (p - 1))) % 2 ^ p = 2 ^ (p - 1) := by
    have h := emod_two_pow_aux (-1) p hp
    have e1 : -((2 : ℤ) ^ (p - 1)) = 2 ^ (p - 1) * (-1) := by ring
    have e2 : (-1 : ℤ) % 2 = 1 := by
      first
      | omega
      | decide
      | norm_num
    rw [e1, h, e2, one_mul]
  have hz' : dyadicToRat a * (2 : ℚ) ^ ((p : ℤ) - k) = ((-((2 : ℤ) ^ (p - 1)) : ℤ) : ℚ) := by
    rw [hz, show (p : ℤ) - 1 = ((p - 1 : ℕ) : ℤ) by omega, zpow_natCast]
    first
    | (push_cast; ring)
    | push_cast
  exact ⟨hkK, hva, hz, hmod, cellIndex_core_aux hp hz' hx⟩

end ProveDog.RegularPaving.Numbers

#print axioms ProveDog.RegularPaving.Numbers.valid_enc
#print axioms ProveDog.RegularPaving.Numbers.mkHeapCode_enc
#print axioms ProveDog.RegularPaving.Numbers.rootCode_eq_enc
#print axioms ProveDog.RegularPaving.Numbers.childCode_enc
#print axioms ProveDog.RegularPaving.Numbers.codeDepth_enc
#print axioms ProveDog.RegularPaving.Numbers.codeTurns_enc
#print axioms ProveDog.RegularPaving.Numbers.isAncestorOrSelf_enc
#print axioms ProveDog.RegularPaving.Numbers.commonAncestor_enc
#print axioms ProveDog.RegularPaving.Numbers.inRoot_iff_cell
#print axioms ProveDog.RegularPaving.Numbers.splitAxes_eq_splitAxis
#print axioms ProveDog.RegularPaving.Numbers.cellBox_eq_box
#print axioms ProveDog.RegularPaving.Numbers.labelAt_eq_locate
#print axioms ProveDog.RegularPaving.Numbers.lem_cellIndex_rootBoxR
#print axioms ProveDog.RegularPaving.Numbers.lem_cellIndex_rootBoxRPlus
#print axioms ProveDog.RegularPaving.Numbers.lem_rootBoxC_ii_cells
#print axioms ProveDog.RegularPaving.Numbers.dyadicToRat_mkDyadic
#print axioms ProveDog.RegularPaving.Numbers.mkDyadic_canonical
#print axioms ProveDog.RegularPaving.Numbers.dyadicToRat_eq_zpow
#print axioms ProveDog.RegularPaving.Numbers.dyadicToRat_pow2D
#print axioms ProveDog.RegularPaving.Numbers.dyadicToRat_addD
#print axioms ProveDog.RegularPaving.Numbers.dyadicToRat_negD
#print axioms ProveDog.RegularPaving.Numbers.dyadicToRat_subD
#print axioms ProveDog.RegularPaving.Numbers.dyadicToRat_mulPow2
#print axioms ProveDog.RegularPaving.Numbers.mulPow2_canonical
#print axioms ProveDog.RegularPaving.Numbers.floorD_eq_floor
#print axioms ProveDog.RegularPaving.Numbers.lem_cellIndex
#print axioms ProveDog.RegularPaving.Numbers.lem_rootBoxC_i
#print axioms ProveDog.RegularPaving.Numbers.lem_rootBoxC_ii
#print axioms ProveDog.RegularPaving.Numbers.lem_rootBoxC_iv
