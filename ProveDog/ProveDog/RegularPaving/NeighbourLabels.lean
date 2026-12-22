/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.RegularPaving.NeighbourLabels
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import ProveDogDefs.ProveDog.RegularPaving.Numbers
public import ProveDogDefs.ProveDog.RegularPaving.Aspect
public import ProveDogDefs.ProveDog.RegularPaving.Cube
public import ProveDog.ProveDog.RegularPaving.Numbers
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.List.FinRange
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

/-!
# Prop-NeighbourLabels, neighbour labels: the proofs (the proof layer)

Map home: ProveDog.RegularPaving (section 4.2)
. Of the three layers (definitions, statements, proofs), this is the proof layer. The definitions
(`turns`, `nCuts`, `axisBits`, `ofBitsMSB`, `coord`, `interleave`) live in the Defs layer,
`ProveDogDefs.ProveDog.RegularPaving.NeighbourLabels`, and each theorem below is stated, with the same name, the same
statement and an unproved body, in the Statements layer, `ProveDogStatements.ProveDog.RegularPaving.NeighbourLabels`,
which this module never imports. It imports the Defs layers of NeighbourLabels, Labels, Numbers, Aspect and Cube, the
proof module of Numbers (for its public bridges `codeDepth_enc`, `codeTurns_enc` and `splitAxes_eq_splitAxis`), and
narrow Mathlib.

The book, Prop-NeighbourLabels (l.2449-2459).
- (A) THE PORT of Prop-NeighbourLabels (ii) from the v4.32 module `ProveDog.ProveDog.RegularPaving.NeighbourLabels`
  (lines 1-437: the Labels part and section Cube): the eighteen theorems of section Port and the three of section Cube,
  their proofs moved with `IasCert.L1MDE.Labels` read as the release's `ProveDog.RegularPaving.Labels` and the cube
  `VC.RegularPaving` read as the release's `ProveDog.RegularPaving.Cube`. The source's `gridEquiv` is gone:
  `gridEquiv_bijective` and `prop_neighbourLabels_ii` are proved from `coord_lt`, `length_interleave`,
  `coord_interleave` and `interleave_coord`.
- (B) C = F: `labelCoordsDigits_eq_ofBitsMSB`, `gridAround_spec`,
  `axisCounts_eq_nCuts`, `labelCoords_eq_coord`, `interleaveCoords_eq_interleave` and `coordsLabel_eq_interleave`.
  `neighbourLabels_eq_interleave` is proved in section `NeighbourCEqF`.
- (C) The new general-box statements wait on a later per-theorem lift and are not proved here.

The private helpers (suffix `_aux`) re-prove the facts the v4.32 proofs took from IasCert's Labels (`bit_le_one`,
`enc_bounds`) and from `VC.RegularPaving` (`box_snd_cons`, `width_eq`), as the release has no proof module for Labels or
Cube, and carry the list bookkeeping of the computable twins (`getD`, `zip`, `filter`, `flatMap` over lists, and the
lists `(List.finRange d).map f` read through `getD`). Every hypothesis is the statement's own.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.RegularPaving.NeighbourLabels

open ProveDog.RegularPaving.Labels

variable {d : ℕ}

/-! ## (A) The port of Prop-NeighbourLabels (ii): words, the heap code and the grid coordinates -/

section Port

/-! ### Labels' facts (re-proved from the v4.32 `IasCert.L1MDE.Labels`) -/

private theorem bit_le_one_aux (b : Bool) : bit b ≤ 1 := by
  cases b <;> decide

private theorem two_pow_le_enc_aux : ∀ p : Label, 2 ^ p.length ≤ enc p
  | [] => by
    first
    | exact Nat.le_refl 1
    | simp [enc]
  | b :: p => by
    have ih := two_pow_le_enc_aux p
    show 2 ^ (p.length + 1) ≤ 2 * enc p + bit b
    rw [pow_succ]
    omega

/-- `drop k` of a label is its entry `k` followed by `drop (k + 1)`. -/
private theorem drop_eq_getElem_cons_aux : ∀ (p : Label) (k : ℕ) (hk : k < p.length),
    p.drop k = p[k]'hk :: p.drop (k + 1)
  | [], k, hk => absurd hk (Nat.not_lt_zero k)
  | _ :: _, 0, _ => rfl
  | _ :: p, k + 1, hk => drop_eq_getElem_cons_aux p k (by simp only [List.length_cons] at hk; omega)

/-! ### `filter` on a cons and on a snoc -/

private theorem filter_cons_pos_aux {α : Type} (Q : α → Bool) (a : α) (l : List α) (h : Q a = true) :
    (a :: l).filter Q = a :: l.filter Q := by
  first
  | (simp [h]; done)
  | (rw [List.filter, h])
  | (simp only [List.filter, h])

private theorem filter_cons_neg_aux {α : Type} (Q : α → Bool) (a : α) (l : List α) (h : ¬ Q a = true) :
    (a :: l).filter Q = l.filter Q := by
  have h' : Q a = false := by
    cases hq : Q a
    · rfl
    · exact absurd hq h
  first
  | (simp [h']; done)
  | (rw [List.filter, h'])
  | (simp only [List.filter, h'])

private theorem filter_snoc_pos_aux {α : Type} (Q : α → Bool) (a : α) (h : Q a = true) :
    ∀ l : List α, (l ++ [a]).filter Q = l.filter Q ++ [a]
  | [] => by
    rw [List.nil_append, filter_cons_pos_aux Q a [] h]
    all_goals rfl
  | x :: l => by
    rw [List.cons_append]
    by_cases hx : Q x = true
    · rw [filter_cons_pos_aux Q x _ hx, filter_cons_pos_aux Q x _ hx, filter_snoc_pos_aux Q a h l,
        List.cons_append]
    · rw [filter_cons_neg_aux Q x _ hx, filter_cons_neg_aux Q x _ hx, filter_snoc_pos_aux Q a h l]

private theorem filter_snoc_neg_aux {α : Type} (Q : α → Bool) (a : α) (h : ¬ Q a = true) :
    ∀ l : List α, (l ++ [a]).filter Q = l.filter Q
  | [] => by
    rw [List.nil_append, filter_cons_neg_aux Q a [] h]
  | x :: l => by
    rw [List.cons_append]
    by_cases hx : Q x = true
    · rw [filter_cons_pos_aux Q x _ hx, filter_cons_pos_aux Q x _ hx, filter_snoc_neg_aux Q a h l]
    · rw [filter_cons_neg_aux Q x _ hx, filter_cons_neg_aux Q x _ hx, filter_snoc_neg_aux Q a h l]

/-! ### Prop-NeighbourLabels (ii): the turns and the heap code -/

/-- `lab(b :: p) - 2^{j+1} = 2 (lab(p) - 2^j) + b`: the heap code below the leading `1`, one turn deeper. -/
theorem low_cons (b : Bool) (p : Label) :
    enc (b :: p) - 2 ^ (b :: p).length = 2 * (enc p - 2 ^ p.length) + bit b := by
  have h1 := two_pow_le_enc_aux p
  have hb := bit_le_one_aux b
  show 2 * enc p + bit b - 2 ^ (p.length + 1) = 2 * (enc p - 2 ^ p.length) + bit b
  rw [pow_succ]
  generalize 2 ^ p.length = M at *
  omega

/-- Bit `k` of `lab(u) - 2^j` is the turn of `u` at index `k` (the label lists its turns deepest first). -/
theorem heap_bit : ∀ (p : Label) (k : ℕ) (hk : k < p.length),
    (enc p - 2 ^ p.length) / 2 ^ k % 2 = bit (p[k]'hk)
  | [], k, hk => absurd hk (Nat.not_lt_zero k)
  | b :: p, 0, _ => by
    rw [low_cons, pow_zero]
    have hb := bit_le_one_aux b
    show (2 * (enc p - 2 ^ p.length) + bit b) / 1 % 2 = bit b
    generalize enc p - 2 ^ p.length = L
    omega
  | b :: p, k + 1, hk => by
    have hk' : k < p.length := by
      simp only [List.length_cons] at hk
      omega
    rw [low_cons, pow_succ', ← Nat.div_div_eq_div_mul]
    have e : (2 * (enc p - 2 ^ p.length) + bit b) / 2 = enc p - 2 ^ p.length := by
      have hb := bit_le_one_aux b
      generalize enc p - 2 ^ p.length = L
      omega
    rw [e]
    exact heap_bit p k hk'

/-- **Prop-NeighbourLabels (ii), the heap code.** For `u = ρ b_1 ⋯ b_j` and `1 ≤ t ≤ j`, the turn `b_t` (the step from
the ancestor of depth `t - 1` to that of depth `t`) is bit `j - t` of `lab(u) - 2^j`. -/
theorem turn_bit {p : Label} {t : ℕ} (h1 : 1 ≤ t) (h2 : t ≤ p.length) :
    truncate t p = p[p.length - t]'(by omega) :: truncate (t - 1) p ∧
      (enc p - 2 ^ p.length) / 2 ^ (p.length - t) % 2 = bit (p[p.length - t]'(by omega)) := by
  have hk : p.length - t < p.length := by omega
  refine ⟨?_, heap_bit p (p.length - t) hk⟩
  unfold truncate
  rw [drop_eq_getElem_cons_aux p (p.length - t) hk, show p.length - t + 1 = p.length - (t - 1) by omega]

/-! ### Prop-NeighbourLabels (ii): the grid coordinates -/

/-- The turns are the word `b_1 ⋯ b_j`. -/
theorem map_snd_turns (p : Label) : (turns p).map Prod.snd = p.reverse := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    first
    | (rw [show turns (b :: p) = turns p ++ [(p.length, b)] from rfl, List.map_append, ih, List.map_cons,
        List.map_nil, List.reverse_cons]
       all_goals rfl)
    | simp [turns, ih]

/-- ... at the depths `0, ..., j - 1`. -/
theorem map_fst_turns (p : Label) : (turns p).map Prod.fst = List.range p.length := by
  induction p with
  | nil => rfl
  | cons b p ih =>
    first
    | (rw [show turns (b :: p) = turns p ++ [(p.length, b)] from rfl, List.map_append, ih, List.map_cons,
        List.map_nil, List.length_cons, List.range_succ]
       all_goals rfl)
    | simp [turns, ih, List.range_succ]

/-- `n_i(0) = 0`. -/
theorem nCuts_zero (ax : ℕ → Fin d) (i : Fin d) : nCuts ax 0 i = 0 := by
  first
  | (simp [nCuts]; done)
  | rfl

/-- `n_i(j + 1) = n_i(j) + [ι_{j+1} = i]`. -/
theorem nCuts_succ (ax : ℕ → Fin d) (j : ℕ) (i : Fin d) :
    nCuts ax (j + 1) i = nCuts ax j i + if ax j = i then 1 else 0 := by
  unfold nCuts
  have hr : Finset.range (j + 1) = insert j (Finset.range j) := by
    first
    | exact Finset.range_add_one
    | exact Finset.range_succ j
    | exact Finset.range_succ
  rw [hr, Finset.filter_insert]
  by_cases h : ax j = i
  · have hn : j ∉ (Finset.range j).filter fun s => ax s = i := by
      rw [Finset.mem_filter, Finset.mem_range]
      exact fun hj => Nat.lt_irrefl j hj.1
    rw [if_pos h, if_pos h]
    first
    | exact Finset.card_insert_of_notMem hn
    | exact Finset.card_insert_of_not_mem hn
    | simp [hn]
  · rw [if_neg h, if_neg h, Nat.add_zero]

/-- One turn deeper, the turn `b` joins the bits of axis `ι_{j+1}`, last. -/
theorem axisBits_cons (ax : ℕ → Fin d) (b : Bool) (p : Label) (i : Fin d) :
    axisBits ax (b :: p) i = if ax p.length = i then axisBits ax p i ++ [b] else axisBits ax p i := by
  unfold axisBits
  first
  | (by_cases h : ax p.length = i <;> simp [turns, h] <;> done)
  | (rw [show turns (b :: p) = turns p ++ [(p.length, b)] from rfl]
     by_cases h : ax p.length = i
     · rw [if_pos h, filter_snoc_pos_aux (fun q : ℕ × Bool => decide (ax q.1 = i)) (p.length, b)
         (decide_eq_true h), List.map_append, List.map_cons, List.map_nil]
       all_goals rfl
     · rw [if_neg h, filter_snoc_neg_aux (fun q : ℕ × Bool => decide (ax q.1 = i)) (p.length, b)
         (fun h' => h (by simpa using h'))])

/-- A new least significant digit: `ofBitsMSB (l ++ [b]) = 2 ofBitsMSB l + b`. -/
theorem ofBitsMSB_append (l : List Bool) (b : Bool) : ofBitsMSB (l ++ [b]) = 2 * ofBitsMSB l + bit b := by
  have e : ((l ++ [b]).map bit).reverse = bit b :: (l.map bit).reverse := by
    first
    | (simp; done)
    | (rw [List.map_append, List.map_cons, List.map_nil, List.reverse_append]; rfl)
  unfold ofBitsMSB
  rw [e]
  first
  | (show bit b + 2 * Nat.ofDigits 2 (l.map bit).reverse = 2 * Nat.ofDigits 2 (l.map bit).reverse + bit b
     omega)
  | (rw [Nat.ofDigits_cons]; push_cast; omega)

/-- The root has the grid coordinates `0`. -/
theorem coord_nil (ax : ℕ → Fin d) (i : Fin d) : coord ax [] i = 0 := by
  first
  | rfl
  | simp [coord, axisBits, turns, ofBitsMSB]

/-- **The proof's step.** The cut at depth `j` is along `ι_{j+1}`, so `c_{ι_{j+1}}` gains `b_{j+1}` as a new least
significant digit and the other coordinates are unchanged. -/
theorem coord_cons (ax : ℕ → Fin d) (b : Bool) (p : Label) (i : Fin d) :
    coord ax (b :: p) i = if ax p.length = i then 2 * coord ax p i + bit b else coord ax p i := by
  unfold coord
  rw [axisBits_cons]
  by_cases h : ax p.length = i
  · rw [if_pos h, if_pos h]
    exact ofBitsMSB_append _ _
  · rw [if_neg h, if_neg h]

/-- `c_i(u)` has `n_i(j)` binary digits. -/
theorem length_axisBits (ax : ℕ → Fin d) (p : Label) (i : Fin d) :
    (axisBits ax p i).length = nCuts ax p.length i := by
  induction p with
  | nil => exact (nCuts_zero ax i).symm
  | cons b p ih =>
    rw [axisBits_cons, List.length_cons, nCuts_succ]
    by_cases h : ax p.length = i
    · rw [if_pos h, if_pos h, List.length_append, ih, List.length_singleton]
    · rw [if_neg h, if_neg h, ih, Nat.add_zero]

/-- `c(u)` lies in the grid: `c_i(u) < 2^{n_i(j)}`. -/
theorem coord_lt (ax : ℕ → Fin d) (p : Label) (i : Fin d) : coord ax p i < 2 ^ nCuts ax p.length i := by
  induction p with
  | nil =>
    rw [coord_nil]
    have h1 : 1 ≤ 2 ^ nCuts ax ([] : Label).length i := Nat.one_le_two_pow
    omega
  | cons b p ih =>
    rw [coord_cons, List.length_cons, nCuts_succ]
    have hb := bit_le_one_aux b
    by_cases h : ax p.length = i
    · rw [if_pos h, if_pos h, pow_succ]
      generalize 2 ^ nCuts ax p.length i = M at *
      omega
    · rw [if_neg h, if_neg h, Nat.add_zero]
      exact ih

/-- `interleave ax j c` has depth `j`. -/
theorem length_interleave (ax : ℕ → Fin d) : ∀ (j : ℕ) (c : Fin d → ℕ), (interleave ax j c).length = j
  | 0, _ => rfl
  | j + 1, c => by
    show (interleave ax j (Function.update c (ax j) (c (ax j) / 2))).length + 1 = j + 1
    rw [length_interleave ax j]

/-- `interleave` is a right inverse of `u ↦ c(u)` on the grid. -/
theorem coord_interleave (ax : ℕ → Fin d) : ∀ (j : ℕ) (c : Fin d → ℕ), (∀ i, c i < 2 ^ nCuts ax j i) →
    coord ax (interleave ax j c) = c
  | 0, c, hc => by
    funext i
    have h := hc i
    rw [nCuts_zero, pow_zero] at h
    show coord ax [] i = c i
    rw [coord_nil]
    omega
  | j + 1, c, hc => by
    obtain ⟨c', hc'⟩ : ∃ c', c' = Function.update c (ax j) (c (ax j) / 2) := ⟨_, rfl⟩
    have hc'lt : ∀ i, c' i < 2 ^ nCuts ax j i := by
      intro i
      have h := hc i
      rw [nCuts_succ] at h
      by_cases hi : ax j = i
      · subst hi
        rw [if_pos rfl, pow_succ] at h
        rw [hc', Function.update_self]
        generalize 2 ^ nCuts ax j (ax j) = M at *
        omega
      · rw [if_neg hi, Nat.add_zero] at h
        rw [hc', Function.update_of_ne (fun h' : i = ax j => hi h'.symm)]
        exact h
    have ih := coord_interleave ax j c' hc'lt
    have hlen := length_interleave ax j c'
    funext i
    show coord ax ((c (ax j) % 2 == 1) :: interleave ax j (Function.update c (ax j) (c (ax j) / 2))) i = c i
    rw [← hc', coord_cons, hlen, ih]
    by_cases hi : ax j = i
    · subst hi
      rw [if_pos rfl, hc', Function.update_self]
      have hb : bit (c (ax j) % 2 == 1) = c (ax j) % 2 := by
        have h0 : c (ax j) % 2 = 0 ∨ c (ax j) % 2 = 1 := by omega
        rcases h0 with h0 | h0 <;> rw [h0] <;> first | rfl | decide
      rw [hb]
      omega
    · rw [if_neg hi, hc', Function.update_of_ne (fun h' : i = ax j => hi h'.symm)]

/-- `interleave` is a left inverse of `u ↦ c(u)`. -/
theorem interleave_coord (ax : ℕ → Fin d) : ∀ p : Label, interleave ax p.length (coord ax p) = p
  | [] => rfl
  | b :: p => by
    show (coord ax (b :: p) (ax p.length) % 2 == 1) ::
        interleave ax p.length
          (Function.update (coord ax (b :: p)) (ax p.length) (coord ax (b :: p) (ax p.length) / 2)) = b :: p
    have e1 : coord ax (b :: p) (ax p.length) = 2 * coord ax p (ax p.length) + bit b := by
      rw [coord_cons, if_pos rfl]
    have e2 : Function.update (coord ax (b :: p)) (ax p.length) (coord ax (b :: p) (ax p.length) / 2) =
        coord ax p := by
      funext i
      by_cases hi : i = ax p.length
      · subst hi
        rw [Function.update_self, e1]
        have hb := bit_le_one_aux b
        omega
      · rw [Function.update_of_ne hi, coord_cons, if_neg (fun h' : ax p.length = i => hi h'.symm)]
    have hb : ((2 * coord ax p (ax p.length) + bit b) % 2 == 1) = b := by
      have h0 : (2 * coord ax p (ax p.length) + bit b) % 2 = bit b := by
        have := bit_le_one_aux b
        omega
      rw [h0]
      cases b <;> rfl
    rw [e2, interleave_coord ax p, e1, hb]

/-- **The map `u ↦ c(u)` is a bijection from the nodes of depth `j` onto the grid** (the content of the source's
`gridEquiv_bijective`, without the `Equiv`, which is not a Defs-layer definition here): it is injective on the labels
of depth `j`, and every grid point `c`, `c_i < 2^{n_i(j)}`, is `c(u)` for a label `u` of depth `j`; with `coord_lt`, it
maps the depth-`j` labels into the grid. -/
theorem gridEquiv_bijective (ax : ℕ → Fin d) (j : ℕ) :
    (∀ p p' : Label, p.length = j → p'.length = j → coord ax p = coord ax p' → p = p') ∧
      (∀ c : Fin d → ℕ, (∀ i, c i < 2 ^ nCuts ax j i) → ∃ p : Label, p.length = j ∧ coord ax p = c) := by
  refine ⟨fun p p' hp hp' h => ?_, fun c hc => ⟨interleave ax j c, length_interleave ax j c, coord_interleave ax j c hc⟩⟩
  have e1 := interleave_coord ax p
  have e2 := interleave_coord ax p'
  rw [hp] at e1
  rw [hp'] at e2
  exact e1.symm.trans ((congrArg (interleave ax j) h).trans e2)

/-- **Prop-NeighbourLabels (ii), on words and the heap code.** For a scheme whose split axis depends on the depth alone
(`ι_{s+1} = ax s`) and `u` of depth `j`: `b_t` is bit `j - t` of `lab(u) - 2^j`; `c_i(u)` has `n_i(j)` binary digits, the
bits `b_t` with `ι_t = i` in the order of `t` (most significant first, by the definition of `coord`), and lies in the
grid; `u ↦ c(u)` is a bijection from the nodes of depth `j` onto the grid (injective on them, onto the grid), and its
inverse interleaves the digits of `c_1, ..., c_d` along `ι_1, ..., ι_j` (`interleave` is a two-sided inverse: a label of
depth `j` on the grid, with coordinates `c`, and the label of `c(u)` is `u`). -/
theorem prop_neighbourLabels_ii (ax : ℕ → Fin d) (j : ℕ) :
    (∀ (p : Label) (hp : p.length = j) (t : ℕ) (h1 : 1 ≤ t) (h2 : t ≤ j),
      truncate t p = p[j - t]'(by omega) :: truncate (t - 1) p ∧
        (enc p - 2 ^ j) / 2 ^ (j - t) % 2 = bit (p[j - t]'(by omega))) ∧
    (∀ (p : Label), p.length = j → ∀ i, (axisBits ax p i).length = nCuts ax j i ∧ coord ax p i < 2 ^ nCuts ax j i) ∧
    ((∀ p p' : Label, p.length = j → p'.length = j → coord ax p = coord ax p' → p = p') ∧
      (∀ c : Fin d → ℕ, (∀ i, c i < 2 ^ nCuts ax j i) → ∃ p : Label, p.length = j ∧ coord ax p = c)) ∧
    (∀ c : Fin d → ℕ, (∀ i, c i < 2 ^ nCuts ax j i) →
      (interleave ax j c).length = j ∧ coord ax (interleave ax j c) = c) ∧
    (∀ p : Label, p.length = j → interleave ax j (coord ax p) = p) := by
  refine ⟨fun p hp t h1 h2 => ?_, fun p hp i => ?_, gridEquiv_bijective ax j,
    fun c hc => ⟨length_interleave ax j c, coord_interleave ax j c hc⟩, fun p hp => ?_⟩
  · subst hp
    exact turn_bit h1 h2
  · subst hp
    exact ⟨length_axisBits ax p i, coord_lt ax p i⟩
  · subst hp
    exact interleave_coord ax p

end Port

/-! ### Prop-NeighbourLabels (ii), the geometric clause, on the cube (the source's section Cube)

The release's `ProveDog.RegularPaving.Cube` is the source's `VC.RegularPaving` (`RP.axis`, `RP.box`, `RP.cell`,
`RP.nsplit`, moved verbatim): the cells of the regular paving of the cube `[-1,1)^d` (equal widths, so the first-widest
rule cuts along `L % d` at depth `L`); `Cube.box q` is the lower corner and the widths of the cell of the reversed path
`q`, which is a `Label`. The three statements are the source's, with `RP.*` read as `Cube.*`. -/

section Cube

variable [NeZero d]

/-- The cube's widths after one more cut (the v4.32 `RP.box_snd_cons`, re-proved). -/
private theorem cube_box_snd_cons_aux (b : Bool) (q : List Bool) (i : Fin d) :
    (Cube.box (b :: q)).2 i =
      if Cube.axis (d := d) q.length = i then (Cube.box q).2 i / 2 else (Cube.box q).2 i := by
  by_cases h : Cube.axis (d := d) q.length = i
  · subst h
    rw [if_pos rfl]
    first
    | (show Function.update (Cube.box (d := d) q).2 (Cube.axis q.length)
          ((Cube.box (d := d) q).2 (Cube.axis q.length) / 2) (Cube.axis q.length) = _
       exact Function.update_self _ _ _)
    | simp [Cube.box]
  · rw [if_neg h]
    first
    | (show Function.update (Cube.box (d := d) q).2 (Cube.axis q.length)
          ((Cube.box (d := d) q).2 (Cube.axis q.length) / 2) i = _
       exact Function.update_of_ne (fun h' => h h'.symm) _ _)
    | simp [Cube.box, Function.update_apply, h, fun h' : i = Cube.axis (d := d) q.length => h h'.symm]

/-- The cube's widths: `2 (1/2)^(nsplit i q)` (the v4.32 `RP.width_eq`, re-proved). -/
private theorem cube_width_eq_aux (q : List Bool) (i : Fin d) :
    (Cube.box q).2 i = 2 * (1 / 2 : ℝ) ^ Cube.nsplit i q := by
  induction q with
  | nil =>
    first
    | (show (2 : ℝ) = 2 * (1 / 2 : ℝ) ^ 0
       rw [pow_zero, mul_one])
    | simp [Cube.box, Cube.nsplit]
  | cons b q ih =>
    rw [cube_box_snd_cons_aux, ih]
    show _ = 2 * (1 / 2 : ℝ) ^ (Cube.nsplit i q + if Cube.axis (d := d) q.length = i then 1 else 0)
    by_cases h : Cube.axis (d := d) q.length = i
    · rw [if_pos h, if_pos h, pow_succ]
      ring
    · rw [if_neg h, if_neg h, Nat.add_zero]

/-- The split count of the cube's regular scheme is `n_i(j)` for its axes. -/
theorem nsplit_eq_nCuts (i : Fin d) (q : List Bool) : Cube.nsplit i q = nCuts Cube.axis q.length i := by
  induction q with
  | nil => exact (nCuts_zero Cube.axis i).symm
  | cons b q ih =>
    rw [List.length_cons, nCuts_succ, ← ih]
    rfl

/-- The lower corner of the cell of `u` is `xlo_i + c_i(u) h_{j,i}`, with `xlo = -1`. -/
theorem box_fst_eq (q : List Bool) (i : Fin d) :
    (Cube.box q).1 i = -1 + (coord Cube.axis q i : ℝ) * (Cube.box q).2 i := by
  induction q with
  | nil =>
    rw [coord_nil]
    simp [Cube.box]
  | cons b q ih =>
    rw [cube_box_snd_cons_aux, coord_cons]
    by_cases h : Cube.axis (d := d) q.length = i
    · subst h
      rw [if_pos rfl, if_pos rfl]
      have e1 : (Cube.box (b :: q)).1 (Cube.axis (d := d) q.length) =
          (Cube.box q).1 (Cube.axis (d := d) q.length) +
            ((bit b : ℕ) : ℝ) * ((Cube.box q).2 (Cube.axis (d := d) q.length) / 2) := by
        cases b <;> simp [Cube.box, bit]
      rw [e1, ih]
      push_cast
      ring
    · rw [if_neg h, if_neg h]
      have e1 : (Cube.box (b :: q)).1 i = (Cube.box q).1 i := by
        first
        | (show Function.update (Cube.box (d := d) q).1 (Cube.axis q.length) _ i = _
           exact Function.update_of_ne (fun h' => h h'.symm) _ _)
        | (simp only [Cube.box]
           exact Function.update_of_ne (fun h' => h h'.symm) _ _)
      rw [e1, ih]

/-- **Prop-NeighbourLabels (ii), the cell of `u` (the cube `[-1,1)^d`, the regular scheme).** The cell of `u` is the
box `∏_i [xlo_i + c_i(u) h_{j,i}, xlo_i + (c_i(u) + 1) h_{j,i})` with `xlo_i = -1` and `h_{j,i} = 2 · 2^{-n_i(j)}`. -/
theorem mem_cell_iff (q : List Bool) (x : Fin d → ℝ) :
    x ∈ Cube.cell q ↔ ∀ i, -1 + (coord Cube.axis q i : ℝ) * (2 * (1 / 2 : ℝ) ^ nCuts Cube.axis q.length i) ≤ x i ∧
      x i < -1 + ((coord Cube.axis q i : ℝ) + 1) * (2 * (1 / 2 : ℝ) ^ nCuts Cube.axis q.length i) := by
  have h1 : ∀ i : Fin d,
      (Cube.box q).1 i = -1 + (coord Cube.axis q i : ℝ) * (2 * (1 / 2 : ℝ) ^ nCuts Cube.axis q.length i) := by
    intro i
    rw [box_fst_eq, cube_width_eq_aux, nsplit_eq_nCuts]
  have h2 : ∀ i : Fin d, (Cube.box q).1 i + (Cube.box q).2 i =
      -1 + ((coord Cube.axis q i : ℝ) + 1) * (2 * (1 / 2 : ℝ) ^ nCuts Cube.axis q.length i) := by
    intro i
    rw [h1, cube_width_eq_aux, nsplit_eq_nCuts]
    ring
  show (∀ i, (Cube.box q).1 i ≤ x i ∧ x i < (Cube.box q).1 i + (Cube.box q).2 i) ↔ _
  constructor
  · intro hx i
    obtain ⟨ha, hb⟩ := hx i
    rw [h1] at ha
    rw [h2] at hb
    exact ⟨ha, hb⟩
  · intro hx i
    obtain ⟨ha, hb⟩ := hx i
    refine ⟨?_, ?_⟩
    · rw [h1]
      exact ha
    · rw [h2]
      exact hb

end Cube

/-! ## (B) C = F: Numbers' neighbour-label twins against the ported definitions

On a root box `rb` of `d ≥ 1` axes, its split axes are Aspect's `splitAxis` on the widths `2^(k_i)` read in `ℝ`,
`fun k : Fin d => (2 : ℝ) ^ rb.exponents.getD (k : ℕ) 0`, the map of `Numbers.splitAxes_eq_splitAxis`. A heap code is
`HeapCode.mk (enc p)` for the label `p` (the `enc` bridge, as `Numbers.codeTurns_enc`). -/

section CEqF

/-! ### `labelCoordsDigits` -/

private theorem labelCoordsDigits_snoc_aux (l : List Bool) (b : Bool) :
    Numbers.labelCoordsDigits (l ++ [b]) = 2 * Numbers.labelCoordsDigits l + ((bit b : ℕ) : ℤ) := by
  unfold Numbers.labelCoordsDigits
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  cases b <;> rfl

private theorem labelCoordsDigits_rev_aux : ∀ r : List Bool,
    Numbers.labelCoordsDigits r.reverse = (ofBitsMSB r.reverse : ℤ)
  | [] => by
    first
    | rfl
    | simp [Numbers.labelCoordsDigits, ofBitsMSB]
  | b :: r => by
    rw [List.reverse_cons, labelCoordsDigits_snoc_aux, ofBitsMSB_append, labelCoordsDigits_rev_aux r]
    first
    | omega
    | (push_cast; ring)

/-- **C = F: the digits** (Prop-NeighbourLabels (ii)). `labelCoords`' `digits`, the integer whose binary digits, most
significant first, are the bits (`true` is `1`), is `ofBitsMSB`, read in `ℤ`. -/
theorem labelCoordsDigits_eq_ofBitsMSB (bits : List Bool) :
    Numbers.labelCoordsDigits bits = (ofBitsMSB bits : ℤ) := by
  have h := labelCoordsDigits_rev_aux bits.reverse
  rw [List.reverse_reverse] at h
  exact h

/-! ### Lists read through `getD`, and the lists `(List.finRange d).map f` -/

private theorem getD_cons_zero_aux {α : Type} (x : α) (xs : List α) (d₀ : α) : (x :: xs).getD 0 d₀ = x := by
  first
  | rfl
  | simp

private theorem getD_cons_succ_aux {α : Type} (x : α) (xs : List α) (n : ℕ) (d₀ : α) :
    (x :: xs).getD (n + 1) d₀ = xs.getD n d₀ := by
  first
  | rfl
  | simp

private theorem getD_eq_getElem_aux {α : Type} (x : α) : ∀ (l : List α) (t : ℕ) (h : t < l.length),
    l.getD t x = l[t]'h
  | [], t, h => absurd h (Nat.not_lt_zero t)
  | a :: l, 0, _ => getD_cons_zero_aux a l x
  | _ :: l, t + 1, h => by
    rw [getD_cons_succ_aux]
    exact getD_eq_getElem_aux x l t (by simp only [List.length_cons] at h; omega)

/-- Two lists of one length with the same entries are equal. -/
private theorem ext_getD_aux {α : Type} (x : α) : ∀ (l₁ l₂ : List α), l₁.length = l₂.length →
    (∀ t < l₁.length, l₁.getD t x = l₂.getD t x) → l₁ = l₂
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => absurd h (Nat.succ_ne_zero _).symm
  | _ :: _, [], h, _ => absurd h (Nat.succ_ne_zero _)
  | a :: l₁, b :: l₂, h, hg => by
    have h0 := hg 0 (by simp)
    rw [getD_cons_zero_aux, getD_cons_zero_aux] at h0
    have hl : l₁.length = l₂.length := by simp only [List.length_cons] at h; omega
    have ht : ∀ t < l₁.length, l₁.getD t x = l₂.getD t x := by
      intro t ht
      have h1 := hg (t + 1) (by simp only [List.length_cons]; omega)
      rw [getD_cons_succ_aux, getD_cons_succ_aux] at h1
      exact h1
    rw [h0, ext_getD_aux x l₁ l₂ hl ht]

private theorem finRange_map_length_aux {α : Type} (f : Fin d → α) : ((List.finRange d).map f).length = d := by
  first
  | (simp; done)
  | rw [List.length_map, List.length_finRange]

private theorem finRange_map_getElem_aux {α : Type} (f : Fin d → α) (t : ℕ)
    (h : t < ((List.finRange d).map f).length) (ht : t < d) : ((List.finRange d).map f)[t]'h = f ⟨t, ht⟩ := by
  first
  | (simp; done)
  | (rw [List.getElem_map, List.getElem_finRange]; rfl)
  | simp [List.getElem_map, List.getElem_finRange]

/-- Entry `t` of the list of `f` over the axes is `f t`. -/
private theorem finRange_map_getD_aux {α : Type} (f : Fin d → α) (x : α) (t : ℕ) (ht : t < d) :
    ((List.finRange d).map f).getD t x = f ⟨t, ht⟩ := by
  rw [getD_eq_getElem_aux x ((List.finRange d).map f) t (by rw [finRange_map_length_aux]; exact ht)]
  exact finRange_map_getElem_aux f t _ ht

private theorem finRange_map_getD_fin_aux {α : Type} (f : Fin d → α) (x : α) (i : Fin d) :
    ((List.finRange d).map f).getD (i : ℕ) x = f i :=
  finRange_map_getD_aux f x i i.isLt

/-! ### Membership in lists -/

private theorem mem_cons_iff_aux {α : Type} (x y : α) (l : List α) : x ∈ y :: l ↔ x = y ∨ x ∈ l := by
  constructor
  · intro h
    cases h with
    | head => exact Or.inl rfl
    | tail _ h' => exact Or.inr h'
  · rintro (h | h)
    · rw [h]
      exact List.Mem.head _
    · exact List.Mem.tail _ h

private theorem mem_append_iff_aux {α : Type} (x : α) : ∀ (l₁ l₂ : List α), x ∈ l₁ ++ l₂ ↔ x ∈ l₁ ∨ x ∈ l₂
  | [], l₂ => by
    rw [List.nil_append]
    constructor
    · exact fun h => Or.inr h
    · rintro (h | h)
      · cases h
      · exact h
  | y :: l₁, l₂ => by
    rw [List.cons_append, mem_cons_iff_aux, mem_cons_iff_aux, mem_append_iff_aux x l₁ l₂]
    constructor
    · rintro (h | h | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · exact Or.inr h
    · rintro ((h | h) | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)

private theorem mem_reverse_aux {α : Type} {x : α} : ∀ l : List α, x ∈ l.reverse → x ∈ l
  | [], h => h
  | y :: l, h => by
    rw [List.reverse_cons, mem_append_iff_aux] at h
    rcases h with h | h
    · exact List.Mem.tail _ (mem_reverse_aux l h)
    · rcases (mem_cons_iff_aux x y []).mp h with h | h
      · rw [h]
        exact List.Mem.head _
      · cases h

private theorem mem_filter_aux {α : Type} (Q : α → Bool) (x : α) :
    ∀ l : List α, x ∈ l.filter Q ↔ x ∈ l ∧ Q x = true
  | [] => by
    constructor
    · intro h
      have h' : x ∈ ([] : List α) := h
      cases h'
    · rintro ⟨h, -⟩
      cases h
  | y :: l => by
    by_cases hy : Q y = true
    · rw [filter_cons_pos_aux Q y l hy, mem_cons_iff_aux, mem_cons_iff_aux, mem_filter_aux Q x l]
      constructor
      · rintro (h | ⟨h1, h2⟩)
        · refine ⟨Or.inl h, ?_⟩
          rw [h]
          exact hy
        · exact ⟨Or.inr h1, h2⟩
      · rintro ⟨h | h, h2⟩
        · exact Or.inl h
        · exact Or.inr ⟨h, h2⟩
    · rw [filter_cons_neg_aux Q y l hy, mem_cons_iff_aux, mem_filter_aux Q x l]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨Or.inr h1, h2⟩
      · rintro ⟨h | h, h2⟩
        · rw [h] at h2
          exact absurd h2 hy
        · exact ⟨h, h2⟩

private theorem length_append_aux {α : Type} : ∀ (l₁ l₂ : List α), (l₁ ++ l₂).length = l₁.length + l₂.length
  | [], l₂ => by
    rw [List.nil_append, List.length_nil, Nat.zero_add]
  | y :: l₁, l₂ => by
    rw [List.cons_append, List.length_cons, List.length_cons, length_append_aux l₁ l₂]
    omega

private theorem length_filter_le_aux {α : Type} (Q : α → Bool) : ∀ l : List α, (l.filter Q).length ≤ l.length
  | [] => by
    first
    | exact Nat.le_refl 0
    | simp
  | y :: l => by
    have ih := length_filter_le_aux Q l
    by_cases hy : Q y = true
    · rw [filter_cons_pos_aux Q y l hy, List.length_cons, List.length_cons]
      omega
    · rw [filter_cons_neg_aux Q y l hy, List.length_cons]
      omega

private theorem flatMap_cons_aux {α β : Type} (f : α → List β) (x : α) (xs : List α) :
    (x :: xs).flatMap f = f x ++ xs.flatMap f := by
  first
  | rfl
  | simp

private theorem mem_flatMap_aux {α β : Type} (f : α → List β) (v : β) : ∀ l : List α,
    v ∈ l.flatMap f ↔ ∃ x, x ∈ l ∧ v ∈ f x
  | [] => by
    constructor
    · intro h
      first
      | (have h' : v ∈ ([] : List β) := h
         cases h')
      | simp at h
    · rintro ⟨x, hx, -⟩
      cases hx
  | y :: l => by
    rw [flatMap_cons_aux, mem_append_iff_aux, mem_flatMap_aux f v l]
    constructor
    · rintro (h | ⟨x, hx, h⟩)
      · exact ⟨y, List.Mem.head _, h⟩
      · exact ⟨x, List.Mem.tail _ hx, h⟩
    · rintro ⟨x, hx, h⟩
      rcases (mem_cons_iff_aux x y l).mp hx with hxy | hx'
      · rw [hxy] at h
        exact Or.inl h
      · exact Or.inr ⟨x, hx', h⟩

private theorem length_flatMap_aux {α β : Type} (f : α → List β) (m : ℕ) (hf : ∀ x, (f x).length = m) :
    ∀ l : List α, (l.flatMap f).length = l.length * m
  | [] => by
    show 0 = 0 * m
    omega
  | x :: l => by
    rw [flatMap_cons_aux, length_append_aux, hf, length_flatMap_aux f m hf l, List.length_cons]
    ring

/-! ### `gridAround` (C = F) -/

/-- One step of `gridAround`: the entries `c - 1, c, c + 1` in `[0, 2^n)`, each in front of every vector of the rest. -/
private theorem gridAround_cons_aux (c : ℤ) (cs : List ℤ) (n : ℕ) (ns : List ℕ) :
    ∃ q : ℤ → Bool, (∀ x, q x = true ↔ 0 ≤ x ∧ x < 2 ^ n) ∧
      Numbers.gridAround (c :: cs) (n :: ns) =
        ([c - 1, c, c + 1].filter q).flatMap fun x => (Numbers.gridAround cs ns).map fun xs => x :: xs := by
  refine ⟨_, fun x => ?_, rfl⟩
  first
  | (show (decide (0 ≤ x) && decide (x < (2 : ℤ) ^ n)) = true ↔ _
     rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
     all_goals exact Iff.rfl)
  | simp

private theorem mem_three_aux {c x : ℤ} (h : x ∈ [c - 1, c, c + 1]) : c - 1 ≤ x ∧ x ≤ c + 1 := by
  rcases (mem_cons_iff_aux _ _ _).mp h with h | h
  · omega
  rcases (mem_cons_iff_aux _ _ _).mp h with h | h
  · omega
  rcases (mem_cons_iff_aux _ _ _).mp h with h | h
  · omega
  cases h

private theorem three_mem_aux {c x : ℤ} (h1 : c - 1 ≤ x) (h2 : x ≤ c + 1) : x ∈ [c - 1, c, c + 1] := by
  rcases (show x = c - 1 ∨ x = c ∨ x = c + 1 by omega) with h | h | h
  · rw [h]
    exact List.Mem.head _
  · rw [h]
    exact List.Mem.tail _ (List.Mem.head _)
  · rw [h]
    exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))

/-- `gridAround cs ns` lists exactly the vectors within `1` of `cs` on every axis and in `[0, 2^(n_t))` on axis `t`. -/
private theorem mem_gridAround_aux : ∀ (cs : List ℤ) (ns : List ℕ), cs.length = ns.length → ∀ v : List ℤ,
    (v ∈ Numbers.gridAround cs ns ↔ v.length = cs.length ∧ ∀ t < cs.length,
      cs.getD t 0 - 1 ≤ v.getD t 0 ∧ v.getD t 0 ≤ cs.getD t 0 + 1 ∧ 0 ≤ v.getD t 0 ∧
        v.getD t 0 < 2 ^ ns.getD t 0)
  | [], [], _, v => by
    have hg : Numbers.gridAround [] [] = [[]] := rfl
    rw [hg, mem_cons_iff_aux]
    constructor
    · rintro (h | h)
      · rw [h]
        exact ⟨rfl, fun t ht => absurd ht (Nat.not_lt_zero t)⟩
      · cases h
    · rintro ⟨h, -⟩
      left
      cases v with
      | nil => rfl
      | cons a w => exact absurd h (Nat.succ_ne_zero _)
  | [], _ :: _, h, _ => absurd h (Nat.succ_ne_zero _).symm
  | _ :: _, [], h, _ => absurd h (Nat.succ_ne_zero _)
  | c :: cs, n :: ns, hl, v => by
    have hl' : cs.length = ns.length := by simp only [List.length_cons] at hl; omega
    obtain ⟨q, hq, hg⟩ := gridAround_cons_aux c cs n ns
    rw [hg, mem_flatMap_aux]
    constructor
    · rintro ⟨x, hx, hv⟩
      obtain ⟨hx3, hxq⟩ := (mem_filter_aux q x _).mp hx
      have hxb := mem_three_aux hx3
      have hxr := (hq x).mp hxq
      obtain ⟨w, hw, hwv⟩ := List.mem_map.mp hv
      subst hwv
      obtain ⟨hwl, hwt⟩ := (mem_gridAround_aux cs ns hl' w).mp hw
      refine ⟨(by simp only [List.length_cons]; omega), fun t ht => ?_⟩
      cases t with
      | zero =>
        rw [getD_cons_zero_aux, getD_cons_zero_aux, getD_cons_zero_aux]
        exact ⟨hxb.1, hxb.2, hxr.1, hxr.2⟩
      | succ t =>
        rw [getD_cons_succ_aux, getD_cons_succ_aux, getD_cons_succ_aux]
        exact hwt t (by simp only [List.length_cons] at ht; omega)
    · rintro ⟨hvl, hvt⟩
      cases v with
      | nil => exact absurd hvl (Nat.succ_ne_zero _).symm
      | cons x w =>
        have h0 := hvt 0 (by simp)
        rw [getD_cons_zero_aux, getD_cons_zero_aux, getD_cons_zero_aux] at h0
        refine ⟨x, (mem_filter_aux q x _).mpr ⟨three_mem_aux h0.1 h0.2.1, (hq x).mpr ⟨h0.2.2.1, h0.2.2.2⟩⟩, ?_⟩
        refine List.mem_map.mpr ⟨w, (mem_gridAround_aux cs ns hl' w).mpr ⟨?_, fun t ht => ?_⟩, rfl⟩
        · simp only [List.length_cons] at hvl
          omega
        · have h1 := hvt (t + 1) (by simp only [List.length_cons]; omega)
          rw [getD_cons_succ_aux, getD_cons_succ_aux, getD_cons_succ_aux] at h1
          exact h1

private theorem length_gridAround_aux : ∀ (cs : List ℤ) (ns : List ℕ),
    (Numbers.gridAround cs ns).length ≤ 3 ^ cs.length
  | [], _ => by
    show 1 ≤ 3 ^ 0
    decide
  | _ :: cs, [] => by
    have h := pow_pos (show (0 : ℕ) < 3 by norm_num) (cs.length + 1)
    show 1 ≤ 3 ^ (cs.length + 1)
    omega
  | c :: cs, n :: ns => by
    obtain ⟨q, -, hg⟩ := gridAround_cons_aux c cs n ns
    rw [hg, length_flatMap_aux (fun x => (Numbers.gridAround cs ns).map fun xs => x :: xs)
      (Numbers.gridAround cs ns).length (fun x => by rw [List.length_map])]
    have h1 : ([c - 1, c, c + 1].filter q).length ≤ 3 := length_filter_le_aux q [c - 1, c, c + 1]
    have h2 := length_gridAround_aux cs ns
    have h3 := Nat.mul_le_mul_right (Numbers.gridAround cs ns).length h1
    have h4 := Nat.mul_le_mul_left 3 h2
    rw [List.length_cons, pow_succ]
    exact Nat.le_trans h3 (Nat.le_trans h4 (Nat.le_of_eq (Nat.mul_comm _ _)))

/-- **C = F: the vectors around a grid point** (Prop-NeighbourLabels (iii)). `gridAround c n` lists exactly the vectors
`c + e`, `e ∈ {-1, 0, 1}^d`, with `0 ≤ c_i + e_i < 2^{n_i}` on every axis, and at most `3^d` of them. -/
theorem gridAround_spec (c : Fin d → ℤ) (n : Fin d → ℕ) :
    (∀ v : List ℤ, v ∈ Numbers.gridAround ((List.finRange d).map c) ((List.finRange d).map n) ↔
      ∃ e : Fin d → ℤ, (∀ i, -1 ≤ e i ∧ e i ≤ 1) ∧ (∀ i, 0 ≤ c i + e i ∧ c i + e i < 2 ^ n i) ∧
        v = (List.finRange d).map fun i => c i + e i) ∧
    (Numbers.gridAround ((List.finRange d).map c) ((List.finRange d).map n)).length ≤ 3 ^ d := by
  have hlc : ((List.finRange d).map c).length = d := finRange_map_length_aux c
  have hln : ((List.finRange d).map n).length = d := finRange_map_length_aux n
  refine ⟨fun v => ?_, ?_⟩
  · rw [mem_gridAround_aux ((List.finRange d).map c) ((List.finRange d).map n) (by rw [hlc, hln]) v, hlc]
    constructor
    · rintro ⟨hvl, hvt⟩
      refine ⟨fun i => v.getD (i : ℕ) 0 - c i, fun i => ?_, fun i => ?_, ?_⟩
      · have h := hvt (i : ℕ) i.isLt
        rw [finRange_map_getD_fin_aux, finRange_map_getD_fin_aux] at h
        show -1 ≤ v.getD (i : ℕ) 0 - c i ∧ v.getD (i : ℕ) 0 - c i ≤ 1
        omega
      · have h := hvt (i : ℕ) i.isLt
        rw [finRange_map_getD_fin_aux, finRange_map_getD_fin_aux] at h
        show 0 ≤ c i + (v.getD (i : ℕ) 0 - c i) ∧ c i + (v.getD (i : ℕ) 0 - c i) < 2 ^ n i
        omega
      · refine ext_getD_aux 0 _ _ (by rw [hvl, finRange_map_length_aux]) (fun t ht => ?_)
        rw [hvl] at ht
        rw [finRange_map_getD_aux _ 0 t ht]
        show v.getD t 0 = c ⟨t, ht⟩ + (v.getD t 0 - c ⟨t, ht⟩)
        omega
    · rintro ⟨e, he1, he2, rfl⟩
      refine ⟨finRange_map_length_aux _, fun t ht => ?_⟩
      rw [finRange_map_getD_aux _ 0 t ht, finRange_map_getD_aux _ 0 t ht, finRange_map_getD_aux _ 0 t ht]
      have h1 := he1 ⟨t, ht⟩
      have h2 := he2 ⟨t, ht⟩
      show c ⟨t, ht⟩ - 1 ≤ c ⟨t, ht⟩ + e ⟨t, ht⟩ ∧ c ⟨t, ht⟩ + e ⟨t, ht⟩ ≤ c ⟨t, ht⟩ + 1 ∧
        0 ≤ c ⟨t, ht⟩ + e ⟨t, ht⟩ ∧ c ⟨t, ht⟩ + e ⟨t, ht⟩ < 2 ^ n ⟨t, ht⟩
      omega
  · have h := length_gridAround_aux ((List.finRange d).map c) ((List.finRange d).map n)
    rw [hlc] at h
    exact h

/-! ### `zip` and the bits of one axis -/

private theorem zip_snoc_aux {α β : Type} (a : α) (b : β) :
    ∀ (l₁ : List α) (l₂ : List β), l₁.length = l₂.length →
      List.zip (l₁ ++ [a]) (l₂ ++ [b]) = List.zip l₁ l₂ ++ [(a, b)]
  | [], [], _ => rfl
  | [], _ :: _, h => absurd h (Nat.succ_ne_zero _).symm
  | _ :: _, [], h => absurd h (Nat.succ_ne_zero _)
  | x :: xs, y :: ys, h => by
    have hl : xs.length = ys.length := by simp only [List.length_cons] at h; omega
    show (x, y) :: List.zip (xs ++ [a]) (ys ++ [b]) = (x, y) :: (List.zip xs ys ++ [(a, b)])
    rw [zip_snoc_aux a b xs ys hl]

/-- The turns that the twin's steps (split axis, turn) put on axis `i` are `axisBits ax p i`, for any test `Q` of the
step's axis. -/
private theorem filterBits_aux (ax : ℕ → Fin d) (i : Fin d) (Q : ℕ × Bool → Bool)
    (hQ : ∀ s : ℕ × Bool, Q s = true ↔ s.1 = (i : ℕ)) : ∀ p : Label,
    ((List.zip ((List.range p.length).map fun s => ((ax s : Fin d) : ℕ)) p.reverse).filter Q).map Prod.snd =
      axisBits ax p i
  | [] => by
    first
    | rfl
    | simp [axisBits, turns]
  | b :: p => by
    have hl : ((List.range p.length).map fun s => ((ax s : Fin d) : ℕ)).length = p.reverse.length := by
      rw [List.length_map, List.length_range, List.length_reverse]
    rw [axisBits_cons, ← filterBits_aux ax i Q hQ p, List.length_cons, List.range_succ, List.map_append,
      List.map_cons, List.map_nil, List.reverse_cons, zip_snoc_aux _ _ _ _ hl]
    by_cases h : ax p.length = i
    · rw [if_pos h, filter_snoc_pos_aux Q (((ax p.length : Fin d) : ℕ), b) ((hQ _).mpr (congrArg Fin.val h)),
        List.map_append, List.map_cons, List.map_nil]
      all_goals rfl
    · rw [if_neg h, filter_snoc_neg_aux Q (((ax p.length : Fin d) : ℕ), b)
        (fun hq => h (Fin.ext ((hQ _).mp hq)))]

/-! ### `axisCounts` and `labelCoords` read through `getD` -/

private theorem countAxis_snoc_aux (t : ℕ) : ∀ (l : List ℕ) (a : ℕ),
    Numbers.countAxis t (l ++ [a]) = Numbers.countAxis t l + (if a = t then 1 else 0)
  | [], a => by
    show (if a = t then 1 else 0) + Numbers.countAxis t [] = Numbers.countAxis t [] + (if a = t then 1 else 0)
    omega
  | x :: l, a => by
    show (if x = t then 1 else 0) + Numbers.countAxis t (l ++ [a]) =
      ((if x = t then 1 else 0) + Numbers.countAxis t l) + (if a = t then 1 else 0)
    rw [countAxis_snoc_aux t l a]
    omega

/-- The count of axis `i` among the first `j` split axes is `n_i(j)`. -/
private theorem countAxis_range_aux (ax : ℕ → Fin d) (i : Fin d) : ∀ j : ℕ,
    Numbers.countAxis (i : ℕ) ((List.range j).map fun s => ((ax s : Fin d) : ℕ)) = nCuts ax j i
  | 0 => by
    rw [nCuts_zero]
    all_goals (first | rfl | simp [Numbers.countAxis])
  | j + 1 => by
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, countAxis_snoc_aux,
      countAxis_range_aux ax i j, nCuts_succ]
    by_cases h : ax j = i
    · rw [if_pos h, if_pos (congrArg Fin.val h)]
    · rw [if_neg h, if_neg (fun h2 : ((ax j : Fin d) : ℕ) = (i : ℕ) => h (Fin.ext h2))]

private theorem axisCountsFrom_length_aux (axes : List ℕ) : ∀ (i : ℕ) (ks : List ℤ),
    (Numbers.axisCountsFrom axes i ks).length = ks.length
  | _, [] => rfl
  | i, _ :: rest => by
    show (Numbers.axisCountsFrom axes (i + 1) rest).length + 1 = rest.length + 1
    rw [axisCountsFrom_length_aux axes (i + 1) rest]

private theorem axisCountsFrom_getD_aux (axes : List ℕ) : ∀ (i : ℕ) (ks : List ℤ) (t : ℕ), t < ks.length →
    (Numbers.axisCountsFrom axes i ks).getD t 0 = Numbers.countAxis (i + t) axes
  | _, [], t, h => absurd h (Nat.not_lt_zero t)
  | i, _ :: rest, 0, _ => by
    show (Numbers.countAxis i axes :: Numbers.axisCountsFrom axes (i + 1) rest).getD 0 0 = _
    rw [getD_cons_zero_aux, Nat.add_zero]
  | i, _ :: rest, t + 1, h => by
    show (Numbers.countAxis i axes :: Numbers.axisCountsFrom axes (i + 1) rest).getD (t + 1) 0 = _
    rw [getD_cons_succ_aux, axisCountsFrom_getD_aux axes (i + 1) rest t (by simp only [List.length_cons] at h; omega),
      show i + 1 + t = i + (t + 1) by omega]

private theorem axisCounts_aux (rb : Numbers.RootBox) (he : rb.exponents.length = d) (j : ℕ) (ax : ℕ → Fin d)
    (hS : Numbers.splitAxes rb j = (List.range j).map fun t => ((ax t : Fin d) : ℕ)) :
    Numbers.axisCounts rb j = (List.finRange d).map fun i => nCuts ax j i := by
  have hlen : (Numbers.axisCounts rb j).length = d := by
    show (Numbers.axisCountsFrom (Numbers.splitAxes rb j) 0 rb.exponents).length = d
    rw [axisCountsFrom_length_aux, he]
  refine ext_getD_aux 0 _ _ (by rw [hlen, finRange_map_length_aux]) (fun t ht => ?_)
  rw [hlen] at ht
  rw [finRange_map_getD_aux _ 0 t ht]
  show (Numbers.axisCountsFrom (Numbers.splitAxes rb j) 0 rb.exponents).getD t 0 = _
  rw [axisCountsFrom_getD_aux _ 0 rb.exponents t (by rw [he]; exact ht), Nat.zero_add, hS]
  exact countAxis_range_aux ax ⟨t, ht⟩ j

private theorem labelCoordsFrom_length_aux (steps : List (ℕ × Bool)) : ∀ (i : ℕ) (ks : List ℤ),
    (Numbers.labelCoordsFrom steps i ks).length = ks.length
  | _, [] => rfl
  | i, _ :: rest => by
    show (Numbers.labelCoordsFrom steps (i + 1) rest).length + 1 = rest.length + 1
    rw [labelCoordsFrom_length_aux steps (i + 1) rest]

/-- Entry `t` of `labelCoordsFrom` is the digits of the turns of the steps on axis `i + t`. -/
private theorem labelCoordsFrom_getD_aux (steps : List (ℕ × Bool)) : ∀ (i : ℕ) (ks : List ℤ) (t : ℕ),
    t < ks.length → ∃ Q : ℕ × Bool → Bool, (∀ s : ℕ × Bool, Q s = true ↔ s.1 = i + t) ∧
      (Numbers.labelCoordsFrom steps i ks).getD t 0 = Numbers.labelCoordsDigits ((steps.filter Q).map Prod.snd)
  | _, [], t, h => absurd h (Nat.not_lt_zero t)
  | i, _ :: rest, 0, _ => by
    refine ⟨_, fun s => ?_, getD_cons_zero_aux _ _ _⟩
    first
    | (rw [Nat.add_zero]
       exact beq_iff_eq)
    | simp
  | i, _ :: rest, t + 1, h => by
    obtain ⟨Q, hQ, hg⟩ := labelCoordsFrom_getD_aux steps (i + 1) rest t
      (by simp only [List.length_cons] at h; omega)
    refine ⟨Q, fun s => ?_, ?_⟩
    · rw [hQ s, show i + 1 + t = i + (t + 1) by omega]
    · rw [← hg]
      exact getD_cons_succ_aux _ _ _ _

private theorem labelCoords_aux (rb : Numbers.RootBox) (he : rb.exponents.length = d) (ax : ℕ → Fin d)
    (hS : ∀ n, Numbers.splitAxes rb n = (List.range n).map fun t => ((ax t : Fin d) : ℕ)) (p : Label) :
    Numbers.labelCoords rb (Numbers.HeapCode.mk (enc p)) =
      (List.finRange d).map fun i => ((coord ax p i : ℕ) : ℤ) := by
  have hlen : (Numbers.labelCoords rb (Numbers.HeapCode.mk (enc p))).length = d := by
    show (Numbers.labelCoordsFrom _ 0 rb.exponents).length = d
    rw [labelCoordsFrom_length_aux, he]
  refine ext_getD_aux 0 _ _ (by rw [hlen, finRange_map_length_aux]) (fun t ht => ?_)
  rw [hlen] at ht
  rw [finRange_map_getD_aux _ 0 t ht]
  obtain ⟨Q, hQ, hg⟩ := labelCoordsFrom_getD_aux
    (List.zip ((List.range p.length).map fun s => ((ax s : Fin d) : ℕ)) p.reverse) 0 rb.exponents t
    (by rw [he]; exact ht)
  have hsteps : List.zip (Numbers.splitAxes rb (Numbers.codeDepth (Numbers.HeapCode.mk (enc p))))
      (Numbers.codeTurns (Numbers.HeapCode.mk (enc p))) =
      List.zip ((List.range p.length).map fun s => ((ax s : Fin d) : ℕ)) p.reverse := by
    rw [Numbers.codeDepth_enc, Numbers.codeTurns_enc, hS]
    all_goals rfl
  have hQ' : ∀ s : ℕ × Bool, Q s = true ↔ s.1 = ((⟨t, ht⟩ : Fin d) : ℕ) := by
    intro s
    rw [hQ s, Nat.zero_add]
    all_goals exact Iff.rfl
  show (Numbers.labelCoordsFrom (List.zip (Numbers.splitAxes rb (Numbers.codeDepth (Numbers.HeapCode.mk (enc p))))
      (Numbers.codeTurns (Numbers.HeapCode.mk (enc p)))) 0 rb.exponents).getD t 0 = _
  rw [hsteps, hg, filterBits_aux ax ⟨t, ht⟩ Q hQ', labelCoordsDigits_eq_ofBitsMSB]
  all_goals rfl

/-! ### `interleaveCoords` (the inverse) -/

/-- The low bit that `interleaveCoords` reads off the entry of axis `a` (the entries indexed from `i`). -/
private def lowBit (a : ℕ) : ℕ → List ℤ → ℕ
  | _, [] => 0
  | i, c :: rest => (if i = a then (c % 2).toNat else 0) + lowBit a (i + 1) rest

/-- The entries indexed from `i`, the entry of axis `a` halved. -/
private def halveAt (a : ℕ) : ℕ → List ℤ → List ℤ
  | _, [] => []
  | i, c :: rest => (if i = a then c / 2 else c) :: halveAt a (i + 1) rest

private theorem lowBit_cons_aux (a i : ℕ) (c : ℤ) (rest : List ℤ) :
    lowBit a i (c :: rest) = (if i = a then (c % 2).toNat else 0) + lowBit a (i + 1) rest := rfl

private theorem halveAt_cons_aux (a i : ℕ) (c : ℤ) (rest : List ℤ) :
    halveAt a i (c :: rest) = (if i = a then c / 2 else c) :: halveAt a (i + 1) rest := rfl

private theorem interleavePositions_cons_aux (i t a : ℕ) (rest : List ℕ) :
    Numbers.interleavePositions i t (a :: rest) =
      if a = i then t :: Numbers.interleavePositions i (t + 1) rest
      else Numbers.interleavePositions i (t + 1) rest := rfl

private theorem interleaveSpread_cons_aux (j t : ℕ) (ts : List ℕ) (c : ℤ) :
    Numbers.interleaveSpread j (t :: ts) c = (c % 2).toNat * 2 ^ (j - t) + Numbers.interleaveSpread j ts (c / 2) :=
  rfl

private theorem interleaveSum_cons_aux (axes : List ℕ) (i : ℕ) (c : ℤ) (rest : List ℤ) :
    Numbers.interleaveSum axes i (c :: rest) =
      Numbers.interleaveSpread axes.length (Numbers.interleavePositions i 1 axes).reverse c +
        Numbers.interleaveSum axes (i + 1) rest := rfl

private theorem reverse_snoc_aux {α : Type} (l : List α) (x : α) : (l ++ [x]).reverse = x :: l.reverse := by
  rw [List.reverse_append]
  all_goals rfl

private theorem interleavePositions_snoc_aux (i a : ℕ) : ∀ (t0 : ℕ) (l : List ℕ),
    Numbers.interleavePositions i t0 (l ++ [a]) =
      Numbers.interleavePositions i t0 l ++ (if a = i then [t0 + l.length] else [])
  | t0, [] => by
    rw [List.nil_append, interleavePositions_cons_aux]
    by_cases h : a = i
    · rw [if_pos h, if_pos h]
      all_goals rfl
    · rw [if_neg h, if_neg h]
      all_goals rfl
  | t0, x :: l => by
    rw [List.cons_append, interleavePositions_cons_aux, interleavePositions_cons_aux,
      interleavePositions_snoc_aux i a (t0 + 1) l, List.length_cons,
      show t0 + 1 + l.length = t0 + (l.length + 1) by omega]
    by_cases h : x = i
    · rw [if_pos h, if_pos h, List.cons_append]
    · rw [if_neg h, if_neg h]

private theorem interleavePositions_lt_aux (i : ℕ) : ∀ (t0 : ℕ) (l : List ℕ) (t : ℕ),
    t ∈ Numbers.interleavePositions i t0 l → t < t0 + l.length
  | t0, [], t, h => by
    have h' : t ∈ ([] : List ℕ) := h
    cases h'
  | t0, x :: l, t, h => by
    rw [interleavePositions_cons_aux] at h
    have ih := interleavePositions_lt_aux i (t0 + 1) l t
    rw [List.length_cons]
    by_cases hx : x = i
    · rw [if_pos hx] at h
      rcases (mem_cons_iff_aux _ _ _).mp h with h | h
      · omega
      · have := ih h
        omega
    · rw [if_neg hx] at h
      have := ih h
      omega

/-- One more bit at the bottom doubles every earlier place value. -/
private theorem interleaveSpread_succ_aux (j : ℕ) : ∀ (P : List ℕ) (c : ℤ), (∀ t ∈ P, t ≤ j) →
    Numbers.interleaveSpread (j + 1) P c = 2 * Numbers.interleaveSpread j P c
  | [], _, _ => rfl
  | t :: P, c, h => by
    have ht : t ≤ j := h t (List.Mem.head _)
    have ih := interleaveSpread_succ_aux j P (c / 2) (fun s hs => h s (List.Mem.tail _ hs))
    rw [interleaveSpread_cons_aux, interleaveSpread_cons_aux, ih, show j + 1 - t = (j - t) + 1 by omega, pow_succ]
    ring

private theorem interleaveSum_nil_aux : ∀ (i : ℕ) (cs : List ℤ), Numbers.interleaveSum [] i cs = 0
  | _, [] => rfl
  | i, c :: rest => by
    rw [interleaveSum_cons_aux, interleaveSum_nil_aux (i + 1) rest]
    all_goals rfl

/-- One more split axis `a`: the sum is the low bit of the entry of axis `a`, plus twice the sum on the entries with that
entry halved. -/
private theorem interleaveSum_snoc_aux (axes : List ℕ) (a : ℕ) : ∀ (i : ℕ) (cs : List ℤ),
    Numbers.interleaveSum (axes ++ [a]) i cs = lowBit a i cs + 2 * Numbers.interleaveSum axes i (halveAt a i cs)
  | _, [] => rfl
  | i, c :: rest => by
    have hlt : ∀ t ∈ (Numbers.interleavePositions i 1 axes).reverse, t ≤ axes.length := by
      intro t ht
      have h := interleavePositions_lt_aux i 1 axes t (mem_reverse_aux _ ht)
      omega
    rw [interleaveSum_cons_aux, lowBit_cons_aux, halveAt_cons_aux, interleaveSum_cons_aux,
      interleaveSum_snoc_aux axes a (i + 1) rest, interleavePositions_snoc_aux, length_append_aux]
    show Numbers.interleaveSpread (axes.length + 1) _ c + _ = _
    by_cases h : a = i
    · rw [if_pos h, if_pos h.symm, if_pos h.symm, reverse_snoc_aux, interleaveSpread_cons_aux,
        interleaveSpread_succ_aux _ _ _ hlt, show axes.length + 1 - (1 + axes.length) = 0 by omega, pow_zero]
      ring
    · rw [if_neg h, if_neg (fun h' : i = a => h h'.symm), if_neg (fun h' : i = a => h h'.symm), List.append_nil,
        interleaveSpread_succ_aux _ _ _ hlt]
      ring

private theorem lowBit_zero_aux (a : ℕ) : ∀ (i : ℕ) (cs : List ℤ), a < i → lowBit a i cs = 0
  | _, [], _ => rfl
  | i, c :: rest, h => by
    rw [lowBit_cons_aux, if_neg (show ¬ (i = a) by omega), lowBit_zero_aux a (i + 1) rest (by omega)]
    all_goals rfl

private theorem lowBit_getD_aux (a : ℕ) : ∀ (i : ℕ) (cs : List ℤ), i ≤ a → a < i + cs.length →
    lowBit a i cs = ((cs.getD (a - i) 0) % 2).toNat
  | i, [], h1, h2 => by
    simp only [List.length_nil] at h2
    omega
  | i, c :: rest, h1, h2 => by
    rw [lowBit_cons_aux]
    by_cases h : i = a
    · rw [if_pos h, lowBit_zero_aux a (i + 1) rest (by omega), show a - i = 0 by omega, getD_cons_zero_aux,
        Nat.add_zero]
    · rw [if_neg h, lowBit_getD_aux a (i + 1) rest (by omega) (by simp only [List.length_cons] at h2; omega),
        show a - i = (a - (i + 1)) + 1 by omega, getD_cons_succ_aux, Nat.zero_add]

private theorem lowBit_coords_aux (c : Fin d → ℕ) (a : Fin d) :
    lowBit (a : ℕ) 0 ((List.finRange d).map fun i => (c i : ℤ)) = c a % 2 := by
  have ha := a.isLt
  rw [lowBit_getD_aux (a : ℕ) 0 ((List.finRange d).map fun i => (c i : ℤ)) (Nat.zero_le _)
    (by rw [finRange_map_length_aux]; omega), show (a : ℕ) - 0 = (a : ℕ) by omega, finRange_map_getD_fin_aux]
  have h2 : ((c a : ℕ) : ℤ) % 2 = ((c a % 2 : ℕ) : ℤ) := by omega
  rw [h2, Int.toNat_natCast]

private theorem halveAt_length_aux (a : ℕ) : ∀ (i : ℕ) (cs : List ℤ), (halveAt a i cs).length = cs.length
  | _, [] => rfl
  | i, _ :: rest => by
    rw [halveAt_cons_aux, List.length_cons, List.length_cons, halveAt_length_aux a (i + 1) rest]

private theorem halveAt_getD_aux (a : ℕ) : ∀ (i : ℕ) (cs : List ℤ) (t : ℕ), t < cs.length →
    (halveAt a i cs).getD t 0 = if i + t = a then cs.getD t 0 / 2 else cs.getD t 0
  | _, [], t, h => absurd h (Nat.not_lt_zero t)
  | i, c :: rest, 0, _ => by
    rw [halveAt_cons_aux, getD_cons_zero_aux, getD_cons_zero_aux, Nat.add_zero]
  | i, c :: rest, t + 1, h => by
    rw [halveAt_cons_aux, getD_cons_succ_aux, getD_cons_succ_aux,
      halveAt_getD_aux a (i + 1) rest t (by simp only [List.length_cons] at h; omega),
      show i + 1 + t = i + (t + 1) by omega]

private theorem halveAt_coords_aux (c : Fin d → ℕ) (a : Fin d) :
    halveAt (a : ℕ) 0 ((List.finRange d).map fun i => (c i : ℤ)) =
      (List.finRange d).map fun i => ((Function.update c a (c a / 2) i : ℕ) : ℤ) := by
  refine ext_getD_aux 0 _ _ (by rw [halveAt_length_aux, finRange_map_length_aux, finRange_map_length_aux])
    (fun t ht => ?_)
  rw [halveAt_length_aux, finRange_map_length_aux] at ht
  rw [halveAt_getD_aux (a : ℕ) 0 ((List.finRange d).map fun i => (c i : ℤ)) t (by rw [finRange_map_length_aux]; exact ht),
    finRange_map_getD_aux _ 0 t ht, finRange_map_getD_aux _ 0 t ht, Nat.zero_add]
  by_cases h : t = (a : ℕ)
  · have ha : (⟨t, ht⟩ : Fin d) = a := Fin.ext h
    rw [if_pos h, ha, Function.update_self]
    first
    | omega
    | (push_cast; rfl)
    | simp
  · have ha : (⟨t, ht⟩ : Fin d) ≠ a := fun h' => h (congrArg Fin.val h')
    rw [if_neg h, Function.update_of_ne ha]

/-- `2^j` plus `interleaveSum` on the first `j` split axes is the heap code of `interleave`, for every `c`. -/
private theorem interleaveSum_eq_aux (ax : ℕ → Fin d) : ∀ (j : ℕ) (c : Fin d → ℕ),
    2 ^ j + Numbers.interleaveSum ((List.range j).map fun t => ((ax t : Fin d) : ℕ)) 0
        ((List.finRange d).map fun i => (c i : ℤ)) = enc (interleave ax j c)
  | 0, c => by
    show 2 ^ 0 + Numbers.interleaveSum [] 0 ((List.finRange d).map fun i => (c i : ℤ)) = enc []
    rw [interleaveSum_nil_aux]
    all_goals rfl
  | j + 1, c => by
    have ih := interleaveSum_eq_aux ax j (Function.update c (ax j) (c (ax j) / 2))
    have hbit : bit (c (ax j) % 2 == 1) = c (ax j) % 2 := by
      have h0 : c (ax j) % 2 = 0 ∨ c (ax j) % 2 = 1 := by omega
      rcases h0 with h0 | h0 <;> rw [h0] <;> first | rfl | decide
    rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, interleaveSum_snoc_aux,
      lowBit_coords_aux, halveAt_coords_aux]
    show _ = 2 * enc (interleave ax j (Function.update c (ax j) (c (ax j) / 2))) + bit (c (ax j) % 2 == 1)
    rw [hbit, ← ih, pow_succ]
    ring

private theorem interleaveCoords_aux (ax : ℕ → Fin d) (j : ℕ) (c : Fin d → ℕ) :
    Numbers.interleaveCoords ((List.range j).map fun t => ((ax t : Fin d) : ℕ))
        ((List.finRange d).map fun i => (c i : ℤ)) = Numbers.HeapCode.mk (enc (interleave ax j c)) := by
  rw [← interleaveSum_eq_aux ax j c]
  show Numbers.HeapCode.mk (2 ^ ((List.range j).map fun t => ((ax t : Fin d) : ℕ)).length + _) = _
  rw [List.length_map, List.length_range]

/-! ### `coordsLabel`: the grid test and the refusals -/

private theorem offGrid_none_aux : ∀ (i : ℕ) (cs : List ℤ) (ns : List ℕ), cs.length = ns.length →
    (Numbers.coordsLabelOffGrid i cs ns = none ↔ ∀ t < cs.length, 0 ≤ cs.getD t 0 ∧ cs.getD t 0 < 2 ^ ns.getD t 0)
  | _, [], [], _ => ⟨fun _ t ht => absurd ht (Nat.not_lt_zero t), fun _ => rfl⟩
  | _, [], _ :: _, h => absurd h (Nat.succ_ne_zero _).symm
  | _, _ :: _, [], h => absurd h (Nat.succ_ne_zero _)
  | i, c :: cs, n :: ns, h => by
    have hl : cs.length = ns.length := by simp only [List.length_cons] at h; omega
    have hstep : Numbers.coordsLabelOffGrid i (c :: cs) (n :: ns) =
        if c < 0 ∨ (2 : ℤ) ^ n ≤ c then some (i, c, n) else Numbers.coordsLabelOffGrid (i + 1) cs ns := rfl
    rw [hstep]
    by_cases hb : c < 0 ∨ (2 : ℤ) ^ n ≤ c
    · rw [if_pos hb]
      constructor
      · intro h'
        cases h'
      · intro hall
        have h0 := hall 0 (by simp)
        rw [getD_cons_zero_aux, getD_cons_zero_aux] at h0
        omega
    · rw [if_neg hb, offGrid_none_aux (i + 1) cs ns hl]
      constructor
      · intro hall t ht
        cases t with
        | zero =>
          rw [getD_cons_zero_aux, getD_cons_zero_aux]
          omega
        | succ t =>
          rw [getD_cons_succ_aux, getD_cons_succ_aux]
          exact hall t (by simp only [List.length_cons] at ht; omega)
      · intro hall t ht
        have h1 := hall (t + 1) (by simp only [List.length_cons]; omega)
        rw [getD_cons_succ_aux, getD_cons_succ_aux] at h1
        exact h1

private theorem coordsLabel_ok_aux (rb : Numbers.RootBox) (j : ℕ) (cs : List ℤ)
    (hl : cs.length = (Numbers.axisCounts rb j).length)
    (hn : Numbers.coordsLabelOffGrid 0 cs (Numbers.axisCounts rb j) = none) :
    Numbers.coordsLabel rb j cs = Except.ok (Numbers.interleaveCoords (Numbers.splitAxes rb j) cs) := by
  have hl' : ¬ (cs.length ≠ (Numbers.axisCounts rb j).length) := fun h => h hl
  first
  | (simp only [Numbers.coordsLabel]
     rw [if_neg hl', hn]
     all_goals rfl)
  | (dsimp only [Numbers.coordsLabel]
     rw [if_neg hl', hn]
     all_goals rfl)
  | simp [Numbers.coordsLabel, hl, hn]

private theorem coordsLabel_ok_inv_aux (rb : Numbers.RootBox) (j : ℕ) (cs : List ℤ) (v : Numbers.HeapCode)
    (h : Numbers.coordsLabel rb j cs = Except.ok v) :
    cs.length = (Numbers.axisCounts rb j).length ∧
      Numbers.coordsLabelOffGrid 0 cs (Numbers.axisCounts rb j) = none ∧
      v = Numbers.interleaveCoords (Numbers.splitAxes rb j) cs := by
  first
  | simp only [Numbers.coordsLabel] at h
  | dsimp only [Numbers.coordsLabel] at h
  by_cases hl : cs.length ≠ (Numbers.axisCounts rb j).length
  · rw [if_pos hl] at h
    cases h
  · rw [if_neg hl] at h
    cases hn : Numbers.coordsLabelOffGrid 0 cs (Numbers.axisCounts rb j) with
    | none =>
      rw [hn] at h
      have h' : Except.ok (Numbers.interleaveCoords (Numbers.splitAxes rb j) cs) =
          (Except.ok v : Except Numbers.NumRefusal Numbers.HeapCode) := h
      exact ⟨by omega, rfl, (Except.ok.inj h').symm⟩
    | some r =>
      obtain ⟨i, c, n⟩ := r
      rw [hn] at h
      have h' : (Except.error (Numbers.NumRefusal.OffGrid i c n) : Except Numbers.NumRefusal Numbers.HeapCode) =
          Except.ok v := h
      cases h'

/-- `coordsLabel` on a root box with split axes `ax`: the twin of `interleave` on the grid, refused off it. -/
private theorem coordsLabel_aux (rb : Numbers.RootBox) (j : ℕ) (ax : ℕ → Fin d)
    (hS : Numbers.splitAxes rb j = (List.range j).map fun t => ((ax t : Fin d) : ℕ))
    (hA : Numbers.axisCounts rb j = (List.finRange d).map fun i => nCuts ax j i) (cs : List ℤ) :
    (∀ v : Numbers.HeapCode, Numbers.coordsLabel rb j cs = Except.ok v ↔
      ∃ c : Fin d → ℕ, (∀ i, c i < 2 ^ nCuts ax j i) ∧ cs = (List.finRange d).map (fun i => (c i : ℤ)) ∧
        v = Numbers.HeapCode.mk (enc (interleave ax j c))) ∧
    ((∀ c : Fin d → ℕ, (∀ i, c i < 2 ^ nCuts ax j i) → cs ≠ (List.finRange d).map (fun i => (c i : ℤ))) →
      ∃ r : Numbers.NumRefusal, Numbers.coordsLabel rb j cs = Except.error r) := by
  have hns : (Numbers.axisCounts rb j).length = d := by rw [hA, finRange_map_length_aux]
  have hfwd : ∀ v : Numbers.HeapCode, Numbers.coordsLabel rb j cs = Except.ok v →
      ∃ c : Fin d → ℕ, (∀ i, c i < 2 ^ nCuts ax j i) ∧ cs = (List.finRange d).map (fun i => (c i : ℤ)) ∧
        v = Numbers.HeapCode.mk (enc (interleave ax j c)) := by
    intro v hv
    obtain ⟨hl, hn, hvi⟩ := coordsLabel_ok_inv_aux rb j cs v hv
    have hcl : cs.length = d := by rw [hl, hns]
    have hall := (offGrid_none_aux 0 cs (Numbers.axisCounts rb j) hl).mp hn
    rw [hcl] at hall
    have hcs : cs = (List.finRange d).map fun (i : Fin d) => (((cs.getD (i : ℕ) 0).toNat : ℕ) : ℤ) := by
      refine ext_getD_aux 0 _ _ (by rw [hcl, finRange_map_length_aux]) (fun t ht => ?_)
      rw [hcl] at ht
      rw [finRange_map_getD_aux _ 0 t ht]
      exact (Int.toNat_of_nonneg (hall t ht).1).symm
    have hgrid : ∀ i : Fin d, (cs.getD (i : ℕ) 0).toNat < 2 ^ nCuts ax j i := by
      intro i
      obtain ⟨h0, h1⟩ := hall (i : ℕ) i.isLt
      rw [hA, finRange_map_getD_fin_aux] at h1
      have h2 : (((cs.getD (i : ℕ) 0).toNat : ℕ) : ℤ) < ((2 ^ nCuts ax j i : ℕ) : ℤ) := by
        rw [Int.toNat_of_nonneg h0]
        first
        | exact_mod_cast h1
        | (rw [Nat.cast_pow, Nat.cast_ofNat]; exact h1)
      exact_mod_cast h2
    refine ⟨fun i => (cs.getD (i : ℕ) 0).toNat, hgrid, hcs, ?_⟩
    rw [hvi, hS]
    exact (congrArg (Numbers.interleaveCoords ((List.range j).map fun t => ((ax t : Fin d) : ℕ))) hcs).trans
      (interleaveCoords_aux ax j _)
  refine ⟨fun v => ⟨hfwd v, ?_⟩, fun hno => ?_⟩
  · rintro ⟨c, hc, rfl, rfl⟩
    have hl : ((List.finRange d).map fun i => (c i : ℤ)).length = (Numbers.axisCounts rb j).length := by
      rw [finRange_map_length_aux, hns]
    have hn : Numbers.coordsLabelOffGrid 0 ((List.finRange d).map fun i => (c i : ℤ)) (Numbers.axisCounts rb j) =
        none := by
      refine (offGrid_none_aux 0 _ _ hl).mpr (fun t ht => ?_)
      rw [finRange_map_length_aux] at ht
      rw [finRange_map_getD_aux _ 0 t ht, hA, finRange_map_getD_aux _ 0 t ht]
      have h1 := hc ⟨t, ht⟩
      refine ⟨by omega, ?_⟩
      exact_mod_cast h1
    rw [coordsLabel_ok_aux rb j _ hl hn, hS, interleaveCoords_aux]
  · cases h : Numbers.coordsLabel rb j cs with
    | error r => exact ⟨r, rfl⟩
    | ok v =>
      obtain ⟨c, hc, hcs, -⟩ := hfwd v h
      exact absurd hcs (hno c hc)

variable [NeZero d]

/-- **C = F: `axisCounts` is `n_i(j)`** (Prop-NeighbourLabels, the counts `n_i(j) = |{t ≤ j : ι_t = i}|`). On a root
box of `d ≥ 1` axes, `axisCounts rb j` lists `nCuts ax j i` over the axes `i`, `ax` the root's split axes. -/
theorem axisCounts_eq_nCuts (rb : Numbers.RootBox) (he : rb.exponents.length = d) (j : ℕ) :
    Numbers.axisCounts rb j = (List.finRange d).map fun i =>
      nCuts (Aspect.splitAxis (fun k : Fin d => (2 : ℝ) ^ rb.exponents.getD (k : ℕ) 0)) j i :=
  axisCounts_aux rb he j (Aspect.splitAxis (fun k : Fin d => (2 : ℝ) ^ rb.exponents.getD (k : ℕ) 0))
    (Numbers.splitAxes_eq_splitAxis rb he j)

/-- **C = F: `labelCoords` is `c(u)`** (Prop-NeighbourLabels (ii)). On a root box of `d ≥ 1` axes, the grid
coordinates that `labelCoords` reads off the heap code of the label `p` are `coord ax p i` over the axes `i`, in `ℤ`. -/
theorem labelCoords_eq_coord (rb : Numbers.RootBox) (he : rb.exponents.length = d) (p : Label) :
    Numbers.labelCoords rb (Numbers.HeapCode.mk (enc p)) = (List.finRange d).map fun i =>
      ((coord (Aspect.splitAxis (fun k : Fin d => (2 : ℝ) ^ rb.exponents.getD (k : ℕ) 0)) p i : ℕ) : ℤ) :=
  labelCoords_aux rb he (Aspect.splitAxis (fun k : Fin d => (2 : ℝ) ^ rb.exponents.getD (k : ℕ) 0))
    (Numbers.splitAxes_eq_splitAxis rb he) p

/-- **C = F: `interleaveCoords` is `interleave`** (Prop-NeighbourLabels (ii), the inverse). On a root box of `d ≥ 1`
axes, for a grid point `c`, `c_i < 2^{n_i(j)}`, `interleaveCoords` on the first `j` split axes and the list of `c` is the
heap code of `interleave ax j c`. -/
theorem interleaveCoords_eq_interleave (rb : Numbers.RootBox) (he : rb.exponents.length = d) (j : ℕ)
    (c : Fin d → ℕ)
    (hc : ∀ i, c i < 2 ^ nCuts (Aspect.splitAxis (fun k : Fin d => (2 : ℝ) ^ rb.exponents.getD (k : ℕ) 0)) j i) :
    Numbers.interleaveCoords (Numbers.splitAxes rb j) ((List.finRange d).map fun i => (c i : ℤ)) =
      Numbers.HeapCode.mk
        (enc (interleave (Aspect.splitAxis (fun k : Fin d => (2 : ℝ) ^ rb.exponents.getD (k : ℕ) 0)) j c)) := by
  have _hc := hc
  rw [Numbers.splitAxes_eq_splitAxis rb he]
  exact interleaveCoords_aux (Aspect.splitAxis (fun k : Fin d => (2 : ℝ) ^ rb.exponents.getD (k : ℕ) 0)) j c

/-- **C = F: `coordsLabel` is `interleave` on the grid, refused off it** (Prop-NeighbourLabels (ii)). On a root box of
`d ≥ 1` axes, `coordsLabel rb j cs` succeeds exactly when `cs` is the list of a grid point `c` (one coordinate per
axis, each in `[0, 2^{n_i(j)})`), and then returns the heap code of `interleave ax j c`; otherwise it is refused. -/
theorem coordsLabel_eq_interleave (rb : Numbers.RootBox) (he : rb.exponents.length = d) (j : ℕ) (cs : List ℤ) :
    (∀ v : Numbers.HeapCode, Numbers.coordsLabel rb j cs = Except.ok v ↔
      ∃ c : Fin d → ℕ,
        (∀ i, c i < 2 ^ nCuts (Aspect.splitAxis (fun k : Fin d => (2 : ℝ) ^ rb.exponents.getD (k : ℕ) 0)) j i) ∧
        cs = (List.finRange d).map (fun i => (c i : ℤ)) ∧
        v = Numbers.HeapCode.mk
          (enc (interleave (Aspect.splitAxis (fun k : Fin d => (2 : ℝ) ^ rb.exponents.getD (k : ℕ) 0)) j c))) ∧
    ((∀ c : Fin d → ℕ,
        (∀ i, c i < 2 ^ nCuts (Aspect.splitAxis (fun k : Fin d => (2 : ℝ) ^ rb.exponents.getD (k : ℕ) 0)) j i) →
        cs ≠ (List.finRange d).map (fun i => (c i : ℤ))) →
      ∃ r : Numbers.NumRefusal, Numbers.coordsLabel rb j cs = Except.error r) :=
  coordsLabel_aux rb j (Aspect.splitAxis (fun k : Fin d => (2 : ℝ) ^ rb.exponents.getD (k : ℕ) 0))
    (Numbers.splitAxes_eq_splitAxis rb he j) (axisCounts_eq_nCuts rb he j) cs

end CEqF

/-! ## (B) C = F, continued: `neighbourLabels` (Prop-NeighbourLabels (iii), from the label alone)

`gridAround` lists its vectors in the strict lexicographic order, the first axis the most significant (`LexLt`); the
filter `v != c(u)` and the offsets `v - c(u)` keep that order, and on a grid vector `interleaveCoords` is the heap code
of `interleave` (`interleaveCoords_aux`). -/

section NeighbourCEqF

/-- `l` is strictly sorted for `R`: each entry is `R`-before every later entry. -/
private def SortedBy {α : Type} (R : α → α → Prop) : List α → Prop
  | [] => True
  | x :: xs => (∀ y ∈ xs, R x y) ∧ SortedBy R xs

/-- The strict lexicographic order on integer vectors, the first entry the most significant. -/
private def LexLt : List ℤ → List ℤ → Prop
  | x :: xs, y :: ys => x < y ∨ (x = y ∧ LexLt xs ys)
  | _, _ => False

/-- The offset `v - c` of an integer vector from the grid point `c`, axis by axis. -/
private def offsetOf (c : Fin d → ℕ) (v : List ℤ) : Fin d → ℤ := fun i => v.getD (i : ℕ) 0 - (c i : ℤ)

private theorem getElem_mem_aux {α : Type} : ∀ (l : List α) (i : ℕ) (h : i < l.length), l[i]'h ∈ l
  | [], i, h => absurd h (Nat.not_lt_zero i)
  | _ :: _, 0, _ => List.Mem.head _
  | _ :: xs, i + 1, h => List.Mem.tail _ (getElem_mem_aux xs i (by simp only [List.length_cons] at h; omega))

/-- Of two positions of a strictly sorted list, the earlier entry is `R`-before the later one. -/
private theorem sortedBy_getElem_aux {α : Type} (R : α → α → Prop) : ∀ (l : List α), SortedBy R l →
    ∀ (a b : ℕ) (ha : a < l.length) (hb : b < l.length), a < b → R (l[a]'ha) (l[b]'hb)
  | [], _, a, _, ha, _, _ => absurd ha (Nat.not_lt_zero a)
  | _ :: _, _, 0, 0, _, _, hab => absurd hab (Nat.lt_irrefl 0)
  | x :: xs, hs, 0, b + 1, _, hb, _ => by
    have hs' : (∀ y ∈ xs, R x y) ∧ SortedBy R xs := hs
    exact hs'.1 _ (getElem_mem_aux xs b (by simp only [List.length_cons] at hb; omega))
  | _ :: _, _, _ + 1, 0, _, _, hab => absurd hab (Nat.not_lt_zero _)
  | x :: xs, hs, a + 1, b + 1, ha, hb, hab => by
    have hs' : (∀ y ∈ xs, R x y) ∧ SortedBy R xs := hs
    exact sortedBy_getElem_aux R xs hs'.2 a b (by simp only [List.length_cons] at ha; omega)
      (by simp only [List.length_cons] at hb; omega) (by omega)

private theorem sortedBy_append_aux {α : Type} (R : α → α → Prop) : ∀ (l₁ l₂ : List α), SortedBy R l₁ →
    SortedBy R l₂ → (∀ x ∈ l₁, ∀ y ∈ l₂, R x y) → SortedBy R (l₁ ++ l₂)
  | [], _, _, h₂, _ => by
    rw [List.nil_append]
    exact h₂
  | x :: l₁, l₂, h₁, h₂, h₁₂ => by
    have h₁' : (∀ y ∈ l₁, R x y) ∧ SortedBy R l₁ := h₁
    rw [List.cons_append]
    show (∀ y ∈ l₁ ++ l₂, R x y) ∧ SortedBy R (l₁ ++ l₂)
    refine ⟨fun y hy => ?_,
      sortedBy_append_aux R l₁ l₂ h₁'.2 h₂ fun a ha b hb => h₁₂ a (List.Mem.tail _ ha) b hb⟩
    rcases (mem_append_iff_aux y l₁ l₂).mp hy with hy | hy
    · exact h₁'.1 y hy
    · exact h₁₂ x (List.Mem.head _) y hy

private theorem sortedBy_map_aux {α β : Type} (R : α → α → Prop) (S : β → β → Prop) (f : α → β) :
    ∀ l : List α, SortedBy R l → (∀ x ∈ l, ∀ y ∈ l, R x y → S (f x) (f y)) → SortedBy S (l.map f)
  | [], _, _ => True.intro
  | x :: l, h, hf => by
    have h' : (∀ y ∈ l, R x y) ∧ SortedBy R l := h
    rw [List.map_cons]
    show (∀ y ∈ l.map f, S (f x) y) ∧ SortedBy S (l.map f)
    refine ⟨fun y hy => ?_, sortedBy_map_aux R S f l h'.2
      fun a ha b hb hab => hf a (List.Mem.tail _ ha) b (List.Mem.tail _ hb) hab⟩
    obtain ⟨z, hz, hzy⟩ := List.mem_map.mp hy
    subst hzy
    exact hf x (List.Mem.head _) z (List.Mem.tail _ hz) (h'.1 z hz)

private theorem sortedBy_filter_aux {α : Type} (R : α → α → Prop) (Q : α → Bool) :
    ∀ l : List α, SortedBy R l → SortedBy R (l.filter Q)
  | [], _ => True.intro
  | x :: l, h => by
    have h' : (∀ y ∈ l, R x y) ∧ SortedBy R l := h
    by_cases hx : Q x = true
    · rw [filter_cons_pos_aux Q x l hx]
      show (∀ y ∈ l.filter Q, R x y) ∧ SortedBy R (l.filter Q)
      exact ⟨fun y hy => h'.1 y ((mem_filter_aux Q y l).mp hy).1, sortedBy_filter_aux R Q l h'.2⟩
    · rw [filter_cons_neg_aux Q x l hx]
      exact sortedBy_filter_aux R Q l h'.2

/-- The blocks `g x` of a flat map, each sorted, and in the order of a sorted `xs`, give a sorted list. -/
private theorem sortedBy_flatMap_aux {α β : Type} (Rx : α → α → Prop) (R : β → β → Prop) (g : α → List β)
    (hg : ∀ x, SortedBy R (g x)) (hcross : ∀ x x', Rx x x' → ∀ v ∈ g x, ∀ w ∈ g x', R v w) :
    ∀ xs : List α, SortedBy Rx xs → SortedBy R (xs.flatMap g)
  | [], _ => by
    first
    | exact True.intro
    | (rw [List.flatMap_nil]; exact True.intro)
    | (simp only [List.flatMap_nil]; exact True.intro)
  | x :: xs, h => by
    have h' : (∀ y ∈ xs, Rx x y) ∧ SortedBy Rx xs := h
    rw [flatMap_cons_aux]
    refine sortedBy_append_aux R (g x) (xs.flatMap g) (hg x) (sortedBy_flatMap_aux Rx R g hg hcross xs h'.2) ?_
    intro v hv w hw
    obtain ⟨x', hx', hw'⟩ := (mem_flatMap_aux g w xs).mp hw
    exact hcross x x' (h'.1 x' hx') v hv w hw'

/-- `gridAround` lists its vectors in the strict lexicographic order, the first axis varying slowest. -/
private theorem sorted_gridAround_aux : ∀ (cs : List ℤ) (ns : List ℕ), SortedBy LexLt (Numbers.gridAround cs ns)
  | [], _ => by
    show (∀ y ∈ ([] : List (List ℤ)), LexLt [] y) ∧ SortedBy LexLt []
    exact ⟨fun _ h => (by cases h), True.intro⟩
  | _ :: _, [] => by
    show (∀ y ∈ ([] : List (List ℤ)), LexLt [] y) ∧ SortedBy LexLt []
    exact ⟨fun _ h => (by cases h), True.intro⟩
  | c :: cs, n :: ns => by
    obtain ⟨q, -, hg⟩ := gridAround_cons_aux c cs n ns
    rw [hg]
    have h3 : SortedBy (fun x y : ℤ => x < y) [c - 1, c, c + 1] := by
      show (∀ y ∈ [c, c + 1], c - 1 < y) ∧ (∀ y ∈ [c + 1], c < y) ∧ (∀ y ∈ ([] : List ℤ), c + 1 < y) ∧ True
      refine ⟨fun y hy => ?_, fun y hy => ?_, fun y hy => (by cases hy), True.intro⟩
      · cases hy with
        | head => omega
        | tail _ hy =>
          cases hy with
          | head => omega
          | tail _ hy => cases hy
      · cases hy with
        | head => omega
        | tail _ hy => cases hy
    refine sortedBy_flatMap_aux (fun x y : ℤ => x < y) LexLt
      (fun x => (Numbers.gridAround cs ns).map fun xs => x :: xs) (fun x => ?_) ?_ _
      (sortedBy_filter_aux _ q _ h3)
    · exact sortedBy_map_aux LexLt LexLt (fun xs => x :: xs) _ (sorted_gridAround_aux cs ns)
        (fun a _ b _ hab => by
          show x < x ∨ (x = x ∧ LexLt a b)
          exact Or.inr ⟨rfl, hab⟩)
    · intro x x' hxx' v hv w hw
      obtain ⟨v', -, rfl⟩ := List.mem_map.mp hv
      obtain ⟨w', -, rfl⟩ := List.mem_map.mp hw
      show x < x' ∨ (x = x' ∧ LexLt v' w')
      exact Or.inl hxx'

/-- Two vectors in the strict lexicographic order first differ at a position `k` of the first, smaller there. -/
private theorem lexLt_index_aux : ∀ (v w : List ℤ), LexLt v w →
    ∃ k, k < v.length ∧ (∀ t < k, v.getD t 0 = w.getD t 0) ∧ v.getD k 0 < w.getD k 0
  | x :: v, y :: w, h => by
    have h' : x < y ∨ (x = y ∧ LexLt v w) := h
    rcases h' with hxy | ⟨hxy, hvw⟩
    · refine ⟨0, by simp, fun t ht => absurd ht (Nat.not_lt_zero t), ?_⟩
      rw [getD_cons_zero_aux, getD_cons_zero_aux]
      exact hxy
    · obtain ⟨k, hk, hkt, hkl⟩ := lexLt_index_aux v w hvw
      refine ⟨k + 1, by simp only [List.length_cons]; omega, fun t ht => ?_, ?_⟩
      · cases t with
        | zero =>
          rw [getD_cons_zero_aux, getD_cons_zero_aux]
          exact hxy
        | succ t =>
          rw [getD_cons_succ_aux, getD_cons_succ_aux]
          exact hkt t (by omega)
      · rw [getD_cons_succ_aux, getD_cons_succ_aux]
        exact hkl
  | [], _, h => False.elim h
  | _ :: _, [], h => False.elim h

private theorem map_eq_map_map_aux {α β γ : Type} (f : α → γ) (h : α → β) (g : β → γ) :
    ∀ l : List α, (∀ v ∈ l, f v = g (h v)) → l.map f = (l.map h).map g
  | [], _ => rfl
  | v :: l, hv => by
    simp only [List.map_cons]
    rw [hv v (List.Mem.head _), map_eq_map_map_aux f h g l fun w hw => hv w (List.Mem.tail _ hw)]

/-- `neighbourLabels`' core, for any grid point `c` and any test `Q` of `v ≠ c`: the offsets of the vectors of
`gridAround c n` that pass `Q` are the `e ≠ 0` in `{-1, 0, 1}^d` with `c + e` in the grid, in the lexicographic
order, and `interleaveCoords` sends each such vector to the heap code of `interleave` at `c + e`. -/
private theorem neighbour_core_aux (ax : ℕ → Fin d) (j : ℕ) (c : Fin d → ℕ) (Q : List ℤ → Bool)
    (hQ : ∀ v, Q v = true ↔ v ≠ (List.finRange d).map fun i => (c i : ℤ)) :
    ∃ es : List (Fin d → ℤ),
      (∀ e : Fin d → ℤ, e ∈ es ↔ (∀ i, -1 ≤ e i ∧ e i ≤ 1) ∧ (∃ i, e i ≠ 0) ∧
        ∀ i, 0 ≤ (c i : ℤ) + e i ∧ (c i : ℤ) + e i < 2 ^ nCuts ax j i) ∧
      (∀ (a b : ℕ) (ha : a < es.length) (hb : b < es.length), a < b →
        ∃ k : Fin d, (∀ i : Fin d, i < k → es[a] i = es[b] i) ∧ es[a] k < es[b] k) ∧
      ((Numbers.gridAround ((List.finRange d).map fun i => (c i : ℤ))
          ((List.finRange d).map fun i => nCuts ax j i)).filter Q).map
          (fun v => Numbers.interleaveCoords ((List.range j).map fun t => ((ax t : Fin d) : ℕ)) v) =
        es.map fun e => Numbers.HeapCode.mk (enc (interleave ax j fun i => ((c i : ℤ) + e i).toNat)) := by
  have hspec : ∀ v : List ℤ, v ∈ Numbers.gridAround ((List.finRange d).map fun i => (c i : ℤ))
      ((List.finRange d).map fun i => nCuts ax j i) ↔
      ∃ e : Fin d → ℤ, (∀ i, -1 ≤ e i ∧ e i ≤ 1) ∧
        (∀ i, 0 ≤ (c i : ℤ) + e i ∧ (c i : ℤ) + e i < 2 ^ nCuts ax j i) ∧
        v = (List.finRange d).map fun i => (c i : ℤ) + e i :=
    (gridAround_spec (fun i => (c i : ℤ)) (fun i => nCuts ax j i)).1
  have htoE : ∀ e : Fin d → ℤ, offsetOf c ((List.finRange d).map fun i => (c i : ℤ) + e i) = e := by
    intro e
    funext i
    have h : ((List.finRange d).map fun i => (c i : ℤ) + e i).getD (i : ℕ) 0 = (c i : ℤ) + e i :=
      finRange_map_getD_fin_aux (fun i => (c i : ℤ) + e i) 0 i
    show ((List.finRange d).map fun i => (c i : ℤ) + e i).getD (i : ℕ) 0 - (c i : ℤ) = e i
    rw [h]
    all_goals omega
  have hlenfl : ∀ v ∈ (Numbers.gridAround ((List.finRange d).map fun i => (c i : ℤ))
      ((List.finRange d).map fun i => nCuts ax j i)).filter Q, v.length = d := by
    intro v hv
    obtain ⟨hvg, -⟩ := (mem_filter_aux Q v _).mp hv
    obtain ⟨e, -, -, rfl⟩ := (hspec v).mp hvg
    exact finRange_map_length_aux _
  refine ⟨((Numbers.gridAround ((List.finRange d).map fun i => (c i : ℤ))
      ((List.finRange d).map fun i => nCuts ax j i)).filter Q).map (offsetOf c), fun e => ?_, ?_, ?_⟩
  · -- the offsets are the nonzero `e` with `c + e` in the grid
    constructor
    · intro he
      obtain ⟨v, hv, hve⟩ := List.mem_map.mp he
      obtain ⟨hvg, hvQ⟩ := (mem_filter_aux Q v _).mp hv
      obtain ⟨e', he1, he2, hv'⟩ := (hspec v).mp hvg
      subst hv'
      have hee : e' = e := (htoE e').symm.trans hve
      rw [← hee]
      refine ⟨he1, ?_, he2⟩
      apply Classical.byContradiction
      intro hno
      apply (hQ _).mp hvQ
      exact congrArg (fun f : Fin d → ℤ => (List.finRange d).map f)
        (funext fun i => by
          have h0 : e' i = 0 := Classical.byContradiction fun hi => hno ⟨i, hi⟩
          show (c i : ℤ) + e' i = (c i : ℤ)
          omega)
    · rintro ⟨he1, ⟨i0, hi0⟩, he2⟩
      have hvg := (hspec ((List.finRange d).map fun i => (c i : ℤ) + e i)).mpr ⟨e, he1, he2, rfl⟩
      have hne : ((List.finRange d).map fun i => (c i : ℤ) + e i) ≠ (List.finRange d).map fun i => (c i : ℤ) := by
        intro h
        apply hi0
        have h1 : ((List.finRange d).map fun i => (c i : ℤ) + e i).getD (i0 : ℕ) 0 =
            ((List.finRange d).map fun i => (c i : ℤ)).getD (i0 : ℕ) 0 := by
          rw [h]
        have h2 : ((List.finRange d).map fun i => (c i : ℤ) + e i).getD (i0 : ℕ) 0 = (c i0 : ℤ) + e i0 :=
          finRange_map_getD_fin_aux (fun i => (c i : ℤ) + e i) 0 i0
        have h3 : ((List.finRange d).map fun i => (c i : ℤ)).getD (i0 : ℕ) 0 = (c i0 : ℤ) :=
          finRange_map_getD_fin_aux (fun i => (c i : ℤ)) 0 i0
        omega
      exact List.mem_map.mpr ⟨_, (mem_filter_aux Q _ _).mpr ⟨hvg, (hQ _).mpr hne⟩, htoE e⟩
  · -- the offsets are in the strict lexicographic order
    refine sortedBy_getElem_aux
      (fun e e' : Fin d → ℤ => ∃ k : Fin d, (∀ i : Fin d, i < k → e i = e' i) ∧ e k < e' k) _ ?_
    refine sortedBy_map_aux LexLt _ (offsetOf c) _ (sortedBy_filter_aux LexLt Q _ (sorted_gridAround_aux _ _)) ?_
    intro x hx y _ hxy
    obtain ⟨k, hk, hkt, hkl⟩ := lexLt_index_aux x y hxy
    have hxd := hlenfl x hx
    have hkd : k < d := by omega
    refine ⟨⟨k, hkd⟩, fun i hi => ?_, ?_⟩
    · have hi' : (i : ℕ) < k := hi
      show x.getD (i : ℕ) 0 - (c i : ℤ) = y.getD (i : ℕ) 0 - (c i : ℤ)
      rw [hkt (i : ℕ) hi']
    · show x.getD k 0 - (c ⟨k, hkd⟩ : ℤ) < y.getD k 0 - (c ⟨k, hkd⟩ : ℤ)
      omega
  · -- on a grid vector `c + e`, `interleaveCoords` is the heap code of `interleave` at `c + e`
    refine map_eq_map_map_aux _ _ _ _ (fun v hv => ?_)
    obtain ⟨hvg, -⟩ := (mem_filter_aux Q v _).mp hv
    obtain ⟨e, -, he2, rfl⟩ := (hspec v).mp hvg
    rw [htoE e]
    show Numbers.interleaveCoords ((List.range j).map fun t => ((ax t : Fin d) : ℕ))
        ((List.finRange d).map fun i => (c i : ℤ) + e i) =
      Numbers.HeapCode.mk (enc (interleave ax j fun i => ((c i : ℤ) + e i).toNat))
    have hl : ((List.finRange d).map fun i => (c i : ℤ) + e i) =
        (List.finRange d).map fun i => ((((c i : ℤ) + e i).toNat : ℕ) : ℤ) :=
      congrArg (fun f : Fin d → ℤ => (List.finRange d).map f)
        (funext fun i => (Int.toNat_of_nonneg (he2 i).1).symm)
    rw [hl]
    exact interleaveCoords_aux ax j (fun i => ((c i : ℤ) + e i).toNat)

variable [NeZero d]

/-- **C = F: `neighbourLabels`** (its F counterpart is Prop-NeighbourLabels (iii), `prop_neighbourLabels_iii`). On a
root box of `d ≥ 1` axes, `neighbourLabels` of the heap code of the label `p` of depth `j` lists the heap codes of
`interleave ax j (c(p) + e)` over the offsets `e ∈ {-1, 0, 1}^d`, `e ≠ 0`, with `c(p) + e` in the grid, each once, in
the order of `e`: the lexicographic order of `(e_1, ..., e_d)`, the first axis varying slowest, `-1` before `0` before
`1` (of two offsets in the list, the earlier is smaller on the first axis where they differ). -/
theorem neighbourLabels_eq_interleave (rb : Numbers.RootBox) (he : rb.exponents.length = d) (p : Label) :
    ∃ es : List (Fin d → ℤ),
      (∀ e : Fin d → ℤ, e ∈ es ↔ (∀ i, -1 ≤ e i ∧ e i ≤ 1) ∧ (∃ i, e i ≠ 0) ∧
        ∀ i, 0 ≤ (coord (Aspect.splitAxis (fun k : Fin d => (2 : ℝ) ^ rb.exponents.getD (k : ℕ) 0)) p i : ℤ) + e i ∧
          (coord (Aspect.splitAxis (fun k : Fin d => (2 : ℝ) ^ rb.exponents.getD (k : ℕ) 0)) p i : ℤ) + e i <
            2 ^ nCuts (Aspect.splitAxis (fun k : Fin d => (2 : ℝ) ^ rb.exponents.getD (k : ℕ) 0)) p.length i) ∧
      (∀ (a b : ℕ) (ha : a < es.length) (hb : b < es.length), a < b →
        ∃ k : Fin d, (∀ i : Fin d, i < k → es[a] i = es[b] i) ∧ es[a] k < es[b] k) ∧
      Numbers.neighbourLabels rb (Numbers.HeapCode.mk (enc p)) =
        es.map fun e => Numbers.HeapCode.mk (enc (interleave
          (Aspect.splitAxis (fun k : Fin d => (2 : ℝ) ^ rb.exponents.getD (k : ℕ) 0)) p.length fun i =>
            ((coord (Aspect.splitAxis (fun k : Fin d => (2 : ℝ) ^ rb.exponents.getD (k : ℕ) 0)) p i : ℤ) +
              e i).toNat)) := by
  have hdep : Numbers.codeDepth (Numbers.HeapCode.mk (enc p)) = p.length := Numbers.codeDepth_enc p
  first
  | simp only [Numbers.neighbourLabels]
  | (unfold Numbers.neighbourLabels; dsimp only)
  rw [hdep, labelCoords_eq_coord rb he p, axisCounts_eq_nCuts rb he p.length,
    Numbers.splitAxes_eq_splitAxis rb he p.length]
  exact neighbour_core_aux (Aspect.splitAxis (fun k : Fin d => (2 : ℝ) ^ rb.exponents.getD (k : ℕ) 0)) p.length
    (coord (Aspect.splitAxis (fun k : Fin d => (2 : ℝ) ^ rb.exponents.getD (k : ℕ) 0)) p) _
    (fun v => by
      first
      | exact bne_iff_ne
      | simp)

end NeighbourCEqF

end ProveDog.RegularPaving.NeighbourLabels

#print axioms ProveDog.RegularPaving.NeighbourLabels.low_cons
#print axioms ProveDog.RegularPaving.NeighbourLabels.heap_bit
#print axioms ProveDog.RegularPaving.NeighbourLabels.turn_bit
#print axioms ProveDog.RegularPaving.NeighbourLabels.map_snd_turns
#print axioms ProveDog.RegularPaving.NeighbourLabels.map_fst_turns
#print axioms ProveDog.RegularPaving.NeighbourLabels.nCuts_zero
#print axioms ProveDog.RegularPaving.NeighbourLabels.nCuts_succ
#print axioms ProveDog.RegularPaving.NeighbourLabels.axisBits_cons
#print axioms ProveDog.RegularPaving.NeighbourLabels.ofBitsMSB_append
#print axioms ProveDog.RegularPaving.NeighbourLabels.coord_nil
#print axioms ProveDog.RegularPaving.NeighbourLabels.coord_cons
#print axioms ProveDog.RegularPaving.NeighbourLabels.length_axisBits
#print axioms ProveDog.RegularPaving.NeighbourLabels.coord_lt
#print axioms ProveDog.RegularPaving.NeighbourLabels.length_interleave
#print axioms ProveDog.RegularPaving.NeighbourLabels.coord_interleave
#print axioms ProveDog.RegularPaving.NeighbourLabels.interleave_coord
#print axioms ProveDog.RegularPaving.NeighbourLabels.gridEquiv_bijective
#print axioms ProveDog.RegularPaving.NeighbourLabels.prop_neighbourLabels_ii
#print axioms ProveDog.RegularPaving.NeighbourLabels.nsplit_eq_nCuts
#print axioms ProveDog.RegularPaving.NeighbourLabels.box_fst_eq
#print axioms ProveDog.RegularPaving.NeighbourLabels.mem_cell_iff
#print axioms ProveDog.RegularPaving.NeighbourLabels.labelCoordsDigits_eq_ofBitsMSB
#print axioms ProveDog.RegularPaving.NeighbourLabels.gridAround_spec
#print axioms ProveDog.RegularPaving.NeighbourLabels.axisCounts_eq_nCuts
#print axioms ProveDog.RegularPaving.NeighbourLabels.labelCoords_eq_coord
#print axioms ProveDog.RegularPaving.NeighbourLabels.interleaveCoords_eq_interleave
#print axioms ProveDog.RegularPaving.NeighbourLabels.coordsLabel_eq_interleave
#print axioms ProveDog.RegularPaving.NeighbourLabels.neighbourLabels_eq_interleave
