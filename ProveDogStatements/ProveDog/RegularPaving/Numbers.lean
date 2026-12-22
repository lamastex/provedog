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
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Data.Nat.Size

/-!
# L0 of the L1MDE spines, numbers and addresses: the statements (the Statements layer)

Map home: ProveDog.ProveDog.RegularPaving.Numbers. Of the three layers (definitions, statements, proofs), this is the
`ProveDogStatements` layer: every theorem of the proof module, with the SAME name and statement and a `sorry` body. It
imports only Defs layers (its own, for the computable twin of `L1mdeNumbers.hs`; Labels', for `Label`, `enc`, `dec`,
`depth`, `AncOrSelf` and `join`; Aspect's and Locate's, for the regular scheme on a general root box: `splitAxis`, `box`,
`cell`, `locate`) and Mathlib, never a proof module, and it is never imported together with the proof module. It is its
own Lake target, outside `lake check` (`sorryAx` is not a standard axiom): comparator's challenge side.

- The dyadic laws: `mkDyadic` canonical and value-preserving, one canonical form per value, `addD`, `negD`, `subD`,
  `mulD`, `mulPow2` the rational operations, `floorD` the floor, the order the rationals' order, `bitLengthNat` Mathlib's
  `Nat.size`, `rationalToDyadic` the inverse of the value on dyadic rationals, `ulpExp` Java's `Math.ulp` exponent.
- The `enc` bridge (S5): a heap code `v ≥ 1` is the F layer's label `Labels.dec v` (deepest turn first), and a label
  `p` is the heap code `Labels.enc p`; the bijection is Labels' own (`dec_enc`, `enc_dec`, cited, not restated). C = F
  for `codeDepth` (`Labels.depth`), `childCode` (`b :: p`), `codeTurns` (the reversed label), `isAncestorOrSelf`
  (`Labels.AncOrSelf`) and `commonAncestor` (`Labels.join`); and, on a root box of `d ≥ 1` axes read in `ℝ`, for
  `inRoot` (Aspect's `cell`), `splitAxes` (Aspect's `splitAxis`), `cellBox` (Aspect's `box`) and `labelAt` (Locate's
  `locate`).
- Dfn-RootBoxR (`dfn_rootBoxR`), About R's zero width (`about_rootBoxR_zeroWidth`), Lem-RootBoxR (i)
  (`lem_rootBoxR_i`), (ii) (`lem_rootBoxR_ii`, `lem_rootBoxR_ii_box`), (iii) (`lem_cellIndex_rootBoxR`); `R⁺` of
  Rmk-Bursts (`dfn_rootBoxRPlus`, `rootBoxRPlus_spec`, `rootBoxRPlus_box`, `lem_cellIndex_rootBoxRPlus`); Lem-RootBoxR
  (i)'s half-open reading on data, for `R` and `R⁺` (`rootBoxR_hull_halfOpen`, `rootBoxRPlus_hull_halfOpen`).
- Lem-CellIndex (`lem_cellIndex`, on any `(a, k)` with `a 2^(p - k)` an integer).
- Dfn-RootBoxC and Lem-RootBoxC (i) (`lem_rootBoxC_i`), (ii) (`lem_rootBoxC_ii`, `lem_rootBoxC_ii_cells`), (iv)
  (`lem_rootBoxC_iv`).
- Rmk-RootChoice's encoding (`rootCentred_spec`, `rootCentred_hull`), and the cell boxes of labels (`cellBox_root`,
  `labelAt_mem`, `labelAt_ancestor`).

Every hypothesis is the statement's own or the setting's; the root box's axes are the lists' positions (`l[j]?`).
Left out, as not statable on these definitions or as separate rows: Lem-RootBoxR (ii)'s "with probability one, for
every n" (stated pointwise, for one hull inside `K`); Lem-CellIndex's last sentence (64-bit exactness for `p ≤ 62`: the
twin computes in `ℤ`, the Scala's `Long` is a `Code.JVM` model); Lem-RootBoxC (i)'s "one reduction over the sample" (a
cost), (ii)'s "the same for every `K`" and "below a cell the scheme is that of the cube above", (ii)'s converse (every
cube `∏_j [c_j 2^(K+1-h), (c_j + 1) 2^(K+1-h))` inside `C_K` is a cell: `lem_rootBoxC_ii_cells` states one direction,
each cell is such a cube, where the book's (ii) is the set equality Prop-RootCost (ii) uses), (iii) (the nesting of
`C_K` in `C_{K'}`) and (v) (its unit depth is `cor_coarsenEvery_unitDepth_cube`, a row of its own); and two claims of
Rmk-Bursts on `R⁺`: "(F3) holds with `r ≥ 1`" and "the cells of depth `L_n` are unit cubes of one grid fixed in
advance, so the keys do not depend on the root" (rows of their own, with Rmk-Bursts' other statements).
Lem-RootBoxR (ii) is stated strict, `a_j > m_j - 2 w_j`, as the proof's chain gives it (`a_j > m_j - 2^(e_j) ≥ m_j - 2 w_j`,
book l.3134); the book states `R ⊆ K'` and Spec.hs checks `≥`.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.RegularPaving.Numbers

/-! ### Dyadic numbers: one canonical form, and the rational operations -/

/-- **One canonical form**: `mkDyadic` returns a
canonical dyadic, `m` odd or `(m, k) = (0, 0)`. -/
theorem mkDyadic_canonical (m k : ℤ) : (mkDyadic m k).Canonical := by
  sorry

/-- `mkDyadic` keeps the value: `mkDyadic m k` is `m 2^k`. -/
theorem dyadicToRat_mkDyadic (m k : ℤ) : dyadicToRat (mkDyadic m k) = (m : ℚ) * (2 : ℚ) ^ k := by
  sorry

/-- `mkDyadic` fixes a canonical dyadic. -/
theorem mkDyadic_of_canonical {d : Dyadic} (hd : d.Canonical) : mkDyadic d.m d.k = d := by
  sorry

/-- **One canonical form per value**: two canonical dyadics are equal exactly when their values are. -/
theorem canonical_eq_iff {a b : Dyadic} (ha : a.Canonical) (hb : b.Canonical) :
    a = b ↔ dyadicToRat a = dyadicToRat b := by
  sorry

/-- The value of `m 2^k` is `m 2^k`, with Mathlib's integer power. -/
theorem dyadicToRat_eq_zpow (d : Dyadic) : dyadicToRat d = (d.m : ℚ) * (2 : ℚ) ^ d.k := by
  sorry

/-- `pow2D e` is `2^e`. -/
theorem dyadicToRat_pow2D (e : ℤ) : dyadicToRat (pow2D e) = (2 : ℚ) ^ e := by
  sorry

/-- `addD` is the rationals' addition (Spec.hs: "+ ... agree with exact rationals"). -/
theorem dyadicToRat_addD (a b : Dyadic) : dyadicToRat (addD a b) = dyadicToRat a + dyadicToRat b := by
  sorry

/-- `negD` is the rationals' negation. -/
theorem dyadicToRat_negD (a : Dyadic) : dyadicToRat (negD a) = -dyadicToRat a := by
  sorry

/-- `subD` is the rationals' subtraction. -/
theorem dyadicToRat_subD (a b : Dyadic) : dyadicToRat (subD a b) = dyadicToRat a - dyadicToRat b := by
  sorry

/-- `mulD` is the rationals' multiplication. -/
theorem dyadicToRat_mulD (a b : Dyadic) : dyadicToRat (mulD a b) = dyadicToRat a * dyadicToRat b := by
  sorry

/-- `mulPow2 x e` is `x 2^e`. -/
theorem dyadicToRat_mulPow2 (a : Dyadic) (e : ℤ) : dyadicToRat (mulPow2 a e) = dyadicToRat a * (2 : ℚ) ^ e := by
  sorry

/-- `addD` returns a canonical dyadic. -/
theorem addD_canonical (a b : Dyadic) : (addD a b).Canonical := by
  sorry

/-- `negD` keeps a canonical dyadic canonical. -/
theorem negD_canonical {a : Dyadic} (ha : a.Canonical) : (negD a).Canonical := by
  sorry

/-- `subD` returns a canonical dyadic. -/
theorem subD_canonical (a b : Dyadic) : (subD a b).Canonical := by
  sorry

/-- `mulD` returns a canonical dyadic. -/
theorem mulD_canonical (a b : Dyadic) : (mulD a b).Canonical := by
  sorry

/-- `mulPow2` returns a canonical dyadic. -/
theorem mulPow2_canonical (a : Dyadic) (e : ℤ) : (mulPow2 a e).Canonical := by
  sorry

/-- The order of dyadics is the order of their values (the Haskell's `compare`). -/
theorem le_iff_dyadicToRat (a b : Dyadic) : a ≤ b ↔ dyadicToRat a ≤ dyadicToRat b := by
  sorry

/-- The strict order of dyadics is the strict order of their values. -/
theorem lt_iff_dyadicToRat (a b : Dyadic) : a < b ↔ dyadicToRat a < dyadicToRat b := by
  sorry

/-- `floorD` is the floor of the value (Spec.hs: "floorD x == floor (q x)"). -/
theorem floorD_eq_floor (d : Dyadic) : floorD d = ⌊dyadicToRat d⌋ := by
  sorry

/-- `bitLengthNat` is Mathlib's `Nat.size` (rule 5: the twin's recursion, bridged to the upstream name). -/
theorem bitLengthNat_eq_size (n : ℕ) : bitLengthNat n = Nat.size n := by
  sorry

/-- `rationalToDyadic` inverts the value on the dyadic rationals: it returns `d` exactly when `d` is the canonical
dyadic of value `r` (Spec.hs: "the round trip"). -/
theorem rationalToDyadic_eq_some_iff (r : ℚ) (d : Dyadic) :
    rationalToDyadic r = some d ↔ d.Canonical ∧ dyadicToRat d = r := by
  sorry

/-! ### The ulp of a double (About R) -/

/-- The ulp's exponent of zero is `-1074`, the least subnormal's. -/
theorem ulpExp_zero (k : ℤ) : ulpExp (Dyadic.mk 0 k) = Except.ok (-1074) := by
  sorry

/-- `ulpExp`'s only refusal is `NotADouble`. -/
theorem ulpExp_error {d : Dyadic} {r : NumRefusal} (h : ulpExp d = Except.error r) :
    r = NumRefusal.NotADouble d := by
  sorry

/-- **`ulpExp` is Java's `Math.ulp` exponent** (About R: "the exponent of the unit in the last place of `m_j`"). For a
canonical nonzero `d` with `2^E ≤ |d| < 2^(E+1)`, `ulpExp d` succeeds exactly when `d` is a finite double, a value
`M 2^e` with `|M| < 2^53` and `-1074 ≤ e ≤ 971`, and its exponent is then `max(E, -1022) - 52`: `E - 52` for a normal
double, `-1074` for a subnormal. -/
theorem ulpExp_spec {d : Dyadic} (hd : d.Canonical) (h0 : d.m ≠ 0) {E : ℤ}
    (hE : (2 : ℚ) ^ E ≤ |dyadicToRat d| ∧ |dyadicToRat d| < (2 : ℚ) ^ (E + 1)) (u : ℤ) :
    ulpExp d = Except.ok u ↔
      (∃ M e : ℤ, M.natAbs < 2 ^ 53 ∧ -1074 ≤ e ∧ e ≤ 971 ∧ dyadicToRat d = (M : ℚ) * (2 : ℚ) ^ e) ∧
        u = max E (-1022) - 52 := by
  sorry

/-! ### Heap codes: the `enc` bridge to Labels (C = F) -/

/-- Every label's encoding is a valid heap code. -/
theorem valid_enc (p : Labels.Label) : (HeapCode.mk (Labels.enc p)).Valid := by
  sorry

/-- `mkHeapCode` accepts every label's encoding. -/
theorem mkHeapCode_enc (p : Labels.Label) :
    mkHeapCode (Labels.enc p : ℤ) = Except.ok (HeapCode.mk (Labels.enc p)) := by
  sorry

/-- `mkHeapCode` refuses below `1`. -/
theorem mkHeapCode_error {n : ℤ} (hn : n < 1) : mkHeapCode n = Except.error (NumRefusal.BadHeapCode n) := by
  sorry

/-- **C = F: the root.** `rootCode` is the encoding of the root label `[]`. -/
theorem rootCode_eq_enc : rootCode = HeapCode.mk (Labels.enc []) := by
  sorry

/-- **C = F: the children.** `childCode` of the encoding of `p` is the encoding of the child `b :: p` (`false`:
Labels' `left`, `true`: Labels' `right`). -/
theorem childCode_enc (p : Labels.Label) (b : Bool) :
    childCode (HeapCode.mk (Labels.enc p)) b = HeapCode.mk (Labels.enc (b :: p)) := by
  sorry

/-- **C = F: the depth.** `codeDepth` of the encoding of `p` is Labels' `depth p`. -/
theorem codeDepth_enc (p : Labels.Label) : codeDepth (HeapCode.mk (Labels.enc p)) = Labels.depth p := by
  sorry

/-- **C = F: the turns.** `codeTurns` (root first) of the encoding of `p` is `p` (deepest first) reversed. -/
theorem codeTurns_enc (p : Labels.Label) : codeTurns (HeapCode.mk (Labels.enc p)) = p.reverse := by
  sorry

/-- **C = F: ancestry.** `isAncestorOrSelf` of two encodings decides Labels' `AncOrSelf`. -/
theorem isAncestorOrSelf_enc (a x : Labels.Label) :
    isAncestorOrSelf (HeapCode.mk (Labels.enc a)) (HeapCode.mk (Labels.enc x)) = decide (Labels.AncOrSelf a x) := by
  sorry

/-- **C = F: the common ancestor.** On two labels of one depth, `commonAncestor` of their encodings is the encoding of
Labels' `join`, the deepest common ancestor-or-self. -/
theorem commonAncestor_enc {a b : Labels.Label} (h : a.length = b.length) :
    commonAncestor (HeapCode.mk (Labels.enc a)) (HeapCode.mk (Labels.enc b)) =
      Except.ok (HeapCode.mk (Labels.enc (Labels.join a b))) := by
  sorry

/-! ### Dfn-RootBoxR, About R and Lem-RootBoxR -/

/-- The shape of `rootBoxR`: one corner and one exponent per axis of a nonempty hull. -/
theorem rootBoxR_shape {hull : List (Dyadic × Dyadic)} {rb : RootBox} (hR : rootBoxR hull = Except.ok rb) :
    hull ≠ [] ∧ rb.corners.length = hull.length ∧ rb.exponents.length = hull.length := by
  sorry

/-- **Dfn-RootBoxR, on an axis of positive width** `w_j = M_j - m_j > 0`: `e_j` is the least integer with
`2^(e_j) > w_j` (so `2^(e_j - 1) ≤ w_j < 2^(e_j)`), the corner is `a_j = 2^(e_j) floor(m_j / 2^(e_j))`, and the side
`2^(k_j)` is `2^(e_j)`, doubled once to `2^(e_j + 1)` if `M_j ≥ a_j + 2^(e_j)`. -/
theorem dfn_rootBoxR {hull : List (Dyadic × Dyadic)} {rb : RootBox} (hR : rootBoxR hull = Except.ok rb)
    {j : ℕ} {lo hi : Dyadic} (hj : hull[j]? = some (lo, hi)) (hw : lo < hi) :
    ∃ (a : Dyadic) (k e : ℤ), rb.corners[j]? = some a ∧ rb.exponents[j]? = some k ∧
      (2 : ℚ) ^ (e - 1) ≤ dyadicToRat hi - dyadicToRat lo ∧ dyadicToRat hi - dyadicToRat lo < (2 : ℚ) ^ e ∧
      dyadicToRat a = (2 : ℚ) ^ e * ((⌊dyadicToRat lo / (2 : ℚ) ^ e⌋ : ℤ) : ℚ) ∧
      ((dyadicToRat a + (2 : ℚ) ^ e ≤ dyadicToRat hi ∧ k = e + 1) ∨
        (dyadicToRat hi < dyadicToRat a + (2 : ℚ) ^ e ∧ k = e)) := by
  sorry

/-- **About R, a zero width**: if all points share coordinate `j` (the hull's two ends the same dyadic, `(m_j, m_j)`),
`e_j` is the exponent `u` of the ulp of `m_j`, the corner is `m_j` itself and the side is `2^u`, the one recorded value
at the data's resolution. (The Defs' zero-width test compares the two dyadics, not their values; on canonical input the
two agree.) -/
theorem about_rootBoxR_zeroWidth {hull : List (Dyadic × Dyadic)} {rb : RootBox}
    (hR : rootBoxR hull = Except.ok rb) {j : ℕ} {m : Dyadic} (hj : hull[j]? = some (m, m)) :
    ∃ (a : Dyadic) (u : ℤ), ulpExp m = Except.ok u ∧ rb.corners[j]? = some a ∧ rb.exponents[j]? = some u ∧
      dyadicToRat a = dyadicToRat m := by
  sorry

/-- **Lem-RootBoxR (i)**: `H_n ⊆ R`. On every axis, `a_j ≤ m_j` and `M_j < a_j + s_j`, `s_j = 2^(k_j)`: the hull's
interval `[m_j, M_j]`, maxima included, lies in the half-open `[a_j, a_j + s_j)`. -/
theorem lem_rootBoxR_i {hull : List (Dyadic × Dyadic)} {rb : RootBox} (hR : rootBoxR hull = Except.ok rb)
    {j : ℕ} {lo hi : Dyadic} (hj : hull[j]? = some (lo, hi)) :
    ∃ (a : Dyadic) (k : ℤ), rb.corners[j]? = some a ∧ rb.exponents[j]? = some k ∧
      dyadicToRat a ≤ dyadicToRat lo ∧ dyadicToRat hi < dyadicToRat a + (2 : ℚ) ^ k := by
  sorry

/-- **Lem-RootBoxR (ii), the proof's inequalities**: on an axis of positive width `w_j`, `a_j > m_j - 2 w_j` and
`a_j + s_j ≤ m_j + 4 w_j`. Strict, as the proof's chain gives it (book l.3134: `a_j > m_j - 2^(e_j) ≥ m_j - 2 w_j`,
since `floor y > y - 1`); Spec.hs checks `≥`. -/
theorem lem_rootBoxR_ii {hull : List (Dyadic × Dyadic)} {rb : RootBox} (hR : rootBoxR hull = Except.ok rb)
    {j : ℕ} {lo hi : Dyadic} (hj : hull[j]? = some (lo, hi)) (hw : lo < hi) :
    ∃ (a : Dyadic) (k : ℤ), rb.corners[j]? = some a ∧ rb.exponents[j]? = some k ∧
      dyadicToRat lo - 2 * (dyadicToRat hi - dyadicToRat lo) < dyadicToRat a ∧
      dyadicToRat a + (2 : ℚ) ^ k ≤ dyadicToRat lo + 4 * (dyadicToRat hi - dyadicToRat lo) := by
  sorry

/-- **Lem-RootBoxR (ii)**, for one hull: if the hull's axis `j` (of positive width) lies in `[L_j, U_j]`, a side of a
box `K` of widest width at most `W`, then `R`'s axis `j` lies in `[L_j - 2W, U_j + 4W]`, the side of `K'`. Taken over
every axis this is `R ⊆ K'`; the book's "with probability one, for every `n`" is this, pointwise. -/
theorem lem_rootBoxR_ii_box {hull : List (Dyadic × Dyadic)} {rb : RootBox} (hR : rootBoxR hull = Except.ok rb)
    {j : ℕ} {lo hi : Dyadic} (hj : hull[j]? = some (lo, hi)) (hw : lo < hi) {Lj Uj W : ℚ}
    (hL : Lj ≤ dyadicToRat lo) (hU : dyadicToRat hi ≤ Uj) (hW : Uj - Lj ≤ W) :
    ∃ (a : Dyadic) (k : ℤ), rb.corners[j]? = some a ∧ rb.exponents[j]? = some k ∧
      Lj - 2 * W ≤ dyadicToRat a ∧ dyadicToRat a + (2 : ℚ) ^ k ≤ Uj + 4 * W := by
  sorry

/-! ### `R⁺` (Rmk-Bursts) -/

/-- **`R⁺`, Rmk-Bursts' definition, on an axis of positive width**: Dfn-RootBoxR with `e_j` replaced by
`max(e_j, 0)`. -/
theorem dfn_rootBoxRPlus {hull : List (Dyadic × Dyadic)} {rp : RootBox} (hP : rootBoxRPlus hull = Except.ok rp)
    {j : ℕ} {lo hi : Dyadic} (hj : hull[j]? = some (lo, hi)) (hw : lo < hi) :
    ∃ (a : Dyadic) (k e : ℤ), rp.corners[j]? = some a ∧ rp.exponents[j]? = some k ∧
      (2 : ℚ) ^ (e - 1) ≤ dyadicToRat hi - dyadicToRat lo ∧ dyadicToRat hi - dyadicToRat lo < (2 : ℚ) ^ e ∧
      dyadicToRat a = (2 : ℚ) ^ (max e 0) * ((⌊dyadicToRat lo / (2 : ℚ) ^ (max e 0)⌋ : ℤ) : ℚ) ∧
      ((dyadicToRat a + (2 : ℚ) ^ (max e 0) ≤ dyadicToRat hi ∧ k = max e 0 + 1) ∨
        (dyadicToRat hi < dyadicToRat a + (2 : ℚ) ^ (max e 0) ∧ k = max e 0)) := by
  sorry

/-- **`R⁺` (Rmk-Bursts; Spec.hs "R+")**: whenever `R` exists, so does `R⁺`; every exponent of `R⁺` is at least `0`
(every width at least the unit), the hull lies in `R⁺`, and `R⁺` is `R` on every axis where `R`'s exponent is at least
`1` (its side at least `2`). -/
theorem rootBoxRPlus_spec {hull : List (Dyadic × Dyadic)} {rb : RootBox} (hR : rootBoxR hull = Except.ok rb) :
    ∃ rp : RootBox, rootBoxRPlus hull = Except.ok rp ∧
      rp.corners.length = hull.length ∧ rp.exponents.length = hull.length ∧
      (∀ k ∈ rp.exponents, 0 ≤ k) ∧
      (∀ (j : ℕ) (lo hi : Dyadic), hull[j]? = some (lo, hi) →
        ∃ (a : Dyadic) (k : ℤ), rp.corners[j]? = some a ∧ rp.exponents[j]? = some k ∧
          dyadicToRat a ≤ dyadicToRat lo ∧ dyadicToRat hi < dyadicToRat a + (2 : ℚ) ^ k) ∧
      (∀ (j : ℕ) (k : ℤ), rb.exponents[j]? = some k → 1 ≤ k →
        rp.corners[j]? = rb.corners[j]? ∧ rp.exponents[j]? = some k) := by
  sorry

/-- **`R⁺` in `K'` enlarged by 2** (Rmk-Bursts: "`R⁺` lies in the box `K'` of Lem-RootBoxR (ii) enlarged by `2` on
each side"), for one hull, axis by axis, as `lem_rootBoxR_ii_box`. -/
theorem rootBoxRPlus_box {hull : List (Dyadic × Dyadic)} {rp : RootBox} (hP : rootBoxRPlus hull = Except.ok rp)
    {j : ℕ} {lo hi : Dyadic} (hj : hull[j]? = some (lo, hi)) (hw : lo < hi) {Lj Uj W : ℚ}
    (hL : Lj ≤ dyadicToRat lo) (hU : dyadicToRat hi ≤ Uj) (hW : Uj - Lj ≤ W) :
    ∃ (a : Dyadic) (k : ℤ), rp.corners[j]? = some a ∧ rp.exponents[j]? = some k ∧
      Lj - 2 * W - 2 ≤ dyadicToRat a ∧ dyadicToRat a + (2 : ℚ) ^ k ≤ Uj + 4 * W + 2 := by
  sorry

/-! ### The half-open reading on data (Lem-RootBoxR (i), `R` and `R⁺`) -/

/-- **Lem-RootBoxR (i), the half-open reading** (the L0 Fable's finding 2): the hull's CLOSED box `∏_j [m_j, M_j]`,
maxima included, lies in `R`'s half-open box `∏_j [a_j, a_j + 2^(k_j))`: both corners of the hull lie in `R`
(`inRoot`), and so does every point `x` with `m_j ≤ x_j ≤ M_j` on every axis; so no data point lies on an upper face
of `R`, where a box closed there (Locate's `bookCell`) would differ. `rootBoxR` answers only on a hull whose ends are
doubles on every axis (any other is refused, `NotADouble`), as the data's hull is. -/
theorem rootBoxR_hull_halfOpen {hull : List (Dyadic × Dyadic)} {rb : RootBox} (hR : rootBoxR hull = Except.ok rb) :
    inRoot rb (hull.map Prod.fst) = true ∧ inRoot rb (hull.map Prod.snd) = true ∧
      ∀ x : List Dyadic, x.length = hull.length →
        (∀ (j : ℕ) (lo hi xj : Dyadic), hull[j]? = some (lo, hi) → x[j]? = some xj → lo ≤ xj ∧ xj ≤ hi) →
        inRoot rb x = true := by
  sorry

/-- **`R⁺`, the half-open reading** (Rmk-Bursts; Lem-RootBoxR (i) for `R⁺`; the L0 Fable's finding 2): as
`rootBoxR_hull_halfOpen`, the hull's closed box lies in `R⁺`'s half-open box. -/
theorem rootBoxRPlus_hull_halfOpen {hull : List (Dyadic × Dyadic)} {rp : RootBox}
    (hP : rootBoxRPlus hull = Except.ok rp) :
    inRoot rp (hull.map Prod.fst) = true ∧ inRoot rp (hull.map Prod.snd) = true ∧
      ∀ x : List Dyadic, x.length = hull.length →
        (∀ (j : ℕ) (lo hi xj : Dyadic), hull[j]? = some (lo, hi) → x[j]? = some xj → lo ≤ xj ∧ xj ≤ hi) →
        inRoot rp x = true := by
  sorry

/-! ### Lem-CellIndex -/

/-- **Lem-CellIndex**, on any axis `[a, a + 2^k)` whose `a 2^(p - k)` is an integer `z`: for `x` in it and `p ≥ 1`
bisections, the index `i = floor((x - a) 2^(p - k))` lies in `{0, ..., 2^p - 1}` and equals the display
`(floor(x 2^(p - k)) - z) mod 2^p`; `cellIndex` computes the first, `cellIndexMod` the second, and they agree. -/
theorem lem_cellIndex {a x : Dyadic} {k : ℤ} {p : ℕ} (hp : 1 ≤ p) {z : ℤ}
    (hz : dyadicToRat a * (2 : ℚ) ^ ((p : ℤ) - k) = (z : ℚ)) (hx : a ≤ x ∧ x < addD a (pow2D k)) :
    ∃ i : ℤ, cellIndex a k p x = Except.ok i ∧ cellIndexMod a k p x = Except.ok i ∧ 0 ≤ i ∧ i < 2 ^ p ∧
      i = ⌊(dyadicToRat x - dyadicToRat a) * (2 : ℚ) ^ ((p : ℤ) - k)⌋ ∧
      i = (⌊dyadicToRat x * (2 : ℚ) ^ ((p : ℤ) - k)⌋ - z) % 2 ^ p := by
  sorry

/-- **Lem-CellIndex on `R`** (Lem-RootBoxR (iii)): on every axis of `R` there are integers `e` and `q` with
`a_j = q 2^e` and `k_j = e` or `e + 1`; `z = a_j 2^(p - k_j)` is an integer, congruent modulo `2^p` to `0` when
`k_j = e` and to `(q mod 2) 2^(p - 1)` (so to `0` or `2^(p-1)`, by the parity of `q`) when `k_j = e + 1`; and the index
is computed exactly, by `cellIndex` and by `cellIndexMod`, in `{0, ..., 2^p - 1}`. The `e` here is existential, not
asserted to be Dfn-RootBoxR's `e_j`, so `k_j = e` need not mean "without a doubling"; the residues hold either way. -/
theorem lem_cellIndex_rootBoxR {hull : List (Dyadic × Dyadic)} {rb : RootBox} (hR : rootBoxR hull = Except.ok rb)
    {j : ℕ} {a : Dyadic} {k : ℤ} (ha : rb.corners[j]? = some a) (hk : rb.exponents[j]? = some k)
    {p : ℕ} (hp : 1 ≤ p) {x : Dyadic} (hx : a ≤ x ∧ x < addD a (pow2D k)) :
    ∃ (e q z : ℤ), dyadicToRat a = (q : ℚ) * (2 : ℚ) ^ e ∧ (k = e ∨ k = e + 1) ∧
      dyadicToRat a * (2 : ℚ) ^ ((p : ℤ) - k) = (z : ℚ) ∧
      (k = e → z % 2 ^ p = 0) ∧ (k = e + 1 → z % 2 ^ p = (q % 2) * 2 ^ (p - 1)) ∧
      ∃ i : ℤ, cellIndex a k p x = Except.ok i ∧ cellIndexMod a k p x = Except.ok i ∧ 0 ≤ i ∧ i < 2 ^ p ∧
        i = ⌊(dyadicToRat x - dyadicToRat a) * (2 : ℚ) ^ ((p : ℤ) - k)⌋ := by
  sorry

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
  sorry

/-! ### Dfn-RootBoxC and Lem-RootBoxC -/

/-- **Lem-RootBoxC (i)**, with Dfn-RootBoxC: `K ≥ 0`; `C_K` has every corner `-2^K` and every exponent `K + 1` (every
width `2^(K+1) ≥ 2`); every sample point lies in `C_K` (so `H_n ⊆ C_K`); every unit cube `∏_j [k_j, k_j + 1)`,
`k_j = floor(x_j)`, has `-2^K ≤ k_j` and `k_j + 1 ≤ 2^K`; and `K` is the least integer `K' ≥ 0` with this property. -/
theorem lem_rootBoxC_i {pts : List (List Dyadic)} {K : ℤ} {ck : RootBox}
    (hC : rootBoxC pts = Except.ok (K, ck)) :
    0 ≤ K ∧ ck.corners ≠ [] ∧ ck.corners.length = ck.exponents.length ∧
      (∀ a ∈ ck.corners, dyadicToRat a = -(2 : ℚ) ^ K) ∧ (∀ k ∈ ck.exponents, k = K + 1) ∧
      (∀ x ∈ pts, x.length = ck.corners.length ∧ inRoot ck x = true) ∧
      (∀ x ∈ pts, ∀ xj ∈ x, -(2 : ℚ) ^ K ≤ (floorD xj : ℚ) ∧ (floorD xj : ℚ) + 1 ≤ (2 : ℚ) ^ K) ∧
      (∀ K' : ℤ, 0 ≤ K' →
        (∀ x ∈ pts, ∀ xj ∈ x, -(2 : ℚ) ^ K' ≤ (floorD xj : ℚ) ∧ (floorD xj : ℚ) + 1 ≤ (2 : ℚ) ^ K') →
        K ≤ K') := by
  sorry

/-- **Lem-RootBoxC (ii), the order of the cuts**: the regular scheme on `C_K` bisects the axes in turn, `1` to `d`
(here `0` to `d - 1`): its `t`-th split axis is `t mod d`. -/
theorem lem_rootBoxC_ii {pts : List (List Dyadic)} {K : ℤ} {ck : RootBox}
    (hC : rootBoxC pts = Except.ok (K, ck)) (n : ℕ) :
    splitAxes ck n = (List.range n).map (fun t => t % ck.exponents.length) := by
  sorry

/-- **Lem-RootBoxC (ii), the cells**: for `h ≥ 1` and `0 ≤ r < d`, a cell of depth `d h + r` of the scheme on `C_K` has
on axis `i` the side `2^(K + 1 - h)`, halved once more on the first `r` axes, and a corner that is an integer multiple of
that side: a cube `∏_j [c_j 2^(K+1-h), (c_j + 1) 2^(K+1-h))` halved on the axes `1, ..., r`, a cell of the dyadic grid of
`ℝ^d`. One direction only: each cell is such a cube (at `h = K + 1`, `r = 0`, a unit cube); the converse, that every
such cube inside `C_K` is a cell, is left out (the header). -/
theorem lem_rootBoxC_ii_cells {pts : List (List Dyadic)} {K : ℤ} {ck : RootBox}
    (hC : rootBoxC pts = Except.ok (K, ck)) {v : HeapCode} (hv : v.Valid) {h r : ℕ} (hh : 1 ≤ h)
    (hr : r < ck.exponents.length) (hn : codeDepth v = ck.exponents.length * h + r) :
    ∀ i < ck.exponents.length, ∃ (a : Dyadic) (c : ℤ),
      (cellBox ck v).corners[i]? = some a ∧
      (cellBox ck v).exponents[i]? = some (K + 1 - (h : ℤ) - (if i < r then 1 else 0)) ∧
      dyadicToRat a = (c : ℚ) * (2 : ℚ) ^ (K + 1 - (h : ℤ) - (if i < r then 1 else 0)) := by
  sorry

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
  sorry

/-! ### Rmk-RootChoice's encoding: the centred root and its cell `A` -/

/-- **The encoding's cell `A`** (Rmk-RootChoice, "The encoding"; Spec.hs "rootCentred"): `K` and `C_K` are
Dfn-RootBoxC's on the hull's two corners; `A` is a valid heap code no deeper than the unit depth `d (K + 1)`; `A`'s box
is `cellBox C_K A` and holds both corners; and `A` is the deepest such cell: it is a unit cube, or no child of `A` holds
both corners. -/
theorem rootCentred_spec {hull : List (Dyadic × Dyadic)} {K : ℤ} {ck : RootBox} {A : HeapCode} {ab : RootBox}
    (hC : rootCentred hull = Except.ok (K, ck, A, ab)) :
    rootBoxC [hull.map Prod.fst, hull.map Prod.snd] = Except.ok (K, ck) ∧ ab = cellBox ck A ∧ A.Valid ∧
      codeDepth A ≤ hull.length * (K.toNat + 1) ∧
      inRoot ab (hull.map Prod.fst) = true ∧ inRoot ab (hull.map Prod.snd) = true ∧
      (codeDepth A = hull.length * (K.toNat + 1) ∨
        ∀ b : Bool, ¬ (inRoot (cellBox ck (childCode A b)) (hull.map Prod.fst) = true ∧
          inRoot (cellBox ck (childCode A b)) (hull.map Prod.snd) = true)) := by
  sorry

/-- **`A` holds the whole hull** (Rmk-RootChoice: "the deepest cell `A` of its scheme that contains every occupied unit
cube"): every point of the hull, `m_j ≤ x_j ≤ M_j` on every axis, lies in `A`'s box. -/
theorem rootCentred_hull {hull : List (Dyadic × Dyadic)} {K : ℤ} {ck : RootBox} {A : HeapCode} {ab : RootBox}
    (hC : rootCentred hull = Except.ok (K, ck, A, ab)) (x : List Dyadic) (hx : x.length = hull.length)
    (hin : ∀ (j : ℕ) (lo hi xj : Dyadic), hull[j]? = some (lo, hi) → x[j]? = some xj → lo ≤ xj ∧ xj ≤ hi) :
    inRoot ab x = true := by
  sorry

/-! ### Cell boxes and labels -/

/-- `cellBox` of the root is the root box (Spec.hs "cellBox of the root is the root box"). -/
theorem cellBox_root (rb : RootBox) : cellBox rb rootCode = rb := by
  sorry

/-- **`labelAt`'s label names the point's cell** (Lem-RootBoxR (iii), Lem-RootBoxC (ii), Lem-CellIndex; Spec.hs "cellBox:
the point lies in the box of its label"): on a box with at least one axis and one exponent per corner, the label is a
valid heap code of depth `D`, and its cell box contains the point. -/
theorem labelAt_mem {rb : RootBox} (hne : rb.exponents ≠ []) (hlen : rb.corners.length = rb.exponents.length)
    {D : ℕ} {x : List Dyadic} {v : HeapCode} (hl : labelAt rb D x = Except.ok v) :
    v.Valid ∧ codeDepth v = D ∧ inRoot (cellBox rb v) x = true := by
  sorry

/-- **The labels of a point are nested** (Spec.hs "labelAt: the label at a smaller depth is an ancestor"). -/
theorem labelAt_ancestor {rb : RootBox} (hne : rb.exponents ≠ []) (hlen : rb.corners.length = rb.exponents.length)
    {D D' : ℕ} (hDD : D' ≤ D) {x : List Dyadic} {v v' : HeapCode} (hl : labelAt rb D x = Except.ok v)
    (hl' : labelAt rb D' x = Except.ok v') : isAncestorOrSelf v' v = true := by
  sorry

/-! ### C = F on a root box read in `ℝ`: Aspect's regular scheme and Locate's labels -/

/-- **C = F: `inRoot` is Aspect's root cell.** On a root box of `d ≥ 1` axes, with lower corner `a_i` and widths
`2^(k_i)` read in `ℝ`, a point lies in the box exactly when it has `d` coordinates and, read in `ℝ`, lies in Aspect's
half-open root cell. -/
theorem inRoot_iff_cell {d : ℕ} [NeZero d] (rb : RootBox) (hc : rb.corners.length = d)
    (he : rb.exponents.length = d) (x : List Dyadic) :
    inRoot rb x = true ↔ x.length = d ∧
      (fun i : Fin d => ((dyadicToRat (x.getD (i : ℕ) (Dyadic.mk 0 0)) : ℚ) : ℝ)) ∈
        Aspect.cell (fun i : Fin d => ((dyadicToRat (rb.corners.getD (i : ℕ) (Dyadic.mk 0 0)) : ℚ) : ℝ))
          (fun i : Fin d => (2 : ℝ) ^ rb.exponents.getD (i : ℕ) 0) [] := by
  sorry

/-- **C = F: `splitAxes` is Aspect's `splitAxis`.** On a root box of `d ≥ 1` axes with widths `2^(k_i)`, the `t`-th
axis that `splitAxes` bisects is Aspect's split axis `ι_t` (the first widest side, ties to the least index). -/
theorem splitAxes_eq_splitAxis {d : ℕ} [NeZero d] (rb : RootBox) (he : rb.exponents.length = d) (n : ℕ) :
    splitAxes rb n = (List.range n).map fun t =>
      ((Aspect.splitAxis (fun i : Fin d => (2 : ℝ) ^ rb.exponents.getD (i : ℕ) 0) t : Fin d) : ℕ) := by
  sorry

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
  sorry

/-- **C = F: `labelAt` is Locate's `locate`** (About R: "no floating-point midpoint is computed"; Spec.hs "labelAt
equals the exact midpoint descent"): the heap code that `labelAt` reads from the integer cell indices is, through the
`enc` bridge, the label that Locate's midpoint descent gives the point read in `ℝ`. -/
theorem labelAt_eq_locate {d : ℕ} [NeZero d] {rb : RootBox} (hc : rb.corners.length = d)
    (he : rb.exponents.length = d) {D : ℕ} {x : List Dyadic} {v : HeapCode} (hl : labelAt rb D x = Except.ok v) :
    Labels.dec v.val =
      Locate.locate (fun i : Fin d => ((dyadicToRat (rb.corners.getD (i : ℕ) (Dyadic.mk 0 0)) : ℚ) : ℝ))
        (fun i : Fin d => (2 : ℝ) ^ rb.exponents.getD (i : ℕ) 0)
        (fun i : Fin d => ((dyadicToRat (x.getD (i : ℕ) (Dyadic.mk 0 0)) : ℚ) : ℝ)) D := by
  sorry

end ProveDog.RegularPaving.Numbers
