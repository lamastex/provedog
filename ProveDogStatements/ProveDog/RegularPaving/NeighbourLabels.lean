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
public import ProveDogDefs.ProveDog.RegularPaving.Locate
public import ProveDogDefs.ProveDog.RegularPaving.Cube
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Prop-NeighbourLabels, neighbour labels: the statements (the Statements layer)

Map home: ProveDog.RegularPaving (section 4.2)
. Of the three layers (definitions, statements, proofs), this is the `ProveDogStatements` layer:
every theorem of the proof module, with the SAME name and statement and a `sorry` body. It imports only Defs layers
(its own, for `turns`, `nCuts`, `axisBits`, `ofBitsMSB`, `coord`, `interleave`, `cellWidth` and `gridCell`; Labels', for
`Label`, `bit`, `enc`, `truncate` and `AncOrSelf`; Numbers', for the computable twins; Aspect's, for the regular scheme
on a general root box: `splitAxis`, `widths`, `box`, `cell`, `closedBox`, `narrowest`; Locate's, for `locate` and the
book's cells `bookCell`; Cube's, for the regular scheme on the cube `[-1,1)^d`: `axis`, `box`, `cell`, `nsplit`) and
Mathlib, never a proof module, and it is never imported together with the proof module. It is its own Lake target,
outside `lake check` (`sorryAx` is not a standard axiom): comparator's challenge side.

The book, Prop-NeighbourLabels (i)-(iv) (l.2449-2459). The
split axes `ι_1, ι_2, ...` are a map `ax : ℕ → Fin d`, `ax s` the axis along which every node of depth `s` is cut
(`ι_{s+1} = ax s`); a label is Labels' `Label`, its turns deepest first, and `lab(u) - 2^j` is `enc p - 2 ^ j`. Three
parts, in three sections:
- (A) THE PORT of Prop-NeighbourLabels (ii) from the v4.32 module `ProveDog.ProveDog.RegularPaving.NeighbourLabels`
  (lines 1-437: the Labels part and section Cube). The twenty-one statements keep their names and content;
  `IasCert.L1MDE.Labels` is now the release's `ProveDog.RegularPaving.Labels` (the same `Label`, `bit`, `enc`,
  `truncate`), and the source's cube `VC.RegularPaving` (`RP.axis`, `RP.box`, `RP.cell`, `RP.nsplit`) is the release's
  `ProveDog.RegularPaving.Cube` (`Cube.axis`, `Cube.box`, `Cube.cell`, `Cube.nsplit`, moved verbatim; nothing of
  `VC.RegularPaving` is ported here). One change of form: the source's `gridEquiv` (an `Equiv` whose fields are four of
  the theorems stated here) is not a definition of the Defs layer, so `gridEquiv_bijective` states its content directly
  (`coord` injective on the depth-`j` labels and onto the grid), and `prop_neighbourLabels_ii` states the inverse as the
  two laws of `interleave`, in place of `(gridEquiv ax j).symm`.
- (B) C = F: one theorem per computable twin of Numbers' Prop-NeighbourLabels section (`labelCoordsDigits`,
  `gridAround`, `axisCounts`, `labelCoords`, `interleaveCoords`, `coordsLabel`, `neighbourLabels`), on a root box of
  `d ≥ 1` axes whose split axes are Aspect's `splitAxis` on the widths `2^(k_i)` read in `ℝ` (the map that
  `Numbers.splitAxes_eq_splitAxis` gives); a heap code is related to a label through `enc` (as `Numbers.codeTurns_enc`).
  These are stated here and proved in a later dispatch.
- (C) NEW, on the release's general root box (lower corner `xlo`, widths `w0`, the regular first-widest scheme of
  Aspect, whose split axis depends on the depth alone, `ax = splitAxis w0`): the general-box forms of the source's cube
  lemmas (`widths_eq_cellWidth` for `nsplit_eq_nCuts` with the cube's `width_eq`; `box_fst_eq_aspect` and
  `mem_cell_iff_aspect`, the cube's `box_fst_eq` and `mem_cell_iff` on a general box, suffixed as the cube's names are
  the port's), (i) (`prop_neighbourLabels_i`), (ii)'s geometric clause (`prop_neighbourLabels_ii_cell`), (iii)
  (`prop_neighbourLabels_iii`) and (iv) (`prop_neighbourLabels_iv`, `prop_neighbourLabels_iv_radius`). The book's cells
  are Locate's `bookCell` (closed root box, half-open cells closed at the root's upper end), the closure of a cell is
  Aspect's `closedBox`, a point's cell of depth `j` is Locate's `locate`, and `‖·‖` on `Fin d → ℝ` is the sup norm.
  Their proofs wait on a later per-theorem lift.

Every hypothesis is the statement's own or the setting's (`d ≥ 1` axes, positive widths `w_i > 0`). Two readings:
in (iv) the point `y` is taken in the closed root box `x_ρ`: the book's "every point `y` with `‖y - x‖_∞ ≤ r` lies in
one of the `3^d` cells" fails for `y` outside `x_ρ`, which lies in no cell (`d = 1`, `x_ρ = [0, 1]`, `j = 0`, `r = 1/2`,
`x = 1`, `y = 3/2`), and so the cells are those of the `c(u) + e` in the grid; in (iii) "the cells whose closures meet
the closure of the cell of `u`" are the OTHER cells (`q' ≠ q`), as `e ≠ 0` says.
Left out, as costs or as not statable on these definitions: (iii)'s "`O(j)` bit operations and no geometry" (the
computation is (B)'s `neighbourLabels`); (iv)'s `3^d` searches in the sorted occupied labels, each the run of
Lem-Order (c), the `2 · 3^d (⌈log₂ N⌉ + 1)` label predicates, the one distance per candidate and the
`∏_i (2 ⌈r/h_{j,i}⌉ + 1)` searches of the general radius; (iv)'s "occupied" (the leaf clause is stated for every label of
depth at least `j`) and "those whose centres lie within `r` of `x` among them" (a sub-family: a centre lies in its
cell); and, for (i), (ii)'s geometric clause, (iii) and (iv), any depth-only midpoint scheme other than the regular one
(Aspect models the regular scheme; the (A) part holds for every `ax`).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.RegularPaving.NeighbourLabels

open ProveDog.RegularPaving.Labels

variable {d : ℕ}

/-! ## (A) The port of Prop-NeighbourLabels (ii): words, the heap code and the grid coordinates -/

section Port

/-! ### Prop-NeighbourLabels (ii): the turns and the heap code -/

/-- `lab(b :: p) - 2^{j+1} = 2 (lab(p) - 2^j) + b`: the heap code below the leading `1`, one turn deeper. -/
theorem low_cons (b : Bool) (p : Label) :
    enc (b :: p) - 2 ^ (b :: p).length = 2 * (enc p - 2 ^ p.length) + bit b := by
  sorry

/-- Bit `k` of `lab(u) - 2^j` is the turn of `u` at index `k` (the label lists its turns deepest first). -/
theorem heap_bit : ∀ (p : Label) (k : ℕ) (hk : k < p.length),
    (enc p - 2 ^ p.length) / 2 ^ k % 2 = bit (p[k]'hk) := by
  sorry

/-- **Prop-NeighbourLabels (ii), the heap code.** For `u = ρ b_1 ⋯ b_j` and `1 ≤ t ≤ j`, the turn `b_t` (the step from
the ancestor of depth `t - 1` to that of depth `t`) is bit `j - t` of `lab(u) - 2^j`. -/
theorem turn_bit {p : Label} {t : ℕ} (h1 : 1 ≤ t) (h2 : t ≤ p.length) :
    truncate t p = p[p.length - t]'(by omega) :: truncate (t - 1) p ∧
      (enc p - 2 ^ p.length) / 2 ^ (p.length - t) % 2 = bit (p[p.length - t]'(by omega)) := by
  sorry

/-! ### Prop-NeighbourLabels (ii): the grid coordinates -/

/-- The turns are the word `b_1 ⋯ b_j`. -/
theorem map_snd_turns (p : Label) : (turns p).map Prod.snd = p.reverse := by
  sorry

/-- ... at the depths `0, ..., j - 1`. -/
theorem map_fst_turns (p : Label) : (turns p).map Prod.fst = List.range p.length := by
  sorry

/-- `n_i(0) = 0`. -/
theorem nCuts_zero (ax : ℕ → Fin d) (i : Fin d) : nCuts ax 0 i = 0 := by
  sorry

/-- `n_i(j + 1) = n_i(j) + [ι_{j+1} = i]`. -/
theorem nCuts_succ (ax : ℕ → Fin d) (j : ℕ) (i : Fin d) :
    nCuts ax (j + 1) i = nCuts ax j i + if ax j = i then 1 else 0 := by
  sorry

/-- One turn deeper, the turn `b` joins the bits of axis `ι_{j+1}`, last. -/
theorem axisBits_cons (ax : ℕ → Fin d) (b : Bool) (p : Label) (i : Fin d) :
    axisBits ax (b :: p) i = if ax p.length = i then axisBits ax p i ++ [b] else axisBits ax p i := by
  sorry

/-- A new least significant digit: `ofBitsMSB (l ++ [b]) = 2 ofBitsMSB l + b`. -/
theorem ofBitsMSB_append (l : List Bool) (b : Bool) : ofBitsMSB (l ++ [b]) = 2 * ofBitsMSB l + bit b := by
  sorry

/-- The root has the grid coordinates `0`. -/
theorem coord_nil (ax : ℕ → Fin d) (i : Fin d) : coord ax [] i = 0 := by
  sorry

/-- **The proof's step.** The cut at depth `j` is along `ι_{j+1}`, so `c_{ι_{j+1}}` gains `b_{j+1}` as a new least
significant digit and the other coordinates are unchanged. -/
theorem coord_cons (ax : ℕ → Fin d) (b : Bool) (p : Label) (i : Fin d) :
    coord ax (b :: p) i = if ax p.length = i then 2 * coord ax p i + bit b else coord ax p i := by
  sorry

/-- `c_i(u)` has `n_i(j)` binary digits. -/
theorem length_axisBits (ax : ℕ → Fin d) (p : Label) (i : Fin d) :
    (axisBits ax p i).length = nCuts ax p.length i := by
  sorry

/-- `c(u)` lies in the grid: `c_i(u) < 2^{n_i(j)}`. -/
theorem coord_lt (ax : ℕ → Fin d) (p : Label) (i : Fin d) : coord ax p i < 2 ^ nCuts ax p.length i := by
  sorry

/-- `interleave ax j c` has depth `j`. -/
theorem length_interleave (ax : ℕ → Fin d) : ∀ (j : ℕ) (c : Fin d → ℕ), (interleave ax j c).length = j := by
  sorry

/-- `interleave` is a right inverse of `u ↦ c(u)` on the grid. -/
theorem coord_interleave (ax : ℕ → Fin d) : ∀ (j : ℕ) (c : Fin d → ℕ), (∀ i, c i < 2 ^ nCuts ax j i) →
    coord ax (interleave ax j c) = c := by
  sorry

/-- `interleave` is a left inverse of `u ↦ c(u)`. -/
theorem interleave_coord (ax : ℕ → Fin d) : ∀ p : Label, interleave ax p.length (coord ax p) = p := by
  sorry

/-- **The map `u ↦ c(u)` is a bijection from the nodes of depth `j` onto the grid** (the content of the source's
`gridEquiv_bijective`, without the `Equiv`, which is not a Defs-layer definition here): it is injective on the labels
of depth `j`, and every grid point `c`, `c_i < 2^{n_i(j)}`, is `c(u)` for a label `u` of depth `j`; with `coord_lt`, it
maps the depth-`j` labels into the grid. -/
theorem gridEquiv_bijective (ax : ℕ → Fin d) (j : ℕ) :
    (∀ p p' : Label, p.length = j → p'.length = j → coord ax p = coord ax p' → p = p') ∧
      (∀ c : Fin d → ℕ, (∀ i, c i < 2 ^ nCuts ax j i) → ∃ p : Label, p.length = j ∧ coord ax p = c) := by
  sorry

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
  sorry

end Port

/-! ### Prop-NeighbourLabels (ii), the geometric clause, on the cube (the source's section Cube)

The release's `ProveDog.RegularPaving.Cube` is the source's `VC.RegularPaving` (`RP.axis`, `RP.box`, `RP.cell`,
`RP.nsplit`, moved verbatim): the cells of the regular paving of the cube `[-1,1)^d` (equal widths, so the first-widest
rule cuts along `L % d` at depth `L`); `Cube.box q` is the lower corner and the widths of the cell of the reversed path
`q`, which is a `Label`. The three statements are the source's, with `RP.*` read as `Cube.*`. -/

section Cube

variable [NeZero d]

/-- The split count of the cube's regular scheme is `n_i(j)` for its axes. -/
theorem nsplit_eq_nCuts (i : Fin d) (q : List Bool) : Cube.nsplit i q = nCuts Cube.axis q.length i := by
  sorry

/-- The lower corner of the cell of `u` is `xlo_i + c_i(u) h_{j,i}`, with `xlo = -1`. -/
theorem box_fst_eq (q : List Bool) (i : Fin d) :
    (Cube.box q).1 i = -1 + (coord Cube.axis q i : ℝ) * (Cube.box q).2 i := by
  sorry

/-- **Prop-NeighbourLabels (ii), the cell of `u` (the cube `[-1,1)^d`, the regular scheme).** The cell of `u` is the
box `∏_i [xlo_i + c_i(u) h_{j,i}, xlo_i + (c_i(u) + 1) h_{j,i})` with `xlo_i = -1` and `h_{j,i} = 2 · 2^{-n_i(j)}`. -/
theorem mem_cell_iff (q : List Bool) (x : Fin d → ℝ) :
    x ∈ Cube.cell q ↔ ∀ i, -1 + (coord Cube.axis q i : ℝ) * (2 * (1 / 2 : ℝ) ^ nCuts Cube.axis q.length i) ≤ x i ∧
      x i < -1 + ((coord Cube.axis q i : ℝ) + 1) * (2 * (1 / 2 : ℝ) ^ nCuts Cube.axis q.length i) := by
  sorry

end Cube

/-! ## (B) C = F: Numbers' neighbour-label twins against the ported definitions

On a root box `rb` of `d ≥ 1` axes, its split axes are Aspect's `splitAxis` on the widths `2^(k_i)` read in `ℝ`,
`fun k : Fin d => (2 : ℝ) ^ rb.exponents.getD (k : ℕ) 0`, the map of `Numbers.splitAxes_eq_splitAxis`. A heap code is
`HeapCode.mk (enc p)` for the label `p` (the `enc` bridge, as `Numbers.codeTurns_enc`). -/

section CEqF

/-- **C = F: the digits** (Prop-NeighbourLabels (ii)). `labelCoords`' `digits`, the integer whose binary digits, most
significant first, are the bits (`true` is `1`), is `ofBitsMSB`, read in `ℤ`. -/
theorem labelCoordsDigits_eq_ofBitsMSB (bits : List Bool) :
    Numbers.labelCoordsDigits bits = (ofBitsMSB bits : ℤ) := by
  sorry

/-- **C = F: the vectors around a grid point** (Prop-NeighbourLabels (iii)). `gridAround c n` lists exactly the vectors
`c + e`, `e ∈ {-1, 0, 1}^d`, with `0 ≤ c_i + e_i < 2^{n_i}` on every axis, and at most `3^d` of them. -/
theorem gridAround_spec (c : Fin d → ℤ) (n : Fin d → ℕ) :
    (∀ v : List ℤ, v ∈ Numbers.gridAround ((List.finRange d).map c) ((List.finRange d).map n) ↔
      ∃ e : Fin d → ℤ, (∀ i, -1 ≤ e i ∧ e i ≤ 1) ∧ (∀ i, 0 ≤ c i + e i ∧ c i + e i < 2 ^ n i) ∧
        v = (List.finRange d).map fun i => c i + e i) ∧
    (Numbers.gridAround ((List.finRange d).map c) ((List.finRange d).map n)).length ≤ 3 ^ d := by
  sorry

variable [NeZero d]

/-- **C = F: `axisCounts` is `n_i(j)`** (Prop-NeighbourLabels, the counts `n_i(j) = |{t ≤ j : ι_t = i}|`). On a root
box of `d ≥ 1` axes, `axisCounts rb j` lists `nCuts ax j i` over the axes `i`, `ax` the root's split axes. -/
theorem axisCounts_eq_nCuts (rb : Numbers.RootBox) (he : rb.exponents.length = d) (j : ℕ) :
    Numbers.axisCounts rb j = (List.finRange d).map fun i =>
      nCuts (Aspect.splitAxis (fun k : Fin d => (2 : ℝ) ^ rb.exponents.getD (k : ℕ) 0)) j i := by
  sorry

/-- **C = F: `labelCoords` is `c(u)`** (Prop-NeighbourLabels (ii)). On a root box of `d ≥ 1` axes, the grid
coordinates that `labelCoords` reads off the heap code of the label `p` are `coord ax p i` over the axes `i`, in `ℤ`. -/
theorem labelCoords_eq_coord (rb : Numbers.RootBox) (he : rb.exponents.length = d) (p : Label) :
    Numbers.labelCoords rb (Numbers.HeapCode.mk (enc p)) = (List.finRange d).map fun i =>
      ((coord (Aspect.splitAxis (fun k : Fin d => (2 : ℝ) ^ rb.exponents.getD (k : ℕ) 0)) p i : ℕ) : ℤ) := by
  sorry

/-- **C = F: `interleaveCoords` is `interleave`** (Prop-NeighbourLabels (ii), the inverse). On a root box of `d ≥ 1`
axes, for a grid point `c`, `c_i < 2^{n_i(j)}`, `interleaveCoords` on the first `j` split axes and the list of `c` is the
heap code of `interleave ax j c`. -/
theorem interleaveCoords_eq_interleave (rb : Numbers.RootBox) (he : rb.exponents.length = d) (j : ℕ)
    (c : Fin d → ℕ)
    (hc : ∀ i, c i < 2 ^ nCuts (Aspect.splitAxis (fun k : Fin d => (2 : ℝ) ^ rb.exponents.getD (k : ℕ) 0)) j i) :
    Numbers.interleaveCoords (Numbers.splitAxes rb j) ((List.finRange d).map fun i => (c i : ℤ)) =
      Numbers.HeapCode.mk
        (enc (interleave (Aspect.splitAxis (fun k : Fin d => (2 : ℝ) ^ rb.exponents.getD (k : ℕ) 0)) j c)) := by
  sorry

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
      ∃ r : Numbers.NumRefusal, Numbers.coordsLabel rb j cs = Except.error r) := by
  sorry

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
  sorry

end CEqF

/-! ## (C) New: Prop-NeighbourLabels (i), (ii)'s geometric clause, (iii) and (iv) on a general root box

The regular scheme of Aspect on the root box with lower corner `xlo` and widths `w0`; its split axis depends on the
depth alone (Lem-Aspect (ii)), `ι_{s+1} = splitAxis w0 s`. -/

section New

variable [NeZero d] {xlo w0 : Fin d → ℝ}

/-- **The widths of depth `j`** (the general-box form of the source's `nsplit_eq_nCuts` with the cube's `width_eq`):
`w_{j,i} = h_{j,i} = w_i 2^{-n_i(j)}`, for the split axes of the regular scheme. -/
theorem widths_eq_cellWidth (j : ℕ) (i : Fin d) :
    Aspect.widths w0 j i = cellWidth (Aspect.splitAxis w0) w0 j i := by
  sorry

/-- **The lower corner of the cell of `u`** (the source's `box_fst_eq`, on a general root box): `xlo_i + c_i(u) h_{j,i}`,
`h_{j,i}` the width of the box of `u` along axis `i`. -/
theorem box_fst_eq_aspect (q : List Bool) (i : Fin d) :
    (Aspect.box xlo w0 q).1 i = xlo i + (coord (Aspect.splitAxis w0) q i : ℝ) * (Aspect.box xlo w0 q).2 i := by
  sorry

/-- **Prop-NeighbourLabels (ii), the half-open cell of `u`** (the source's `mem_cell_iff`, on a general root box): the
half-open cell of `u` is the box `∏_i [xlo_i + c_i(u) h_{j,i}, xlo_i + (c_i(u) + 1) h_{j,i})`. -/
theorem mem_cell_iff_aspect (q : List Bool) (x : Fin d → ℝ) :
    x ∈ Aspect.cell xlo w0 q ↔ ∀ i,
      xlo i + (coord (Aspect.splitAxis w0) q i : ℝ) * cellWidth (Aspect.splitAxis w0) w0 q.length i ≤ x i ∧
        x i < xlo i + ((coord (Aspect.splitAxis w0) q i : ℝ) + 1) * cellWidth (Aspect.splitAxis w0) w0 q.length i := by
  sorry

/-- **Prop-NeighbourLabels (i), the grid.** With positive widths, the cells of depth `j` (the book's cells, closed at
the upper end of the closed root box) are the boxes `∏_i [xlo_i + c_i h_{j,i}, xlo_i + (c_i + 1) h_{j,i})` of the grid
points `c`, `0 ≤ c_i < 2^{n_i(j)}`, closed at the upper end of `x_ρ`: every cell of depth `j` is the box of a grid
point, the box of every grid point is a cell of depth `j`, distinct labels of depth `j` have distinct cells (one cell for
each grid point), and the grid has `∏_i 2^{n_i(j)} = 2^j` points. -/
theorem prop_neighbourLabels_i (hw : ∀ i, 0 < w0 i) (j : ℕ) :
    (∀ q : List Bool, q.length = j → ∃ c : Fin d → ℕ, (∀ i, c i < 2 ^ nCuts (Aspect.splitAxis w0) j i) ∧
      Locate.bookCell xlo w0 q = gridCell xlo w0 (Aspect.splitAxis w0) j c) ∧
    (∀ c : Fin d → ℕ, (∀ i, c i < 2 ^ nCuts (Aspect.splitAxis w0) j i) →
      ∃ q : List Bool, q.length = j ∧ Locate.bookCell xlo w0 q = gridCell xlo w0 (Aspect.splitAxis w0) j c) ∧
    (∀ q q' : List Bool, q.length = j → q'.length = j →
      Locate.bookCell xlo w0 q = Locate.bookCell xlo w0 q' → q = q') ∧
    ∏ i, (2 : ℕ) ^ nCuts (Aspect.splitAxis w0) j i = 2 ^ j := by
  sorry

/-- **Prop-NeighbourLabels (ii), the geometric clause.** The cell of `u` (the book's cell) is the box of (i) at the
grid coordinates `c(u)`. -/
theorem prop_neighbourLabels_ii_cell (q : List Bool) :
    Locate.bookCell xlo w0 q = gridCell xlo w0 (Aspect.splitAxis w0) q.length (coord (Aspect.splitAxis w0) q) := by
  sorry

/-- **Prop-NeighbourLabels (iii), neighbours.** With positive widths, for `u` of depth `j`: the other cells of depth
`j` whose closures meet the closure of the cell of `u` are those of `c(u) + e`, `e ∈ {-1, 0, 1}^d \ {0}`, with
`c(u) + e` in the grid, each label `interleave ax j (c(u) + e)` computed by (ii) from the label of `u`; and there are
at most `3^d - 1` of them. -/
theorem prop_neighbourLabels_iii (hw : ∀ i, 0 < w0 i) {j : ℕ} {q : List Bool} (hq : q.length = j) :
    (∀ q' : List Bool, q'.length = j →
      ((q' ≠ q ∧ ∃ y : Fin d → ℝ, y ∈ Aspect.closedBox xlo w0 q ∧ y ∈ Aspect.closedBox xlo w0 q') ↔
        ∃ e : Fin d → ℤ, (∀ i, -1 ≤ e i ∧ e i ≤ 1) ∧ (∃ i, e i ≠ 0) ∧
          (∀ i, 0 ≤ (coord (Aspect.splitAxis w0) q i : ℤ) + e i ∧
            (coord (Aspect.splitAxis w0) q i : ℤ) + e i < 2 ^ nCuts (Aspect.splitAxis w0) j i) ∧
          q' = interleave (Aspect.splitAxis w0) j fun i => ((coord (Aspect.splitAxis w0) q i : ℤ) + e i).toNat)) ∧
    ∃ L : List (List Bool), L.length ≤ 3 ^ d - 1 ∧ ∀ q' : List Bool,
      q' ∈ L ↔ q'.length = j ∧ q' ≠ q ∧
        ∃ y : Fin d → ℝ, y ∈ Aspect.closedBox xlo w0 q ∧ y ∈ Aspect.closedBox xlo w0 q' := by
  sorry

/-- **Prop-NeighbourLabels (iv), ball queries.** With positive widths, let `x` be in the closed root box `x_ρ`, `u` its
cell of depth `j`, and `0 < r ≤ h_j = min_i h_{j,i}`. Every `y ∈ x_ρ` with `‖y - x‖_∞ ≤ r`, and so every `y ∈ x_ρ` with
`‖y - x‖_2 ≤ r`, lies in the cell of `c(u) + e` for some `e ∈ {-1, 0, 1}^d` with `c(u) + e` in the grid; so every label
of depth at least `j` whose cell meets the closed ball `{y : ‖y - x‖_∞ ≤ r}` lies at or below one of those labels. -/
theorem prop_neighbourLabels_iv (hw : ∀ i, 0 < w0 i) {x : Fin d → ℝ} (hx : x ∈ Aspect.closedBox xlo w0 [])
    {j : ℕ} {u : List Bool} (hu : Locate.locate xlo w0 x j = u) {r : ℝ} (hr0 : 0 < r)
    (hr : r ≤ Aspect.narrowest (cellWidth (Aspect.splitAxis w0) w0 j)) :
    (∀ y : Fin d → ℝ, y ∈ Aspect.closedBox xlo w0 [] → ‖y - x‖ ≤ r →
      ∃ e : Fin d → ℤ, (∀ i, -1 ≤ e i ∧ e i ≤ 1) ∧
        (∀ i, 0 ≤ (coord (Aspect.splitAxis w0) u i : ℤ) + e i ∧
          (coord (Aspect.splitAxis w0) u i : ℤ) + e i < 2 ^ nCuts (Aspect.splitAxis w0) j i) ∧
        y ∈ Locate.bookCell xlo w0
          (interleave (Aspect.splitAxis w0) j fun i => ((coord (Aspect.splitAxis w0) u i : ℤ) + e i).toNat)) ∧
    (∀ y z : EuclideanSpace ℝ (Fin d), WithLp.ofLp z = x → WithLp.ofLp y ∈ Aspect.closedBox xlo w0 [] →
      dist y z ≤ r →
      ∃ e : Fin d → ℤ, (∀ i, -1 ≤ e i ∧ e i ≤ 1) ∧
        (∀ i, 0 ≤ (coord (Aspect.splitAxis w0) u i : ℤ) + e i ∧
          (coord (Aspect.splitAxis w0) u i : ℤ) + e i < 2 ^ nCuts (Aspect.splitAxis w0) j i) ∧
        WithLp.ofLp y ∈ Locate.bookCell xlo w0
          (interleave (Aspect.splitAxis w0) j fun i => ((coord (Aspect.splitAxis w0) u i : ℤ) + e i).toNat)) ∧
    (∀ v : List Bool, j ≤ v.length → (∃ y : Fin d → ℝ, y ∈ Locate.bookCell xlo w0 v ∧ ‖y - x‖ ≤ r) →
      ∃ e : Fin d → ℤ, (∀ i, -1 ≤ e i ∧ e i ≤ 1) ∧
        (∀ i, 0 ≤ (coord (Aspect.splitAxis w0) u i : ℤ) + e i ∧
          (coord (Aspect.splitAxis w0) u i : ℤ) + e i < 2 ^ nCuts (Aspect.splitAxis w0) j i) ∧
        AncOrSelf
          (interleave (Aspect.splitAxis w0) j fun i => ((coord (Aspect.splitAxis w0) u i : ℤ) + e i).toNat) v) := by
  sorry

/-- **Prop-NeighbourLabels (iv), the general radius.** With positive widths, `x ∈ x_ρ`, `u` its cell of depth `j` and
`r > h_j`: every `y ∈ x_ρ` with `‖y - x‖_∞ ≤ r` lies in the cell of `c(u) + e` for some `e` with
`|e_i| ≤ ⌈r / h_{j,i}⌉` on every axis and `c(u) + e` in the grid; so every label of depth at least `j` whose cell meets
the closed ball `{y : ‖y - x‖_∞ ≤ r}` lies at or below one of those labels. -/
theorem prop_neighbourLabels_iv_radius (hw : ∀ i, 0 < w0 i) {x : Fin d → ℝ} (hx : x ∈ Aspect.closedBox xlo w0 [])
    {j : ℕ} {u : List Bool} (hu : Locate.locate xlo w0 x j = u) {r : ℝ}
    (hr : Aspect.narrowest (cellWidth (Aspect.splitAxis w0) w0 j) < r) :
    (∀ y : Fin d → ℝ, y ∈ Aspect.closedBox xlo w0 [] → ‖y - x‖ ≤ r →
      ∃ e : Fin d → ℤ, (∀ i, |e i| ≤ ⌈r / cellWidth (Aspect.splitAxis w0) w0 j i⌉) ∧
        (∀ i, 0 ≤ (coord (Aspect.splitAxis w0) u i : ℤ) + e i ∧
          (coord (Aspect.splitAxis w0) u i : ℤ) + e i < 2 ^ nCuts (Aspect.splitAxis w0) j i) ∧
        y ∈ Locate.bookCell xlo w0
          (interleave (Aspect.splitAxis w0) j fun i => ((coord (Aspect.splitAxis w0) u i : ℤ) + e i).toNat)) ∧
    (∀ v : List Bool, j ≤ v.length → (∃ y : Fin d → ℝ, y ∈ Locate.bookCell xlo w0 v ∧ ‖y - x‖ ≤ r) →
      ∃ e : Fin d → ℤ, (∀ i, |e i| ≤ ⌈r / cellWidth (Aspect.splitAxis w0) w0 j i⌉) ∧
        (∀ i, 0 ≤ (coord (Aspect.splitAxis w0) u i : ℤ) + e i ∧
          (coord (Aspect.splitAxis w0) u i : ℤ) + e i < 2 ^ nCuts (Aspect.splitAxis w0) j i) ∧
        AncOrSelf
          (interleave (Aspect.splitAxis w0) j fun i => ((coord (Aspect.splitAxis w0) u i : ℤ) + e i).toNat) v) := by
  sorry

end New

end ProveDog.RegularPaving.NeighbourLabels
