/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.RegularPaving.Thresholds
public import ProveDogDefs.ProveDog.RegularPaving.Numbers
public import ProveDogDefs.ProveDog.RegularPaving.CountTables
public import ProveDogDefs.ProveDog.RegularPaving.Pavings
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import ProveDogDefs.ProveDog.RegularPaving.CountMap
public import ProveDogDefs.ProveDog.RegularPaving.ThresholdPaving
public import Mathlib.Data.Finset.Dedup

/-!
# L1 of the L1MDE spines, the threshold paving: the statements (the Statements layer)

Map home: ProveDog.ProveDog.RegularPaving.Thresholds. Of the three layers (definitions, statements, proofs), this is
the `ProveDogStatements` layer: every theorem of the proof module, with the SAME name and statement and a `sorry` body.
It imports only Defs layers (its own, for the computable threshold paving; Numbers', for `HeapCode`, `codeDepth` and
`rootCode`; CountTables', for `CountTable`, its `Canonical` and `Valid`, `countAt`, `countOf`, `mass` and `total`;
Pavings', for `Paving` and its `Canonical`; Labels', for `Label` and `enc`; CountMap's, for layer F's `countOf` and
`mass`; ThresholdPaving's, for `AncClosed`, `leavesOf`, `CondG`, `internalSet` and `leafSet`) and Mathlib, never a
proof module, and it is never imported together with the proof module. It is its own Lake target, outside `lake check`
(`sorryAx` is not a standard axiom): comparator's challenge side.

The book, Dfn-Threshold and
Lem-Threshold (over Dfn-Scheme, Dfn-RP and Lem-Internal).
- The counts of the nodes (B2, B3, B6): `nodeCounts` is canonical, and on a depth-`D` table it tabulates `#`
  (CountTables' `mass`; CountMap's `mass` through `enc`).
- Generic in the count function (B2, B6): `thresholdInternal` returns a set; it is Dfn-Threshold's `S_{cap,D}` for the
  count function a canonical table tabulates; for a monotone one it is a canonical paving (Lem-Threshold (i),
  well-defined), and the leaves of `leavesOf` it of depth less than `D` hold at most `cap` points (Lem-Threshold (i)).
  These hold for the later levels' counts as for the regular paving's.
- (G) and the leaves (B2, B3): `condG` is ThresholdPaving's `CondG` on a sample's depth-`D` count table; `leavesOf`
  returns a set and is ThresholdPaving's `leavesOf` on ancestor-closed sets.
- `s*_D` (B2, B3, B6): `thresholdPaving` is a canonical paving (Lem-Threshold (i), well-defined); its internal nodes are
  ThresholdPaving's `internalSet` (Dfn-Threshold) and its leaves `sStar` are its `leafSet`; the leaves of depth less
  than `D` hold at most `cap` points and `|L| = 1 + |S| ≤ 1 + D ⌊n / (cap + 1)⌋` (Lem-Threshold (i)); under (G) the
  internal nodes are those of `#(u) > cap`, and the leaves are the root when `#(ρ) ≤ cap` and otherwise the nodes of
  `#(u) ≤ cap < #(parent(u))` (Lem-Threshold (ii)). These are Lem-Threshold's finite facts as ThresholdPaving states
  them (`mem_internalSet_iff`, `mem_leafSet`, `card_leafSet`, `card_leafSet_le`, `internalD_iff`, `leaf_mass_le`,
  `isLeaf_root_iff`, `isLeaf_cons_iff`), stated on C.

The setting. The bridges to F take the sample's depth-`D` labels `xs : List Label` (`∀ x ∈ xs, x.length = D`, F's
`AtDepth` of `countOf xs`): their C count table is CountTables' `countOf` of their encodings, their F count map
CountMap's `countOf xs` (CountTables' `countOf_enc`, cited). The C-side statements take a table of valid codes of depth
`D` (every code at least `1`, of `codeDepth` `D`), canonical where (G) is read entry by entry. On such tables the
oracle's `nodeCounts` is the book's `#`; the Defs' header names the tables where it is not.

Every hypothesis is the statement's own or the setting's: validity (heap codes are at least `1`), the depth-`D` table
(the oracle's `sampleCounts`; F's `AtDepth`), canonicity (the Haskell's maps are canonical by construction), and, for a
generic count function, monotonicity along ancestry (the book's notation before sec-threshold: `#(w) ≤ #(u)` when
`w ⊑ u`). Left out: Lem-Threshold (iii) and the (G)-depth `D^G` (DecisionTheory.L1MDE's Depth and GDepthBound, on count
maps at a finest depth; ThresholdPaving does not state them); Dfn-Threshold's `D = ∞` (C takes a finite depth; `s*` is
reached under (G) at `D`, `thresholdPaving_condG` and `sStar_condG`); the counting step and the shallow leaves' mass
(ThresholdPaving's `card_internalAt_mul_le` and `shallow_leaves_mass_le`, carried to C by `thresholdPaving_enc` and
`sStar_enc`, cited, not restated); the helpers `nodeCountsLevels` and `unionLeft`; the left-right order of the leaves
(`sStar` is in ascending code; Pavings' `pavingLeaves_enc` gives the left-right order). Nothing here refuses, so there
is no B5 or B8 statement; Pavings' `mkPaving_of_canonical` (cited) turns each canonical paving here into `mkPaving`'s
acceptance.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.RegularPaving.Thresholds

/-! ### The counts of the nodes (Dfn-Threshold's `#(u)`) -/

/-- **B2: `nodeCounts` returns a canonical table**, on any table and depth. -/
theorem nodeCounts_canonical (dD : ℕ) (t : CountTables.CountTable) : (nodeCounts dD t).Canonical := by
  sorry

/-- **B6: `nodeCounts` tabulates `#`**: on a table of valid codes of depth `dD` (a sample's depth-`dD` count table), the
count of `nodeCounts dD t` at every code is CountTables' `mass t` there, the book's `#(u)` (Dfn-Relabel's `#_c(u)`): the
count of the node at a node of depth at most `dD`, and `0` below that depth and at the code `0`. With CountTables'
`mass_enc` (cited) it is F's `mass`. -/
theorem countAt_nodeCounts {dD : ℕ} {t : CountTables.CountTable} (hv : t.Valid)
    (hd : ∀ e ∈ t.entries, Numbers.codeDepth e.1 = dD) (u : Numbers.HeapCode) :
    CountTables.countAt (nodeCounts dD t) u = CountTables.mass t u := by
  sorry

/-- **B3, C = F: the counts of the nodes**: on the count table of a sample's depth-`dD` labels `xs`, the count of
`nodeCounts` at the encoding of `u` is CountMap's `mass (countOf xs) u`, the book's `#(u)`, at every node `u`. -/
theorem nodeCounts_enc (dD : ℕ) (xs : List Labels.Label) (hxs : ∀ x ∈ xs, x.length = dD) (u : Labels.Label) :
    CountTables.countAt
        (nodeCounts dD (CountTables.countOf (xs.map fun (p : Labels.Label) => Numbers.HeapCode.mk (Labels.enc p))))
        (Numbers.HeapCode.mk (Labels.enc u)) =
      CountMap.mass (CountMap.countOf xs) u := by
  sorry

/-! ### The threshold, generic in the count function (Dfn-Threshold, Lem-Threshold (i)) -/

/-- **B2: `thresholdInternal` returns a set**: its codes ascend strictly (`S.fromList`'s order), on any table. -/
theorem thresholdInternal_sorted (dD cap : ℕ) (cs : CountTables.CountTable) :
    (thresholdInternal dD cap cs).Pairwise fun (x y : Numbers.HeapCode) => x.val < y.val := by
  sorry

/-- **B6: Dfn-Threshold's `S_{cap,D}`, for the count function a table tabulates**: on a canonical table, `u` is in
`thresholdInternal dD cap cs` exactly when `#(u) > cap` and `|u| < dD`, with `#(u)` CountTables' `countAt cs u` (`0` at
a node the table does not list, which holds no point). -/
theorem mem_thresholdInternal {dD cap : ℕ} {cs : CountTables.CountTable} (hcs : cs.Canonical) (u : Numbers.HeapCode) :
    u ∈ thresholdInternal dD cap cs ↔ cap < CountTables.countAt cs u ∧ Numbers.codeDepth u < dD := by
  sorry

/-- **B2, B6: Lem-Threshold (i), well-defined, for any monotone count function**: on a canonical table of valid codes
whose count at a node below the root is at most its parent's (the book's monotonicity of counts along ancestry), the
internal nodes form a canonical paving (Lem-Internal (i): a set closed under taking parents). -/
theorem thresholdInternal_paving {dD cap : ℕ} {cs : CountTables.CountTable} (hcs : cs.Canonical) (hv : cs.Valid)
    (hmono : ∀ u : Numbers.HeapCode, 1 < u.val →
      CountTables.countAt cs u ≤ CountTables.countAt cs (Numbers.HeapCode.mk (u.val / 2))) :
    (Pavings.Paving.mk (thresholdInternal dD cap cs)).Canonical := by
  sorry

/-! ### Condition (G) and the leaves -/

/-- **B3, C = F: condition (G)** (Dfn-Threshold): on the count table of a sample's depth-`dD` labels `xs`, `condG`
decides ThresholdPaving's `CondG dD cap` of CountMap's `countOf xs` (every depth-`dD` cell holds at most `cap`
points). -/
theorem condG_enc (dD cap : ℕ) (xs : List Labels.Label) (hxs : ∀ x ∈ xs, x.length = dD) :
    condG cap (CountTables.countOf (xs.map fun (p : Labels.Label) => Numbers.HeapCode.mk (Labels.enc p))) = true ↔
      ThresholdPaving.CondG dD cap (CountMap.countOf xs) := by
  sorry

/-- **B2: `leavesOf` returns a set**: its codes ascend strictly (`S.fromList`'s order), on any input. -/
theorem leavesOf_sorted (i : List Numbers.HeapCode) :
    (leavesOf i).Pairwise fun (x y : Numbers.HeapCode) => x.val < y.val := by
  sorry

/-- **B3, C = F: the leaves** (Lem-Internal (i)): for an ancestor-closed finite set `I` of nodes (ThresholdPaving's
`AncClosed`), `leavesOf` of the encodings of `I` holds exactly the encodings of ThresholdPaving's `leavesOf I`. -/
theorem leavesOf_enc (I : List Labels.Label) (hI : ThresholdPaving.AncClosed (· ∈ I.toFinset))
    (c : Numbers.HeapCode) :
    c ∈ leavesOf (I.map fun (l : Labels.Label) => Numbers.HeapCode.mk (Labels.enc l)) ↔
      ∃ l ∈ ThresholdPaving.leavesOf I.toFinset, c = Numbers.HeapCode.mk (Labels.enc l) := by
  sorry

/-- **B6: Lem-Threshold (i), the leaves, for any count function**: on a canonical table, a leaf of the paving with
internal nodes `thresholdInternal dD cap cs` of depth less than `dD` holds at most `cap` points (`#` is CountTables'
`countAt cs`). -/
theorem leavesOf_thresholdInternal_le {dD cap : ℕ} {cs : CountTables.CountTable} (hcs : cs.Canonical)
    {l : Numbers.HeapCode} (hl : l ∈ leavesOf (thresholdInternal dD cap cs)) (hlD : Numbers.codeDepth l < dD) :
    CountTables.countAt cs l ≤ cap := by
  sorry

/-! ### The regular paving's threshold paving `s*_D` (Dfn-Threshold, Lem-Threshold (i), (ii)) -/

/-- **B2: Lem-Threshold (i), `s*_D` is a well-defined RP**: on a table of valid codes of depth `dD`, `thresholdPaving`
is a canonical paving. -/
theorem thresholdPaving_canonical {dD : ℕ} (cap : ℕ) {t : CountTables.CountTable} (hv : t.Valid)
    (hd : ∀ e ∈ t.entries, Numbers.codeDepth e.1 = dD) : (thresholdPaving dD cap t).Canonical := by
  sorry

/-- **B3, C = F: Dfn-Threshold's internal nodes**: on the count table of a sample's depth-`dD` labels `xs`, the internal
nodes of `thresholdPaving` are exactly the encodings of ThresholdPaving's `internalSet cap (countOf xs) dD`, the book's
`S_{cap,D}`. -/
theorem thresholdPaving_enc (dD cap : ℕ) (xs : List Labels.Label) (hxs : ∀ x ∈ xs, x.length = dD)
    (c : Numbers.HeapCode) :
    c ∈ (thresholdPaving dD cap
        (CountTables.countOf (xs.map fun (p : Labels.Label) => Numbers.HeapCode.mk (Labels.enc p)))).splits ↔
      ∃ l ∈ ThresholdPaving.internalSet cap (CountMap.countOf xs) dD, c = Numbers.HeapCode.mk (Labels.enc l) := by
  sorry

/-- **B3, C = F: Lem-Threshold (i), the leaves of `s*_D`**: on the count table of a sample's depth-`dD` labels `xs`,
`sStar` holds exactly the encodings of ThresholdPaving's `leafSet dD cap (countOf xs)`, the leaves of the depth-`dD`
truncated threshold paving. -/
theorem sStar_enc (dD cap : ℕ) (xs : List Labels.Label) (hxs : ∀ x ∈ xs, x.length = dD) (c : Numbers.HeapCode) :
    c ∈ sStar dD cap (CountTables.countOf (xs.map fun (p : Labels.Label) => Numbers.HeapCode.mk (Labels.enc p))) ↔
      ∃ l ∈ ThresholdPaving.leafSet dD cap (CountMap.countOf xs), c = Numbers.HeapCode.mk (Labels.enc l) := by
  sorry

/-- **B6: Lem-Threshold (i), the leaves of depth less than `D`**: on a table of valid codes of depth `dD`, a leaf of
`s*_D` of depth less than `dD` holds at most `cap` points (`#` is CountTables' `mass`). -/
theorem sStar_mass_le {dD cap : ℕ} {t : CountTables.CountTable} (hv : t.Valid)
    (hd : ∀ e ∈ t.entries, Numbers.codeDepth e.1 = dD) {l : Numbers.HeapCode} (hl : l ∈ sStar dD cap t)
    (hlD : Numbers.codeDepth l < dD) : CountTables.mass t l ≤ cap := by
  sorry

/-- **B6: Lem-Threshold (i), the leaf count** (ThresholdPaving's `card_leafSet` and `card_leafSet_le`): on a table of
valid codes of depth `dD`, `|L(s*_D)| = 1 + |S_{cap,D}| ≤ 1 + D ⌊n / (cap + 1)⌋`, with `n` the table's `total`. -/
theorem sStar_card {dD : ℕ} (cap : ℕ) {t : CountTables.CountTable} (hv : t.Valid)
    (hd : ∀ e ∈ t.entries, Numbers.codeDepth e.1 = dD) :
    (sStar dD cap t).length = (thresholdPaving dD cap t).splits.length + 1 ∧
      (sStar dD cap t).length ≤ 1 + dD * (CountTables.total t / (cap + 1)) := by
  sorry

/-- **B6: Lem-Threshold (ii), the internal nodes under (G)** (ThresholdPaving's `internalD_iff`): on a canonical table
of valid codes of depth `dD` that satisfies (G), the truncation at `dD` changes nothing, `S_{cap,D} = S_cap`: the
internal nodes of `s*_D` are exactly the nodes of `#(u) > cap`. -/
theorem thresholdPaving_condG {dD cap : ℕ} {t : CountTables.CountTable} (hc : t.Canonical) (hv : t.Valid)
    (hd : ∀ e ∈ t.entries, Numbers.codeDepth e.1 = dD) (hG : condG cap t = true) (u : Numbers.HeapCode) :
    u ∈ (thresholdPaving dD cap t).splits ↔ cap < CountTables.mass t u := by
  sorry

/-- **B6: Lem-Threshold (ii), the leaves under (G)** (ThresholdPaving's `leaf_mass_le`, `isLeaf_root_iff` and
`isLeaf_cons_iff`): on a canonical table of valid codes of depth `dD` that satisfies (G), a node is a leaf of `s*`
exactly when it holds at most `cap` points and is the root or the child of a node holding more than `cap`. So every
leaf holds at most `cap` points, the root is the leaf when `#(ρ) ≤ cap`, and otherwise the leaves are the nodes `u` with
`#(u) ≤ cap < #(parent(u))`. -/
theorem sStar_condG {dD cap : ℕ} {t : CountTables.CountTable} (hc : t.Canonical) (hv : t.Valid)
    (hd : ∀ e ∈ t.entries, Numbers.codeDepth e.1 = dD) (hG : condG cap t = true) (u : Numbers.HeapCode) :
    u ∈ sStar dD cap t ↔
      CountTables.mass t u ≤ cap ∧
        (u = Numbers.rootCode ∨ (1 < u.val ∧ cap < CountTables.mass t (Numbers.HeapCode.mk (u.val / 2)))) := by
  sorry

end ProveDog.RegularPaving.Thresholds
