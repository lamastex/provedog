/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.RegularPaving.CountTables
public import ProveDogDefs.ProveDog.RegularPaving.Numbers
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import ProveDogDefs.ProveDog.RegularPaving.CountMap
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-!
# L1 of the L1MDE spines, count tables: the statements (the Statements layer)

Map home: ProveDog.ProveDog.RegularPaving.CountTables. Of the three layers (definitions, statements, proofs), this is
the `ProveDogStatements` layer: every theorem of the proof module, with the SAME name and statement and a `sorry` body.
It imports only Defs layers (its own, for the computable count tables; Numbers', for `HeapCode`; Labels', for `Label`,
`enc`, `dec` and `truncate`; CountMap's, for layer F's `CountMap`, `total`, `relabel`, `coarsen`, `countOf`,
`collapse`, `mergeSubtree`, `mass` and `maxCnt`) and Mathlib, never a proof module, and it is never imported together
with the proof module. It is its own Lake target, outside `lake check` (`sorryAx` is not a standard axiom):
comparator's challenge side.

The book, Dfn-Relabel and
Prop-Relabel.
- The canonical form (B2, B6, B8): `normalize` and every operation return canonical tables; `normalize` fixes exactly
  the canonical tables; its count at a code is the sum of the listed counts there; one canonical table per count
  function. Validity (every code at least `1`) is kept by every operation.
- C = F through `enc` (B1, B3; S5): `truncateTo` and `collapse` on encodings are Labels' `truncate` and CountMap's
  `collapse`, encoded; read back as count maps, `normalize` keeps the read-back, `emptyCT` is `0`, `merge` is `+`, and
  `countOf`, `relabel`, `coarsen` and `mergeSubtree` are CountMap's; `countAt`, `mass`, `total` and `maxCnt` are the
  count map's value, `mass`, `total` and `maxCnt`.

The read-back. A `Finsupp` is not computable, so the read-back of a table as a `CountMap` is no definition of either
layer: each statement writes it out, as CountMap's `countOf` builds a count map, a `List.sum` of `Finsupp.single`s, one
per listed pair, at the pair's code decoded by Labels' `dec`:
`((countTable t).map fun e => Finsupp.single (Labels.dec e.1.val) e.2).sum`. Labels' `dec` inverts `enc` on the codes
at least `1` (Labels' `dec_enc` and `enc_dec`, cited, not restated), so on a valid table the read-back is the count map
whose value at `p` is the count at `enc p`. A code `0` would read back at the root, beside `1`: hence the validity
hypotheses (`CountTable.Valid`), where a statement needs one.

Every hypothesis is the statement's own or the setting's: validity (heap codes are at least `1`) and canonicity (the
Haskell's tables are normalized by construction). Left out: Prop-Relabel's laws stated on C (CountMap's `merge_comm`,
`relabel_add`, `coarsen_coarsen`, `countOf_append`, ... are F's theorems, cited, not restated; with `canonical_eq_iff`
and `countAt_enc` they carry to canonical valid tables); Prop-Relabel (vi) (the one-pass cost on a left-right ordered
antichain; C's `coarsen` is the sorting form); Dfn-Relabel's general commutative monoid (C's counts are `ℕ`; the monoid
case is F's MRPLift); and `countTable`'s own F counterpart (the support listed in order, no computable F object): the
listing is what every read-back reads.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.RegularPaving.CountTables

/-! ### The canonical form (B2, B6, B8) -/

/-- **B2: the smart constructor's output is canonical** (the Haskell's `normalize`, a normalized `Data.Map`): codes
strictly ascending, no zero count. -/
theorem normalize_canonical (l : List (Numbers.HeapCode × ℕ)) : (normalize l).Canonical := by
  sorry

/-- **B2**: the empty table is canonical. -/
theorem emptyCT_canonical : CountTable.Canonical emptyCT := by
  sorry

/-- **B2**: `countOf` returns a canonical table. -/
theorem countOf_canonical (ls : List Numbers.HeapCode) : (countOf ls).Canonical := by
  sorry

/-- **B2**: `merge` returns a canonical table. -/
theorem merge_canonical (a b : CountTable) : (merge a b).Canonical := by
  sorry

/-- **B2**: `relabel` returns a canonical table. -/
theorem relabel_canonical (f : Numbers.HeapCode → Numbers.HeapCode) (t : CountTable) : (relabel f t).Canonical := by
  sorry

/-- **B2**: `coarsen` returns a canonical table. -/
theorem coarsen_canonical (k : ℕ) (t : CountTable) : (coarsen k t).Canonical := by
  sorry

/-- **B2**: `mergeSubtree` returns a canonical table. -/
theorem mergeSubtree_canonical (a : Numbers.HeapCode) (t : CountTable) : (mergeSubtree a t).Canonical := by
  sorry

/-- **B8: the smart constructor characterised**: `normalize` returns a table's own listing exactly when the table is
canonical. -/
theorem normalize_countTable_eq_iff (t : CountTable) : normalize (countTable t) = t ↔ t.Canonical := by
  sorry

/-- **B6: `normalize`'s spec**: its count at the code `v` is the sum of the listed counts at `v` (`M.fromListWith (+)`,
then `M.filter (/= 0)`). -/
theorem countAt_normalize (l : List (Numbers.HeapCode × ℕ)) (v : Numbers.HeapCode) :
    countAt (normalize l) v = ((l.filter fun (e : Numbers.HeapCode × ℕ) => e.1 == v).map Prod.snd).sum := by
  sorry

/-- **B2: one canonical table per count function**: two canonical tables are equal exactly when their counts agree at
every code. -/
theorem canonical_eq_iff {a b : CountTable} (ha : a.Canonical) (hb : b.Canonical) :
    a = b ↔ ∀ v : Numbers.HeapCode, countAt a v = countAt b v := by
  sorry

/-! ### Validity (B2) -/

/-- **B2**: `normalize` keeps validity: pairs at valid codes give a valid table. -/
theorem normalize_valid {l : List (Numbers.HeapCode × ℕ)} (hl : ∀ e ∈ l, e.1.Valid) : (normalize l).Valid := by
  sorry

/-- **B2**: the count table of valid codes is valid. -/
theorem countOf_valid {ls : List Numbers.HeapCode} (hls : ∀ v ∈ ls, v.Valid) : (countOf ls).Valid := by
  sorry

/-- **B2**: `merge` keeps validity. -/
theorem merge_valid {a b : CountTable} (ha : a.Valid) (hb : b.Valid) : (merge a b).Valid := by
  sorry

/-- **B2**: `relabel` along a map sending valid codes to valid codes keeps validity. -/
theorem relabel_valid {f : Numbers.HeapCode → Numbers.HeapCode} (hf : ∀ v : Numbers.HeapCode, v.Valid → (f v).Valid)
    {t : CountTable} (ht : t.Valid) : (relabel f t).Valid := by
  sorry

/-- **B2**: a valid code truncated to any depth is valid. -/
theorem truncateTo_valid (k : ℕ) {v : Numbers.HeapCode} (hv : v.Valid) : (truncateTo k v).Valid := by
  sorry

/-- **B2**: `coarsen` keeps validity. -/
theorem coarsen_valid (k : ℕ) {t : CountTable} (ht : t.Valid) : (coarsen k t).Valid := by
  sorry

/-- **B2**: `mergeSubtree` keeps validity, at any code `a`: a valid code at or below `a` makes `a` valid. -/
theorem mergeSubtree_valid (a : Numbers.HeapCode) {t : CountTable} (ht : t.Valid) : (mergeSubtree a t).Valid := by
  sorry

/-! ### C = F on codes: the `enc` bridge (B3) -/

/-- **B3, C = F: truncation.** `truncateTo k` of the encoding of `p` is the encoding of Labels' `truncate k p`, its
ancestor-or-self at depth at most `k`. -/
theorem truncateTo_enc (k : ℕ) (p : Labels.Label) :
    truncateTo k (Numbers.HeapCode.mk (Labels.enc p)) = Numbers.HeapCode.mk (Labels.enc (Labels.truncate k p)) := by
  sorry

/-- **B3, C = F: the leaf a merge moves.** `collapse` of two encodings is the encoding of CountMap's `collapse`. -/
theorem collapse_enc (a p : Labels.Label) :
    collapse (Numbers.HeapCode.mk (Labels.enc a)) (Numbers.HeapCode.mk (Labels.enc p)) =
      Numbers.HeapCode.mk (Labels.enc (CountMap.collapse a p)) := by
  sorry

/-! ### C = F on tables, read back as count maps (B1, B3) -/

/-- **B1: `normalize` keeps the read-back**: the canonical table of a list of pairs reads back as the pairs do,
summed. -/
theorem normalize_enc (l : List (Numbers.HeapCode × ℕ)) :
    ((countTable (normalize l)).map fun (e : Numbers.HeapCode × ℕ) => Finsupp.single (Labels.dec e.1.val) e.2).sum =
      (l.map fun (e : Numbers.HeapCode × ℕ) => Finsupp.single (Labels.dec e.1.val) e.2).sum := by
  sorry

/-- **B1, C = F: the empty table** reads back as the empty count map. -/
theorem emptyCT_enc :
    ((countTable emptyCT).map fun (e : Numbers.HeapCode × ℕ) => Finsupp.single (Labels.dec e.1.val) e.2).sum =
      (0 : CountMap.CountMap) := by
  sorry

/-- **B1, C = F: merging** (Prop-Relabel (iv); Spec.hs "countOf: a monoid homomorphism"): `merge` reads back as the
sum of the two count maps, F's merge. -/
theorem merge_enc (a b : CountTable) :
    ((countTable (merge a b)).map fun (e : Numbers.HeapCode × ℕ) => Finsupp.single (Labels.dec e.1.val) e.2).sum =
      ((countTable a).map fun (e : Numbers.HeapCode × ℕ) => Finsupp.single (Labels.dec e.1.val) e.2).sum +
        ((countTable b).map fun (e : Numbers.HeapCode × ℕ) => Finsupp.single (Labels.dec e.1.val) e.2).sum := by
  sorry

/-- **B3, C = F: counting a sample** (Dfn-Relabel's `countOf_D`): the count table of the encodings of the labels `xs`
reads back as CountMap's `countOf xs`. -/
theorem countOf_enc (xs : List Labels.Label) :
    ((countTable (countOf (xs.map fun (p : Labels.Label) => Numbers.HeapCode.mk (Labels.enc p)))).map
        fun (e : Numbers.HeapCode × ℕ) => Finsupp.single (Labels.dec e.1.val) e.2).sum =
      CountMap.countOf xs := by
  sorry

/-- **B3, C = F: the pushforward** (Dfn-Relabel's `relabel_f`): on a valid table, `relabel` along a map `fC` that is
`fF` on encodings reads back as CountMap's `relabel fF` of the read-back. -/
theorem relabel_enc {fC : Numbers.HeapCode → Numbers.HeapCode} {fF : Labels.Label → Labels.Label}
    (hf : ∀ p : Labels.Label, fC (Numbers.HeapCode.mk (Labels.enc p)) = Numbers.HeapCode.mk (Labels.enc (fF p)))
    {t : CountTable} (ht : t.Valid) :
    ((countTable (relabel fC t)).map fun (e : Numbers.HeapCode × ℕ) => Finsupp.single (Labels.dec e.1.val) e.2).sum =
      CountMap.relabel fF
        (((countTable t).map fun (e : Numbers.HeapCode × ℕ) => Finsupp.single (Labels.dec e.1.val) e.2).sum) := by
  sorry

/-- **B3, C = F: coarsening** (Dfn-Relabel's `coarsen_j`; Spec.hs "coarsen"): `coarsen k` reads back as CountMap's
`coarsen k` of the read-back, on any table (a code `0` reads back at the root and stays there). -/
theorem coarsen_enc (k : ℕ) (t : CountTable) :
    ((countTable (coarsen k t)).map fun (e : Numbers.HeapCode × ℕ) => Finsupp.single (Labels.dec e.1.val) e.2).sum =
      CountMap.coarsen k
        (((countTable t).map fun (e : Numbers.HeapCode × ℕ) => Finsupp.single (Labels.dec e.1.val) e.2).sum) := by
  sorry

/-- **B3, C = F: merging a subtree** (Scala `LeafMap.mergeSubtree(at, _ + _)`): `mergeSubtree` at the encoding of `a`
reads back as CountMap's `mergeSubtree a` of the read-back, on any table (a code `0` reads back at the root and stays
there). -/
theorem mergeSubtree_enc (a : Labels.Label) (t : CountTable) :
    ((countTable (mergeSubtree (Numbers.HeapCode.mk (Labels.enc a)) t)).map
        fun (e : Numbers.HeapCode × ℕ) => Finsupp.single (Labels.dec e.1.val) e.2).sum =
      CountMap.mergeSubtree a
        (((countTable t).map fun (e : Numbers.HeapCode × ℕ) => Finsupp.single (Labels.dec e.1.val) e.2).sum) := by
  sorry

/-- **B3, C = F: the count at a code**: on a canonical valid table, the count at the encoding of `p` is the read-back's
value at `p`. -/
theorem countAt_enc {t : CountTable} (hc : t.Canonical) (ht : t.Valid) (p : Labels.Label) :
    countAt t (Numbers.HeapCode.mk (Labels.enc p)) =
      (((countTable t).map fun (e : Numbers.HeapCode × ℕ) => Finsupp.single (Labels.dec e.1.val) e.2).sum) p := by
  sorry

/-- **B3, C = F: the count of a node** (Dfn-Relabel's `#_c(u)`): on a valid table, `mass` at the encoding of `u` is
CountMap's `mass` of the read-back at `u`. -/
theorem mass_enc {t : CountTable} (ht : t.Valid) (u : Labels.Label) :
    mass t (Numbers.HeapCode.mk (Labels.enc u)) =
      CountMap.mass
        (((countTable t).map fun (e : Numbers.HeapCode × ℕ) => Finsupp.single (Labels.dec e.1.val) e.2).sum) u := by
  sorry

/-- **B3, C = F: the number of points** (Prop-Relabel (i)'s total; the Haskell's `mass`): `total` is CountMap's `total`
of the read-back. -/
theorem total_enc (t : CountTable) :
    total t =
      CountMap.total
        (((countTable t).map fun (e : Numbers.HeapCode × ℕ) => Finsupp.single (Labels.dec e.1.val) e.2).sum) := by
  sorry

/-- **B3, C = F: the largest count**: on a canonical valid table, `maxCnt` is CountMap's `maxCnt` of the read-back. -/
theorem maxCnt_enc {t : CountTable} (hc : t.Canonical) (ht : t.Valid) :
    maxCnt t =
      CountMap.maxCnt
        (((countTable t).map fun (e : Numbers.HeapCode × ℕ) => Finsupp.single (Labels.dec e.1.val) e.2).sum) := by
  sorry

end ProveDog.RegularPaving.CountTables
