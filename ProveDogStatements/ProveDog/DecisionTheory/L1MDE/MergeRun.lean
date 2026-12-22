/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.MergeRun
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.MergeWalk
public import ProveDogDefs.ProveDog.RegularPaving.Numbers
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import ProveDogDefs.ProveDog.RegularPaving.CountMap
public import ProveDogDefs.ProveDog.RegularPaving.ThresholdPaving
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Data.List.Nodup
public import Mathlib.Data.List.Perm.Basic

/-!
# L1 of the L1MDE spines, the merge walk run: the statements (the Statements layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.MergeRun. Of the three layers (definitions, statements, proofs), this
is the `ProveDogStatements` layer: every theorem of the proof module, with the SAME name and statement and a `sorry`
body. It imports only Defs layers (its own, for the computable merge walk; MergeWalk's, for layer F's `walkD`,
`raiseD`, `emittedD`, `SafeDepth` and `localCounts`; Numbers', for `HeapCode`, `codeDepth` and `isAncestorOrSelf`;
Labels', for `Label`, `enc`, `dec`, `join`, `AncOrSelf` and `IsStrictLeftOf`; CountMap's, for `CountMap`, `AtDepth` and
`mass`; ThresholdPaving's, for `IsLeaf` and `CondG`) and Mathlib (`Finsupp.single` and the `List.sum` of count maps;
`List.Nodup`; `List.Perm`), never a proof module, and it is never imported together with the proof module. It is its
own Lake target, outside `lake check` (`sorryAx` is not a standard axiom): comparator's challenge side.

The book, sec-exact.
- The meet, the count and the order (B2, B3, B8; Lem-Order, Dfn-Walk, Dfn-Relabel): `meet` is Labels' `join`;
  `countW` is CountMap's `mass` of the atoms' count map; `byLeftEnd` gives one order per set of codes and sorts an
  antichain strictly left to right; after it, `isAntichainSorted` decides the antichain; `inOrder` decides
  `IsStrictLeftOf`, pairwise.
- The walk (B3, B5, B2; Dfn-Walk, Lem-CountWalk (a), (c)): a walk that succeeds emits F's `walkD` and outputs F's
  `raiseD` of each emitted subtree, with its `mass`; each refusal string means exactly its test on the atoms, and the
  raising's refusal never occurs; the outputs are a sorted antichain, of depth at least `δ`, holding their emitted
  subtrees and counts; no atom, no output.
- The driver and the distributed merge (B3, B5; Lem-Merge (ii), the sharp example after Cor-Safe): the driver is `W(0)`
  over the strictly left-right listing; it refuses exactly a non-antichain; the distributed merge refuses only as a
  local walk or the driver does.
- The leaves of `s*` (B2, B3; Lem-Threshold (ii)): `thresholdLeaves` is a sorted antichain, and over an antichain of
  atoms within `cap` carrying their counts `#(a)` it is exactly ThresholdPaving's `IsLeaf`s holding points.
- Lem-Merge (B6): (i) `W(0)` over such atoms in left-right order, and the driver over them in any order, return
  `thresholdLeaves`, and (G) holds; (ii) under (G) and a safe `δ ≤ D`, the local walks then the driver return what the
  driver returns on all the stored labels at once, which is `thresholdLeaves`.

The read-back. A `Finsupp` is not computable, so the count map of a list of labelled atoms is no definition of either
layer: where a statement needs it, it is named by the statement's own equation `hc`, the `List.sum` of
`Finsupp.single`s, one per atom (as CountTables' read-back and ThmExact's `driverCounts`). The atoms of a bridge are
labels encoded by Labels' `enc`, so their codes are valid; Labels' `dec_enc` and `enc_dec` are cited, not restated.

Every hypothesis is the statement's own or the setting's: valid codes (heap codes at least `1`), the read-back's naming
equation, Dfn-Walk's atoms (an antichain, in left-right order where the walk reads them in order), and Lem-Merge's own
(a count map at depth `D`, atoms between `1` and `cap` covering the stored labels with `κ(a) = #(a)`; (G), a safe
`δ ≤ D`, each partition's stored labels in left-right order). Left out: Lem-Merge (iii) (the streaming walk, the
Scala's; F's Stream and StreamCounts); Lem-CountWalk (b) and (d) on C (F's `walk_spec` and Raise's `lem_raise`, cited,
carried by `walk_enc`); Lem-Merge (i)'s SEBTreeMC and merge-queue clauses (F's `lem_merge_book`, carried by
`thresholdLeaves_enc`); a direct statement of `localThenDriver`'s codes as F's `driverAtoms` and `mergeOutput` (the
composition of `walk_enc` on each partition, whose atoms' count map is F's `localCounts`, `driver_enc`, and `walk_enc`
at `δ = 0`; `lem_merge_ii` gives the end-to-end equality); the merge without (G) (F's MergeNoG); the helpers
`byLeftEndLe`, `walkGo`, `othersAt`, `raiseAt`, `raiseAll`, `localOutputs`, `ancestorsOrSelf`, `thresholdCounts`,
`leafOf`, `nubCodes` (stated through their users); the driver's outputs' canonical form (they are a walk's outputs,
`walk_outputs_canonical`).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.MergeRun

open ProveDog.RegularPaving

/-! ### The meet, the count `#_W`, the driver's order (Lem-Order, Dfn-Walk) -/

/-- **B3, C = F: the meet is the join** (Lem-Order's `u ∧ v`): `meet` of two encodings is the encoding of Labels'
`join`, the deepest common ancestor-or-self, at any two depths. -/
theorem meet_enc (a b : Labels.Label) :
    meet (Numbers.HeapCode.mk (Labels.enc a)) (Numbers.HeapCode.mk (Labels.enc b)) =
      Numbers.HeapCode.mk (Labels.enc (Labels.join a b)) := by
  sorry

/-- **B3, C = F: Dfn-Walk's count `#_W(u)`.** On atoms that are labels with counts, whose count map is `c`, `countW`
at the encoding of `u` is CountMap's `mass c u` (Dfn-Relabel's `#_c(u)`). -/
theorem countW_enc (as : List (Labels.Label × ℕ)) {c : CountMap.CountMap}
    (hc : c = (as.map fun (a : Labels.Label × ℕ) => Finsupp.single a.1 a.2).sum) (u : Labels.Label) :
    countW (as.map fun (a : Labels.Label × ℕ) => (Numbers.HeapCode.mk (Labels.enc a.1), a.2))
        (Numbers.HeapCode.mk (Labels.enc u)) = CountMap.mass c u := by
  sorry

/-- **B2: one order per set** (Thm-Exact's proof, step 2: "the driver sorts an antichain, so the order is unique"):
two lists of atoms that are permutations of each other, no code repeated, have the same `byLeftEnd`. -/
theorem byLeftEnd_eq_of_perm {as bs : List Atom} (hnd : (as.map Prod.fst).Nodup) (hp : as.Perm bs) :
    byLeftEnd as = byLeftEnd bs := by
  sorry

/-- **B3, C = F: `byLeftEnd` sorts an antichain** (Lem-Order (a), (b)): on labels pairwise not nested, with any counts,
`byLeftEnd` of their encodings is a permutation of them whose codes are strictly left-right sorted. -/
theorem byLeftEnd_enc (as : List (Labels.Label × ℕ))
    (has : as.Pairwise fun (a b : Labels.Label × ℕ) => ¬ Labels.AncOrSelf a.1 b.1 ∧ ¬ Labels.AncOrSelf b.1 a.1) :
    (byLeftEnd (as.map fun (a : Labels.Label × ℕ) => (Numbers.HeapCode.mk (Labels.enc a.1), a.2))).Perm
        (as.map fun (a : Labels.Label × ℕ) => (Numbers.HeapCode.mk (Labels.enc a.1), a.2)) ∧
      (byLeftEnd (as.map fun (a : Labels.Label × ℕ) => (Numbers.HeapCode.mk (Labels.enc a.1), a.2))).Pairwise
        fun (x y : Atom) => Labels.IsStrictLeftOf (Labels.dec x.1.val) (Labels.dec y.1.val) := by
  sorry

/-- **B8, C = F: the antichain test** (the oracle's: "a list sorted by byLeftEnd is an antichain exactly when no
element contains the next one"; Prop-Block (vi)): after `byLeftEnd`, `isAntichainSorted` holds exactly when the labels
are pairwise not nested (in particular distinct). -/
theorem isAntichainSorted_enc (as : List (Labels.Label × ℕ)) :
    isAntichainSorted
        ((byLeftEnd (as.map fun (a : Labels.Label × ℕ) => (Numbers.HeapCode.mk (Labels.enc a.1), a.2))).map
          Prod.fst) = true ↔
      as.Pairwise fun (a b : Labels.Label × ℕ) => ¬ Labels.AncOrSelf a.1 b.1 ∧ ¬ Labels.AncOrSelf b.1 a.1 := by
  sorry

/-- **B8, C = F: the walk's order test** (Dfn-Walk's atoms `a₁ ≺ ⋯ ≺ a_N`, an antichain in left-right order): on
encodings, `inOrder` holds exactly when the labels are strictly left-right sorted (Labels' `IsStrictLeftOf`,
pairwise). -/
theorem inOrder_enc (ls : List Labels.Label) :
    inOrder (ls.map fun (l : Labels.Label) => Numbers.HeapCode.mk (Labels.enc l)) = true ↔
      ls.Pairwise Labels.IsStrictLeftOf := by
  sorry

/-! ### The merge walk `W(δ)` (Dfn-Walk, Lem-CountWalk) -/

/-- **B6: no atom, no output** (Lem-Merge (ii): "An empty partition emits nothing"). -/
theorem walk_nil (cap δ : ℕ) : walk cap δ [] = Except.ok (WalkResult.mk [] []) := by
  sorry

/-- **B3, C = F: the merge walk `W(δ)`** (Dfn-Walk; MergeWalk's `walkD`, `raiseD` and `emittedD`). On atoms that are
labels with counts, whose count map is `c`, a walk that succeeds emits F's `walkD δ cap c` over the atoms' labels, in
order, each with its `mass` in `c`, and outputs each emitted subtree raised by F's `raiseD δ` within the emitted set,
each with its `mass` in `c`. -/
theorem walk_enc (cap δ : ℕ) (a0 : Labels.Label × ℕ) (as : List (Labels.Label × ℕ)) {c : CountMap.CountMap}
    (hc : c = ((a0 :: as).map fun (a : Labels.Label × ℕ) => Finsupp.single a.1 a.2).sum) {r : WalkResult}
    (h : walk cap δ ((a0 :: as).map fun (a : Labels.Label × ℕ) => (Numbers.HeapCode.mk (Labels.enc a.1), a.2)) =
      Except.ok r) :
    r.wEmitted = (MergeWalk.walkD δ cap c none a0.1 (as.map Prod.fst)).map
        (fun (e : Labels.Label) => (Numbers.HeapCode.mk (Labels.enc e), CountMap.mass c e)) ∧
      r.wOutputs = (MergeWalk.walkD δ cap c none a0.1 (as.map Prod.fst)).map
        (fun (e : Labels.Label) =>
          (Numbers.HeapCode.mk
              (Labels.enc (MergeWalk.raiseD δ (MergeWalk.emittedD δ cap c a0.1 (as.map Prod.fst)) e)),
            CountMap.mass c (MergeWalk.raiseD δ (MergeWalk.emittedD δ cap c a0.1 (as.map Prod.fst)) e))) := by
  sorry

/-- **B5: the walk's first refusal**: "an atom with count below 1" exactly when some atom has count `0` (Dfn-Walk's
counts are at least `1`). -/
theorem walk_error_count (cap δ : ℕ) (atoms : List Atom) :
    walk cap δ atoms = Except.error "an atom with count below 1" ↔ ∃ a ∈ atoms, a.2 < 1 := by
  sorry

/-- **B5: the walk's second refusal**: "an atom above the depth limit" exactly when every count is at least `1` and
some atom is shallower than `δ` (Dfn-Walk: `δ ≤ min_i |a_i|`). -/
theorem walk_error_depth (cap δ : ℕ) (atoms : List Atom) :
    walk cap δ atoms = Except.error "an atom above the depth limit" ↔
      (∀ a ∈ atoms, 1 ≤ a.2) ∧ ∃ a ∈ atoms, Numbers.codeDepth a.1 < δ := by
  sorry

/-- **B5: the walk's third refusal**: "the atoms are not an antichain in left-right order" exactly when the first two
tests pass and `inOrder` fails (by `inOrder_enc`, on encodings: the labels are not strictly left-right sorted). -/
theorem walk_error_order (cap δ : ℕ) (atoms : List Atom) :
    walk cap δ atoms = Except.error "the atoms are not an antichain in left-right order" ↔
      (∀ a ∈ atoms, 1 ≤ a.2) ∧ (∀ a ∈ atoms, δ ≤ Numbers.codeDepth a.1) ∧ inOrder (atoms.map Prod.fst) = false := by
  sorry

/-- **B5: the walk refuses only its input** (Lem-CountWalk (a) and (c): the emitted subtrees are disjoint and of depth
at least `δ`, so the raising finds its depth, `k = |e|` at the latest): on valid codes every refusal is one of the
three tests on the atoms, never "no raising for ...". -/
theorem walk_error_cases (cap δ : ℕ) {atoms : List Atom} (hv : ∀ a ∈ atoms, a.1.Valid) {msg : String}
    (h : walk cap δ atoms = Except.error msg) :
    msg = "an atom with count below 1" ∨ msg = "an atom above the depth limit" ∨
      msg = "the atoms are not an antichain in left-right order" := by
  sorry

/-- **B2 and B6: the walk's outputs are a sorted antichain** (Lem-CountWalk (a), (c); the oracle's law "outputs a
sorted antichain of depth >= delta holding their emitted counts"): on valid codes, a walk that succeeds outputs codes
that pass `isAntichainSorted`, in `byLeftEnd` order, each of depth at least `δ` and at or above its emitted subtree,
with its emitted subtree's count; the counts add up to the atoms'. -/
theorem walk_outputs_canonical (cap δ : ℕ) {atoms : List Atom} (hv : ∀ a ∈ atoms, a.1.Valid) {r : WalkResult}
    (h : walk cap δ atoms = Except.ok r) :
    isAntichainSorted (r.wOutputs.map Prod.fst) = true ∧ byLeftEnd r.wOutputs = r.wOutputs ∧
      (∀ o ∈ r.wOutputs, δ ≤ Numbers.codeDepth o.1) ∧
      (∀ oe ∈ List.zip r.wOutputs r.wEmitted, Numbers.isAncestorOrSelf oe.1.1 oe.2.1 = true) ∧
      r.wOutputs.map Prod.snd = r.wEmitted.map Prod.snd ∧
      (r.wOutputs.map Prod.snd).sum = (atoms.map Prod.snd).sum := by
  sorry

/-! ### The driver and the distributed merge (Lem-Merge (ii), Cor-Safe) -/

/-- **B5: the driver's refusal** (the sharp example after Cor-Safe, an unsafe depth limit): "the collected outputs are
not an antichain (an unsafe depth limit)" exactly when the collected codes, after `byLeftEnd`, fail
`isAntichainSorted` (by `isAntichainSorted_enc`, on encodings: exactly when they are not pairwise disjoint). -/
theorem driver_error_antichain (cap : ℕ) (collected : List Atom) :
    driver cap collected = Except.error "the collected outputs are not an antichain (an unsafe depth limit)" ↔
      isAntichainSorted ((byLeftEnd collected).map Prod.fst) = false := by
  sorry

/-- **B5: the driver refuses nothing else but a count `0`**: on valid codes its walk `W(0)` over a sorted antichain
never refuses the depth or the order. -/
theorem driver_error_cases (cap : ℕ) {collected : List Atom} (hv : ∀ a ∈ collected, a.1.Valid) {msg : String}
    (h : driver cap collected = Except.error msg) :
    msg = "the collected outputs are not an antichain (an unsafe depth limit)" ∨
      msg = "an atom with count below 1" := by
  sorry

/-- **B3, C = F: the driver** (Lem-Merge (ii): it "sorts them in left-right order, and runs `W(0)` on them"): on atoms
that are labels with counts, collected in any order, the driver is the walk `W(0)` over their strictly left-right
listing `bs`; by `walk_enc` at `δ = 0`, its outputs are F's `walkD 0` over `bs`'s labels, raised by `raiseD 0`. -/
theorem driver_enc (cap : ℕ) {as bs : List (Labels.Label × ℕ)} (hp : bs.Perm as)
    (hs : (bs.map Prod.fst).Pairwise Labels.IsStrictLeftOf) :
    driver cap (as.map fun (a : Labels.Label × ℕ) => (Numbers.HeapCode.mk (Labels.enc a.1), a.2)) =
      WalkResult.wOutputs <$>
        walk cap 0 (bs.map fun (a : Labels.Label × ℕ) => (Numbers.HeapCode.mk (Labels.enc a.1), a.2)) := by
  sorry

/-- **B5: the distributed merge's refusals**: on valid codes, `localThenDriver` refuses only as a local walk refuses
(`walk_error_cases`) or as the driver does (`driver_error_cases`). -/
theorem localThenDriver_error_cases (cap δ : ℕ) {parts : List (List Atom)} (hv : ∀ p ∈ parts, ∀ a ∈ p, a.1.Valid)
    {msg : String} (h : localThenDriver cap δ parts = Except.error msg) :
    msg = "an atom with count below 1" ∨ msg = "an atom above the depth limit" ∨
      msg = "the atoms are not an antichain in left-right order" ∨
      msg = "the collected outputs are not an antichain (an unsafe depth limit)" := by
  sorry

/-! ### The leaves of `s*` read off the counts (Lem-Threshold (ii)) -/

/-- **B2: `thresholdLeaves` returns a sorted antichain** (the leaves of one paving): on an antichain of valid codes, its
codes pass `isAntichainSorted`, and it is in `byLeftEnd` order. -/
theorem thresholdLeaves_canonical (cap : ℕ) {atoms : List Atom} (hv : ∀ a ∈ atoms, a.1.Valid)
    (ha : atoms.Pairwise fun (a b : Atom) =>
      Numbers.isAncestorOrSelf a.1 b.1 = false ∧ Numbers.isAncestorOrSelf b.1 a.1 = false) :
    isAntichainSorted ((thresholdLeaves cap atoms).map Prod.fst) = true ∧
      byLeftEnd (thresholdLeaves cap atoms) = thresholdLeaves cap atoms := by
  sorry

/-- **B3, C = F: the leaves of `s*` that hold points** (Lem-Threshold (ii), the answer Lem-Merge (i) names; the
oracle's "Under (G) every atom qualifies"). Let the labels `as` be an antichain covering the stored labels of `c`, each
holding between `1` and `cap` points, each atom carrying its count `#(a)`. Then `thresholdLeaves` holds
`(enc u, k)` exactly when `u` is a leaf of `s*` (ThresholdPaving's `IsLeaf`) holding a point and `k = #(u)`, and its
codes are strictly left-right sorted. -/
theorem thresholdLeaves_enc {cap : ℕ} {c : CountMap.CountMap} (as : List Labels.Label)
    (hanti : as.Pairwise fun (a b : Labels.Label) => ¬ Labels.AncOrSelf a b ∧ ¬ Labels.AncOrSelf b a)
    (hpos : ∀ a ∈ as, 0 < CountMap.mass c a) (hcap : ∀ a ∈ as, CountMap.mass c a ≤ cap)
    (hcov : ∀ l ∈ c.support, ∃ a ∈ as, Labels.AncOrSelf a l) :
    (∀ (u : Labels.Label) (k : ℕ),
        (Numbers.HeapCode.mk (Labels.enc u), k) ∈
            thresholdLeaves cap
              (as.map fun (a : Labels.Label) => (Numbers.HeapCode.mk (Labels.enc a), CountMap.mass c a)) ↔
          ThresholdPaving.IsLeaf cap c u ∧ 0 < CountMap.mass c u ∧ k = CountMap.mass c u) ∧
      (thresholdLeaves cap
          (as.map fun (a : Labels.Label) => (Numbers.HeapCode.mk (Labels.enc a), CountMap.mass c a))).Pairwise
        fun (x y : Atom) => Labels.IsStrictLeftOf (Labels.dec x.1.val) (Labels.dec y.1.val) := by
  sorry

/-! ### Lem-Merge (i) and (ii) -/

/-- **B6: Lem-Merge (i), one list** (F's `lem_merge` and `condG_of_atoms`). Let `c` be a count map at depth `D`, and let
the labels `as`, in strictly left-right order, each hold between `1` and `cap` points and together hold every stored
label, each atom carrying its count `#(a)` (`κ(a) = #(a)`). Then (G) holds; `W(0)` over the atoms returns
`thresholdLeaves` (by `thresholdLeaves_enc`, exactly the leaves of `s*` that hold points, each with its count); and so
does the driver over the same atoms listed in any order. -/
theorem lem_merge_i {D cap : ℕ} {c : CountMap.CountMap} (hc : CountMap.AtDepth D c) (as : List Labels.Label)
    (hsort : as.Pairwise Labels.IsStrictLeftOf)
    (hpos : ∀ a ∈ as, 0 < CountMap.mass c a) (hcap : ∀ a ∈ as, CountMap.mass c a ≤ cap)
    (hcov : ∀ l ∈ c.support, ∃ a ∈ as, Labels.AncOrSelf a l) {bs : List Labels.Label} (hbs : bs.Perm as) :
    ThresholdPaving.CondG D cap c ∧
      WalkResult.wOutputs <$>
          walk cap 0 (as.map fun (a : Labels.Label) => (Numbers.HeapCode.mk (Labels.enc a), CountMap.mass c a)) =
        Except.ok
          (thresholdLeaves cap
            (as.map fun (a : Labels.Label) => (Numbers.HeapCode.mk (Labels.enc a), CountMap.mass c a))) ∧
      driver cap (bs.map fun (a : Labels.Label) => (Numbers.HeapCode.mk (Labels.enc a), CountMap.mass c a)) =
        Except.ok
          (thresholdLeaves cap
            (as.map fun (a : Labels.Label) => (Numbers.HeapCode.mk (Labels.enc a), CountMap.mass c a))) := by
  sorry

/-- **B6: Lem-Merge (ii), distributed** (F's `lem_merge_book` (ii), `driver_atom_props`, `driver_atoms_cover` and
`driver_atoms_antichain`; Pipeline's `thm_exact_pipeline`). Assume (G) at `D`, and a depth limit `δ ≤ D` safe for the
partitioner `part` (Dfn-Safe: (Safe-1) is F's `SafeDepth`; (Safe-2), each partition `p` lists its stored labels
`xs p` in strictly left-right order), the `q` partitions holding every stored label, empty partitions included. Then
the local walks `W(δ)`, each over its partition's stored labels with their counts, followed by the driver's `W(0)`,
return what the driver returns on all the stored labels at once, whatever the grouping; and that is `thresholdLeaves`
(by `thresholdLeaves_enc`, the leaves of `s*` that hold points, with their counts). -/
theorem lem_merge_ii {D cap δ : ℕ} {c : CountMap.CountMap} (hc : CountMap.AtDepth D c)
    (hG : ThresholdPaving.CondG D cap c) (hδD : δ ≤ D) {part : Labels.Label → ℕ}
    (hsafe : MergeWalk.SafeDepth part δ c) (q : ℕ) (xs : ℕ → List Labels.Label)
    (hsort : ∀ p, (xs p).Pairwise Labels.IsStrictLeftOf)
    (hxs : ∀ (p : ℕ) (l : Labels.Label), l ∈ (MergeWalk.localCounts part p c).support ↔ l ∈ xs p)
    (hq : ∀ l ∈ c.support, part l < q) :
    localThenDriver cap δ ((List.range q).map fun (p : ℕ) =>
        (xs p).map fun (l : Labels.Label) => (Numbers.HeapCode.mk (Labels.enc l), c l)) =
      driver cap ((List.range q).flatMap fun (p : ℕ) =>
        (xs p).map fun (l : Labels.Label) => (Numbers.HeapCode.mk (Labels.enc l), c l)) ∧
    driver cap ((List.range q).flatMap fun (p : ℕ) =>
        (xs p).map fun (l : Labels.Label) => (Numbers.HeapCode.mk (Labels.enc l), c l)) =
      Except.ok (thresholdLeaves cap ((List.range q).flatMap fun (p : ℕ) =>
        (xs p).map fun (l : Labels.Label) => (Numbers.HeapCode.mk (Labels.enc l), c l))) := by
  sorry

end ProveDog.DecisionTheory.L1MDE.MergeRun
