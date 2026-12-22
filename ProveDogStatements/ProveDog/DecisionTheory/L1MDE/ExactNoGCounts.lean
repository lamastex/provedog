/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.ThmExact
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.MergeNoGDist
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.MergeNoG
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.MergeWalk
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Exact
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.OneDelta
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.RangeSafe
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Scan
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.CertifiedSearch
public import ProveDogDefs.ProveDog.RegularPaving.ThresholdPaving
public import ProveDogDefs.ProveDog.RegularPaving.CountMap
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Order.Defs.LinearOrder
public import Mathlib.Logic.Relation
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Empty
public import Mathlib.Data.Set.Basic

/-!
# Thm-Exact without (G), on the counts the records carry: the statements (the Statements layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.ExactNoGCounts. This is the `ProveDogStatements` layer: every theorem
of the proof module, with the SAME name and statement and a `sorry` body. The module has no definition, so it has no
Defs layer of its own: this file imports only the Defs layers of ThmExact (`distCount`, `seqCount`, `records`,
`driverCounts`), MergeNoGDist (`localWalk`), MergeNoG (`outFinset`, `internalOf`, `starSet`), MergeWalk (`walk`,
`SafeDepth`, `localCounts`, `raiseD`, `driverAtoms`, `mergeOutput`), Exact (`ReachIn`, `SEBStep`, `BackStep`,
`BackFrom`), OneDelta (`OnPath`), RangeSafe (`cutDepth`), Scan (`Sorted`), CertifiedSearch (`arc`), ThresholdPaving
(`CondG`, `IsLeaf`, `AncClosed`, `internalSet`, `leavesOf`), CountMap (`CountMap`, `AtDepth`, `mass`, `total`) and
Labels (`Label`, `AncOrSelf`, `IsStrictLeftOf`, `IsAncestorOf`), and Mathlib, never a proof module, and it is never
imported together with the proof module. It is its own Lake target, outside `lake check` (`sorryAx` is not a standard
axiom): comparator's challenge side, the proof module its solution side. Its Mathlib imports are the proof module's,
less the tactic file, so that each statement (`ℝ` with `|·|` and `max`, `Relation.ReflTransGen`, the iterate `f^[n]`,
`Finset.card`, `Finset.Nonempty`, the set-builder `{u | ...}`) elaborates with the same instances on both sides. The
`variable` line and the `open` lines are part of the statements and are kept.

Split from the module `ProveDog.ProveDog.DecisionTheory.L1MDE.ExactNoGCounts` of the v4.32 development (namespace
unchanged, `ProveDog.DecisionTheory.L1MDE.ExactNoGCounts`). No theorem sits in a Defs layer, so all seven are here.
Their text is that of the v4.32 development with one change of the same kind as ExactTheorem's: `thm_exact_full` names
CertifiedSearch's `arc` in full (twice), and that full name is now `ProveDog.DecisionTheory.L1MDE.CertifiedSearch.arc`
(the same definition, moved with its module). The namespaces opened move from ProveDog's v4.32 development modules
`L1MDE.Labels`, `L1MDE.CountMap`, `L1MDE.ThresholdPaving`, `L1MDE.MergeWalk` and `L1MDE.MergeNoG` to
`ProveDog.RegularPaving.Labels`, `ProveDog.RegularPaving.CountMap`, `ProveDog.RegularPaving.ThresholdPaving`,
`ProveDog.DecisionTheory.L1MDE.MergeWalk` and `ProveDog.DecisionTheory.L1MDE.MergeNoG`. The selective `open`s name only
definitions: Scan's `Sorted`, Exact's `ReachIn`, `SEBStep`, `BackStep` and `BackFrom`, OneDelta's `OnPath`, RangeSafe's
`cutDepth`, ThmExact's `distCount`, `seqCount`, `records` and `driverCounts`, and MergeNoGDist's `localWalk`, at their
new namespaces. The theorems the source also opened (ExactTheorem's `thm_exact_book`; ThmExact's
`distCount_eq_seqCount`, `walk_congr` and `mass_driverCounts_eq`; MergeNoGDist's `localWalk_props`, `lem_mergeNoG_iv`,
`driver_atom_props_noG`, `driver_atoms_cover_noG` and `driver_atom_mass_local`) live in proof modules, which this layer
never imports, and no statement names them. No statement uses ExactTheorem's definitions (`optOf`, `optListing`), so its
Defs layer is neither imported nor opened here.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.ExactNoGCounts

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.CountMap ProveDog.RegularPaving.ThresholdPaving
  ProveDog.DecisionTheory.L1MDE.MergeWalk ProveDog.DecisionTheory.L1MDE.MergeNoG
open ProveDog.DecisionTheory.L1MDE.Scan (Sorted)
open ProveDog.DecisionTheory.L1MDE.Exact (ReachIn SEBStep BackStep BackFrom)
open ProveDog.DecisionTheory.L1MDE.OneDelta (OnPath)
open ProveDog.DecisionTheory.L1MDE.RangeSafe (cutDepth)
open ProveDog.DecisionTheory.L1MDE.ThmExact (distCount seqCount records driverCounts)
open ProveDog.DecisionTheory.L1MDE.MergeNoGDist (localWalk)

variable {D cap : ℕ} {c : CountMap}

/-- **Every subtree the walk emits lies at or above one of its atoms** (the current subtree or a remaining atom): the
walk `W(0)` emits only atoms and extensions `join w x`, which lie above the atoms they join (Dfn-Walk; the step of
Lem-MergeNoG (i) that puts every output above an atom, used for the records' counts). -/
theorem walk_anc_atom (rest : List Label) :
    ∀ (e : Option Label) (w : Label), ∀ o ∈ walk cap c e w rest, ∃ x ∈ w :: rest, AncOrSelf o x := by
  sorry

/-- **The merge's raised outputs read only the counts of its atoms' ancestors** (ThmExact's `walk_congr`, carried to
MergeNoG's `outFinset`): two count maps that give every ancestor-or-self of a remaining atom the same count give the
same outputs, hence the same paving `internalOf`. -/
theorem outFinset_congr {c₁ c₂ : CountMap} (x0 : Label) (rest : List Label)
    (h : ∀ u, ∀ x ∈ rest, AncOrSelf u x → mass c₁ u = mass c₂ u) :
    outFinset cap c₁ x0 rest = outFinset cap c₂ x0 rest := by
  sorry

/-- **Lem-MergeNoG (i), the outputs as leaves holding points.** Over atoms in strictly left-right order, each holding a
point, together covering every stored label ((G) not assumed): every output of `W(0)` lies at or above an atom, and
the outputs are exactly the point-holding leaves of the paving whose internal nodes are their proper ancestors. -/
theorem outFinset_props (hc : AtDepth D c) (x0 : Label) (rest : List Label)
    (hsort : (x0 :: rest).Pairwise IsStrictLeftOf) (hposA : ∀ x ∈ x0 :: rest, 0 < mass c x)
    (hcovA : ∀ l ∈ c.support, ∃ x ∈ x0 :: rest, AncOrSelf x l) :
    (∀ r ∈ outFinset cap c x0 rest, ∃ x ∈ x0 :: rest, AncOrSelf r x) ∧
    ({u | u ∈ outFinset cap c x0 rest} : Set Label) =
      {u | u ∈ leavesOf (internalOf (outFinset cap c x0 rest)) ∧ 0 < mass c u} := by
  sorry

/-- **The records carry the global counts, without (G)** (Lem-Merge (i)'s local-equals-global step, which uses safety
alone; MergeNoGDist's `driver_atom_mass_local`). If each partition attaches to the raised version of an emitted subtree
the subtree's local count (`hcnt`), every driver record carries its atom's global count. -/
theorem noG_record_count {part : Label → ℕ} {δ : ℕ} {E : ℕ → Set Label}
    (hE : ∀ p, ∀ e ∈ E p, ∀ e' ∈ E p, e ≠ e' → ¬ AncOrSelf e e')
    (hlocD : ∀ p, ∀ e ∈ E p, 0 < mass (localCounts part p c) e ∧ δ ≤ e.length)
    (hcovL : ∀ p, ∀ l ∈ (localCounts part p c).support, ∃ e ∈ E p, AncOrSelf e l)
    (hsafe : SafeDepth part δ c) (cnt : Label → ℕ)
    (hcnt : ∀ p, ∀ e ∈ E p, cnt (raiseD δ (E p) e) = mass (localCounts part p c) e)
    {y : Label} (hy : y ∈ driverAtoms δ E) : cnt y = mass c y := by
  sorry

/-- **Lem-MergeNoG (iv) on the counts the records carry** (Thm-Exact (i) without (G), proof steps 2-3). Under a safe
`δ`, let each partition's emitted local subtrees meet Lem-MergeNoG (iv)'s hypotheses and carry their local counts
(`hcnt`), and let the driver list the raised outputs left to right. Then each record carries its atom's global count;
the driver's count map (`driverCounts`) gives every ancestor-or-self of an atom its global count; so the driver's walk
over the records' counts returns the raised outputs of the walk over the global counts (walk congruence on the atoms),
whose paving is `π*_D`; each output's count, as the driver computes it from the records, is its global count; and the
merged histogram's records are `π*_D`'s point-holding leaves with their counts. -/
theorem driver_noG_counts (hc : AtDepth D c) {part : Label → ℕ} {δ : ℕ} (hsafe : SafeDepth part δ c)
    {E : ℕ → Set Label} (hE : ∀ p, ∀ e ∈ E p, ∀ e' ∈ E p, e ≠ e' → ¬ AncOrSelf e e')
    (hloc : ∀ p, ∀ e ∈ E p, 0 < mass (localCounts part p c) e ∧ δ ≤ e.length ∧
      (mass (localCounts part p c) e ≤ cap ∨ e ∈ (localCounts part p c).support))
    (hcovL : ∀ p, ∀ l ∈ (localCounts part p c).support, ∃ e ∈ E p, AncOrSelf e l)
    (cnt : Label → ℕ) (hcnt : ∀ p, ∀ e ∈ E p, cnt (raiseD δ (E p) e) = mass (localCounts part p c) e)
    (y0 : Label) (ys : List Label) (hsort : (y0 :: ys).Pairwise IsStrictLeftOf)
    (hlist : ∀ y, y ∈ y0 :: ys ↔ y ∈ driverAtoms δ E) :
    (∀ y ∈ y0 :: ys, cnt y = mass c y) ∧
    (∀ u, ∀ x ∈ y0 :: ys, AncOrSelf u x → mass (driverCounts cnt (y0 :: ys)) u = mass c u) ∧
    outFinset cap (driverCounts cnt (y0 :: ys)) y0 ys = outFinset cap c y0 ys ∧
    internalOf (outFinset cap (driverCounts cnt (y0 :: ys)) y0 ys) = starSet D cap c ∧
    (∀ r ∈ outFinset cap (driverCounts cnt (y0 :: ys)) y0 ys,
      mass (driverCounts cnt (y0 :: ys)) r = mass c r) ∧
    ({u | u ∈ outFinset cap (driverCounts cnt (y0 :: ys)) y0 ys} : Set Label) =
      {u | u ∈ leavesOf (starSet D cap c) ∧ 0 < mass c u} ∧
    records (driverCounts cnt (y0 :: ys)) {u | u ∈ outFinset cap (driverCounts cnt (y0 :: ys)) y0 ys} =
      records c {u | u ∈ leavesOf (starSet D cap c) ∧ 0 < mass c u} := by
  sorry

/-- **Thm-Exact without (G), on the counts the records carry** (Thm-Exact (i)-(iv) without (G); proof steps 2-3: "P is
computed on the driver from the merged histogram's leaves and counts"). Fix the training sample (`c` at depth `D`),
`cap`, the validation records and the rounds. Let `δ ≤ D` be safe for `part`, let each partition list its stored labels
in left-right order, run `W(δ)` keeping an over-full stored label as an atom, and attach to each raised output its local
count (`hcnt`); let the validation records of each round be spread over any partitions with (C), (E), (S), (R). Then for
every left-right listing of the collected outputs: each record carries its atom's global count; (i) the driver's walk
over the records' counts returns the outputs of the walk over the global counts, its paving is `π*_D` (`s*` under (G)),
each output's count from the records is its global count, and the merged histogram's records are `π*_D`'s point-holding
leaves with their counts; (ii) every function of the histogram's records (the path `P`, every arc length along it) is
the sequential one; (iii) every function of the histogram's records and the counts (the scored states, the scores bit
for bit, the estimate, the report) is the sequential one; (iv) every statement about the sequential estimate holds for
the distributed one; (iii)-(iv) also for every function that reads the paving's tree as well. -/
theorem thm_exact_noG_records {R ι β : Type*} (hc : AtDepth D c)
    {part : Label → ℕ} {δ : ℕ} (hδD : δ ≤ D) (hsafe : SafeDepth part δ c)
    (xs : ℕ → List Label) (hxs : ∀ p, (xs p).Pairwise IsStrictLeftOf)
    (hlistp : ∀ p l, l ∈ (localCounts part p c).support ↔ l ∈ xs p)
    (cnt : Label → ℕ)
    (hcnt : ∀ p, ∀ e ∈ localWalk δ cap (localCounts part p c) (xs p),
      cnt (raiseD δ {o | o ∈ localWalk δ cap (localCounts part p c) (xs p)} e) = mass (localCounts part p c) e)
    (cells : R → List Label) (f : R → ι → Label → ℝ) (parts : R → List (List (Label × ℕ)))
    (recs : List (Label × ℕ))
    (hcs : ∀ Θ, (cells Θ).Pairwise IsStrictLeftOf)
    (hperm : ∀ Θ, (parts Θ).flatten.Perm recs)
    (hS : ∀ Θ, ∀ p ∈ parts Θ, Sorted (p.map (·.1)))
    (hR : ∀ Θ, ∀ r ∈ recs, ∀ x ∈ cells Θ, ¬ IsAncestorOf r.1 x)
    (search : Set (Label × ℕ) → (R → ι → ι → ℕ) → β) :
    ∀ (y0 : Label) (ys : List Label), (y0 :: ys).Pairwise IsStrictLeftOf →
      (∀ y, y ∈ y0 :: ys ↔ y ∈ driverAtoms δ (fun p => {o | o ∈ localWalk δ cap (localCounts part p c) (xs p)})) →
      -- each record carries its atom's global count
      (∀ y ∈ y0 :: ys, cnt y = mass c y) ∧
      -- (i) the driver's walk over the records' counts is the walk over the global counts
      outFinset cap (driverCounts cnt (y0 :: ys)) y0 ys = outFinset cap c y0 ys ∧
      -- (i) `π*_D`, which is `s*` under (G), with `s*`'s records
      internalOf (outFinset cap (driverCounts cnt (y0 :: ys)) y0 ys) = starSet D cap c ∧
      (CondG D cap c → starSet D cap c = internalSet cap c D ∧
        records c {u | u ∈ leavesOf (starSet D cap c) ∧ 0 < mass c u} =
          records c {u | IsLeaf cap c u ∧ 0 < mass c u}) ∧
      -- (i) each output's count, as the driver computes it from the records, is its global count
      (∀ r ∈ outFinset cap (driverCounts cnt (y0 :: ys)) y0 ys,
        mass (driverCounts cnt (y0 :: ys)) r = mass c r) ∧
      -- (i) the stored leaves are `π*_D`'s point-holding leaves, and the records are those leaves with their counts
      ({u | u ∈ outFinset cap (driverCounts cnt (y0 :: ys)) y0 ys} : Set Label) =
        {u | u ∈ leavesOf (starSet D cap c) ∧ 0 < mass c u} ∧
      records (driverCounts cnt (y0 :: ys)) {u | u ∈ outFinset cap (driverCounts cnt (y0 :: ys)) y0 ys} =
        records c {u | u ∈ leavesOf (starSet D cap c) ∧ 0 < mass c u} ∧
      -- (ii) the path and its arc lengths: every function of the histogram's records
      (∀ (γ : Type) (F : Set (Label × ℕ) → γ),
        F (records (driverCounts cnt (y0 :: ys)) {u | u ∈ outFinset cap (driverCounts cnt (y0 :: ys)) y0 ys}) =
          F (records c {u | u ∈ leavesOf (starSet D cap c) ∧ 0 < mass c u})) ∧
      -- (iii) the scored states, their counts and scores, the estimate and the report
      search (records (driverCounts cnt (y0 :: ys)) {u | u ∈ outFinset cap (driverCounts cnt (y0 :: ys)) y0 ys})
          (distCount cells f parts) =
        search (records c {u | u ∈ leavesOf (starSet D cap c) ∧ 0 < mass c u}) (seqCount cells f recs) ∧
      -- (iv) every statement about the sequential estimate
      (∀ Q : β → Prop,
        Q (search (records c {u | u ∈ leavesOf (starSet D cap c) ∧ 0 < mass c u}) (seqCount cells f recs)) →
          Q (search (records (driverCounts cnt (y0 :: ys))
            {u | u ∈ outFinset cap (driverCounts cnt (y0 :: ys)) y0 ys}) (distCount cells f parts))) ∧
      -- (iii)-(iv) for every function that also reads the paving's tree
      ∀ searchT : Finset Label → Set (Label × ℕ) → (R → ι → ι → ℕ) → β,
        searchT (internalOf (outFinset cap (driverCounts cnt (y0 :: ys)) y0 ys))
            (records (driverCounts cnt (y0 :: ys)) {u | u ∈ outFinset cap (driverCounts cnt (y0 :: ys)) y0 ys})
            (distCount cells f parts) =
          searchT (starSet D cap c) (records c {u | u ∈ leavesOf (starSet D cap c) ∧ 0 < mass c u})
            (seqCount cells f recs) ∧
        ∀ Q : β → Prop,
          Q (searchT (starSet D cap c) (records c {u | u ∈ leavesOf (starSet D cap c) ∧ 0 < mass c u})
            (seqCount cells f recs)) →
          Q (searchT (internalOf (outFinset cap (driverCounts cnt (y0 :: ys)) y0 ys))
            (records (driverCounts cnt (y0 :: ys)) {u | u ∈ outFinset cap (driverCounts cnt (y0 :: ys)) y0 ys})
            (distCount cells f parts)) := by
  sorry

/-- **Thm-Exact, as written, under (G) and without it** (the composite of the two cases). The same hypotheses as
ExactTheorem's `thm_exact_book` and `thm_exact_noG_records` (they coincide): the first conjunct is `thm_exact_book`'s
conclusion verbatim (the hypothesis on `δ`, (X3)'s sort, the counts, (i)-(iv) under (G), (i) without (G)); the second is
`thm_exact_noG_records`' conclusion verbatim ((i)-(iv) without (G) on the counts the records carry). Proved by pairing
the two. -/
theorem thm_exact_full {R ι β : Type*} (hc : AtDepth D c)
    {part : Label → ℕ} {δ : ℕ} (hδD : δ ≤ D) (hsafe : SafeDepth part δ c)
    (xs : ℕ → List Label) (hxs : ∀ p, (xs p).Pairwise IsStrictLeftOf)
    (hlistp : ∀ p l, l ∈ (localCounts part p c).support ↔ l ∈ xs p)
    (cnt : Label → ℕ)
    (hcnt : ∀ p, ∀ e ∈ localWalk δ cap (localCounts part p c) (xs p),
      cnt (raiseD δ {o | o ∈ localWalk δ cap (localCounts part p c) (xs p)} e) = mass (localCounts part p c) e)
    (cells : R → List Label) (f : R → ι → Label → ℝ) (parts : R → List (List (Label × ℕ)))
    (recs : List (Label × ℕ))
    (hcs : ∀ Θ, (cells Θ).Pairwise IsStrictLeftOf)
    (hperm : ∀ Θ, (parts Θ).flatten.Perm recs)
    (hS : ∀ Θ, ∀ p ∈ parts Θ, Sorted (p.map (·.1)))
    (hR : ∀ Θ, ∀ r ∈ recs, ∀ x ∈ cells Θ, ¬ IsAncestorOf r.1 x)
    (search : Set (Label × ℕ) → (R → ι → ι → ℕ) → β) :
    -- `thm_exact_book`'s conclusion
    ((∀ (part' : Label → ℕ) (ls : List Label), ls.Pairwise IsStrictLeftOf → (∀ l, l ∈ c.support ↔ l ∈ ls) →
      SafeDepth part' (cutDepth part' ls) c ∧ cutDepth part' ls ≤ D) ∧
    (c.support.Nonempty → ∃ (y0 : Label) (ys : List Label), (y0 :: ys).Pairwise IsStrictLeftOf ∧
      ∀ y, y ∈ y0 :: ys ↔ y ∈ driverAtoms δ (fun p => {o | o ∈ localWalk δ cap (localCounts part p c) (xs p)})) ∧
    distCount cells f parts = seqCount cells f recs ∧
    (∀ parts₂ : R → List (List (Label × ℕ)), (∀ Θ, (parts₂ Θ).flatten.Perm recs) →
      (∀ Θ, ∀ p ∈ parts₂ Θ, Sorted (p.map (·.1))) →
      ∀ searchC : (R → ι → ι → ℕ) → β, searchC (distCount cells f parts) = searchC (distCount cells f parts₂)) ∧
    (Sorted (recs.map (·.1)) → ∀ searchC : (R → ι → ι → ℕ) → β,
      searchC (distCount cells f parts) = searchC (distCount cells f fun _ => [recs])) ∧
    (CondG D cap c →
      (1 ≤ cap → D * (total c / (cap + 1)) < 1 + (D * total c + cap - 1) / cap) ∧
      (∀ mbar : ℕ, D * (total c / (cap + 1)) < mbar →
        (∀ S : Finset Label, BackFrom (internalSet cap c D) c S →
            (AncClosed (· ∈ S) ∧ S ⊆ internalSet cap c D ∧
              ∀ w ∈ internalSet cap c D, w ∉ S → ∀ v ∈ S, mass c w ≤ mass c v) ∧
            ReachIn D cap mbar c S.card S ∧
            Relation.ReflTransGen (SEBStep D cap mbar c) S (internalSet cap c D)) ∧
          (¬ ∃ S', SEBStep D cap mbar c (internalSet cap c D) S') ∧
          (∀ next : Finset Label → Finset Label,
            (∀ S, BackFrom (internalSet cap c D) c S → S.Nonempty → BackStep c S (next S)) → next ∅ = ∅ →
              (∀ k : ℕ, BackFrom (internalSet cap c D) c (next^[k] (internalSet cap c D))) ∧
              ∀ start : ℕ → Finset Label, start 0 = internalSet cap c D →
                (∀ r, ∃ i ≤ r, ∃ j, start (r + 1) = next^[j] (start i)) →
                  ∀ r j, OnPath next (internalSet cap c D) (next^[j] (start r)) ∧
                    BackFrom (internalSet cap c D) c (next^[j] (start r)))) ∧
      ∀ (y0 : Label) (ys : List Label), (y0 :: ys).Pairwise IsStrictLeftOf →
        (∀ y, y ∈ y0 :: ys ↔ y ∈ driverAtoms δ (fun p => {o | o ∈ localWalk δ cap (localCounts part p c) (xs p)})) →
        mergeOutput cap (driverCounts cnt (y0 :: ys)) y0 ys = {u | IsLeaf cap c u ∧ 0 < mass c u} ∧
        records (driverCounts cnt (y0 :: ys)) (mergeOutput cap (driverCounts cnt (y0 :: ys)) y0 ys) =
          records c {u | IsLeaf cap c u ∧ 0 < mass c u} ∧
        (∀ mbar : ℕ, D * (total c / (cap + 1)) < mbar →
          (∃ (k : ℕ) (S : Finset Label), ReachIn D cap mbar c k S ∧ ¬ ∃ S', SEBStep D cap mbar c S S') ∧
          ∀ (k : ℕ) (S : Finset Label), ReachIn D cap mbar c k S → k ≤ (internalSet cap c D).card ∧
            ((¬ ∃ S', SEBStep D cap mbar c S S') → S = internalSet cap c D ∧
              mergeOutput cap (driverCounts cnt (y0 :: ys)) y0 ys = {u | u ∈ leavesOf S ∧ 0 < mass c u} ∧
              records (driverCounts cnt (y0 :: ys)) (mergeOutput cap (driverCounts cnt (y0 :: ys)) y0 ys) =
                records c {u | u ∈ leavesOf S ∧ 0 < mass c u})) ∧
        (∀ (γ : Type) (F : Set (Label × ℕ) → γ),
          F (records (driverCounts cnt (y0 :: ys)) (mergeOutput cap (driverCounts cnt (y0 :: ys)) y0 ys)) =
            F (records c {u | IsLeaf cap c u ∧ 0 < mass c u})) ∧
        search (records (driverCounts cnt (y0 :: ys)) (mergeOutput cap (driverCounts cnt (y0 :: ys)) y0 ys))
            (distCount cells f parts) =
          search (records c {u | IsLeaf cap c u ∧ 0 < mass c u}) (seqCount cells f recs) ∧
        (∀ Q : β → Prop, Q (search (records c {u | IsLeaf cap c u ∧ 0 < mass c u}) (seqCount cells f recs)) →
          Q (search (records (driverCounts cnt (y0 :: ys)) (mergeOutput cap (driverCounts cnt (y0 :: ys)) y0 ys))
            (distCount cells f parts))) ∧
        ∀ (errOf : β → ℝ) (err d score : ℕ → ℝ), (∀ i, |err i - err (i + 1)| ≤ d i) → (∀ t, 0 ≤ err t) →
          ∀ (ξ ε0 Δbar : ℝ), 0 ≤ ξ → 0 ≤ ε0 → ∀ (Lp : ℕ) (U : Finset ℕ), 0 ∈ U → Lp ∈ U →
            (∀ s ∈ U, 2 * (score s - Δbar) ≤ err s) →
            (∀ s ∈ U, ∀ s' ∈ U, s < s' → (∀ u ∈ U, ¬ (s < u ∧ u < s')) → (∃ t, s < t ∧ t < s') →
              ProveDog.DecisionTheory.L1MDE.CertifiedSearch.arc d s s' / 2 ≤
                max (ξ * (score s + score s' - 2 * Δbar -
                  ProveDog.DecisionTheory.L1MDE.CertifiedSearch.arc d s s' / 2)) ε0) →
            (∀ s ∈ U, errOf (search (records c {u | IsLeaf cap c u ∧ 0 < mass c u}) (seqCount cells f recs)) ≤
              3 * err s + 4 * Δbar) →
            ∀ t ≤ Lp, errOf (search (records (driverCounts cnt (y0 :: ys))
                (mergeOutput cap (driverCounts cnt (y0 :: ys)) y0 ys)) (distCount cells f parts)) ≤
              3 * (1 + ξ) * err t + 3 * ε0 + 4 * Δbar) ∧
    (∀ (y0 : Label) (ys : List Label), (y0 :: ys).Pairwise IsStrictLeftOf →
      (∀ y, y ∈ y0 :: ys ↔ y ∈ driverAtoms δ (fun p => {o | o ∈ localWalk δ cap (localCounts part p c) (xs p)})) →
      internalOf (outFinset cap c y0 ys) = starSet D cap c ∧
      (CondG D cap c → starSet D cap c = internalSet cap c D) ∧
      (∀ (γ : Type) (F : Finset Label → γ), F (internalOf (outFinset cap c y0 ys)) = F (starSet D cap c)) ∧
      ∀ searchN : Finset Label → (R → ι → ι → ℕ) → β,
        searchN (internalOf (outFinset cap c y0 ys)) (distCount cells f parts) =
            searchN (starSet D cap c) (seqCount cells f recs) ∧
          ∀ Q : β → Prop, Q (searchN (starSet D cap c) (seqCount cells f recs)) →
            Q (searchN (internalOf (outFinset cap c y0 ys)) (distCount cells f parts)))) ∧
    -- `thm_exact_noG_records`' conclusion
    (∀ (y0 : Label) (ys : List Label), (y0 :: ys).Pairwise IsStrictLeftOf →
      (∀ y, y ∈ y0 :: ys ↔ y ∈ driverAtoms δ (fun p => {o | o ∈ localWalk δ cap (localCounts part p c) (xs p)})) →
      (∀ y ∈ y0 :: ys, cnt y = mass c y) ∧
      outFinset cap (driverCounts cnt (y0 :: ys)) y0 ys = outFinset cap c y0 ys ∧
      internalOf (outFinset cap (driverCounts cnt (y0 :: ys)) y0 ys) = starSet D cap c ∧
      (CondG D cap c → starSet D cap c = internalSet cap c D ∧
        records c {u | u ∈ leavesOf (starSet D cap c) ∧ 0 < mass c u} =
          records c {u | IsLeaf cap c u ∧ 0 < mass c u}) ∧
      (∀ r ∈ outFinset cap (driverCounts cnt (y0 :: ys)) y0 ys,
        mass (driverCounts cnt (y0 :: ys)) r = mass c r) ∧
      ({u | u ∈ outFinset cap (driverCounts cnt (y0 :: ys)) y0 ys} : Set Label) =
        {u | u ∈ leavesOf (starSet D cap c) ∧ 0 < mass c u} ∧
      records (driverCounts cnt (y0 :: ys)) {u | u ∈ outFinset cap (driverCounts cnt (y0 :: ys)) y0 ys} =
        records c {u | u ∈ leavesOf (starSet D cap c) ∧ 0 < mass c u} ∧
      (∀ (γ : Type) (F : Set (Label × ℕ) → γ),
        F (records (driverCounts cnt (y0 :: ys)) {u | u ∈ outFinset cap (driverCounts cnt (y0 :: ys)) y0 ys}) =
          F (records c {u | u ∈ leavesOf (starSet D cap c) ∧ 0 < mass c u})) ∧
      search (records (driverCounts cnt (y0 :: ys)) {u | u ∈ outFinset cap (driverCounts cnt (y0 :: ys)) y0 ys})
          (distCount cells f parts) =
        search (records c {u | u ∈ leavesOf (starSet D cap c) ∧ 0 < mass c u}) (seqCount cells f recs) ∧
      (∀ Q : β → Prop,
        Q (search (records c {u | u ∈ leavesOf (starSet D cap c) ∧ 0 < mass c u}) (seqCount cells f recs)) →
          Q (search (records (driverCounts cnt (y0 :: ys))
            {u | u ∈ outFinset cap (driverCounts cnt (y0 :: ys)) y0 ys}) (distCount cells f parts))) ∧
      ∀ searchT : Finset Label → Set (Label × ℕ) → (R → ι → ι → ℕ) → β,
        searchT (internalOf (outFinset cap (driverCounts cnt (y0 :: ys)) y0 ys))
            (records (driverCounts cnt (y0 :: ys)) {u | u ∈ outFinset cap (driverCounts cnt (y0 :: ys)) y0 ys})
            (distCount cells f parts) =
          searchT (starSet D cap c) (records c {u | u ∈ leavesOf (starSet D cap c) ∧ 0 < mass c u})
            (seqCount cells f recs) ∧
        ∀ Q : β → Prop,
          Q (searchT (starSet D cap c) (records c {u | u ∈ leavesOf (starSet D cap c) ∧ 0 < mass c u})
            (seqCount cells f recs)) →
          Q (searchT (internalOf (outFinset cap (driverCounts cnt (y0 :: ys)) y0 ys))
            (records (driverCounts cnt (y0 :: ys)) {u | u ∈ outFinset cap (driverCounts cnt (y0 :: ys)) y0 ys})
            (distCount cells f parts))) := by
  sorry

end ProveDog.DecisionTheory.L1MDE.ExactNoGCounts
