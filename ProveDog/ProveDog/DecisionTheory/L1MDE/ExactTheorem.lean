/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.ExactTheorem
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.ThmExact
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.RangeSafe
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Pipeline
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Exact
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.MergeNoGDist
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.MergeNoG
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.MergeWalk
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.OneDelta
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Scan
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.CertifiedSearch
public import ProveDogDefs.ProveDog.RegularPaving.ThresholdPaving
public import ProveDogDefs.ProveDog.RegularPaving.CountMap
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import ProveDog.ProveDog.DecisionTheory.L1MDE.ThmExact
public import ProveDog.ProveDog.DecisionTheory.L1MDE.RangeSafe
public import ProveDog.ProveDog.DecisionTheory.L1MDE.Pipeline
public import ProveDog.ProveDog.DecisionTheory.L1MDE.Exact
public import ProveDog.ProveDog.DecisionTheory.L1MDE.Backtrack
public import ProveDog.ProveDog.DecisionTheory.L1MDE.MergeNoGDist
public import ProveDog.ProveDog.DecisionTheory.L1MDE.MergeNoGLemma
public import ProveDog.ProveDog.DecisionTheory.L1MDE.MergeNoG
public import ProveDog.ProveDog.RegularPaving.ThresholdPaving
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Order.Defs.LinearOrder
public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Logic.Relation
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Empty
public import Mathlib.Data.Set.Basic

/-!
# Thm-Exact, as written (exactness under distribution): the proofs (the proof layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.ExactTheorem. Of the three layers (definitions, statements, proofs), this is the proof layer. The definitions
(`optOf`, `optListing`) live in the Defs layer, `ProveDogDefs.ProveDog.DecisionTheory.L1MDE.ExactTheorem`, and each
theorem below (`listing_G`, `thm_exact_book`) is stated, with the same name, the same statement and an unproved body, in
the Statements layer, `ProveDogStatements.ProveDog.DecisionTheory.L1MDE.ExactTheorem`, which this module never imports.
It imports the Defs layers the Statements layer imports (this module's, for `optOf` and `optListing`; ThmExact's,
RangeSafe's, Pipeline's, Exact's, MergeNoGDist's, MergeNoG's, MergeWalk's, OneDelta's, Scan's, CertifiedSearch's,
ThresholdPaving's, CountMap's and Labels'); the proof modules of ThmExact (for its frozen `distCount_eq_seqCount`,
`thm_exact_regroup`, `thm_exact_one_partition`, `thm_exact_records_mbar` and `thm_exact_certified`), RangeSafe
(`safe_cutDepth`, `cutDepth_le_of_atDepth`), Pipeline (`mbar_bound`), Exact (`lem_seb`), Backtrack (`lem_backtrack`;
Backtrack has no Defs layer), MergeNoGDist (`lem_mergeNoG_iv_walks`), MergeNoGLemma (`exists_sorted_listing`;
MergeNoGLemma has no Defs layer), MergeNoG (`starSet_eq_of_condG`) and ThresholdPaving (`mem_leafSet`, `isLeafD_iff`),
all cited, never re-proved; and exactly the Mathlib files of the Statements layer (for `ℝ` with `|·|` and `max`,
`Relation.ReflTransGen`, the iterate `f^[n]`, `Finset.card`, `Finset.Nonempty` and `Set`; no tactic file: every tactic
used here is Lean core's).

THE PORT. This is the proof layer ported from ProveDog's v4.32 development module
`ProveDog/ProveDog/DecisionTheory/L1MDE/ExactTheorem.lean` (namespace `ProveDog.DecisionTheory.L1MDE.ExactTheorem`,
unchanged), with `IasCert.L1MDE.Labels`, `IasCert.L1MDE.CountMap` and `IasCert.L1MDE.ThresholdPaving` read as the
release's `ProveDog.RegularPaving.Labels`, `ProveDog.RegularPaving.CountMap` and
`ProveDog.RegularPaving.ThresholdPaving`; `IasCert.L1MDE.MergeWalk`, `IasCert.L1MDE.MergeNoG`, `IasCert.L1MDE.Exact`,
`IasCert.L1MDE.Pipeline`, `IasCert.L1MDE.Backtrack`, `IasCert.L1MDE.OneDelta`, `IasCert.L1MDE.Scan` and
`IasCert.L1MDE.CertifiedSearch` as `ProveDog.DecisionTheory.L1MDE.<M>`; and `ProveDog.L1MDE.ThmExact` and
`ProveDog.L1MDE.RangeSafe` as `ProveDog.DecisionTheory.L1MDE.ThmExact` and `ProveDog.DecisionTheory.L1MDE.RangeSafe`
(MergeNoGDist and MergeNoGLemma keep their namespaces). ThmExact's proof module is ported in parallel and is cited by
its frozen Statements names only. The statements are unchanged, and the proofs are still the source's. Every hypothesis
is the statement's own. Where a proof departs from the source's:
- The definitions `optOf` and `optListing` are the Defs layer's.
- The opens are the Statements layer's, which name definitions only, so the theorems the source also opened (Pipeline's
  `mbar_bound`; Backtrack's `lem_backtrack`; ThmExact's `distCount_eq_seqCount`, `thm_exact_regroup`,
  `thm_exact_one_partition`, `thm_exact_records_mbar`, `thm_exact_certified`; RangeSafe's `safe_cutDepth`,
  `cutDepth_le_of_atDepth`; MergeNoGDist's `lem_mergeNoG_iv_walks`; MergeNoGLemma's `exists_sorted_listing`) are named
  in full. Exact's `lem_seb` and `BackFrom.start`, MergeNoG's `starSet_eq_of_condG` and ThresholdPaving's `mem_leafSet`
  and `isLeafD_iff` are reached, as in the source, through the namespaces the Statements layer opens whole.
- Order lemmas: `le_rfl` (`thm_exact_book`, `hm0`) becomes `Nat.le_refl _`.
- `thm_exact_book` states the pointwise step of its leaf-set equation (`hleafS`) as a `have` (`key`) before the set
  equation.
- `first` keeps the source's step first and a direct proof after it, each closing its goal on its own, in:
  `listing_G` (`hgen`: the source's whole proof, `unfold localEmitted`, `rw [hL]`, `cases`, against a proof by `cases`
  that states the two values of `localEmitted` as `have`s, each by `simp only [localEmitted, hL, optOf]` against
  `unfold localEmitted` with `rw [hL]` and `all_goals rfl`, closing the empty one by `Set.ext`; inside the source's
  proof, the empty walk's `simp [localWalk]` against a two-way proof, `False.elim` (membership in `∅` is `False` by
  definition) one way and a type ascription to `o ∈ []` with `cases` the other; the empty listing's `simp at hmem`
  against `cases hmem`; the three `simp [optOf] at h'` against a type ascription of `h'` to an equation of `Option`
  constructors closed by `cases`; the driver's sort, `rw [hEm]` against `hEm ▸`) and `thm_exact_book` (`hm0`:
  `Nat.lt_succ_of_le` against `Nat.lt_succ_self` against `omega`; `key`: `rw [mem_leafSet hc, isLeafD_iff hc hG]`
  against the two-way term through the same two theorems; `hleafS`: `ext` against `Set.ext` against `funext` with
  `propext`; `hlistE`, `hcntE`, the transfer of every predicate `Q` and Thm-Certified's oracle hypothesis: `rw` against
  `▸`; `hs`, without (G): `rw [hpi, hcount]` against a `congrArg` chain joined by `.trans`).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.ExactTheorem

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.CountMap ProveDog.RegularPaving.ThresholdPaving
  ProveDog.DecisionTheory.L1MDE.MergeWalk ProveDog.DecisionTheory.L1MDE.MergeNoG ProveDog.DecisionTheory.L1MDE.Exact
open ProveDog.DecisionTheory.L1MDE.Pipeline (localEmitted)
open ProveDog.DecisionTheory.L1MDE.OneDelta (OnPath)
open ProveDog.DecisionTheory.L1MDE.Scan (Sorted)
open ProveDog.DecisionTheory.L1MDE.ThmExact (distCount seqCount records driverCounts)
open ProveDog.DecisionTheory.L1MDE.RangeSafe (cutDepth)
open ProveDog.DecisionTheory.L1MDE.MergeNoGDist (localWalk)

variable {D cap : ℕ} {c : CountMap}

/-- **The driver's listing under (G)** (Thm-Exact (i), the merge half; (X3): "the driver runs `W(0)` on the sorted union
of the partitions' outputs"). With partition `p`'s stored labels listed in left-right order (`xs p`), the `Option`
listing `optListing xs` meets Pipeline's hypotheses `hnone`, `hsome`; Pipeline's local walks over it are MergeNoGDist's
`localWalk` over `xs` (the same walk `walkD ... none`, nothing for an empty partition); so, with at least one stored
label, the collected outputs admit a strictly left-right listing (MergeNoGLemma's `exists_sorted_listing`): the listing
hypothesis of ThmExact's `thm_exact_records_mbar`. -/
theorem listing_G (hc : AtDepth D c) {part : Label → ℕ} {δ : ℕ} (hδD : δ ≤ D) (hsafe : SafeDepth part δ c)
    (xs : ℕ → List Label) (hxs : ∀ p, (xs p).Pairwise IsStrictLeftOf)
    (hlistp : ∀ p l, l ∈ (localCounts part p c).support ↔ l ∈ xs p) :
    (∀ p, optListing xs p = none → ∀ l, l ∉ (localCounts part p c).support) ∧
    (∀ p x0 rest, optListing xs p = some (x0, rest) →
      (x0 :: rest).Pairwise IsStrictLeftOf ∧ ∀ l, l ∈ (localCounts part p c).support ↔ l ∈ x0 :: rest) ∧
    localEmitted δ cap part c (optListing xs) =
      (fun p => {o | o ∈ localWalk δ cap (localCounts part p c) (xs p)}) ∧
    (c.support.Nonempty → ∃ (y0 : Label) (ys : List Label), (y0 :: ys).Pairwise IsStrictLeftOf ∧
      ∀ y, y ∈ y0 :: ys ↔ y ∈ driverAtoms δ (localEmitted δ cap part c (optListing xs))) := by
  -- the same walk: Pipeline's `localEmitted` over the `Option` listing is MergeNoGDist's `localWalk`
  have hgen : ∀ (p : ℕ) (l : List Label), optListing xs p = optOf l →
      localEmitted δ cap part c (optListing xs) p = {o | o ∈ localWalk δ cap (localCounts part p c) l} := by
    intro p l hL
    first
    | (unfold localEmitted
       rw [hL]
       cases l with
       | nil =>
         show (∅ : Set Label) = {o | o ∈ localWalk δ cap (localCounts part p c) []}
         ext o
         first
         | (simp [localWalk]; done)
         | (constructor
            · intro h
              exact False.elim h
            · intro h
              have h' : o ∈ ([] : List Label) := h
              cases h')
       | cons x0 rest => rfl)
    | (cases l with
       | nil =>
         have hE : localEmitted δ cap part c (optListing xs) p = ∅ := by
           first
           | (simp only [localEmitted, hL, optOf]; done)
           | (unfold localEmitted
              rw [hL]
              all_goals rfl)
         rw [hE]
         apply Set.ext
         intro o
         constructor
         · intro h
           exact False.elim h
         · intro h
           have h' : o ∈ ([] : List Label) := h
           cases h'
       | cons x0 rest =>
         have hE : localEmitted δ cap part c (optListing xs) p =
             emittedD δ cap (localCounts part p c) x0 rest := by
           first
           | (simp only [localEmitted, hL, optOf]; done)
           | (unfold localEmitted
              rw [hL]
              all_goals rfl)
         rw [hE]
         all_goals rfl)
  have hEmp : ∀ p, localEmitted δ cap part c (optListing xs) p =
      {o | o ∈ localWalk δ cap (localCounts part p c) (xs p)} := fun p => hgen p (xs p) rfl
  have hEm : localEmitted δ cap part c (optListing xs) =
      (fun p => {o | o ∈ localWalk δ cap (localCounts part p c) (xs p)}) := funext hEmp
  refine ⟨fun p h l hl => ?_, fun p x0 rest h => ?_, hEm, fun hne => ?_⟩
  · -- an empty listing: the partition holds no stored label
    cases hx : xs p with
    | nil =>
      have hmem := (hlistp p l).1 hl
      rw [hx] at hmem
      first
      | (simp at hmem; done)
      | cases hmem
    | cons a t =>
      have h' : optOf (xs p) = none := h
      rw [hx] at h'
      first
      | (simp [optOf] at h'; done)
      | (have h'' : some (a, t) = (none : Option (Label × List Label)) := h'
         cases h'')
  · -- a nonempty listing: the partition's stored labels, in left-right order
    cases hx : xs p with
    | nil =>
      have h' : optOf (xs p) = some (x0, rest) := h
      rw [hx] at h'
      first
      | (simp [optOf] at h'; done)
      | (have h'' : (none : Option (Label × List Label)) = some (x0, rest) := h'
         cases h'')
    | cons a t =>
      have h' : optOf (xs p) = some (x0, rest) := h
      have h1 := hxs p
      have h2 := hlistp p
      rw [hx] at h' h1 h2
      first
      | (simp [optOf] at h'
         obtain ⟨rfl, rfl⟩ := h'
         exact ⟨h1, h2⟩)
      | (have h'' : some (a, t) = some (x0, rest) := h'
         cases h''
         exact ⟨h1, h2⟩)
  · -- the driver's sort (MergeNoGLemma's `exists_sorted_listing`), carried to Pipeline's form
    first
    | (rw [hEm]
       exact ProveDog.DecisionTheory.L1MDE.MergeNoGLemma.exists_sorted_listing (cap := cap) hc hδD hsafe xs hxs
         hlistp hne)
    | exact hEm ▸ ProveDog.DecisionTheory.L1MDE.MergeNoGLemma.exists_sorted_listing (cap := cap) hc hδD hsafe xs
        hxs hlistp hne

/-- **Thm-Exact, as written** (exactness under distribution). Fix the training sample (`c` at depth `D`), `cap`, the
validation records and the rounds. Let `δ ≤ D` be safe for `part` (range partitioning's `δ = 1 + max_i |c_i|` is safe
and at most `D`), let each partition list its stored labels in left-right order (any number of partitions, any
grouping), carry its local counts on its records, and let the validation records of each round be spread over any
partitions with (C), (E), (S), (R). Then (X3)'s sort exists, and:
(iii) every round and every pair has the same validation count, for every grouping;
under (G), for every left-right listing of the collected outputs,
(i) the merged histogram is `s*` with its stored leaves and their counts, and the terminal state of every run of
SEBTreeMC with leaf cap `mbar > D floor(n'/(cap+1))`, for example `1 + ceil(D n'/cap)` when `cap ≥ 1`;
(ii) every function of the merged histogram (the path `P`, every arc length along it) is the sequential one;
(iii) every function of the histogram and the counts (the scored states, the scores bit for bit, the estimate, the
report) is the sequential one;
(iv) every statement about the sequential estimate holds for the distributed one, Thm-Certified written out, and
Lem-Backtrack places every scored state on an SEBTreeMC path that ends at `s*`;
without (G), for every left-right listing, (i) the merged histogram is `π*_D` (`s*` under (G)), and (ii)-(iv) hold for
every function of it and the counts. -/
theorem thm_exact_book {R ι β : Type*} (hc : AtDepth D c)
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
    -- the hypothesis on `δ`: range partitioning's `δ = 1 + max_i |c_i|` is safe and at most `D` (Cor-Safe (b))
    (∀ (part' : Label → ℕ) (ls : List Label), ls.Pairwise IsStrictLeftOf → (∀ l, l ∈ c.support ↔ l ∈ ls) →
      SafeDepth part' (cutDepth part' ls) c ∧ cutDepth part' ls ≤ D) ∧
    -- (X3): the driver's left-right sort of the collected outputs exists
    (c.support.Nonempty → ∃ (y0 : Label) (ys : List Label), (y0 :: ys).Pairwise IsStrictLeftOf ∧
      ∀ y, y ∈ y0 :: ys ↔ y ∈ driverAtoms δ (fun p => {o | o ∈ localWalk δ cap (localCounts part p c) (xs p)})) ∧
    -- (iii) the validation counts: every round, every pair, every grouping
    distCount cells f parts = seqCount cells f recs ∧
    (∀ parts₂ : R → List (List (Label × ℕ)), (∀ Θ, (parts₂ Θ).flatten.Perm recs) →
      (∀ Θ, ∀ p ∈ parts₂ Θ, Sorted (p.map (·.1))) →
      ∀ searchC : (R → ι → ι → ℕ) → β, searchC (distCount cells f parts) = searchC (distCount cells f parts₂)) ∧
    (Sorted (recs.map (·.1)) → ∀ searchC : (R → ι → ι → ℕ) → β,
      searchC (distCount cells f parts) = searchC (distCount cells f fun _ => [recs])) ∧
    -- under (G)
    (CondG D cap c →
      -- (i) the leaf cap `1 + ceil(D n' / cap)`
      (1 ≤ cap → D * (total c / (cap + 1)) < 1 + (D * total c + cap - 1) / cap) ∧
      -- (iv) Lem-Backtrack, every leaf cap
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
        -- (i) `s*`, with its stored leaves and their counts
        mergeOutput cap (driverCounts cnt (y0 :: ys)) y0 ys = {u | IsLeaf cap c u ∧ 0 < mass c u} ∧
        records (driverCounts cnt (y0 :: ys)) (mergeOutput cap (driverCounts cnt (y0 :: ys)) y0 ys) =
          records c {u | IsLeaf cap c u ∧ 0 < mass c u} ∧
        -- (i) the terminal state of every run of SEBTreeMC with `mbar > D floor(n'/(cap+1))`
        (∀ mbar : ℕ, D * (total c / (cap + 1)) < mbar →
          (∃ (k : ℕ) (S : Finset Label), ReachIn D cap mbar c k S ∧ ¬ ∃ S', SEBStep D cap mbar c S S') ∧
          ∀ (k : ℕ) (S : Finset Label), ReachIn D cap mbar c k S → k ≤ (internalSet cap c D).card ∧
            ((¬ ∃ S', SEBStep D cap mbar c S S') → S = internalSet cap c D ∧
              mergeOutput cap (driverCounts cnt (y0 :: ys)) y0 ys = {u | u ∈ leavesOf S ∧ 0 < mass c u} ∧
              records (driverCounts cnt (y0 :: ys)) (mergeOutput cap (driverCounts cnt (y0 :: ys)) y0 ys) =
                records c {u | u ∈ leavesOf S ∧ 0 < mass c u})) ∧
        -- (ii) the path and its arc lengths: every function of the histogram's records
        (∀ (γ : Type) (F : Set (Label × ℕ) → γ),
          F (records (driverCounts cnt (y0 :: ys)) (mergeOutput cap (driverCounts cnt (y0 :: ys)) y0 ys)) =
            F (records c {u | IsLeaf cap c u ∧ 0 < mass c u})) ∧
        -- (iii) the scored states, their counts and scores, the estimate and the report
        search (records (driverCounts cnt (y0 :: ys)) (mergeOutput cap (driverCounts cnt (y0 :: ys)) y0 ys))
            (distCount cells f parts) =
          search (records c {u | IsLeaf cap c u ∧ 0 < mass c u}) (seqCount cells f recs) ∧
        -- (iv) every statement about the sequential estimate
        (∀ Q : β → Prop, Q (search (records c {u | IsLeaf cap c u ∧ 0 < mass c u}) (seqCount cells f recs)) →
          Q (search (records (driverCounts cnt (y0 :: ys)) (mergeOutput cap (driverCounts cnt (y0 :: ys)) y0 ys))
            (distCount cells f parts))) ∧
        -- (iv) Thm-Certified, written out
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
    -- without (G)
    (∀ (y0 : Label) (ys : List Label), (y0 :: ys).Pairwise IsStrictLeftOf →
      (∀ y, y ∈ y0 :: ys ↔ y ∈ driverAtoms δ (fun p => {o | o ∈ localWalk δ cap (localCounts part p c) (xs p)})) →
      -- (i) `π*_D`, which is `s*` under (G)
      internalOf (outFinset cap c y0 ys) = starSet D cap c ∧
      (CondG D cap c → starSet D cap c = internalSet cap c D) ∧
      -- (ii) every function of the merged histogram
      (∀ (γ : Type) (F : Finset Label → γ), F (internalOf (outFinset cap c y0 ys)) = F (starSet D cap c)) ∧
      -- (iii) every function of the histogram and the counts; (iv) every statement about the estimate
      ∀ searchN : Finset Label → (R → ι → ι → ℕ) → β,
        searchN (internalOf (outFinset cap c y0 ys)) (distCount cells f parts) =
            searchN (starSet D cap c) (seqCount cells f recs) ∧
          ∀ Q : β → Prop, Q (searchN (starSet D cap c) (seqCount cells f recs)) →
            Q (searchN (internalOf (outFinset cap c y0 ys)) (distCount cells f parts))) := by
  -- the count oracle (Thm-DSSC (i), every round and every pair; ThmExact's `distCount_eq_seqCount`)
  have hcount : distCount cells f parts = seqCount cells f recs :=
    ProveDog.DecisionTheory.L1MDE.ThmExact.distCount_eq_seqCount cells f parts recs hcs hperm hS hR
  -- Pipeline's listing hypotheses and the same walk (`listing_G`)
  obtain ⟨hnone, hsome, hEm, -⟩ := listing_G (cap := cap) hc hδD hsafe xs hxs hlistp
  refine ⟨fun part' ls hls hsupp =>
      ⟨ProveDog.DecisionTheory.L1MDE.RangeSafe.safe_cutDepth (part := part') hls hsupp,
        ProveDog.DecisionTheory.L1MDE.RangeSafe.cutDepth_le_of_atDepth (part := part') hls hsupp hc⟩,
    fun hne => ProveDog.DecisionTheory.L1MDE.MergeNoGLemma.exists_sorted_listing (cap := cap) hc hδD hsafe xs hxs
      hlistp hne,
    hcount,
    fun parts₂ hperm₂ hS₂ searchC => ProveDog.DecisionTheory.L1MDE.ThmExact.thm_exact_regroup cells f parts parts₂
      recs hcs hperm hperm₂ hS hS₂ hR searchC,
    fun hrecs searchC => ProveDog.DecisionTheory.L1MDE.ThmExact.thm_exact_one_partition cells f parts recs hcs hperm
      hS hrecs hR searchC,
    fun hG => ?_, fun y0 ys hsort hlist => ?_⟩
  · -- under (G): `s*` is reached by SEBTreeMC and is terminal (Lem-Backtrack (i) at `s*` itself, any leaf cap)
    have hm0 : D * (total c / (cap + 1)) < D * (total c / (cap + 1)) + 1 := by
      first
      | exact Nat.lt_succ_of_le (Nat.le_refl _)
      | exact Nat.lt_succ_self _
      | omega
    have hreach0 := ((ProveDog.DecisionTheory.L1MDE.Backtrack.lem_backtrack hc hG hm0).1 (internalSet cap c D)
      BackFrom.start).2.1
    have hstop0 := (ProveDog.DecisionTheory.L1MDE.Backtrack.lem_backtrack hc hG hm0).2.1
    -- the point-holding leaves of `s*` (ThresholdPaving's `mem_leafSet`, `isLeafD_iff`)
    have key : ∀ u : Label, u ∈ ({u | u ∈ leavesOf (internalSet cap c D) ∧ 0 < mass c u} : Set Label) ↔
        u ∈ ({u | IsLeaf cap c u ∧ 0 < mass c u} : Set Label) := by
      intro u
      show u ∈ leafSet D cap c ∧ 0 < mass c u ↔ IsLeaf cap c u ∧ 0 < mass c u
      first
      | (rw [mem_leafSet hc, isLeafD_iff hc hG]; done)
      | exact ⟨fun h => ⟨(isLeafD_iff hc hG).1 ((mem_leafSet hc).1 h.1), h.2⟩,
          fun h => ⟨(mem_leafSet hc).2 ((isLeafD_iff hc hG).2 h.1), h.2⟩⟩
    have hleafS : ({u | u ∈ leavesOf (internalSet cap c D) ∧ 0 < mass c u} : Set Label) =
        {u | IsLeaf cap c u ∧ 0 < mass c u} := by
      first
      | (ext u
         exact key u)
      | exact Set.ext key
      | exact funext fun u => propext (key u)
    refine ⟨fun hcap => ProveDog.DecisionTheory.L1MDE.Pipeline.mbar_bound hcap D (total c),
      fun mbar hm => ProveDog.DecisionTheory.L1MDE.Backtrack.lem_backtrack hc hG hm, fun y0 ys hsort hlist => ?_⟩
    -- the listing and the records' counts in Pipeline's form
    have hlistE : ∀ y, y ∈ y0 :: ys ↔ y ∈ driverAtoms δ (localEmitted δ cap part c (optListing xs)) := by
      first
      | (rw [hEm]
         exact hlist)
      | exact hEm ▸ hlist
    have hcntE : ∀ p, ∀ e ∈ localEmitted δ cap part c (optListing xs) p,
        cnt (raiseD δ (localEmitted δ cap part c (optListing xs) p) e) = mass (localCounts part p c) e := by
      first
      | (rw [hEm]
         exact hcnt)
      | exact hEm ▸ hcnt
    -- ThmExact's records capstone at `s*`
    obtain ⟨hmo0, hrec0, hsearch0⟩ := ProveDog.DecisionTheory.L1MDE.ThmExact.thm_exact_records_mbar hc hG hm0 hδD
      hsafe (optListing xs) hnone hsome y0 ys hsort hlistE cnt hcntE hreach0 hstop0 cells f parts recs hcs hperm hS
      hR search
    rw [hleafS] at hmo0 hrec0 hsearch0
    refine ⟨hmo0, hrec0, fun mbar hm => ⟨⟨(internalSet cap c D).card, internalSet cap c D,
        ((ProveDog.DecisionTheory.L1MDE.Backtrack.lem_backtrack hc hG hm).1 (internalSet cap c D)
          BackFrom.start).2.1, (ProveDog.DecisionTheory.L1MDE.Backtrack.lem_backtrack hc hG hm).2.1⟩,
      fun k S hr => ?_⟩, fun _ F => congrArg F hrec0, hsearch0, fun Q hQ => ?_, ?_⟩
    · -- every run: at most `|S_#|` splits, and a terminal state is `s*` (Lem-SEB), the merged histogram's
      obtain ⟨hk, hiff⟩ := lem_seb hc hG hm hr
      refine ⟨hk, fun hstop => ?_⟩
      obtain ⟨hmo, hrec, -⟩ := ProveDog.DecisionTheory.L1MDE.ThmExact.thm_exact_records_mbar hc hG hm hδD hsafe
        (optListing xs) hnone hsome y0 ys hsort hlistE cnt hcntE hr hstop cells f parts recs hcs hperm hS hR search
      exact ⟨hiff.1 hstop, hmo, hrec⟩
    · -- (iv) every predicate of the estimate transfers
      first
      | (rw [hsearch0]
         exact hQ)
      | exact hsearch0 ▸ hQ
    · -- (iv) Thm-Certified (ThmExact's `thm_exact_certified`, at `s*`)
      intro errOf err d score hstep herr ξ ε0 Δbar hξ hε Lp U h0 hL hscore hsettled horacle
      exact ProveDog.DecisionTheory.L1MDE.ThmExact.thm_exact_certified hc hG hm0 hδD hsafe (optListing xs) hnone
        hsome y0 ys hsort hlistE cnt hcntE hreach0 hstop0 cells f parts recs hcs hperm hS hR search errOf err d score
        hstep herr ξ ε0 Δbar hξ hε Lp U h0 hL hscore hsettled
        (by
          first
          | (rw [hleafS]
             exact horacle)
          | exact hleafS ▸ horacle)
  · -- without (G): MergeNoGDist's `lem_mergeNoG_iv_walks`, then the count oracle
    have hpi : internalOf (outFinset cap c y0 ys) = starSet D cap c :=
      ProveDog.DecisionTheory.L1MDE.MergeNoGDist.lem_mergeNoG_iv_walks (cap := cap) hc hδD hsafe xs hxs hlistp
        y0 ys hsort hlist
    refine ⟨hpi, fun hG => starSet_eq_of_condG hc hG, fun _ F => congrArg F hpi, fun searchN => ?_⟩
    have hs : searchN (internalOf (outFinset cap c y0 ys)) (distCount cells f parts) =
        searchN (starSet D cap c) (seqCount cells f recs) := by
      first
      | (rw [hpi, hcount]; done)
      | exact (congrArg (fun z => searchN z (distCount cells f parts)) hpi).trans
          (congrArg (searchN (starSet D cap c)) hcount)
    exact ⟨hs, fun Q hQ => by rw [hs]; exact hQ⟩

end ProveDog.DecisionTheory.L1MDE.ExactTheorem

#print axioms ProveDog.DecisionTheory.L1MDE.ExactTheorem.listing_G
#print axioms ProveDog.DecisionTheory.L1MDE.ExactTheorem.thm_exact_book
