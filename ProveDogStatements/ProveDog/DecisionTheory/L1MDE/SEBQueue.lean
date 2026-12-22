/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.SEBQueue
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.SEB
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.PQThreshold
public import ProveDogDefs.ProveDog.DecisionTheory.L1MDE.Consistency
public import ProveDogDefs.ProveDog.RegularPaving.Numbers
public import ProveDogDefs.ProveDog.RegularPaving.CountTables
public import ProveDogDefs.ProveDog.RegularPaving.Pavings
public import ProveDogDefs.ProveDog.RegularPaving.Thresholds
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import ProveDogDefs.ProveDog.RegularPaving.CountMap
public import ProveDogDefs.ProveDog.RegularPaving.ThresholdPaving
public import Mathlib.Data.Finset.Empty
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.Order.Basic

/-!
# L1 of the L1MDE spines, the SEBTreeMC splitting queue: the statements (the Statements layer)

Map home: ProveDog.ProveDog.DecisionTheory.L1MDE.SEBQueue. Of the three layers (definitions, statements, proofs), this
is the `ProveDogStatements` layer: every theorem of the proof module, with the SAME name and statement and a `sorry`
body. It imports only Defs layers (its own, for the computable queue; SEB's, for layer F's `psiD` and `CountCrit`;
PQThreshold's, for `SplitRun`, `IsMaxLeaf` and `IsKthLargest`; Consistency's, for `SEBTerminal`; Numbers', for
`HeapCode`, its `Valid`, `codeDepth` and `childCode`; CountTables', for `CountTable`, its `Canonical` and `Valid`,
`countOf`, `mass` and `total`; Pavings', for `Paving`, its `Canonical`, and `pavingLeaves`; Thresholds', for
`thresholdPaving`, `sStar`, `leavesOf` and `condG`; Labels', for `Label` and `enc`; CountMap's, for `countOf` and
`total`; ThresholdPaving's, for `leavesOf`, `internalSet` and `leafSet`) and Mathlib (`Finset`'s empty
set and `card`, and the linear order on `ℤ` at which PQThreshold reads a priority, as SEB's Statements do), never a
proof module, and it is never imported together with the proof module. It is its own Lake target, outside `lake check`
(`sorryAx` is not a standard axiom): comparator's challenge side.

The book: Dfn-SEB, the priority
`ψ_D` of sec-seb, Lem-SEB and Prop-PQThreshold (i), over Dfn-Threshold and Lem-Threshold.
- The priority (B3, B6): `psiD` is F's `SEB.psiD` through `enc`, and it is monotone (sec-seb).
- The leaf of largest priority (B8, B3): `maxLeaf` returns the leaf of largest priority of smallest heap code (the tie
  rule, exactly), and on a paving's leaves it is PQThreshold's `IsMaxLeaf`.
- The splitting queue of a priority (B2, B3, B6; Prop-PQThreshold (i)): its states are canonical pavings, one split per
  step; through `enc` it is a run of PQThreshold's `SplitRun`; for a monotone priority its split priorities do not
  increase, `{ψ > t} ⊆ I(s_k) ⊆ {ψ ≥ t}`, and `t` is the `k`-th largest value (F's `IsKthLargest`).
- SEBTreeMC (B2, B3, B6; Dfn-SEB, sec-seb): `countCrit` is F's `SEB.CountCrit`; the terminal state is canonical;
  SEBTreeMC is the splitting queue of `ψ_D` (its path is `pqRun`'s); its fuel never binds (it stops at its own test);
  through `enc` its run is F's `ψ_D` queue with its stops, and its terminal state is a Consistency `SEBTerminal`.
- Lem-SEB (B6 against Thresholds' `s*_D`, B3 against F): on a sample's depth-`D` table the run stops by its count
  criterion exactly when `mbar > |S_{cap,D}|`, and is then `thresholdPaving` (`s*_D`, its leaves `sStar`); otherwise
  the leaf cap stops it after `mbar - 1` splits inside `S_{cap,D}`; it makes at most `|S_{cap,D}|` splits; with
  `mbar > D ⌊n / (cap + 1)⌋` (no binding leaf cap) it reaches `s*_D`, which is `s*` under (G); and through `enc` the
  terminal state is ThresholdPaving's `internalSet` and its leaves `leafSet`.

The setting. The C-side statements of Lem-SEB take a table of valid codes of depth `D` (a sample's depth-`D` count
table, the oracle's `sampleCounts`), canonical where (G) is read entry by entry (Thresholds' `condG`). The bridges to F
take the labels `xs` of the sample: their C table is CountTables' `countOf` of their encodings (named by the
statement's equation `ht`), their F count map CountMap's `countOf xs`; they need `x.length = D` only where F's objects
are truncated at `D` (`internalSet`, `leafSet`). A priority `ψC` on codes bridges to `ψF` on labels when it is `ψF` on
encodings (`hψ`, as CountTables' `relabel_enc` takes its map); a paving bridges to the finite set its internal nodes
encode (`hS`, as Pavings' `pavingLeaves_enc`).

Every hypothesis is the statement's own or the setting's: validity and the depth-`D` table, canonicity for (G), the
leaf cap `mbar ≥ 1` (Dfn-SEB's), Lem-SEB's bound and (G), Prop-PQThreshold (i)'s monotone priority (on valid codes, the
labels' encodings), and the bridges' `ht`, `hψ`, `hs` and `hS`. Left out: Dfn-SEB's `D = ∞` (F's SEBInfinite; C takes a
finite depth cap); the uniform law of the ties (probability); Prop-PQThreshold (ii), (iv) and Lem-PruneTies (the
pruning queue, the backtrack's later module); (iii)'s combinatorial half (F's `prop_pqThreshold_iii`, carried to C by
`pqRun_enc`, cited, not restated) and (v); sec-seb's threshold sentence on SEBTreeMC's path (`sebRun_eq_pqRun` with
`psiD_mono` and `prop_pqThreshold_i`, not restated); the existence of a terminal state (C computes it; with
`sebTerminal_enc` it witnesses Consistency's `exists_sebTerminal`); the helpers `maxLeafFrom`, `splitLeaf`,
`splitQueueGo` and `sebTest` (stated through their users). Nothing here refuses, so there is no B5 statement.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.DecisionTheory.L1MDE.SEBQueue

open ProveDog.RegularPaving

/-! ### The priority `ψ_D` (sec-seb) -/

/-- **B3, C = F: the priority `ψ_D`** (sec-seb, after Dfn-SEB): on the count table of the labels `xs`, `psiD` at the
encoding of `u` is F's `SEB.psiD` of CountMap's `countOf xs` at `u`, at every node and depth cap. -/
theorem psiD_enc (dD : ℕ) (xs : List Labels.Label) (u : Labels.Label) :
    psiD dD (CountTables.countOf (xs.map fun (p : Labels.Label) => Numbers.HeapCode.mk (Labels.enc p)))
        (Numbers.HeapCode.mk (Labels.enc u)) =
      SEB.psiD dD (CountMap.countOf xs) u := by
  sorry

/-- **B6: `ψ_D` is monotone** (sec-seb: "This priority `ψ_D` is monotone"; Consistency's `prioMono_psiD`, on C): on any
table, a child of a valid node has priority at most its parent's (a child of depth `< dD` holds at most its parent's
points, and a deeper child has priority `-1`). -/
theorem psiD_mono (dD : ℕ) (t : CountTables.CountTable) (b : Bool) {u : Numbers.HeapCode} (hu : u.Valid) :
    psiD dD t (Numbers.childCode u b) ≤ psiD dD t u := by
  sorry

/-! ### The leaf of largest priority (the tie rule) -/

/-- **B8: the leaf the queue splits, characterised** (the tie rule): `maxLeaf` finds a leaf exactly when there is one,
and the leaf it finds is the one of largest priority with the smallest heap code among those (the shallowest, then the
leftmost: the breadth-first order of the code's rounds), whatever the order of the list. -/
theorem maxLeaf_spec (ψ : Numbers.HeapCode → ℤ) (ls : List Numbers.HeapCode) :
    (maxLeaf ψ ls = none ↔ ls = []) ∧
      ∀ u : Numbers.HeapCode, maxLeaf ψ ls = some u ↔
        u ∈ ls ∧ (∀ v ∈ ls, ψ v ≤ ψ u) ∧ ∀ v ∈ ls, ψ v = ψ u → u.val ≤ v.val := by
  sorry

/-- **B3, C = F: the queue's step splits a leaf of largest priority** (PQThreshold's `IsMaxLeaf`): for a canonical
paving whose internal nodes encode the finite set `S`, and a priority `ψC` that is `ψF` on encodings, `maxLeaf` on the
paving's leaves finds the encoding of a leaf of `S` of largest `ψF`. -/
theorem maxLeaf_enc {ψC : Numbers.HeapCode → ℤ} {ψF : Labels.Label → ℤ}
    (hψ : ∀ l : Labels.Label, ψC (Numbers.HeapCode.mk (Labels.enc l)) = ψF l) {s : Pavings.Paving}
    (hs : s.Canonical) {S : Finset Labels.Label}
    (hS : ∀ c : Numbers.HeapCode, c ∈ s.splits ↔ ∃ l ∈ S, c = Numbers.HeapCode.mk (Labels.enc l)) :
    ∃ u : Labels.Label, maxLeaf ψC (Pavings.pavingLeaves s) = some (Numbers.HeapCode.mk (Labels.enc u)) ∧
      PQThreshold.IsMaxLeaf ψF S u := by
  sorry

/-! ### The splitting queue of a priority (Prop-PQThreshold (i)) -/

/-- **B2: the queue's states are canonical pavings, one split per step**: after `k` steps from the root, whatever the
priority, the state is a canonical paving whose internal nodes are exactly the split nodes, `k` of them, each split once
(a paving always has a leaf, so the fuel `k` is never cut short). -/
theorem pqState_canonical (ψ : Numbers.HeapCode → ℤ) (k : ℕ) :
    (pqState ψ k).Canonical ∧ (∀ c : Numbers.HeapCode, c ∈ (pqState ψ k).splits ↔ c ∈ pqSplits ψ k) ∧
      (pqSplits ψ k).length = k ∧ (pqState ψ k).splits.length = k := by
  sorry

/-- **B3, C = F: the splitting queue is a run of PQThreshold's queue** (`SplitRun` from the root, `θ 0 = ∅`, every
state of it): for a priority `ψC` that is `ψF` on encodings, the `k` split nodes of `pqRun` are the encodings of the
split nodes `x 0, ..., x (k - 1)` of a run of `ψF`'s splitting queue, and the state's internal nodes encode its state
`θ k`. With F's `prop_pqThreshold_iii` (cited) it carries Prop-PQThreshold (iii)'s combinatorial half to C. -/
theorem pqRun_enc {ψC : Numbers.HeapCode → ℤ} {ψF : Labels.Label → ℤ}
    (hψ : ∀ l : Labels.Label, ψC (Numbers.HeapCode.mk (Labels.enc l)) = ψF l) (k : ℕ) :
    ∃ (θ : ℕ → Finset Labels.Label) (x : ℕ → Labels.Label), PQThreshold.SplitRun ψF ∅ k θ x ∧
      pqSplits ψC k = (List.range k).map (fun (j : ℕ) => Numbers.HeapCode.mk (Labels.enc (x j))) ∧
      ∀ c : Numbers.HeapCode,
        c ∈ (pqState ψC k).splits ↔ ∃ l ∈ θ k, c = Numbers.HeapCode.mk (Labels.enc l) := by
  sorry

/-- **B6: Prop-PQThreshold (i)** (F's `prop_pqThreshold_i`, on C). Let `ψ` be monotone (a child of a valid node has
priority at most its parent's), and run the queue from the root for `k = n + 1` splits, with `t = p_k` its threshold.
Then the split priorities do not increase, `{u : ψ(u) > t} ⊆ I(s_k) ⊆ {u : ψ(u) ≥ t}` (over valid codes, the nodes),
and `t` is the `k`-th largest value of `ψ` over all nodes, counted with multiplicity (PQThreshold's `IsKthLargest` of
`ψ` read on labels through `enc`). `I(s_k)` has `k` nodes by `pqState_canonical`. -/
theorem prop_pqThreshold_i {ψ : Numbers.HeapCode → ℤ}
    (hψ : ∀ (b : Bool) (u : Numbers.HeapCode), u.Valid → ψ (Numbers.childCode u b) ≤ ψ u) (n : ℕ) :
    (pqSplits ψ (n + 1)).Pairwise (fun (a b : Numbers.HeapCode) => ψ b ≤ ψ a) ∧
      (∀ v : Numbers.HeapCode, v.Valid → pqThreshold ψ n < ψ v → v ∈ (pqState ψ (n + 1)).splits) ∧
      (∀ v ∈ (pqState ψ (n + 1)).splits, pqThreshold ψ n ≤ ψ v) ∧
      PQThreshold.IsKthLargest (fun (l : Labels.Label) => ψ (Numbers.HeapCode.mk (Labels.enc l))) (n + 1)
        (pqThreshold ψ n) := by
  sorry

/-! ### SEBTreeMC (Dfn-SEB, sec-seb) -/

/-- **B3, C = F: Dfn-SEB's count criterion**: on the count table of the labels `xs`, at a canonical paving whose
internal nodes encode the finite set `S`, `countCrit` decides F's `SEB.CountCrit` of CountMap's `countOf xs` at `S`. -/
theorem countCrit_enc (dD cap : ℕ) (xs : List Labels.Label) {s : Pavings.Paving} (hs : s.Canonical)
    {S : Finset Labels.Label}
    (hS : ∀ c : Numbers.HeapCode, c ∈ s.splits ↔ ∃ l ∈ S, c = Numbers.HeapCode.mk (Labels.enc l)) :
    countCrit dD cap (CountTables.countOf (xs.map fun (p : Labels.Label) => Numbers.HeapCode.mk (Labels.enc p))) s =
        true ↔
      SEB.CountCrit dD cap (CountMap.countOf xs) S := by
  sorry

/-- **B2: the terminal state is a canonical paving** whose internal nodes are exactly the path's split nodes, each split
once, on any table. -/
theorem sebRun_canonical (dD cap mbar : ℕ) (t : CountTables.CountTable) :
    (sebTerminal dD cap mbar t).Canonical ∧
      (∀ c : Numbers.HeapCode, c ∈ (sebTerminal dD cap mbar t).splits ↔ c ∈ sebSplits dD cap mbar t) ∧
      (sebTerminal dD cap mbar t).splits.length = (sebSplits dD cap mbar t).length := by
  sorry

/-- **B6: SEBTreeMC is the splitting queue of `ψ_D`** (sec-seb: "as long as a splittable leaf exists, a splittable leaf
of largest count is a leaf of largest `ψ_D`"; F's `isMaxLeaf_psiD_iff`): its run is the queue of `ψ_D` stopped after
its own number of splits, so its path `S₀, ..., S_T` is `pqState (psiD dD t) j`, `j ≤ T`, on any table. -/
theorem sebRun_eq_pqRun (dD cap mbar : ℕ) (t : CountTables.CountTable) :
    sebRun dD cap mbar t = pqRun (psiD dD t) (sebSplits dD cap mbar t).length := by
  sorry

/-- **B6: the run ends at its own stopping rule** (Dfn-SEB's stops; the fuel `mbar` never binds): at the terminal
state, Algorithm 1's loop test fails at the leaf of largest `ψ_D`, so the count criterion holds or the paving has
`mbar` leaves, on any table and leaf cap. -/
theorem sebTerminal_stop (dD cap mbar : ℕ) (t : CountTables.CountTable) {u : Numbers.HeapCode}
    (hu : maxLeaf (psiD dD t) (Pavings.pavingLeaves (sebTerminal dD cap mbar t)) = some u) :
    sebTest dD cap mbar t (sebTerminal dD cap mbar t) u = false := by
  sorry

/-- **B3, C = F: SEBTreeMC's run is F's `ψ_D` queue** (SEB's and Consistency's model of Dfn-SEB): on the count table
`t` of the labels `xs`, with `k` the number of splits of `sebRun`, there is a run `θ, x` of PQThreshold's `SplitRun`
for F's `SEB.psiD` from the root that splits while the count criterion fails and the paving has fewer than `mbar` leaves
and stops when the count criterion holds or the paving has `mbar` leaves, whose split nodes encode to `sebSplits` and
whose last state `θ k` the terminal state's internal nodes encode. -/
theorem sebRun_enc (dD cap mbar : ℕ) (xs : List Labels.Label) {t : CountTables.CountTable}
    (ht : t = CountTables.countOf (xs.map fun (p : Labels.Label) => Numbers.HeapCode.mk (Labels.enc p))) :
    ∃ (θ : ℕ → Finset Labels.Label) (x : ℕ → Labels.Label),
      PQThreshold.SplitRun (SEB.psiD dD (CountMap.countOf xs)) ∅ (sebSplits dD cap mbar t).length θ x ∧
      (∀ j < (sebSplits dD cap mbar t).length,
        ¬ SEB.CountCrit dD cap (CountMap.countOf xs) (θ j) ∧ (ThresholdPaving.leavesOf (θ j)).card < mbar) ∧
      (SEB.CountCrit dD cap (CountMap.countOf xs) (θ (sebSplits dD cap mbar t).length) ∨
        mbar ≤ (ThresholdPaving.leavesOf (θ (sebSplits dD cap mbar t).length)).card) ∧
      sebSplits dD cap mbar t =
        (List.range (sebSplits dD cap mbar t).length).map (fun (j : ℕ) => Numbers.HeapCode.mk (Labels.enc (x j))) ∧
      ∀ c : Numbers.HeapCode, c ∈ (sebTerminal dD cap mbar t).splits ↔
        ∃ l ∈ θ (sebSplits dD cap mbar t).length, c = Numbers.HeapCode.mk (Labels.enc l) := by
  sorry

/-- **B3, C = F: the terminal state is a terminal state of F's SEBTreeMC** (Consistency's `SEBTerminal`, the object of
Thm-Consistency's `hT`): on the count table `t` of the labels `xs`, the internal nodes of `sebTerminal` encode a set
`S` with `SEBTerminal dD cap mbar (countOf xs) S`, any leaf cap. -/
theorem sebTerminal_enc (dD cap mbar : ℕ) (xs : List Labels.Label) {t : CountTables.CountTable}
    (ht : t = CountTables.countOf (xs.map fun (p : Labels.Label) => Numbers.HeapCode.mk (Labels.enc p))) :
    ∃ S : Finset Labels.Label, Consistency.SEBTerminal dD cap mbar (CountMap.countOf xs) S ∧
      ∀ c : Numbers.HeapCode, c ∈ (sebTerminal dD cap mbar t).splits ↔
        ∃ l ∈ S, c = Numbers.HeapCode.mk (Labels.enc l) := by
  sorry

/-! ### Lem-SEB: SEBTreeMC reaches the threshold paving `s*_D` -/

/-- **B6: Lem-SEB, without (G)** (F's `lem_seb_noG`, on C against Thresholds' `s*_D`). On a table of valid codes of
depth `dD`, with leaf cap `mbar ≥ 1`, whatever the tie-breaking: the run stops by its count criterion exactly when
`mbar > |S_{cap,D}|` (the internal nodes of `thresholdPaving`), and its terminal state is then `s*_D`; if
`mbar ≤ |S_{cap,D}|`, the leaf cap stops it after `mbar - 1` splits, its internal nodes strictly inside `S_{cap,D}`. In
every case it makes fewer than `mbar` and at most `|S_{cap,D}|` splits. -/
theorem lem_seb {dD cap mbar : ℕ} {t : CountTables.CountTable} (hv : t.Valid)
    (hd : ∀ e ∈ t.entries, Numbers.codeDepth e.1 = dD) (hmbar : 0 < mbar) :
    (countCrit dD cap t (sebTerminal dD cap mbar t) = true ↔
        (Thresholds.thresholdPaving dD cap t).splits.length < mbar) ∧
      (countCrit dD cap t (sebTerminal dD cap mbar t) = true →
        sebTerminal dD cap mbar t = Thresholds.thresholdPaving dD cap t) ∧
      (mbar ≤ (Thresholds.thresholdPaving dD cap t).splits.length →
        (sebSplits dD cap mbar t).length + 1 = mbar ∧
          (∀ c ∈ (sebTerminal dD cap mbar t).splits, c ∈ (Thresholds.thresholdPaving dD cap t).splits) ∧
          (sebTerminal dD cap mbar t).splits.length < (Thresholds.thresholdPaving dD cap t).splits.length) ∧
      (sebSplits dD cap mbar t).length < mbar ∧
      (sebSplits dD cap mbar t).length ≤ (Thresholds.thresholdPaving dD cap t).splits.length := by
  sorry

/-- **B6: Lem-SEB, "in particular"** (F's `lem_seb_noG_bound`, on C; the leaf cap does not bind). On a table of valid
codes of depth `dD`, with `mbar > D ⌊n / (cap + 1)⌋` (`n` the table's `total`; Lem-Threshold (i)), the run stops by its
count criterion and its terminal state is `s*_D`: Thresholds' `thresholdPaving`, its leaves Thresholds' `sStar`. -/
theorem lem_seb_bound {dD cap mbar : ℕ} {t : CountTables.CountTable} (hv : t.Valid)
    (hd : ∀ e ∈ t.entries, Numbers.codeDepth e.1 = dD) (hm : dD * (CountTables.total t / (cap + 1)) < mbar) :
    countCrit dD cap t (sebTerminal dD cap mbar t) = true ∧
      sebTerminal dD cap mbar t = Thresholds.thresholdPaving dD cap t ∧
      Thresholds.leavesOf (sebTerminal dD cap mbar t).splits = Thresholds.sStar dD cap t := by
  sorry

/-- **B6: Lem-SEB, under (G) at `D`** (F's `lem_seb_noG_threshold_bound`, on C): on a canonical table of valid codes of
depth `dD` that satisfies (G), with `mbar > D ⌊n / (cap + 1)⌋`, the terminal state is the threshold paving `s*`: its
internal nodes are exactly the nodes holding more than `cap` points. -/
theorem lem_seb_condG {dD cap mbar : ℕ} {t : CountTables.CountTable} (hc : t.Canonical) (hv : t.Valid)
    (hd : ∀ e ∈ t.entries, Numbers.codeDepth e.1 = dD) (hG : Thresholds.condG cap t = true)
    (hm : dD * (CountTables.total t / (cap + 1)) < mbar) (u : Numbers.HeapCode) :
    u ∈ (sebTerminal dD cap mbar t).splits ↔ cap < CountTables.mass t u := by
  sorry

/-- **B3, C = F: Lem-SEB on F's threshold paving** (F's `lem_seb_noG_bound` and ThresholdPaving's `leafSet`): on the
count table `t` of a sample's depth-`dD` labels `xs`, with `mbar > D ⌊n / (cap + 1)⌋` (`n` the sample's size, CountMap's
`total`), the terminal state's internal nodes encode ThresholdPaving's `internalSet cap (countOf xs) dD`
(`S_{cap,D}`), and its leaves encode ThresholdPaving's `leafSet dD cap (countOf xs)`. -/
theorem sebTerminal_enc_threshold (dD cap mbar : ℕ) (xs : List Labels.Label) (hxs : ∀ x ∈ xs, x.length = dD)
    {t : CountTables.CountTable}
    (ht : t = CountTables.countOf (xs.map fun (p : Labels.Label) => Numbers.HeapCode.mk (Labels.enc p)))
    (hm : dD * (CountMap.total (CountMap.countOf xs) / (cap + 1)) < mbar) :
    (∀ c : Numbers.HeapCode, c ∈ (sebTerminal dD cap mbar t).splits ↔
        ∃ l ∈ ThresholdPaving.internalSet cap (CountMap.countOf xs) dD, c = Numbers.HeapCode.mk (Labels.enc l)) ∧
      ∀ c : Numbers.HeapCode, c ∈ Thresholds.leavesOf (sebTerminal dD cap mbar t).splits ↔
        ∃ l ∈ ThresholdPaving.leafSet dD cap (CountMap.countOf xs), c = Numbers.HeapCode.mk (Labels.enc l) := by
  sorry

end ProveDog.DecisionTheory.L1MDE.SEBQueue
