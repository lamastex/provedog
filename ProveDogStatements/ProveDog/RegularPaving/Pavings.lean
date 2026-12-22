/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.RegularPaving.Pavings
public import ProveDogDefs.ProveDog.RegularPaving.Numbers
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import ProveDogDefs.ProveDog.RegularPaving.ThresholdPaving
public import ProveDogDefs.ProveDog.RegularPaving.SparseUnion
public import ProveDogDefs.ProveDog.RegularPaving.Union
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Data.Finset.Lattice.Basic
public import Mathlib.Data.Nat.Log

/-!
# L1 of the L1MDE spines, regular pavings as heap-code antichains: the statements (the Statements layer)

Map home: ProveDog.ProveDog.RegularPaving.Pavings. Of the three layers (definitions, statements, proofs), this is the
`ProveDogStatements` layer: every theorem of the proof module, with the SAME name and statement and a `sorry` body. It
imports only Defs layers (its own, for the computable pavings; Numbers', for `HeapCode`; Labels', for `Label`, `enc`,
`dec`, `AncOrSelf`, `IsAncestorOf`, `IsStrictLeftOf`, `ancestor` and `lo`; ThresholdPaving's, for `AncClosed`,
`leavesOf` and `LeafOf`; SparseUnion's, for `InCl` and `Disj`; Union's, for `Antichain`, `Refines`, `UpVal` and
`OpVal`) and Mathlib, never a proof module, and it is never imported together with the proof module. It is its own
Lake target, outside `lake check` (`sorryAx` is not a standard axiom): comparator's challenge side.

- The left-right order (B3; Lem-Order (a), (b), Prop-Block (iv)): `lrKey` is the cell's lower end, it orders disjoint
  cells as `IsStrictLeftOf`; `sortLR` sorts an antichain into that order; `strictLeftOf` is `IsStrictLeftOf`; `preLe`
  puts ancestors first and is the left-right order on disjoint cells.
- Internal nodes (B3; Lem-Internal (v)): `strictAncestors` and `internalOf` are the strict ancestors.
- The smart constructors (B2, B5, B8): `sortAntichain` and `mkPaving` return canonical values, fix canonical inputs,
  give one canonical value per set, and accept exactly the antichains (Union's `Antichain`) and the ancestor-closed sets
  (ThresholdPaving's `AncClosed`; Lem-Internal (i)); `sortAntichain`'s refusal is a nested pair of the input.
- Pavings (B2, B3, B6; Prop-Union): `rootPaving`, `pavingOf` and `pavingUnion` keep canonicity; `pavingLeaves` is
  ThresholdPaving's `leavesOf` in left-right order; `pavingUnion` is the union of the internal-node sets.
- The sparse union and the operation (B3; Dfn-Closure, Prop-SparseUnion, Dfn-Operate): `rpUnion` is SparseUnion's
  `cl(A ∪ B)` in left-right order, `valueAt` is Union's `f↑` (`UpVal`), `mrpOperate` is Union's `OpVal` on
  `cl(A ∪ B)`; `minimalCompletion` is the leaf set of the paving of the strict ancestors (sec-sparse's "dense MRP in
  disguise"); `refines` is ancestry, and Union's `Refines` on leaf sets.
- Lem-Order (c) (B6): `subtreeAt` returns the interval `I(u)`, after at most `2(⌈log₂ N⌉ + 1)` predicate evaluations.

Every hypothesis is the statement's own or the setting's: valid heap codes (at least `1`), antichain supports
(Dfn-Sparse), and Lem-Order (c)'s own. Union's names are written in full (`ProveDog.RegularPaving.Union.*`): Lean core
has a root `Union` class. Left out: the costs (Prop-SparseUnion (iii)'s and Prop-Operate (ii)'s one pass); Dfn-Operate's
two backgrounds and its dropping of the cells of value `e₁ ⋆ e₂` (C is the oracle's `mrpOperate`, the Defs' header);
Prop-Union's monoid and join-semilattice laws on C (with `paving_eq_iff` and `pavingUnion_enc` they are Union's
`union_monoid`, `refines_order` and `prop_union`, cited, not restated); `rpUnionNested` (it is `rpUnion`); the accessors
`internalNodes` and `antichainCells`; `truncateTo_enc` (CountTables'). Lem-Order (c)'s count is stated for this module's
binary search (`searchWithin`, the code's `binarySearchWithin` probe for probe, the Defs' header), on every list and
node; `⌈log₂ N⌉` is Mathlib's `Nat.clog 2 N`.

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.RegularPaving.Pavings

/-! ### The left-right order (Lem-Order (a), (b); Prop-Block) -/

/-- **B3, C = F: `lrKey` is the cell's lower end.** At any depth `D` at or below `p`, the key of the encoding of `p` is the
start `lo D p` of `p`'s dyadic block, scaled into `[0,1)`: `lo D p / 2^D - 1`. -/
theorem lrKey_enc (p : Labels.Label) {D : ℕ} (hD : p.length ≤ D) :
    lrKey (Numbers.HeapCode.mk (Labels.enc p)) = ((Labels.lo D p : ℕ) : ℚ) / ((2 ^ D : ℕ) : ℚ) - 1 := by
  sorry

/-- **B3, C = F: the key orders disjoint cells** (Lem-Order (a)): on two labels neither of which is at or below the
other, the key of `a` is below that of `b` exactly when `a` is strictly left of `b`. -/
theorem lrKey_lt_iff {a b : Labels.Label} (hab : ¬ Labels.AncOrSelf a b) (hba : ¬ Labels.AncOrSelf b a) :
    lrKey (Numbers.HeapCode.mk (Labels.enc a)) < lrKey (Numbers.HeapCode.mk (Labels.enc b)) ↔
      Labels.IsStrictLeftOf a b := by
  sorry

/-- **B3, C = F: `sortLR` sorts an antichain** (Lem-Order (b): on an antichain the order is a lawful total order): on
labels pairwise not nested, `sortLR` of their encodings is a permutation of them, strictly left-right sorted. -/
theorem sortLR_enc (ls : List Labels.Label)
    (hls : ls.Pairwise fun (a b : Labels.Label) => ¬ Labels.AncOrSelf a b ∧ ¬ Labels.AncOrSelf b a) :
    (sortLR (ls.map fun (l : Labels.Label) => Numbers.HeapCode.mk (Labels.enc l))).Perm
        (ls.map fun (l : Labels.Label) => Numbers.HeapCode.mk (Labels.enc l)) ∧
      (sortLR (ls.map fun (l : Labels.Label) => Numbers.HeapCode.mk (Labels.enc l))).Pairwise
        fun (x y : Numbers.HeapCode) => Labels.IsStrictLeftOf (Labels.dec x.val) (Labels.dec y.val) := by
  sorry

/-- **B3, C = F: the code's `isStrictLeftOf`.** `strictLeftOf` of two encodings decides Labels' `IsStrictLeftOf`. -/
theorem strictLeftOf_enc (a b : Labels.Label) :
    strictLeftOf (Numbers.HeapCode.mk (Labels.enc a)) (Numbers.HeapCode.mk (Labels.enc b)) =
      decide (Labels.IsStrictLeftOf a b) := by
  sorry

/-- **B3, C = F: the preorder order** (the Haskell's `comparePre`; Prop-Block (iv)): an ancestor-or-self comes first,
and on two labels neither of which is at or below the other, `a` comes first exactly when it is strictly left of `b`. -/
theorem preLe_enc (a b : Labels.Label) :
    (Labels.AncOrSelf a b → preLe (Numbers.HeapCode.mk (Labels.enc a)) (Numbers.HeapCode.mk (Labels.enc b)) = true) ∧
      (¬ Labels.AncOrSelf a b → ¬ Labels.AncOrSelf b a →
        (preLe (Numbers.HeapCode.mk (Labels.enc a)) (Numbers.HeapCode.mk (Labels.enc b)) = true ↔
          Labels.IsStrictLeftOf a b)) := by
  sorry

/-! ### Strict ancestors and internal nodes (Lem-Internal (v)) -/

/-- **B3, C = F: the strict ancestors.** The strict ancestors of the encoding of `x` are the encodings of Labels'
`ancestor (k + 1) x`, `k < |x|`: the parent first, the root last. -/
theorem strictAncestors_enc (x : Labels.Label) :
    strictAncestors (Numbers.HeapCode.mk (Labels.enc x)) =
      (List.range x.length).map fun (k : ℕ) => Numbers.HeapCode.mk (Labels.enc (Labels.ancestor (k + 1) x)) := by
  sorry

/-- **B3, C = F: the internal nodes** (Lem-Internal (v): `I(s)` is the set of strict ancestors of the leaves): a code is
in `internalOf` of the encodings of `ls` exactly when it encodes a strict ancestor (Labels' `IsAncestorOf`) of a label of
`ls`. -/
theorem internalOf_enc (ls : List Labels.Label) (c : Numbers.HeapCode) :
    c ∈ internalOf (ls.map fun (l : Labels.Label) => Numbers.HeapCode.mk (Labels.enc l)) ↔
      ∃ v : Labels.Label, c = Numbers.HeapCode.mk (Labels.enc v) ∧ ∃ x ∈ ls, Labels.IsAncestorOf v x := by
  sorry

/-! ### Antichains: the smart constructor `sortAntichain` -/

/-- **B2: `sortAntichain`'s output is canonical**: on valid codes, an accepted list comes back canonical, a permutation
of itself. -/
theorem sortAntichain_spec {cs : List Numbers.HeapCode} (hv : ∀ c ∈ cs, c.Valid) {a : Antichain}
    (h : sortAntichain cs = Except.ok a) : a.Canonical ∧ a.cells.Perm cs := by
  sorry

/-- **B2**: `sortAntichain` fixes a canonical antichain. -/
theorem sortAntichain_of_canonical {a : Antichain} (ha : a.Canonical) : sortAntichain a.cells = Except.ok a := by
  sorry

/-- **B2: one canonical antichain per set of cells.** -/
theorem antichain_eq_iff {a b : Antichain} (ha : a.Canonical) (hb : b.Canonical) :
    a = b ↔ ∀ c : Numbers.HeapCode, c ∈ a.cells ↔ c ∈ b.cells := by
  sorry

/-- **B5: `sortAntichain`'s refusal**: a refused pair `(a, b)` is two entries of the input, `a` at or above `b`. -/
theorem sortAntichain_error {cs : List Numbers.HeapCode} {a b : Numbers.HeapCode}
    (h : sortAntichain cs = Except.error (a, b)) : a ∈ cs ∧ b ∈ cs ∧ Numbers.isAncestorOrSelf a b = true := by
  sorry

/-- **B8 and B3, C = F: `sortAntichain` accepts exactly the antichains.** On the encodings of `ls` it succeeds exactly
when the labels are distinct and form an antichain (Union's `Antichain`), and its cells are then strictly left-right
sorted (Lem-Order (b)). -/
theorem sortAntichain_enc (ls : List Labels.Label) :
    ((∃ a : Antichain,
        sortAntichain (ls.map fun (l : Labels.Label) => Numbers.HeapCode.mk (Labels.enc l)) = Except.ok a) ↔
        ls.Nodup ∧ ProveDog.RegularPaving.Union.Antichain ls.toFinset) ∧
      ∀ a : Antichain,
        sortAntichain (ls.map fun (l : Labels.Label) => Numbers.HeapCode.mk (Labels.enc l)) = Except.ok a →
          a.cells.Pairwise fun (x y : Numbers.HeapCode) =>
            Labels.IsStrictLeftOf (Labels.dec x.val) (Labels.dec y.val) := by
  sorry

/-! ### Pavings: the smart constructor `mkPaving`, the leaves and the union (Lem-Internal, Prop-Union) -/

/-- **B2: `mkPaving`'s output is canonical**, and holds the input's codes. -/
theorem mkPaving_spec {i : List Numbers.HeapCode} {p : Paving} (h : mkPaving i = some p) :
    p.Canonical ∧ ∀ c : Numbers.HeapCode, c ∈ p.splits ↔ c ∈ i := by
  sorry

/-- **B2**: `mkPaving` fixes a canonical paving. -/
theorem mkPaving_of_canonical {p : Paving} (hp : p.Canonical) : mkPaving p.splits = some p := by
  sorry

/-- **B2: one canonical paving per set of internal nodes.** With `pavingUnion_enc` it carries Union's `union_monoid`
(Prop-Union's commutative monoid, `rootPaving` its identity) to the canonical pavings. -/
theorem paving_eq_iff {p q : Paving} (hp : p.Canonical) (hq : q.Canonical) :
    p = q ↔ ∀ c : Numbers.HeapCode, c ∈ p.splits ↔ c ∈ q.splits := by
  sorry

/-- **B8, C = F: `mkPaving` accepts exactly the ancestor-closed sets** (Lem-Internal (i): a finite set of nodes is the
internal-node set of a paving exactly when it is closed under taking ancestors, ThresholdPaving's `AncClosed`). -/
theorem mkPaving_enc (I : List Labels.Label) :
    (∃ p : Paving, mkPaving (I.map fun (l : Labels.Label) => Numbers.HeapCode.mk (Labels.enc l)) = some p) ↔
      ThresholdPaving.AncClosed (· ∈ I.toFinset) := by
  sorry

/-- **B6, B2: the root paving** (Prop-Union's identity `s₀`): canonical, and its one leaf is the root (as Union's
`union_monoid` has `leavesOf ∅ = {[]}`). -/
theorem rootPaving_spec :
    rootPaving.Canonical ∧ pavingLeaves rootPaving = [Numbers.HeapCode.mk (Labels.enc [])] := by
  sorry

/-- **B2**: `pavingOf` returns a canonical paving, on any codes. -/
theorem pavingOf_canonical (ls : List Numbers.HeapCode) : (pavingOf ls).Canonical := by
  sorry

/-- **B3, C = F: the leaves.** For a canonical paving whose internal nodes encode the finite set `I`, `pavingLeaves` holds
exactly the encodings of ThresholdPaving's `leavesOf I`, strictly left-right sorted (the left-to-right order of the
leaves, sec-catalan). -/
theorem pavingLeaves_enc {p : Paving} (hp : p.Canonical) {I : Finset Labels.Label}
    (hI : ∀ c : Numbers.HeapCode, c ∈ p.splits ↔ ∃ l ∈ I, c = Numbers.HeapCode.mk (Labels.enc l)) :
    (∀ c : Numbers.HeapCode,
        c ∈ pavingLeaves p ↔ ∃ l ∈ ThresholdPaving.leavesOf I, c = Numbers.HeapCode.mk (Labels.enc l)) ∧
      (pavingLeaves p).Pairwise fun (x y : Numbers.HeapCode) =>
        Labels.IsStrictLeftOf (Labels.dec x.val) (Labels.dec y.val) := by
  sorry

/-- **B2**: `pavingUnion` keeps pavings canonical. -/
theorem pavingUnion_canonical {p q : Paving} (hp : p.Canonical) (hq : q.Canonical) : (pavingUnion p q).Canonical := by
  sorry

/-- **B3, C = F: the union of pavings** (Prop-Union: `I(s⁽¹⁾ ∪ s⁽²⁾) = I(s⁽¹⁾) ∪ I(s⁽²⁾)`): when the internal nodes of
`p` and `q` encode `I₁` and `I₂`, those of `pavingUnion p q` encode `I₁ ∪ I₂`. -/
theorem pavingUnion_enc {p q : Paving} {I₁ I₂ : Finset Labels.Label}
    (h₁ : ∀ c : Numbers.HeapCode, c ∈ p.splits ↔ ∃ l ∈ I₁, c = Numbers.HeapCode.mk (Labels.enc l))
    (h₂ : ∀ c : Numbers.HeapCode, c ∈ q.splits ↔ ∃ l ∈ I₂, c = Numbers.HeapCode.mk (Labels.enc l))
    (c : Numbers.HeapCode) :
    c ∈ (pavingUnion p q).splits ↔ ∃ l ∈ I₁ ∪ I₂, c = Numbers.HeapCode.mk (Labels.enc l) := by
  sorry

/-! ### The sparse union, the operation, the completion and refinement (Prop-SparseUnion, Dfn-Operate) -/

/-- **B3, C = F: the sparse union is the sparse closure** (Dfn-Closure and Prop-SparseUnion: `U(A, B) = cl(A ∪ B)`,
emitted in left-right order as in (iii)): `rpUnion` of the encodings of `A` and `B` holds exactly the encodings of the
cells of SparseUnion's `cl(A ∪ B)` (`InCl`), strictly left-right sorted. No antichain hypothesis: for every finite set
`N`, the leaves at or below an element of `N` of the paving whose internal nodes are the strict ancestors of `N` are
`cl(N)`. -/
theorem rpUnion_enc (A B : List Labels.Label) :
    (∀ c : Numbers.HeapCode,
        c ∈ rpUnion (A.map fun (a : Labels.Label) => Numbers.HeapCode.mk (Labels.enc a))
            (B.map fun (b : Labels.Label) => Numbers.HeapCode.mk (Labels.enc b)) ↔
          ∃ l : Labels.Label,
            c = Numbers.HeapCode.mk (Labels.enc l) ∧ SparseUnion.InCl (A.toFinset ∪ B.toFinset) l) ∧
      (rpUnion (A.map fun (a : Labels.Label) => Numbers.HeapCode.mk (Labels.enc a))
          (B.map fun (b : Labels.Label) => Numbers.HeapCode.mk (Labels.enc b))).Pairwise
        fun (x y : Numbers.HeapCode) => Labels.IsStrictLeftOf (Labels.dec x.val) (Labels.dec y.val) := by
  sorry

/-- **B3, C = F: `valueAt` is Dfn-Operate's `f↑`** (Union's `UpVal`): at a node `u` that lies in or is disjoint from
every label of `ls` (where `f↑` is defined), `valueAt` on the stored leaves `(enc a, f a)`, read at the background `e`
where it finds none, is a value of `f↑` at `u`. -/
theorem valueAt_upVal {α : Type} (ls : List Labels.Label) (f : Labels.Label → α) (e : α) {u : Labels.Label}
    (hu : ∀ a ∈ ls, SparseUnion.Disj u a ∨ Labels.AncOrSelf a u) :
    ProveDog.RegularPaving.Union.UpVal ls.toFinset f e u
      ((valueAt (ls.map fun (a : Labels.Label) => (Numbers.HeapCode.mk (Labels.enc a), f a))
          (Numbers.HeapCode.mk (Labels.enc u))).getD e) := by
  sorry

/-- **B3, C = F: `mrpOperate` is Dfn-Operate on `U(A, B)`** (one background `e` for both operands, no cell dropped): for
sparse MRPs whose supports `A` and `B` are antichains (Dfn-Sparse), the cells of `mrpOperate` are `rpUnion`'s, and it
holds `(enc u, v)` exactly when `u` is a cell of SparseUnion's `cl(A ∪ B)` and `v = f₁↑(u) ⋆ f₂↑(u)` (Union's
`OpVal`). -/
theorem mrpOperate_enc {α : Type} (A B : List Labels.Label) (f₁ f₂ : Labels.Label → α) (star : α → α → α) (e : α)
    (hA : ProveDog.RegularPaving.Union.Antichain A.toFinset)
    (hB : ProveDog.RegularPaving.Union.Antichain B.toFinset) :
    (mrpOperate star e (A.map fun (a : Labels.Label) => (Numbers.HeapCode.mk (Labels.enc a), f₁ a))
          (B.map fun (b : Labels.Label) => (Numbers.HeapCode.mk (Labels.enc b), f₂ b))).map Prod.fst =
        rpUnion (A.map fun (a : Labels.Label) => Numbers.HeapCode.mk (Labels.enc a))
          (B.map fun (b : Labels.Label) => Numbers.HeapCode.mk (Labels.enc b)) ∧
      ∀ (u : Labels.Label) (v : α),
        (Numbers.HeapCode.mk (Labels.enc u), v) ∈
            mrpOperate star e (A.map fun (a : Labels.Label) => (Numbers.HeapCode.mk (Labels.enc a), f₁ a))
              (B.map fun (b : Labels.Label) => (Numbers.HeapCode.mk (Labels.enc b), f₂ b)) ↔
          SparseUnion.InCl (A.toFinset ∪ B.toFinset) u ∧
            ProveDog.RegularPaving.Union.OpVal A.toFinset B.toFinset f₁ f₂ star e u v := by
  sorry

/-- **B2**: `minimalCompletion` returns a canonical antichain, on any input. -/
theorem minimalCompletion_canonical (a : Antichain) : (minimalCompletion a).Canonical := by
  sorry

/-- **B3, C = F: the minimal completion** (sec-sparse: "the paving whose internal nodes are the strict ancestors of the
support has as leaves the support and the gaps between its elements"): the completion of the encodings of `ls` holds
exactly the encodings of the leaves (ThresholdPaving's `LeafOf`) of the tree whose internal nodes are the strict
ancestors of `ls`; when `ls` is an antichain, each of its labels is one of them. -/
theorem minimalCompletion_enc (ls : List Labels.Label) :
    (∀ c : Numbers.HeapCode,
        c ∈ (minimalCompletion
            (Antichain.mk (ls.map fun (l : Labels.Label) => Numbers.HeapCode.mk (Labels.enc l)))).cells ↔
          ∃ v : Labels.Label, c = Numbers.HeapCode.mk (Labels.enc v) ∧
            ThresholdPaving.LeafOf (fun (w : Labels.Label) => ∃ x ∈ ls, Labels.IsAncestorOf w x) v) ∧
      (ProveDog.RegularPaving.Union.Antichain ls.toFinset → ∀ y ∈ ls,
        Numbers.HeapCode.mk (Labels.enc y) ∈
          (minimalCompletion
            (Antichain.mk (ls.map fun (l : Labels.Label) => Numbers.HeapCode.mk (Labels.enc l)))).cells) := by
  sorry

/-- **B3, C = F: `refines` decides ancestry**: on encodings, `refines fine coarse` holds exactly when every label of
`fine` lies at or below a label of `coarse`. -/
theorem refines_enc (fine coarse : List Labels.Label) :
    refines (fine.map fun (l : Labels.Label) => Numbers.HeapCode.mk (Labels.enc l))
        (coarse.map fun (l : Labels.Label) => Numbers.HeapCode.mk (Labels.enc l)) = true ↔
      ∀ f ∈ fine, ∃ c ∈ coarse, Labels.AncOrSelf c f := by
  sorry

/-- **B3, C = F: `refines` on leaves is Union's `Refines`**: for canonical pavings whose internal nodes encode `I` and
`J`, the leaves of the second refine those of the first exactly when `J` refines `I`. -/
theorem refines_pavingLeaves {p q : Paving} (hp : p.Canonical) (hq : q.Canonical) {I J : Finset Labels.Label}
    (hI : ∀ c : Numbers.HeapCode, c ∈ p.splits ↔ ∃ l ∈ I, c = Numbers.HeapCode.mk (Labels.enc l))
    (hJ : ∀ c : Numbers.HeapCode, c ∈ q.splits ↔ ∃ l ∈ J, c = Numbers.HeapCode.mk (Labels.enc l)) :
    refines (pavingLeaves q) (pavingLeaves p) = true ↔ ProveDog.RegularPaving.Union.Refines J I := by
  sorry

/-! ### Lem-Order (c): `subtreeAt` -/

/-- **B6: Lem-Order (c), the interval.** Let the labels `ls` (`ℓ_0, ..., ℓ_{N-1}`) be listed in left-right order with
equal entries adjacent (their distinct entries an antichain), and let no `ℓ_i` be a strict ancestor of `u`. Then
`subtreeAt` returns `(lo, up)` with `lo ≤ up ≤ N`, and `I(u) = {i : ℓ_i ⊑ u}` is the interval `[lo, up)` (an empty one
is `(0, 0)`, the code's `normalise`). -/
theorem lem_order_c {ls : List Labels.Label}
    (hs : ls.Pairwise fun (a b : Labels.Label) => a = b ∨ Labels.IsStrictLeftOf a b) {u : Labels.Label}
    (hu : ∀ l ∈ ls, ¬ Labels.IsAncestorOf l u) :
    ∃ lo up : ℕ,
      subtreeAt (ls.map fun (l : Labels.Label) => Numbers.HeapCode.mk (Labels.enc l))
          (Numbers.HeapCode.mk (Labels.enc u)) = (lo, up) ∧
        lo ≤ up ∧ up ≤ ls.length ∧
          ∀ (i : ℕ) (hi : i < ls.length), (lo ≤ i ∧ i < up) ↔ Labels.AncOrSelf u ls[i] := by
  sorry

/-- **B6: Lem-Order (c), the count.** `subtreeAt` evaluates label predicates at most `2(⌈log₂ N⌉ + 1)` times
(`⌈log₂ N⌉` is `Nat.clog 2 N`), on every list and node: each of its two searches halves its range, rounding up,
at each evaluation until one index is left, then tests that index once. -/
theorem lem_order_c_count (ls : List Numbers.HeapCode) (u : Numbers.HeapCode) :
    subtreeAtEvals ls u ≤ 2 * (Nat.clog 2 ls.length + 1) := by
  sorry

end ProveDog.RegularPaving.Pavings
