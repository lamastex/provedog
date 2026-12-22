/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.RegularPaving.Canonical
public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import ProveDogDefs.ProveDog.RegularPaving.ThresholdPaving
public import Mathlib.Data.Set.Defs
public import Mathlib.Logic.Function.Basic
public import Mathlib.Data.Finset.Erase
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Nat
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Dedup
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Finset.Range
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Max

/-!
# The canonical form of a mapped regular paving: the statements (the Statements layer)

Map home: ProveDog.ProveDog.RegularPaving.Canonical. Of the three layers (definitions, statements, proofs), this is
the `ProveDogStatements` layer: every theorem of the proof module, with the SAME name and statement and a
`sorry` body. It imports only Defs layers and Mathlib, never the proof module, and it is never imported together with
the proof module. It is its own Lake target, outside `lake check` (`sorryAx` is not a standard axiom): comparator's
challenge side, the proof module its solution side. It imports the same Mathlib files as the proof module, less the
tactic files, so that each statement elaborates to the same term on both sides. The statements mention the
definitions of this module and those of Labels (`Label`, `truncate`, `parent`, `AncOrSelf`, `IsStrictLeftOf`) and of
ThresholdPaving (`AncClosed`, `leavesOf`, `IsCherry`), whose Defs layers are imported and whose namespaces are opened
here; no statement names a declaration of PropBlock or SparseUnion, which the proof module opens for its proofs only.

Split from ProveDog's v4.32 development module `L1MDE.Canonical` (namespace `ProveDog.L1MDE.Canonical`). The
declarations move from the namespace `ProveDog.L1MDE.Canonical` to
`ProveDog.RegularPaving.Canonical`; the statements are unchanged. `IsCherry`, named in the statements of
`terminal_eq_canonical`, `mergeAt_noCherry` and `minimiseAt_noCherry`, is the same definition as before, now
ThresholdPaving's (it moved there from the v4.32 development module `L1MDE.Exact`).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

public section

namespace ProveDog.RegularPaving.Canonical

open ProveDog.RegularPaving.Labels ProveDog.RegularPaving.ThresholdPaving

variable {X A B : Type*}

/-! ### The root box, functions on it, and `𝒩(φ)` -/

/-- A point in the cell of `b :: u` lies in the cell of `u`. -/
theorem Scheme.mem_parent (K : Scheme X) {b : Bool} {u : Label} {x : X} (hx : x ∈ K.cell (b :: u)) :
    x ∈ K.cell u := by
  sorry

/-- For every label `t`, a point in the cell of `t ++ a` lies in the cell of `a`. -/
theorem Scheme.mem_of_suffix (K : Scheme X) {a : Label} {x : X} :
    ∀ t : Label, x ∈ K.cell (t ++ a) → x ∈ K.cell a := by
  sorry

/-- Cells along a path are nested. -/
theorem Scheme.mem_of_ancOrSelf (K : Scheme X) {a u : Label} {x : X} (h : AncOrSelf a u) (hx : x ∈ K.cell u) :
    x ∈ K.cell a := by
  sorry

/-- Two cells with a common point are nested. -/
theorem Scheme.nested_of_mem (K : Scheme X) {a b : Label} {x : X} (ha : x ∈ K.cell a) (hb : x ∈ K.cell b) :
    AncOrSelf a b ∨ AncOrSelf b a := by
  sorry

/-! ### Labels -/

/-- The root `[]` is an ancestor-or-self of every label. -/
theorem ancOrSelf_nil (w : Label) : AncOrSelf [] w := by
  sorry

/-- A child `b :: u` is not an ancestor-or-self of `u`. -/
theorem not_anc_child (b : Bool) (u : Label) : ¬ AncOrSelf (b :: u) u := by
  sorry

/-- No node lies below both children of `u`. -/
theorem not_anc_both {u v : Label} (h1 : AncOrSelf (false :: u) v) (h2 : AncOrSelf (true :: u) v) : False := by
  sorry

/-- If `a = b :: u`, then `u` is an ancestor-or-self of `a`. -/
theorem anc_of_eq_cons {a u : Label} {b : Bool} (h : a = b :: u) : AncOrSelf u a := by
  sorry

/-- A node at or below `u` is `u` or lies at or below one of its children. -/
theorem below_cases {u r : Label} (h : AncOrSelf u r) :
    r = u ∨ AncOrSelf (false :: u) r ∨ AncOrSelf (true :: u) r := by
  sorry

/-! ### Lem-Terminal and Thm-Canonical (i), (ii) -/

/-- If `φ` is constant on the cell of `a` and `a` is an ancestor-or-self of `u`, then `φ` is constant on the cell of
`u`. -/
theorem constOn_of_ancOrSelf {K : Scheme X} {φ : X → A} {a u : Label} (h : AncOrSelf a u)
    (hc : ConstOn K φ a) : ConstOn K φ u := by
  sorry

/-- If the MRP `(I, f)` represents `φ`, then `φ` is constant on the cell of every leaf `l ∈ leavesOf I`. -/
theorem constOn_of_represents {K : Scheme X} {φ : X → A} {I : Finset Label} {f : Label → A}
    (hrep : Represents K φ I f) {l : Label} (hl : l ∈ leavesOf I) : ConstOn K φ l := by
  sorry

/-- **Thm-Canonical (i), ancestors.** If `φ` is not constant on a cell, it is not constant on any larger cell:
`𝒩(φ)` is closed under taking ancestors. -/
theorem nset_ancClosed (K : Scheme X) (φ : X → A) : AncClosed (NSet K φ) := by
  sorry

/-- **Lem-Terminal, first part.** If `φ` is constant on the leaves of `s`, then `𝒩(φ) ⊆ I(s)`. -/
theorem nset_subset {K : Scheme X} {φ : X → A} {I : Finset Label} (hI : AncClosed (· ∈ I))
    (hrep : ∀ l ∈ leavesOf I, ConstOn K φ l) {u : Label} (hu : NSet K φ u) : u ∈ I := by
  sorry

/-- **Lem-Terminal (`terminal_eq_canonical`).** If `φ` is constant on the leaves of `s` and no cherry of `s` has two
leaves on which `φ` takes the same value, then `I(s) = 𝒩(φ)`. -/
theorem terminal_eq_canonical (K : Scheme X) {φ : X → A} {I : Finset Label} (hI : AncClosed (· ∈ I))
    (hrep : ∀ l ∈ leavesOf I, ConstOn K φ l)
    (hcherry : ∀ u, IsCherry I u →
      ¬ ∃ a, (∀ x ∈ K.cell (false :: u), φ x = a) ∧ ∀ x ∈ K.cell (true :: u), φ x = a) :
    ∀ u, u ∈ I ↔ NSet K φ u := by
  sorry

/-- **Thm-Canonical (i).** For `φ ∈ F_A`, `𝒩(φ)` is a finite set closed under ancestors, so it is the internal-node set
of exactly one paving `s*(φ)`, and `φ` is constant on each leaf of `s*(φ)`. -/
theorem thm_canonical_i {K : Scheme X} {φ : X → A} (hF : InF K φ) :
    ∃ N : Finset Label, (∀ u, u ∈ N ↔ NSet K φ u) ∧ AncClosed (· ∈ N) ∧ (∀ l ∈ leavesOf N, ConstOn K φ l) ∧
      ∀ N' : Finset Label, (∀ u, u ∈ N' ↔ NSet K φ u) → N' = N := by
  sorry

/-- **Thm-Canonical (ii).** A paving `s` represents `φ` exactly when `I(s) ⊇ 𝒩(φ)`. -/
theorem thm_canonical_ii {K : Scheme X} {φ : X → A} {I : Finset Label} (hI : AncClosed (· ∈ I)) :
    (∀ l ∈ leavesOf I, ConstOn K φ l) ↔ ∀ u, NSet K φ u → u ∈ I := by
  sorry

/-- **Thm-Canonical (ii), fewest leaves.** Every paving that represents `φ` refines `s*(φ)` and has at least as many
leaves, with equality only for `s*(φ)` itself. -/
theorem thm_canonical_ii_min {K : Scheme X} {φ : X → A} {N I : Finset Label} (hN : ∀ u, u ∈ N ↔ NSet K φ u)
    (hNc : AncClosed (· ∈ N)) (hI : AncClosed (· ∈ I)) (hrep : ∀ l ∈ leavesOf I, ConstOn K φ l) :
    N ⊆ I ∧ (leavesOf N).card ≤ (leavesOf I).card ∧ ((leavesOf I).card = (leavesOf N).card → I = N) := by
  sorry

/-! ### MinimiseLeaves, pointer form: the post-order pass -/

/-- With `n + 1` levels, the call at `u` returns `st` unchanged when `u ∉ st.1`; otherwise it runs the calls with `n`
levels on `false :: u` and then `true :: u`, then the merge at `u`. -/
theorem minimiseAt_succ [DecidableEq A] (n : ℕ) (u : Label) (st : Finset Label × (Label → A)) :
    minimiseAt (n + 1) u st =
      if u ∈ st.1 then mergeAt u (minimiseAt n (true :: u) (minimiseAt n (false :: u) st)) else st := by
  sorry

/-- `Function.update f u a` takes the value `a` at `u`. -/
theorem upd_self (f : Label → A) (u : Label) (a : A) : Function.update f u a u = a := by
  sorry

/-- `Function.update f u a` agrees with `f` at every `v ≠ u`. -/
theorem upd_ne {f : Label → A} {u v : Label} {a : A} (h : v ≠ u) : Function.update f u a v = f v := by
  sorry

/-- The merge at `u` only removes internal nodes: `(mergeAt u st).1 ⊆ st.1`. -/
theorem mergeAt_sub [DecidableEq A] (u : Label) (st : Finset Label × (Label → A)) : (mergeAt u st).1 ⊆ st.1 := by
  sorry

/-- For `v ≠ u`, the merge at `u` changes neither whether `v` is an internal node nor the value at `v`. -/
theorem mergeAt_frame [DecidableEq A] {u v : Label} (st : Finset Label × (Label → A)) (hv : v ≠ u) :
    (v ∈ (mergeAt u st).1 ↔ v ∈ st.1) ∧ (mergeAt u st).2 v = st.2 v := by
  sorry

/-- An internal node `w` that survives the merge at `u` keeps its value: `(mergeAt u st).2 w = st.2 w`. -/
theorem mergeAt_vals [DecidableEq A] {u w : Label} (st : Finset Label × (Label → A))
    (hw : w ∈ (mergeAt u st).1) : (mergeAt u st).2 w = st.2 w := by
  sorry

/-- If the internal-node set `st.1` is ancestor-closed and contains `u`, the merge at `u` keeps it ancestor-closed. -/
theorem mergeAt_ancClosed [DecidableEq A] {u : Label} {st : Finset Label × (Label → A)}
    (hI : AncClosed (· ∈ st.1)) (hu : u ∈ st.1) : AncClosed (· ∈ (mergeAt u st).1) := by
  sorry

/-- A merge keeps the represented function. -/
theorem mergeAt_represents [DecidableEq A] {K : Scheme X} {φ : X → A} {u : Label}
    {st : Finset Label × (Label → A)} (hI : AncClosed (· ∈ st.1)) (hu : u ∈ st.1)
    (hrep : Represents K φ st.1 st.2) : Represents K φ (mergeAt u st).1 (mergeAt u st).2 := by
  sorry

/-- If no cherry strictly below `u` has equal leaf values, none at or below `u` has after the test at `u`. -/
theorem mergeAt_noCherry [DecidableEq A] {u : Label} {st : Finset Label × (Label → A)}
    (hreg : ∀ v, v ≠ u → AncOrSelf u v → IsCherry st.1 v → st.2 (false :: v) ≠ st.2 (true :: v))
    {w : Label} (huw : AncOrSelf u w) (hw : IsCherry (mergeAt u st).1 w) :
    (mergeAt u st).2 (false :: w) ≠ (mergeAt u st).2 (true :: w) := by
  sorry

/-- The call at `u` with `n` levels only removes internal nodes: `(minimiseAt n u st).1 ⊆ st.1`. -/
theorem minimiseAt_sub [DecidableEq A] :
    ∀ (n : ℕ) (u : Label) (st : Finset Label × (Label → A)), (minimiseAt n u st).1 ⊆ st.1 := by
  sorry

/-- The call at `u` changes nothing outside the subtree at `u`. -/
theorem minimiseAt_frame [DecidableEq A] :
    ∀ (n : ℕ) (u : Label) (st : Finset Label × (Label → A)) (v : Label), ¬ AncOrSelf u v →
      (v ∈ (minimiseAt n u st).1 ↔ v ∈ st.1) ∧ (minimiseAt n u st).2 v = st.2 v := by
  sorry

/-- The surviving internal nodes keep their values. -/
theorem minimiseAt_vals [DecidableEq A] :
    ∀ (n : ℕ) (u : Label) (st : Finset Label × (Label → A)) (w : Label),
      w ∈ (minimiseAt n u st).1 → (minimiseAt n u st).2 w = st.2 w := by
  sorry

/-- If the internal-node set `st.1` is ancestor-closed, so is the internal-node set of `minimiseAt n u st`. -/
theorem minimiseAt_ancClosed [DecidableEq A] :
    ∀ (n : ℕ) (u : Label) (st : Finset Label × (Label → A)), AncClosed (· ∈ st.1) →
      AncClosed (· ∈ (minimiseAt n u st).1) := by
  sorry

/-- Every merge keeps the represented function. -/
theorem minimiseAt_represents [DecidableEq A] {K : Scheme X} {φ : X → A} :
    ∀ (n : ℕ) (u : Label) (st : Finset Label × (Label → A)), AncClosed (· ∈ st.1) →
      Represents K φ st.1 st.2 → Represents K φ (minimiseAt n u st).1 (minimiseAt n u st).2 := by
  sorry

/-- **The post-order pass.** With enough levels of recursion, after the call at `u` no cherry at or below `u` has
equal leaf values: at the test of a cherry both recursive calls had returned, and nothing below it changes later. -/
theorem minimiseAt_noCherry [DecidableEq A] :
    ∀ (n : ℕ) (u : Label) (st : Finset Label × (Label → A)), AncClosed (· ∈ st.1) →
      (∀ w ∈ st.1, AncOrSelf u w → w.length < u.length + n) →
      ∀ w, AncOrSelf u w → IsCherry (minimiseAt n u st).1 w →
        (minimiseAt n u st).2 (false :: w) ≠ (minimiseAt n u st).2 (true :: w) := by
  sorry

/-- **Thm-Canonical (iii), pointer form.** For every MRP `(I, f)` representing `φ` (in either form), MinimiseLeaves
returns the internal-node set `𝒩(φ)` of `s*(φ)` with the values of `φ` on its leaves, and leaves the values of the
surviving internal nodes as they were; its internal nodes are among the old ones. -/
theorem thm_canonical_iii [DecidableEq A] {K : Scheme X} {φ : X → A} {I : Finset Label} {f : Label → A}
    (hI : AncClosed (· ∈ I)) (hrep : Represents K φ I f) :
    (∀ u, u ∈ (minimiseLeaves I f).1 ↔ NSet K φ u) ∧
      Represents K φ (minimiseLeaves I f).1 (minimiseLeaves I f).2 ∧
      (∀ u ∈ (minimiseLeaves I f).1, (minimiseLeaves I f).2 u = f u) ∧ (minimiseLeaves I f).1 ⊆ I := by
  sorry

/-- **Thm-Canonical (iii), uniqueness.** Two MRPs representing one function have the same canonical shape and the
same leaf values. -/
theorem canonical_unique [DecidableEq A] {K : Scheme X} {φ : X → A} {I J : Finset Label} {f g : Label → A}
    (hI : AncClosed (· ∈ I)) (hJ : AncClosed (· ∈ J)) (hf : Represents K φ I f) (hg : Represents K φ J g) :
    (minimiseLeaves I f).1 = (minimiseLeaves J g).1 ∧
      ∀ l ∈ leavesOf (minimiseLeaves I f).1, (minimiseLeaves I f).2 l = (minimiseLeaves J g).2 l := by
  sorry

/-! ### Prop-Transform (v) -/

/-- MRPTransform represents `τ ∘ φ` (Prop-Transform (i), used for (v)). -/
theorem transform_represents {K : Scheme X} {φ : X → A} {I : Finset Label} {f : Label → A} (τ : A → B)
    (hrep : Represents K φ I f) : Represents K (fun x => τ (φ x)) I (fun u => τ (f u)) := by
  sorry

/-- **Prop-Transform (v).** Up to the values at internal nodes,
`MinimiseLeaves(MRPTransform(f, τ)) = MinimiseLeaves(MRPTransform(MinimiseLeaves(f), τ))`: the same internal-node set
and the same leaf values. -/
theorem prop_transform_v [DecidableEq A] [DecidableEq B] {K : Scheme X} {φ : X → A} {I : Finset Label}
    {f : Label → A} (τ : A → B) (hI : AncClosed (· ∈ I)) (hrep : Represents K φ I f) :
    (minimiseLeaves I (fun u => τ (f u))).1 =
        (minimiseLeaves (minimiseLeaves I f).1 (fun u => τ ((minimiseLeaves I f).2 u))).1 ∧
      ∀ l ∈ leavesOf (minimiseLeaves I (fun u => τ (f u))).1,
        (minimiseLeaves I (fun u => τ (f u))).2 l =
          (minimiseLeaves (minimiseLeaves I f).1 (fun u => τ ((minimiseLeaves I f).2 u))).2 l := by
  sorry

/-- **Prop-Transform (v), injective maps.** If `τ` is injective, MRPTransform maps a canonical MRP (internal-node set
`𝒩` of the function it represents) to a canonical MRP. -/
theorem prop_transform_v_inj {K : Scheme X} {φ : X → A} {I : Finset Label} {f : Label → A} {τ : A → B}
    (hτ : Function.Injective τ) (hrep : Represents K φ I f) (hcan : ∀ u, u ∈ I ↔ NSet K φ u) :
    Represents K (fun x => τ (φ x)) I (fun u => τ (f u)) ∧ ∀ u, u ∈ I ↔ NSet K (fun x => τ (φ x)) u := by
  sorry

/-! ### MinimiseLeaves, leaf-list form: the stack pass -/

/-- Pushing `q` onto the empty stack gives the stack `[q]`. -/
theorem reduce_nil [DecidableEq A] (q : Label × A) : stackReduce q [] = [q] := by
  sorry

/-- Pushing `q` onto `p :: S` gives the result of pushing `(parent q.1, q.2)` onto `S` when `SibEq p q`, and
`q :: p :: S` otherwise. -/
theorem reduce_cons [DecidableEq A] (q p : Label × A) (S : List (Label × A)) :
    stackReduce q (p :: S) = if SibEq p q then stackReduce (parent q.1, q.2) S else q :: p :: S := by
  sorry

/-- The stack pass with no input left returns the stack `S` unchanged. -/
theorem pass_nil [DecidableEq A] (S : List (Label × A)) : stackPass S [] = S := by
  sorry

/-- The stack pass from `S` over `x :: xs` is the stack pass from `stackReduce x S` over `xs`. -/
theorem pass_cons [DecidableEq A] (S : List (Label × A)) (x : Label × A) (xs : List (Label × A)) :
    stackPass S (x :: xs) = stackPass (stackReduce x S) xs := by
  sorry

/-- No entry `q` satisfies `SibEq q q`. -/
theorem not_sibEq_self (q : Label × A) : ¬ SibEq q q := by
  sorry

/-- An entry `p` at `false :: u` and an entry `q` at `true :: u` with equal values satisfy `SibEq p q`. -/
theorem sibEq_of {u : Label} {p q : Label × A} (hp : p.1 = false :: u) (hq : q.1 = true :: u)
    (hv : p.2 = q.2) : SibEq p q := by
  sorry

/-- If `SibEq p q`, the label of `p` is strictly left of the label of `q`. -/
theorem sibEq_strictLeft {p q : Label × A} (h : SibEq p q) : IsStrictLeftOf p.1 q.1 := by
  sorry

/-- Nothing lies strictly between two siblings in the left-right order without meeting one of them. -/
theorem sib_adjacent {a c : Label × A} {b : Label} (h : SibEq a c) (h1 : IsStrictLeftOf a.1 b)
    (h2 : IsStrictLeftOf b c.1) : False := by
  sorry

/-- A node left of `uL` is left of `u`. -/
theorem strictLeft_parent_of_left {r a u : Label} (ha : a = false :: u) (h : IsStrictLeftOf r a) :
    IsStrictLeftOf r u := by
  sorry

/-- A node right of `uR` is right of `u`. -/
theorem strictLeft_parent_of_right {a u r : Label} (ha : a = true :: u) (h : IsStrictLeftOf a r) :
    IsStrictLeftOf u r := by
  sorry

/-- If the stack `p :: S` satisfies the invariants `StackInv K φ P xs`, so does its tail `S`. -/
theorem StackInv.tail {K : Scheme X} {φ : X → A} {P : A → Prop} {xs : List (Label × A)} {p : Label × A}
    {S : List (Label × A)} (h : StackInv K φ P xs (p :: S)) : StackInv K φ P xs S := by
  sorry

/-- **One push and its while loop keep the invariants**, and every node at or below the pushed entry or an old entry
lies at or below a new entry. -/
theorem reduce_spec [DecidableEq A] {K : Scheme X} {φ : X → A} {P : A → Prop} {xs : List (Label × A)} :
    ∀ (S : List (Label × A)) (q : Label × A), StackInv K φ P xs S → (∀ p ∈ S, IsStrictLeftOf p.1 q.1) →
      (∀ x ∈ K.cell q.1, φ x = q.2) → P q.2 → (∀ r ∈ xs, IsStrictLeftOf q.1 r.1) →
      StackInv K φ P xs (stackReduce q S) ∧
        ∀ l, (AncOrSelf q.1 l ∨ ∃ p ∈ S, AncOrSelf p.1 l) → ∃ p ∈ stackReduce q S, AncOrSelf p.1 l := by
  sorry

/-- **The stack pass keeps the invariants**, and every input leaf lies at or below an entry of the final stack. -/
theorem pass_spec [DecidableEq A] {K : Scheme X} {φ : X → A} {P : A → Prop} :
    ∀ (xs S : List (Label × A)), xs.Pairwise (fun p q => IsStrictLeftOf p.1 q.1) →
      (∀ r ∈ xs, ∀ x ∈ K.cell r.1, φ x = r.2) → (∀ r ∈ xs, P r.2) → StackInv K φ P xs S →
      StackInv K φ P [] (stackPass S xs) ∧
        ∀ l, ((∃ p ∈ S, AncOrSelf p.1 l) ∨ ∃ r ∈ xs, AncOrSelf r.1 l) → ∃ p ∈ stackPass S xs, AncOrSelf p.1 l := by
  sorry

/-! ### The paving `s_F` of the final stack -/

/-- In a list pairwise related by `R`, any two members `a` and `b` satisfy `a = b`, `R a b` or `R b a`. -/
theorem stack_pairwise_or {α : Type*} {R : α → α → Prop} :
    ∀ (l : List α), l.Pairwise R → ∀ a ∈ l, ∀ b ∈ l, a = b ∨ R a b ∨ R b a := by
  sorry

/-- Two entries of a sorted stack whose labels are nested are the same entry. -/
theorem entry_eq_of_nested {F : List (Label × A)} (hF : F.Pairwise fun q p => IsStrictLeftOf p.1 q.1)
    {p p' : Label × A} (hp : p ∈ F) (hp' : p' ∈ F) (h : AncOrSelf p.1 p'.1) : p = p' := by
  sorry

/-- `u ∈ ancSet F` exactly when `u = truncate k p.1` for some entry `p ∈ F` and some `k < p.1.length`. -/
theorem mem_ancSet {F : List (Label × A)} {u : Label} :
    u ∈ ancSet F ↔ ∃ p ∈ F, ∃ k < p.1.length, truncate k p.1 = u := by
  sorry

/-- `ancSet F` is closed under taking ancestors. -/
theorem ancClosed_ancSet (F : List (Label × A)) : AncClosed (· ∈ ancSet F) := by
  sorry

/-- Every entry of a sorted stack is a leaf of `s_F`. -/
theorem stack_leaf {F : List (Label × A)} (hF : F.Pairwise fun q p => IsStrictLeftOf p.1 q.1) {p : Label × A}
    (hp : p ∈ F) : p.1 ∈ leavesOf (ancSet F) := by
  sorry

/-- A leaf of `s_F` nested with an entry is that entry: the other leaves (the gaps) are disjoint from every entry. -/
theorem stack_leaf_eq {F : List (Label × A)} (hF : F.Pairwise fun q p => IsStrictLeftOf p.1 q.1) {l : Label}
    (hl : l ∈ leavesOf (ancSet F)) {p : Label × A} (hp : p ∈ F) (h : AncOrSelf l p.1 ∨ AncOrSelf p.1 l) :
    l = p.1 := by
  sorry

/-- **The final stack is canonical.** Let `F` be a sorted stack, `φ` the entry's value on each entry's cell, no two
entries siblings of equal value, and `φ` constant on each gap of `s_F` with a value that is no stored value. Then
`I(s_F) = 𝒩(φ)`: every cherry of `s_F` has an entry as one child, and as the other an entry of another value or a
gap (Lem-Terminal). -/
theorem stack_canonical {K : Scheme X} {φ : X → A} {F : List (Label × A)}
    (hF : F.Pairwise fun q p => IsStrictLeftOf p.1 q.1) (hval : ∀ p ∈ F, ∀ x ∈ K.cell p.1, φ x = p.2)
    (hno : ∀ p ∈ F, ∀ p' ∈ F, ¬ SibEq p p')
    (hgap : ∀ l ∈ leavesOf (ancSet F), (∀ p ∈ F, p.1 ≠ l) →
      ∃ a, (∀ x ∈ K.cell l, φ x = a) ∧ ∀ p ∈ F, a ≠ p.2) :
    ∀ u, u ∈ ancSet F ↔ NSet K φ u := by
  sorry

/-! ### Prop-MinimiseStack -/

/-- **Prop-MinimiseStack, sparse.** Let `L` be the sorted leaf list of a sparse MRP with background `e` and no stored
value `e`, representing `φ` (`φ` is the stored value on each stored cell and `e` elsewhere in the root box). The stack
pass returns, in strict left-right order, exactly the leaves of `s*(φ)` whose value is not `e`, with their values. -/
theorem prop_minimiseStack_sparse [DecidableEq A] {K : Scheme X} {φ : X → A} {e : A}
    {L : List (Label × A)} (hsort : L.Pairwise fun p q => IsStrictLeftOf p.1 q.1)
    (hne : ∀ r ∈ L, r.2 ≠ e) (hrep : ∀ r ∈ L, ∀ x ∈ K.cell r.1, φ x = r.2)
    (hbg : ∀ x ∈ K.cell [], (∀ r ∈ L, x ∉ K.cell r.1) → φ x = e) :
    (minimiseStack L).Pairwise (fun p q => IsStrictLeftOf p.1 q.1) ∧
      ∃ N : Finset Label, (∀ u, u ∈ N ↔ NSet K φ u) ∧
        ∀ l y, (l, y) ∈ minimiseStack L ↔ l ∈ leavesOf N ∧ (∀ x ∈ K.cell l, φ x = y) ∧ y ≠ e := by
  sorry

/-- **Prop-MinimiseStack, dense.** Let `L` be the sorted leaf list of a dense MRP (its labels are the leaves of a
paving) representing `φ`. The stack pass returns, in strict left-right order, exactly the leaves of `s*(φ)`, with their
values: a dense list leaves no gaps. -/
theorem prop_minimiseStack_dense [DecidableEq A] {K : Scheme X} {φ : X → A} {I : Finset Label}
    {L : List (Label × A)} (hI : AncClosed (· ∈ I)) (hlab : ∀ l, l ∈ leavesOf I ↔ ∃ r ∈ L, r.1 = l)
    (hsort : L.Pairwise fun p q => IsStrictLeftOf p.1 q.1) (hrep : ∀ r ∈ L, ∀ x ∈ K.cell r.1, φ x = r.2) :
    (minimiseStack L).Pairwise (fun p q => IsStrictLeftOf p.1 q.1) ∧
      ∃ N : Finset Label, (∀ u, u ∈ N ↔ NSet K φ u) ∧
        ∀ l y, (l, y) ∈ minimiseStack L ↔ l ∈ leavesOf N ∧ ∀ x ∈ K.cell l, φ x = y := by
  sorry

end ProveDog.RegularPaving.Canonical
