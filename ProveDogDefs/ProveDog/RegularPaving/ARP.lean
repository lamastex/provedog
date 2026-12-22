/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
module

public import ProveDogDefs.ProveDog.RegularPaving.Labels
public import ProveDogDefs.ProveDog.RegularPaving.Canonical
public import ProveDogDefs.ProveDog.RegularPaving.PavingCount
public import ProveDogDefs.ProveDog.RegularPaving.Aspect
public import Mathlib.Data.Tree.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Defs
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Finset.Filter
public import Mathlib.Data.Finset.Card

/-!
# Axis-rule pavings, the foundation: the definitions (the Defs layer)

Map home: ProveDog.ProveDog.RegularPaving.ARP (the foundation of the axis-rule pavings of sec-arp; the three layers:
definitions, statements, proofs). This is the `ProveDogDefs` layer: the definitions only, trusted, imported by the
Statements and proof layers of the modules that state results on axis-rule pavings (`ARPGuillotine`, `ARPOverlay`,
`ARPCount`, `CanonicalTree`, `ARPStatistic`, and the frame modules of `DecisionTheory.L1MDE`). It holds no theorem.

New in the release: it has no v4.32 source. Coordinates are root-relative: the root box is the unit box `[0,1)^d` and a
dyadic box is named by its key `(l, m)`; the widths `w` of the actual root enter only the guard and the default rule.
An ARP of a dyadic box `B` is a tree `t : BinaryTree (Fin d)` (Mathlib's binary tree, reused, not copied: a node
carries the axis of its cut, its left child is the lower half and its right child the upper half, and
`BinaryTree.nil` is a leaf) read from the key `B`; its number of splits is Mathlib's `BinaryTree.numNodes`.

The definitions, in source order, with the book label each renders:
- the key: `Key` (Dfn-AxisRulePaving, first clause: level vector and index vector; Rmk-Codes, the order-free key),
  `Key.Valid` (the index range), `Key.root`, `Key.depth` (`|l|`), `Key.heap` (the per-axis heap code `2 ^ l_j + m_j`
  of the refined code's cell key), `Key.half` (the halves along an axis, Dfn-AxisRulePaving, second clause),
  `Key.ContainsOn`, `Key.Contains`, `Key.Meets` and `Key.meet` (the first paragraph of Prop-ARPOverlay's proof: two
  dyadic boxes are nested or disjoint, and they meet in the box of the larger levels);
- the geometry: `cell` (the half-open dyadic box, Dfn-AxisRulePaving, first clause), `wid` (its widths);
- the guard: `Admits` (Dfn-AxisRulePaving, fourth clause, the guard in widths), `AdmitsCube` (its level form on a cube
  root, sec-arp after Cor-ARPFunctions), `numAdmits` (`a_g(x)`), `defaultAxis` (`a_0`, the first widest side);
- the trees: `leaves`, `internals`, `AllCuts` (`ARP_g` with the test `Admits`), `splitAt` (a split, Prop-ARPCount
  (i)), `restrict` (Prop-ARPOverlay (i)), `overlayAt` and `overlay` (Prop-ARPOverlay (ii));
- the scheme of a split rule: `ruleKey`, `ruleAxis`, `ruleCell` (Dfn-AxisRulePaving, second clause; Dfn-Frame, the
  split-rule component), `defaultRule` (Dfn-AxisRulePaving, third clause), `ofRule` (a Catalan binary tree read
  through a rule, Dfn-AxisRulePaving, second clause);
- the abstract scheme: `SplitScheme` (Dfn-Scheme, whose cells may be empty: Lem-SEBFrame's lead-in) and
  `SplitScheme.ofScheme` (from Canonical's `Scheme`, which also asks every cell to be nonempty).

No body uses a theorem except the termination proof of `ofRule`, PavingCount's `card_sub_lt` (as for PavingCount's
`toTree`). From the Defs layers: Labels' `Label` and `bit`, Canonical's `Scheme`, PavingCount's `sub` and
`card_sub_lt`, Aspect's `firstWidest`. Mathlib: the files the bodies use: `BinaryTree` (`Mathlib.Data.Tree.Basic`),
`ℝ` with the cast from `ℕ` (`Mathlib.Basic.Real.Basic`), the set-builder notation (`Mathlib.Data.Set.Defs`),
`Fintype (Fin d)` with the decidability of `∀` over `Fin d` and of equality of functions on `Fin d`
(`Mathlib.Data.Fintype.Basic`), the sum `∑` (`Mathlib.Algebra.BigOperators.Group.Finset.Defs`), `Finset.filter` and
`Finset.card` (`Mathlib.Data.Finset.Filter`, `Mathlib.Data.Finset.Card`).

Labels such as Thm-Exact refer to the companion monograph (Sainudiin et al., 2026).
-/

@[expose] public section

namespace ProveDog.RegularPaving.ARP

open ProveDog.RegularPaving.Labels (Label bit)

/-! ### Dyadic boxes: keys -/

/-- **The key `(l, m)` of a dyadic box** of the root (Dfn-AxisRulePaving, first clause; Rmk-Codes, second bullet: the
order-free key, which names a cell whatever the tree): the level vector `l` (side `j` halved `l j` times) and the index
vector `m`. It is a dyadic box of the root when `m j < 2 ^ l j` on every side (`Key.Valid`). -/
structure Key (d : ℕ) where
  /-- the level vector `l` -/
  lev : Fin d → ℕ
  /-- the index vector `m` -/
  idx : Fin d → ℕ
  deriving DecidableEq

variable {d : ℕ}

/-- The index range (Dfn-AxisRulePaving, first clause): `m_j ∈ {0, ..., 2 ^ l_j - 1}` on every side. -/
def Key.Valid (K : Key d) : Prop := ∀ j, K.idx j < 2 ^ K.lev j

instance (K : Key d) : Decidable K.Valid := by
  unfold Key.Valid
  infer_instance

/-- The key of the root box (Dfn-AxisRulePaving): level `0` and index `0` on every side. -/
def Key.root : Key d := ⟨fun _ => 0, fun _ => 0⟩

/-- The depth `|l| = l_1 + ... + l_d` of a dyadic box (Dfn-AxisRulePaving, first clause): its volume is `2 ^ (-|l|)`
times that of the root, and a node of depth `k` of an ARP has a box of depth `k`. -/
def Key.depth (K : Key d) : ℕ := ∑ j, K.lev j

/-- The heap code of side `j`, `h_j = 2 ^ l_j + m_j` (the refined code's cell key; Rmk-Codes): `1` at the root, and
the two halves of side `j` have the codes `2 h_j` and `2 h_j + 1`. -/
def Key.heap (K : Key d) (j : Fin d) : ℕ := 2 ^ K.lev j + K.idx j

/-- The half of `K` at the midpoint of its side `j` (Dfn-AxisRulePaving, second clause, with the convention of the
regular bisection): the lower half for `false` (the left child), the upper half for `true` (the right child); on side
`j` the level `l_j + 1` and the index `2 m_j` or `2 m_j + 1`, the other sides kept. -/
def Key.half (K : Key d) (j : Fin d) (b : Bool) : Key d where
  lev i := if i = j then K.lev i + 1 else K.lev i
  idx i := if i = j then 2 * K.idx i + bit b else K.idx i

/-- On side `j` the interval of `K` contains that of `K'` (the proof of Prop-ARPOverlay, first paragraph: an interval
of level `l' ≥ l` and index `m'` lies in the interval of level `l` and index `⌊m' 2 ^ (l - l')⌋`): `l_j ≤ l'_j` and
`m'_j / 2 ^ (l'_j - l_j) = m_j`. -/
def Key.ContainsOn (K K' : Key d) (j : Fin d) : Prop :=
  K.lev j ≤ K'.lev j ∧ K'.idx j / 2 ^ (K'.lev j - K.lev j) = K.idx j

instance (K K' : Key d) (j : Fin d) : Decidable (K.ContainsOn K' j) := by
  unfold Key.ContainsOn
  infer_instance

/-- **Containment of keys** (the proof of Prop-ARPOverlay, first paragraph): the box of `K` contains the box of `K'`,
side by side. -/
def Key.Contains (K K' : Key d) : Prop := ∀ j, K.ContainsOn K' j

instance (K K' : Key d) : Decidable (K.Contains K') := by
  unfold Key.Contains
  infer_instance

/-- The boxes of `K` and `K'` meet (the proof of Prop-ARPOverlay, first paragraph: two dyadic boxes meet exactly when
their intervals are nested on every side); otherwise they are disjoint. -/
def Key.Meets (K K' : Key d) : Prop := ∀ j, K.ContainsOn K' j ∨ K'.ContainsOn K j

instance (K K' : Key d) : Decidable (K.Meets K') := by
  unfold Key.Meets
  infer_instance

/-- **The meet of two keys** (the proof of Prop-ARPOverlay, first paragraph): side by side the deeper interval, the
dyadic box with the larger level on each side. It is the key of the intersection when `K.Meets K'`; otherwise the
intersection is empty and `meet` is junk. -/
def Key.meet (K K' : Key d) : Key d where
  lev j := max (K.lev j) (K'.lev j)
  idx j := if K.lev j ≤ K'.lev j then K'.idx j else K.idx j

/-! ### The cell and its widths -/

/-- **The cell of a key** (Dfn-AxisRulePaving, first clause), in root-relative coordinates, the root being the unit box
`[0,1)^d`: the product over the sides of the half-open dyadic intervals `[m_j / 2 ^ l_j, (m_j + 1) / 2 ^ l_j)`. -/
def cell (K : Key d) : Set (Fin d → ℝ) :=
  {x | ∀ j, (K.idx j : ℝ) / 2 ^ K.lev j ≤ x j ∧ x j < ((K.idx j : ℝ) + 1) / 2 ^ K.lev j}

/-- `wid_j(x)` (Dfn-AxisRulePaving): the width `w_j 2 ^ (-l_j)` of side `j` of the dyadic box `K` of a root box of
widths `w`. -/
noncomputable def wid (w : Fin d → ℝ) (K : Key d) (j : Fin d) : ℝ := w j / 2 ^ K.lev j

/-! ### The guard and the default axis -/

/-- **The guard `g` admits the axis `j` at the box `K`** of a root box of widths `w` (Dfn-AxisRulePaving, fourth
clause): `wid_j(x) / 2 ≥ 2 ^ (-g) max_k wid_k(x)`, written as one inequality per side `k`. -/
def Admits (w : Fin d → ℝ) (g : ℕ) (K : Key d) (j : Fin d) : Prop := ∀ k, wid w K k / 2 ^ g ≤ wid w K j / 2

/-- The guard on a cube root, in levels (sec-arp, the paragraph after Cor-ARPFunctions): `l_j + 1 ≤ min_i l_i + g`,
written as one inequality per side `i`. On a root of equal widths it is `Admits` (a statement to prove). -/
def AdmitsCube (g : ℕ) (K : Key d) (j : Fin d) : Prop := ∀ i, K.lev j + 1 ≤ K.lev i + g

instance (g : ℕ) (K : Key d) (j : Fin d) : Decidable (AdmitsCube g K j) := by
  unfold AdmitsCube
  infer_instance

open scoped Classical in
/-- `a_g(x)` (Dfn-AxisRulePaving, fourth clause): the number of axes that the guard `g` admits at the box `K` of a root
box of widths `w`. -/
noncomputable def numAdmits (w : Fin d → ℝ) (g : ℕ) (K : Key d) : ℕ :=
  (Finset.univ.filter fun j => Admits w g K j).card

/-- `a_0(x)` (Dfn-AxisRulePaving, third clause): the default axis at the box `K` of a root box of widths `w`, its first
widest side, Aspect's `firstWidest` of its widths (Dfn-RP's `ι`, ties to the least index). -/
noncomputable def defaultAxis [NeZero d] (w : Fin d → ℝ) (K : Key d) : Fin d := Aspect.firstWidest (wid w K)

/-! ### Axis-rule pavings of a dyadic box -/

/-- **The leaves of an ARP** (Dfn-AxisRulePaving, second clause; the inductive ARP of Prop-ARPOverlay's Marks): the
keys of the cells that the tree `t` reaches from the box `B`, left to right. -/
def leaves : Key d → BinaryTree (Fin d) → List (Key d)
  | B, BinaryTree.nil => [B]
  | B, BinaryTree.node j lo hi => leaves (B.half j false) lo ++ leaves (B.half j true) hi

/-- The boxes of the internal nodes of the ARP `t` of the box `B`, in preorder (Dfn-AxisRulePaving: `I(s)` read
through the scheme; Prop-ARPCount (vi)). -/
def internals : Key d → BinaryTree (Fin d) → List (Key d)
  | _, BinaryTree.nil => []
  | B, BinaryTree.node j lo hi => B :: (internals (B.half j false) lo ++ internals (B.half j true) hi)

/-- Every internal node of the ARP `t` of the box `B` is cut along an axis that passes the test `P` at its box. With
`P = Admits w g` this is `t ∈ ARP_g` (Dfn-AxisRulePaving, fourth clause); every tree is in `ARP_∞`. -/
def AllCuts (P : Key d → Fin d → Prop) : Key d → BinaryTree (Fin d) → Prop
  | _, BinaryTree.nil => True
  | B, BinaryTree.node j lo hi => P B j ∧ AllCuts P (B.half j false) lo ∧ AllCuts P (B.half j true) hi

/-- **A split** (Prop-ARPCount (i)): the ARP `t` of the box `B` with its leaf of box `C` cut at its midpoint along `j`,
that leaf becoming an internal node with two leaves. If no leaf has the box `C`, `t` is unchanged. -/
def splitAt (C : Key d) (j : Fin d) : Key d → BinaryTree (Fin d) → BinaryTree (Fin d)
  | B, BinaryTree.nil => if B = C then BinaryTree.node j BinaryTree.nil BinaryTree.nil else BinaryTree.nil
  | B, BinaryTree.node a lo hi =>
      BinaryTree.node a (splitAt C j (B.half a false) lo) (splitAt C j (B.half a true) hi)

/-! ### Restriction and overlay -/

/-- **Restriction** `t|_L` (Prop-ARPOverlay (i)): the ARP `t` of the box `B` restricted to a dyadic box `L` inside `B`
(`B.Contains L`; otherwise the value is junk, so every statement about `restrict` carries the hypothesis
`B.Contains L`), by descending `t` with `L`. At a leaf of `t`, `L` is a leaf. At a node cut along `j`:
if `L` has the whole side `j` of the node's box (equal levels on `j`), cut `L` at its midpoint along `j` and descend
with its lower half to the lower child and with its upper half to the upper child; otherwise `L` lies in one half, the
upper one exactly when the bit of `m_j` one level below the node's box is `1`, and descend with `L` there. -/
def restrict : Key d → BinaryTree (Fin d) → Key d → BinaryTree (Fin d)
  | _, BinaryTree.nil, _ => BinaryTree.nil
  | B, BinaryTree.node j lo hi, L =>
      if L.lev j = B.lev j then
        BinaryTree.node j (restrict (B.half j false) lo (L.half j false))
          (restrict (B.half j true) hi (L.half j true))
      else if L.idx j / 2 ^ (L.lev j - (B.lev j + 1)) % 2 = 1 then restrict (B.half j true) hi L
      else restrict (B.half j false) lo L

/-- The overlay below the box `L` (Prop-ARPOverlay (ii)): the ARP `s` of `L` with each of its leaves `C` replaced by
`t|_C`, where `t` is an ARP of the box `B`. -/
def overlayAt (B : Key d) (t : BinaryTree (Fin d)) : Key d → BinaryTree (Fin d) → BinaryTree (Fin d)
  | L, BinaryTree.nil => restrict B t L
  | L, BinaryTree.node j lo hi =>
      BinaryTree.node j (overlayAt B t (L.half j false) lo) (overlayAt B t (L.half j true) hi)

/-- **The overlay `s ∨ t`** of two ARPs of the box `B` (Prop-ARPOverlay (ii)): each leaf `L` of `s` replaced by
`t|_L`. -/
def overlay (B : Key d) (s t : BinaryTree (Fin d)) : BinaryTree (Fin d) := overlayAt B t B s

/-! ### The scheme of a split rule -/

/-- **The box of a node in the scheme of a rule** (Dfn-AxisRulePaving, second clause; Dfn-Frame, the split-rule
component): the root has the root box, and the children `false :: u` and `true :: u` of `u` (labels read deepest
first, as in Labels) have the lower and the upper half of the box of `u` along `a u x_u`. The rule may read the node and
its box (a node-local rule, such as the fitted rule, reads the node only through its box); a rule `𝔞` on the nodes
alone is `fun u _ => 𝔞 u`. -/
def ruleKey (a : Label → Key d → Fin d) : Label → Key d
  | [] => Key.root
  | b :: u => (ruleKey a u).half (a u (ruleKey a u)) b

/-- The axis `𝔞(u)` of the node `u` under the rule `a` (Dfn-AxisRulePaving, second clause). -/
def ruleAxis (a : Label → Key d → Fin d) (u : Label) : Fin d := a u (ruleKey a u)

/-- The cell `x_u` of the node `u` in the scheme of the rule `a` (Dfn-AxisRulePaving, second clause), in root-relative
coordinates: the cell function of the rule's splitting scheme (its laws, the split, the disjointness and the nonempty
cells that `Canonical.Scheme` asks, are statements for the proof layer). -/
def ruleCell (a : Label → Key d → Fin d) (u : Label) : Set (Fin d → ℝ) := cell (ruleKey a u)

/-- **The default rule** `𝔞_0` on a root box of widths `w` (Dfn-AxisRulePaving, third clause): the first widest side of
the node's box. Its scheme is the regular scheme, so the RPs are the ARPs of this rule. -/
noncomputable def defaultRule [NeZero d] (w : Fin d → ℝ) : Label → Key d → Fin d := fun _ K => defaultAxis w K

/-- **A Catalan binary tree read through a rule** (Dfn-AxisRulePaving, second clause: an ARP is the pair of a Catalan
binary tree `s` and `𝔞|I(s)`): the ARP of the root whose internal nodes are the labels of `I` (ancestor-closed, as in
PavingCount), the node `u` cut along `r u`. By recursion on the size of `I`, as PavingCount's `toTree`. -/
noncomputable def ofRule (r : Label → Fin d) (I : Finset Label) : BinaryTree (Fin d) :=
  if _h : [] ∈ I then
    BinaryTree.node (r []) (ofRule (fun w => r (w ++ [false])) (PavingCount.sub false I))
      (ofRule (fun w => r (w ++ [true])) (PavingCount.sub true I))
  else BinaryTree.nil
termination_by I.card
decreasing_by
  all_goals exact PavingCount.card_sub_lt _h

/-! ### The abstract scheme -/

/-- **A splitting scheme** (Dfn-Scheme; Lem-SEBFrame's lead-in: the children's cells partition the parent's, and a
child is deeper): every node `u` has a cell, the disjoint union of the cells of its children `false :: u` and
`true :: u`. No field states "deeper": a child's label `b :: u` is one longer than `u` by construction. Unlike Canonical's `Scheme`, a cell may be empty, as the cell `T⁻¹(x_v) ∩ B` of a frame is when the
support cut `B` misses `T⁻¹(x_v)` (Dfn-Frame). -/
structure SplitScheme (X : Type*) where
  /-- the cell `x_u` of the node `u` -/
  cell : Label → Set X
  /-- `x_u = x_{uL} ∪ x_{uR}` -/
  cell_split : ∀ (u : Label) (x : X), x ∈ cell u ↔ x ∈ cell (false :: u) ∨ x ∈ cell (true :: u)
  /-- the union is disjoint -/
  cell_disj : ∀ (u : Label) (x : X), x ∈ cell (false :: u) → x ∉ cell (true :: u)

/-- Canonical's `Scheme` (Dfn-Scheme with nonempty cells, the hypothesis of Thm-Canonical) as a splitting scheme: the
same cells, forgetting that each is nonempty. -/
def SplitScheme.ofScheme {X : Type*} (K : Canonical.Scheme X) : SplitScheme X where
  cell := K.cell
  cell_split := K.cell_split
  cell_disj := K.cell_disj

end ProveDog.RegularPaving.ARP
