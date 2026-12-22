/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 The ProveDog Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raazesh Sainudiin.
-/
import ProveDogDefs.ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.Schedule
import ProveDogIndependent.ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.ScheduleDeepSeek
import Mathlib

/-!
# Brent's theorem: our statement implies the independent one (the Equiv layer)

The componentwise equivalence proof, step (c) (spec ai.claim 0.3
`equivalence.submitted`, direction `stronger`). Left: `S_brent_schedule` (the Defs layer, our formalisation of Brent,
JACM 21(2), 1974). Right: `BrentIndependent.S_brent_independent` (the ProveDogIndependent layer, written by an
independent formaliser that saw only the prose).

- Hypotheses component: `1 ≤ p ↔ 0 < p` (`equiv`).
- Conclusion component: ours, `p · T ≤ n + H · (p − 1)` for some schedule in `T` steps, implies theirs,
  `time ≤ work / p + depth` (`stronger`).

This module imports the Defs layer, the Independent layer and Mathlib, NEVER the proof library `ProveDog`: the proof
below takes `S_brent_schedule` as a hypothesis and never uses `brent_schedule`, so the closure check can show that no
proof-library declaration is in its constant closure. Its steps are unfolding and these named translation lemmas:

1. `exists_numbering`: a computation's operations numbered so that every dependency goes forward (an order iso of
   `Fin (work C)` with a linear order that refines the dependency order, keyed by the number of ancestors).
2. `exists_chain_level`, `H_le_depth`: a node at level `k` ends a chain of `k + 1` nodes, so `H ≤ depth` for a nonempty
   DAG. At `n = 0` the two differ (`H = 1`, `depth = 0`): harmless for the bound, where `time = 0`.
3. `rank_lt`, `rank_lt_rank`: within one step, a node's rank among that step's nodes is a processor, at most `p`.
4. The arithmetic in `ℚ`: `p · T ≤ n + depth · p` gives `T ≤ n / p + depth`.
-/

namespace ProveDogEquiv.AMM.PRAM.AsymptoticEfficiency.Time.ScheduleDeepSeek

open ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.TBMLSLevels
  ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.BrentOnLevels
  ProveDog.AMM.PRAM.AsymptoticEfficiency.Time.Schedule

/-! ### Translation lemma 1: a computation as a `TopoDAG` -/

/-- The operations of a computation, numbered so that every dependency goes forward. -/
theorem exists_numbering (C : BrentIndependent.Computation) :
    ∃ e : Fin (BrentIndependent.work C) ≃ C.Op, ∀ x y, C.dep x y → e.symm x < e.symm y := by
  classical
  let instFt : Fintype C.Op := C.fintypeOp
  -- the number of ancestors strictly increases along a dependency
  obtain ⟨a, ha⟩ : ∃ a : C.Op → ℕ, ∀ x y, C.dep x y → a x < a y := by
    refine ⟨fun x => (Finset.univ.filter (fun y => Relation.TransGen C.dep y x)).card, ?_⟩
    intro x y hxy
    apply Finset.card_lt_card
    refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨x, ?_, ?_⟩
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact hz.tail hxy
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Relation.TransGen.single hxy
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact C.acyclic x
  -- break ties by any numbering: an injective key, hence a linear order refining the dependencies
  let f : C.Op → ℕ ×ₗ Fin (Fintype.card C.Op) := fun x => toLex (a x, Fintype.equivFin C.Op x)
  have hf : Function.Injective f := fun x y h =>
    (Fintype.equivFin C.Op).injective (congrArg (fun q => (ofLex q).2) h)
  let instLO : LinearOrder C.Op := LinearOrder.lift' f hf
  let e := Fintype.orderIsoFinOfCardEq C.Op (rfl : Fintype.card C.Op = BrentIndependent.work C)
  refine ⟨e.toEquiv, fun x y hxy => ?_⟩
  have hlt : x < y := by
    show f x < f y
    exact Prod.Lex.lt_iff.mpr (Or.inl (ha x y hxy))
  exact e.symm.lt_iff_lt.mpr hlt

/-! ### Translation lemma 2: levels are chains, so `H ≤ depth` -/

/-- A node at level `k` ends a chain of `k + 1` nodes, each edge of `G` between consecutive ones. -/
theorem exists_chain_level {n : ℕ} (G : TopoDAG n) (v : Fin n) :
    ∃ c : Fin (level G v + 1) → Fin n,
      (∀ i j : Fin (level G v + 1), i.val + 1 = j.val → G.E (c i) (c j)) ∧
        c ⟨level G v, Nat.lt_succ_self _⟩ = v := by
  induction v using WellFoundedLT.induction
  rename_i v ih
  by_cases h0 : level G v = 0
  · refine ⟨fun _ => v, ?_, rfl⟩
    intro i j hij
    exfalso
    have hj := j.isLt
    omega
  · have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨v, Finset.mem_univ _⟩
    obtain ⟨u, -, hu⟩ := Finset.exists_mem_eq_sup Finset.univ hne
      (fun u : Fin n => if h : G.E u v then level G u + 1 else 0)
    have hlv : level G v = Finset.univ.sup (fun u : Fin n => if h : G.E u v then level G u + 1 else 0) := by
      rw [level]
    have hlv' : level G v = if h : G.E u v then level G u + 1 else 0 := hlv.trans hu
    by_cases huv : G.E u v
    · rw [dite_eq_left huv] at hlv'
      obtain ⟨c', hc', hend⟩ := ih u (G.forward u v huv)
      rw [hlv']
      refine ⟨fun k => if hk : k.val < level G u + 1 then c' ⟨k.val, hk⟩ else v, ?_, ?_⟩
      · intro i j hij
        have hj := j.isLt
        by_cases hj' : j.val < level G u + 1
        · have hi' : i.val < level G u + 1 := by omega
          simp only [dite_eq_left hi', dite_eq_left hj']
          exact hc' ⟨i.val, hi'⟩ ⟨j.val, hj'⟩ hij
        · have hi' : i.val < level G u + 1 := by omega
          have hiu : (⟨i.val, hi'⟩ : Fin (level G u + 1)) = ⟨level G u, Nat.lt_succ_self _⟩ :=
            Fin.ext (by show i.val = level G u; omega)
          simp only [dite_eq_left hi', dite_eq_right hj', hiu, hend]
          exact huv
      · simp
    · rw [dite_eq_right huv] at hlv'
      exact absurd hlv' h0

/-- For a nonempty DAG, `H ≤ depth`: the top level ends a chain of `H` nodes, which is a dependency chain of the
computation. -/
theorem H_le_depth (C : BrentIndependent.Computation) (e : Fin (BrentIndependent.work C) ≃ C.Op)
    (G : TopoDAG (BrentIndependent.work C)) (hG : ∀ i j, G.E i j → C.dep (e i) (e j))
    (hn : 0 < BrentIndependent.work C) : H G ≤ BrentIndependent.depth C := by
  classical
  have hne : (Finset.univ : Finset (Fin (BrentIndependent.work C))).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨w, -, hw⟩ := Finset.exists_mem_eq_sup Finset.univ hne (level G)
  obtain ⟨c, hc, -⟩ := exists_chain_level G w
  have hH : H G = level G w + 1 := by
    show top G + 1 = level G w + 1
    rw [show top G = level G w from hw]
  rw [hH]
  have hmono : StrictMono c := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    exact G.forward _ _ (hc _ _ (by simp))
  have hle : level G w + 1 ≤ BrentIndependent.work C := by
    simpa using Fintype.card_le_of_injective c hmono.injective
  have hchain : BrentIndependent.HasChainLength C (level G w + 1) :=
    ⟨fun i => e (c i), fun i j hij => hG _ _ (hc i j hij)⟩
  unfold BrentIndependent.depth
  exact Nat.le_findGreatest hle hchain

/-! ### Translation lemma 3: a step's nodes on distinct processors -/

/-- A node's rank among the nodes of its step is below `p`. -/
theorem rank_lt {n p : ℕ} (t : Fin n → ℕ) (hcap : ∀ s, (Finset.univ.filter (fun v => t v = s)).card ≤ p)
    (v : Fin n) : ((Finset.univ.filter (fun w => t w = t v)).filter (fun w => w < v)).card < p :=
  lt_of_lt_of_le (Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨v, by simp, lt_irrefl v⟩)) (hcap (t v))

/-- Within one step, a lower node has a lower rank. -/
theorem rank_lt_rank {n : ℕ} (t : Fin n → ℕ) {u v : Fin n} (htuv : t u = t v) (h : u < v) :
    ((Finset.univ.filter (fun w => t w = t u)).filter (fun w => w < u)).card <
      ((Finset.univ.filter (fun w => t w = t v)).filter (fun w => w < v)).card := by
  rw [htuv]
  apply Finset.card_lt_card
  refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨u, ?_, ?_⟩
  · intro w hw
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact ⟨hw.1, hw.2.trans h⟩
  · simp [htuv, h]
  · simp

/-! ### The translation of the binders: a computation's DAG -/

/-- The numbering of `exists_numbering`, fixed once. -/
noncomputable def numbering (C : BrentIndependent.Computation) : Fin (BrentIndependent.work C) ≃ C.Op :=
  (exists_numbering C).choose

theorem numbering_forward (C : BrentIndependent.Computation) :
    ∀ x y, C.dep x y → (numbering C).symm x < (numbering C).symm y :=
  (exists_numbering C).choose_spec

/-- A computation as our `TopoDAG` on `Fin (work C)`: an edge is a dependency of the numbered operations. -/
noncomputable def toDAG (C : BrentIndependent.Computation) : TopoDAG (BrentIndependent.work C) where
  E i j := C.dep (numbering C i) (numbering C j)
  dec i j := C.decDep (numbering C i) (numbering C j)
  forward i j hij := by simpa using numbering_forward C _ _ hij

/-! ### The components -/

/-- **Hypotheses component** (direction `equiv`): ours asks `1 ≤ p`, theirs `0 < p`. -/
theorem hypotheses_component (p : ℕ) : 1 ≤ p ↔ 0 < p :=
  Nat.one_le_iff_ne_zero.trans Nat.pos_iff_ne_zero.symm

/-- **Conclusion component** (direction `stronger`): for every computation `C` and every `p`, our conclusion on
`toDAG C` implies theirs on `C`. It takes no hypothesis: at `p = 0` ours holds only for an empty computation. -/
theorem conclusion_component (C : BrentIndependent.Computation) (p : ℕ)
    (hours : ∃ (T : ℕ) (t : Fin (BrentIndependent.work C) → ℕ),
      IsSchedule (toDAG C) p T t ∧ p * T ≤ BrentIndependent.work C + H (toDAG C) * (p - 1)) :
    ∃ s : BrentIndependent.Schedule C p,
      (BrentIndependent.Schedule.time s : ℚ) ≤
        (BrentIndependent.work C : ℚ) / (p : ℚ) + (BrentIndependent.depth C : ℚ) := by
  classical
  let instFt : Fintype C.Op := C.fintypeOp
  obtain ⟨T, t, hsched, hbound⟩ := hours
  let e := numbering C
  let G := toDAG C
  let r : Fin (BrentIndependent.work C) → ℕ := fun v =>
    ((Finset.univ.filter (fun w => t w = t v)).filter (fun w => w < v)).card
  have hr_inj : ∀ u v, t u = t v → r u = r v → u = v := by
    intro u v htuv hruv
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact absurd hruv (rank_lt_rank t htuv h).ne
    · exact absurd hruv (rank_lt_rank t htuv.symm h).ne'
  -- translation lemma 3: the step-indexed schedule as a processor schedule
  let sched : BrentIndependent.Schedule C p :=
    { start := fun x => t (e.symm x)
      proc := fun x => ⟨r (e.symm x), rank_lt t hsched.card_le (e.symm x)⟩
      respects_dependencies := by
        intro x y hxy
        have hE : G.E (e.symm x) (e.symm y) := by
          show C.dep (e (e.symm x)) (e (e.symm y))
          simpa using hxy
        exact hsched.edge_lt _ _ hE
      no_processor_conflict := by
        intro x y hxy hproc hstart
        apply hxy
        have hr : r (e.symm x) = r (e.symm y) := congrArg Fin.val hproc
        exact e.symm.injective (hr_inj _ _ hstart hr) }
  refine ⟨sched, ?_⟩
  by_cases hn : BrentIndependent.work C = 0
  · -- no operations: the schedule takes no time
    have : IsEmpty C.Op := Fintype.card_eq_zero_iff.mp hn
    have h0 : sched.time = 0 := by
      unfold BrentIndependent.Schedule.time
      simp [Finset.univ_eq_empty]
    rw [h0]
    push_cast
    positivity
  · -- translation lemma 2, then the arithmetic (translation lemma 4)
    have hHd : H G ≤ BrentIndependent.depth C :=
      H_le_depth C e G (fun i j h => h) (Nat.pos_of_ne_zero hn)
    have htime : sched.time ≤ T := by
      unfold BrentIndependent.Schedule.time
      exact Finset.sup_le (fun x _ => hsched.step_lt _)
    have hnat : p * T ≤ BrentIndependent.work C + BrentIndependent.depth C * p :=
      hbound.trans (Nat.add_le_add_left (Nat.mul_le_mul hHd (Nat.sub_le p 1)) _)
    -- p > 0 from the schedule itself: a nonempty step holds at least one node and at most p
    have hp : 0 < p := by
      have hv : (⟨0, Nat.pos_of_ne_zero hn⟩ : Fin (BrentIndependent.work C)) ∈
          Finset.univ.filter (fun w => t w = t ⟨0, Nat.pos_of_ne_zero hn⟩) := by simp
      exact lt_of_lt_of_le (Finset.card_pos.mpr ⟨_, hv⟩) (hsched.card_le _)
    have hpq : (0 : ℚ) < p := by exact_mod_cast hp
    have hT : (T : ℚ) ≤ (BrentIndependent.work C : ℚ) / p + BrentIndependent.depth C := by
      rw [div_add' _ _ _ hpq.ne', le_div_iff₀ hpq]
      have hq : ((p * T : ℕ) : ℚ) ≤ ((BrentIndependent.work C + BrentIndependent.depth C * p : ℕ) : ℚ) := by
        exact_mod_cast hnat
      push_cast at hq
      linarith
    calc (sched.time : ℚ) ≤ T := by exact_mod_cast htime
      _ ≤ _ := hT

/-! ### The equivalence proof, assembled from its components -/

/-- **Brent, ours implies theirs** (direction `stronger`): `S_brent_schedule → S_brent_independent`, by the translation
`toDAG`, `hypotheses_component` and `conclusion_component`, and nothing else. -/
theorem brent_schedule_imp_independent : S_brent_schedule → BrentIndependent.S_brent_independent := by
  intro hS C p hp
  exact conclusion_component C p (hS (toDAG C) (p := p) ((hypotheses_component p).mpr hp))

end ProveDogEquiv.AMM.PRAM.AsymptoticEfficiency.Time.ScheduleDeepSeek
