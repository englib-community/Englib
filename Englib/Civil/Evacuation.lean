/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Civil.Evacuation.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Evacuation of a building as a flow over time

The time needed to leave a building is found from a flow of people over time: the building is a
network of spaces (rooms, corridors, stair landings, places of safety) joined by one-way links
(doors, corridor and stair sections). Each link lets at most a given number of people in per
step of time and takes a given number of steps to go through; each space may hold at most a
given number of people. A schedule says how many people enter each link at each step. If a
schedule takes everyone to a place of safety within `T` steps, everyone can leave in the model
within `T` steps; the design check compares that time with the time available, which comes from
fire models (evidence, not part of this module).

## Main definitions

* `Evacuation.Building`, `Evacuation.Building.occ`: the network, and the people in each space
  at each time under a schedule (in `Defs`).
* `Evacuation.Building.Evacuates`: a schedule takes everyone to safety by step `T` within the
  capacities and limits (in `Defs`).
* The check `Evacuation.Building.evacBQ` (in `Defs`).

## Main statements

* `Evacuation.Building.evacuates_of_evacBQ`: the check is sound.
* `Evacuation.Building.Evacuates.occ_nonneg`: no space ever holds a negative number of people.
* `Evacuation.Building.Evacuates.evacuated`: **at time `T`, the places of safety hold everyone
  who was in the building**: nobody is lost or counted twice.

## Implementation notes

People are a fluid: flows may be fractions of a person, and a link's capacity is a number of
people per step (the specific flow of a code times a width, or a project choice). Walking speeds
give the delays. The model has no smoke, behaviour, pre-movement time or merging rules beyond the
capacities: those are the code's or the designer's. A schedule shows an upper bound on the time
needed in the model; it is not shown to be the fastest.

## Tags

evacuation, egress, flow over time, dynamic network flow, fire safety, building

## Summary

- Contents: evacuation of a building as a flow of people over time through doors and stairs
- Results: a checked schedule **takes everyone to a place of safety by step `T`**, within the
  capacities and space limits, with nobody lost or counted twice

## Field

ANZSRC 2020 `400507`
-/

@[expose] public section

namespace Englib

namespace Evacuation

namespace Building

variable {n : Nat} (B : Building n)

/-! ### The one-pass sums are the model's -/

/-- Adding one link keeps the size and adds its share at each space. -/
theorem addMoveQ_spec (d a : Fin B.graph.numEdges → ℚ) (A : Array ℚ) (hA : A.size = n)
    (j : Fin B.graph.numEdges) (i : Fin n) :
    (B.addMoveQ B.graph.edges.toArray d a A j).size = n ∧
      (B.addMoveQ B.graph.edges.toArray d a A j)[i.val]?.getD 0 =
        A[i.val]?.getD 0 + B.moveQ d a j i := by
  have hE : B.graph.edges.toArray[j.val]? = some (B.graph.edge j) := by simp [FinGraph.edge]
  have hi : i.val < A.size := hA ▸ i.isLt
  refine ⟨by simp [addMoveQ, hA], ?_⟩
  simp only [addMoveQ, hE, moveQ, Array.getElem?_modify, Array.getElem?_eq_getElem hi]
  split_ifs <;> simp_all [Fin.ext_iff] <;> ring

/-- After a list of links, each total is the start value plus the shares of those links. -/
theorem foldl_addMoveQ (d a : Fin B.graph.numEdges → ℚ) (L : List (Fin B.graph.numEdges)) :
    ∀ (A : Array ℚ), A.size = n → ∀ i : Fin n,
      (L.foldl (B.addMoveQ B.graph.edges.toArray d a) A).size = n ∧
        (L.foldl (B.addMoveQ B.graph.edges.toArray d a) A)[i.val]?.getD 0 =
          A[i.val]?.getD 0 + (L.map fun j => B.moveQ d a j i).sum := by
  induction L with
  | nil => intro A hA i; simp [hA]
  | cons j L ih =>
    intro A hA i
    obtain ⟨hs, hv⟩ := B.addMoveQ_spec d a A hA j i
    obtain ⟨hs', hv'⟩ := ih (B.addMoveQ B.graph.edges.toArray d a A j) hs i
    refine ⟨by simpa using hs', ?_⟩
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [hv', hv]; ring

/-- **The one-pass totals are `netMoveQ`.** -/
theorem netMoveArr_eq (d a : Fin B.graph.numEdges → ℚ) (i : Fin n) :
    (B.netMoveArr d a)[i.val]?.getD 0 = B.netMoveQ d a i := by
  obtain ⟨_, h⟩ := B.foldl_addMoveQ d a (List.finRange B.graph.numEdges)
    (Array.replicate n 0) (by simp) i
  rw [netMoveArr, h]
  have h0 : (Array.replicate n (0 : ℚ))[i.val]?.getD 0 = 0 := by simp
  rw [h0, zero_add, netMoveQ, List.ofFn_eq_map]

/-- The occupancies after a step, read back. -/
theorem nextArr_get (A N : Array ℚ) (i : Fin n) :
    (nextArr (n := n) A N)[i.val]?.getD 0 = A[i.val]?.getD 0 - N[i.val]?.getD 0 := by
  simp [nextArr]

/-- The occupancies at the start, read back. -/
theorem initArr_get (i : Fin n) : B.initArr[i.val]?.getD 0 = B.init i := by
  simp [initArr]

/-! ### The steps of the check -/

variable {B}

/-- One more step of the check. -/
theorem runO_succ (f : Schedule B) (T k : Nat) :
    B.runO f T (k + 1) = B.stepO f T k (B.runO f T k) := by
  simp [runO, List.range_succ, List.foldl_append]

/-- A step that passed came from a state that passed its checks. -/
theorem runO_succ_some {f : Schedule B} {T k : Nat} {A : Array ℚ}
    (h : B.runO f T (k + 1) = some A) :
    ∃ A', B.runO f T k = some A' ∧
      B.stepOkB f T k A' (B.netMoveArr (f k) (arriving f k)) (B.netMoveArr (f k) fun _ => 0)
        = true ∧ A = nextArr (n := n) A' (B.netMoveArr (f k) (arriving f k)) := by
  rw [runO_succ] at h
  cases h0 : B.runO f T k with
  | none => rw [h0] at h; simp [stepO] at h
  | some A' =>
    rw [h0] at h
    simp only [stepO] at h
    split_ifs at h with hok
    exact ⟨A', rfl, hok, (Option.some.inj h).symm⟩

/-- Every earlier step passed too. -/
theorem runO_le {f : Schedule B} {T : Nat} :
    ∀ {k t : Nat} {A : Array ℚ}, B.runO f T k = some A → t ≤ k →
      ∃ A', B.runO f T t = some A'
  | k, t, A, h, htk => by
    rcases Nat.lt_or_eq_of_le htk with hlt | rfl
    · cases k with
      | zero => omega
      | succ k =>
        obtain ⟨A', h', -⟩ := runO_succ_some h
        exact runO_le h' (by omega)
    · exact ⟨A, h⟩

/-- **The state of the check is the model's occupancy.** -/
theorem runO_occ {f : Schedule B} {T : Nat} :
    ∀ {k : Nat} {A : Array ℚ}, B.runO f T k = some A → ∀ i : Fin n,
      A[i.val]?.getD 0 = B.occ f k i
  | 0, A, h, i => by
    simp only [runO, List.range_zero, List.foldl_nil, Option.some.injEq] at h
    rw [← h, initArr_get]; rfl
  | k + 1, A, h, i => by
    obtain ⟨A', h', -, rfl⟩ := runO_succ_some h
    rw [nextArr_get, runO_occ h' i, netMoveArr_eq]; rfl

/-- **The check is sound**: if `evacBQ` says yes, the schedule takes everyone to a place of
safety by step `T` within the capacities and limits. -/
theorem evacuates_of_evacBQ {f : Schedule B} {T : Nat} (h : B.evacBQ f T = true) :
    B.Evacuates f T := by
  simp only [evacBQ, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
    decide_eq_true_eq] at h
  obtain ⟨⟨hdel, hinit⟩, hrun⟩ := h
  cases hT : B.runO f T T with
  | none => rw [hT] at hrun; simp at hrun
  | some AT =>
    rw [hT] at hrun
    simp only [List.all_eq_true, List.mem_finRange, true_implies, Bool.or_eq_true,
      beq_iff_eq] at hrun
    -- the checks of step `t`, for `t < T`
    have step : ∀ t < T, ∃ A', B.runO f T t = some A' ∧
        B.stepOkB f T t A' (B.netMoveArr (f t) (arriving f t))
          (B.netMoveArr (f t) fun _ => 0) = true ∧
        B.runO f T (t + 1) = some (nextArr (n := n) A' (B.netMoveArr (f t) (arriving f t))) := by
      intro t ht
      obtain ⟨A, hA⟩ := runO_le hT (show t + 1 ≤ T by omega)
      obtain ⟨A', h1, h2, h3⟩ := runO_succ_some hA
      exact ⟨A', h1, h2, h3 ▸ hA⟩
    have stepOk : ∀ t < T,
        (∀ j, 0 ≤ f t j ∧ f t j ≤ B.cap j ∧ (T < t + B.delay j → f t j = 0))
        ∧ (∀ i, B.leaving f t i ≤ B.occ f t i)
        ∧ (∀ i, B.holdsB i (B.occ f (t + 1) i) = true) := by
      intro t ht
      obtain ⟨A', h1, h2, h3⟩ := step t ht
      simp only [stepOkB, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies,
        decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        beq_iff_eq] at h2
      obtain ⟨⟨hf, hD⟩, hH⟩ := h2
      refine ⟨fun j => ?_, fun i => ?_, fun i => ?_⟩
      · obtain ⟨⟨h0, hc⟩, ht'⟩ := hf j
        exact ⟨h0, hc, fun hlt => ht'.resolve_left (not_not.mpr hlt)⟩
      · have := hD i
        rwa [netMoveArr_eq, runO_occ h1] at this
      · rw [← runO_occ h3 i]; exact hH i
    refine ⟨hdel, fun i => (hinit i).1, fun t ht j => ((stepOk t ht).1 j).1,
      fun t ht j => ((stepOk t ht).1 j).2.1, fun t ht j => ((stepOk t ht).1 j).2.2,
      fun t ht i => (stepOk t ht).2.1 i, ?_, ?_⟩
    · intro t ht i
      cases t with
      | zero => exact (hinit i).2
      | succ t => exact (stepOk t (by omega)).2.2 i
    · intro i hi
      have := hrun i
      rw [runO_occ hT i, hi] at this
      simpa using this

/-! ### What a schedule that evacuates means -/

variable {f : Schedule B} {T : Nat}

/-- `netMoveQ` as a sum over the links. -/
theorem netMoveQ_eq (d a : Fin B.graph.numEdges → ℚ) (i : Fin n) :
    B.netMoveQ d a i = ∑ j, B.moveQ d a j i := by
  rw [netMoveQ, List.sum_ofFn]

/-- What a step takes from a space: those leaving, minus those arriving. -/
theorem netMoveQ_split (d a : Fin B.graph.numEdges → ℚ) (i : Fin n) :
    B.netMoveQ d a i =
      B.netMoveQ d (fun _ => 0) i - ∑ j, (if (B.graph.edge j).v = i then a j else 0) := by
  simp only [netMoveQ_eq, moveQ, ite_self, sub_zero, ← Finset.sum_sub_distrib]

/-- Over all spaces, a link takes what leaves through it and gives what comes out of it. -/
theorem sum_moveQ (d a : Fin B.graph.numEdges → ℚ) (j : Fin B.graph.numEdges) :
    ∑ i, B.moveQ d a j i = d j - a j := by
  simp [moveQ, Finset.sum_sub_distrib]

/-- Over all spaces, a step takes everything that leaves and gives everything that arrives. -/
theorem sum_netMoveQ (d a : Fin B.graph.numEdges → ℚ) :
    ∑ i, B.netMoveQ d a i = ∑ j, d j - ∑ j, a j := by
  simp only [netMoveQ_eq]
  rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ => B.sum_moveQ d a j

namespace Evacuates

/-- The people coming out of a link at a step entered it earlier, so they are not negative. -/
theorem arriving_nonneg (h : B.Evacuates f T) {t : Nat} (ht : t < T)
    (j : Fin B.graph.numEdges) : 0 ≤ arriving f t j := by
  unfold arriving
  split_ifs with hd
  · exact h.flow_nonneg _ (by have := h.delay_pos j; omega) j
  · exact le_refl 0

/-- **No space ever holds a negative number of people.** -/
theorem occ_nonneg (h : B.Evacuates f T) : ∀ t ≤ T, ∀ i, 0 ≤ B.occ f t i
  | 0, _, i => h.init_nonneg i
  | t + 1, ht, i => by
    have hp := h.present t (by omega) i
    have ha : 0 ≤ ∑ j, (if (B.graph.edge j).v = i then arriving f t j else 0) :=
      Finset.sum_nonneg fun j _ => by
        split_ifs
        · exact h.arriving_nonneg (by omega) j
        · exact le_refl 0
    simp only [occ]
    rw [netMoveQ_split]
    simp only [leaving] at hp
    linarith

/-- The people who came out of link `j` during the first `T` steps are those who entered it
in time. -/
theorem sum_arriving (h : B.Evacuates f T) (j : Fin B.graph.numEdges) :
    ∑ t ∈ Finset.range T, arriving f t j = ∑ s ∈ Finset.range T, f s j := by
  have hd := h.delay_pos j
  -- each arrival is one term of a sum over the times of entry
  have h1 : ∀ t ∈ Finset.range T, arriving f t j =
      ∑ s ∈ Finset.range T, if t + 1 = s + B.delay j then f s j else 0 := by
    intro t ht
    rw [Finset.mem_range] at ht
    unfold arriving
    split_ifs with hle
    · rw [Finset.sum_congr rfl fun s _ => show (if t + 1 = s + B.delay j then f s j else 0)
          = if s = t + 1 - B.delay j then f s j else 0 by
            congr 1; exact propext ⟨fun e => by omega, fun e => by omega⟩,
        Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr (by omega))]
    · symm
      exact Finset.sum_eq_zero fun s _ => ite_eq_right_iff.mpr fun e => by omega
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Finset.mem_range] at hs
  by_cases hin : s + B.delay j ≤ T
  · rw [Finset.sum_congr rfl fun t _ => show (if t + 1 = s + B.delay j then f s j else 0)
        = if t = s + B.delay j - 1 then f s j else 0 by
          congr 1; exact propext ⟨fun e => by omega, fun e => by omega⟩,
      Finset.sum_ite_eq' (Finset.range T) (s + B.delay j - 1) (fun _ => f s j),
      ite_eq_left (Finset.mem_range.mpr (by omega))]
  · rw [h.in_time s hs j (by omega)]
    exact Finset.sum_eq_zero fun t _ => by split_ifs <;> rfl

/-- The people in the building and in the links: those inside at time `t` are those at the
start, minus those who entered links, plus those who came out. -/
theorem sum_occ (t : Nat) :
    ∑ i, B.occ f t i = ∑ i, B.init i
      - ∑ s ∈ Finset.range t, ∑ j, f s j
      + ∑ s ∈ Finset.range t, ∑ j, arriving f s j := by
  induction t with
  | zero => simp [occ]
  | succ t ih =>
    simp only [occ, Finset.sum_sub_distrib, sum_netMoveQ, ih, Finset.sum_range_succ]
    ring

/-- **Everyone reaches a place of safety**: at time `T`, the places of safety hold all the
people who were in the building at the start. -/
theorem evacuated (h : B.Evacuates f T) :
    ∑ i, (if B.exit i then B.occ f T i else 0) = ∑ i, B.init i := by
  have hall : ∑ i, B.occ f T i = ∑ i, B.init i := by
    rw [sum_occ, Finset.sum_comm (f := fun s j => arriving f s j),
      Finset.sum_comm (f := fun s j => f s j)]
    rw [Finset.sum_congr rfl fun j _ => h.sum_arriving j]
    ring
  rw [← hall]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases he : B.exit i
  · rw [h.cleared i he]; rfl
  · rfl

end Evacuates

end Building

end Evacuation

end Englib
