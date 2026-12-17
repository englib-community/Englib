/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.Formula.CaseTable.Defs
public import Englib.Core.Interval
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.Sections
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Basic.Real.Basic

/-!
# Case tables: complete and disjoint, checked exactly

Design rules are often case tables: "if `λ ≤ 0.2`, then …; if `0.2 < λ ≤ 2`, then …". Each case
here is a list of conditions, each a range of one input with open or closed ends. A table is
*complete* on a box of inputs when some case applies at every point, and *disjoint* when no two
apply at the same point.

Both are properties of infinitely many real points, but a finite check decides them: on each
input, only the position of the value relative to the ends of the conditions matters. The check
takes, on each input, the ends themselves and the midpoints between them, and counts the cases
that apply at every combination.

## Main definitions

* `CaseTable.Cond`: a range of one input; `Cond.Holds`.
* `CaseTable.partitionOk box cases`: the finite check.

## Main statements

* `CaseTable.existsUnique_of_partitionOk`: **if the check passes, exactly one case applies at
  every real point of the box**.

## Implementation notes

The points checked on one input are the ends `E` (with the ends of the box) and the midpoints of
every pair of them: for any real `x` between the lowest and highest end, one of them lies on
the same side of every end as `x` (`exists_rep`). The number of points is the product, over
the inputs, of their numbers: fine for tables of a few inputs.

## Tags

case table, decision table, complete, disjoint, partition, design rule

## Summary

- Contents: case tables: conditions are ranges of inputs with open or closed ends
- Results: **if the finite check passes, exactly one case applies at every real point of the box**
  (complete and disjoint)
-/

@[expose] public section

namespace Englib

namespace CaseTable

/-- `v` is above the end `p` (strictly when `p.2`). -/
def Above (p : ℚ × Bool) (v : ℝ) : Prop := if p.2 then (p.1 : ℝ) < v else (p.1 : ℝ) ≤ v

/-- `v` is below the end `p` (strictly when `p.2`). -/
def Below (p : ℚ × Bool) (v : ℝ) : Prop := if p.2 then v < p.1 else v ≤ p.1

/-- The condition holds at the inputs `x`. -/
def Cond.Holds (c : Cond) (x : ℕ → ℝ) : Prop :=
  (∀ p ∈ c.lower, Above p (x c.input)) ∧ ∀ p ∈ c.upper, Below p (x c.input)

/-- A case (all its conditions) applies at the inputs `x`. -/
def Applies (cs : List Cond) (x : ℕ → ℝ) : Prop := ∀ c ∈ cs, c.Holds x

/-- The real inputs of a list of exact values. -/
def point (l : List ℚ) : ℕ → ℝ := fun k => (l.getD k 0 : ℝ)

/-- `aboveQ` is `Above` at the real value. -/
theorem aboveQ_iff (p : ℚ × Bool) (v : ℚ) : aboveQ p v = true ↔ Above p (v : ℝ) := by
  unfold aboveQ Above; cases p.2 <;> simp

/-- `belowQ` is `Below` at the real value. -/
theorem belowQ_iff (p : ℚ × Bool) (v : ℚ) : belowQ p v = true ↔ Below p (v : ℝ) := by
  unfold belowQ Below; cases p.2 <;> simp

/-- `Option.all` holds when the predicate holds for the value, if any. -/
theorem option_all_iff {α : Type} (f : α → Bool) (o : Option α) :
    o.all f = true ↔ ∀ a ∈ o, f a = true := by
  cases o <;> simp

/-- `appliesQ` is `Applies` at the real point. -/
theorem appliesQ_iff (cs : List Cond) (l : List ℚ) :
    appliesQ cs l = true ↔ Applies cs (point l) := by
  simp only [appliesQ, List.all_eq_true, Bool.and_eq_true, option_all_iff, aboveQ_iff,
    belowQ_iff, Applies, Cond.Holds, point]

/-- The points checked on one input: the ends, and the midpoints of every pair of them. -/
def reps (E : List ℚ) : List ℚ := (E ++ E.flatMap fun a => E.map fun b => (a + b) / 2).dedup

/-- The points checked: every combination of the points of each input. -/
def grid (box : Array (Interval ℚ)) (cases : List (List Cond)) : List (List ℚ) :=
  ((List.range box.size).map fun k => reps (ends box cases k)).sections

/-- The number of cases that apply at the exact point `l`. -/
def count (cases : List (List Cond)) (l : List ℚ) : ℕ :=
  (Finset.univ.filter fun i : Fin cases.length => appliesQ cases[i] l).card

/-- `dedupQ` (in `Defs`, written by hand) is Mathlib's `List.dedup`. -/
theorem dedupQ_eq (l : List ℚ) : dedupQ l = l.dedup := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : a ∈ l
    · simp [dedupQ, ih, List.dedup_cons_of_mem h, List.mem_dedup, h]
    · simp [dedupQ, ih, List.dedup_cons_of_notMem h, List.mem_dedup, h]

/-- `sectionsQ` (in `Defs`, written by hand) is Mathlib's `List.sections`. -/
theorem sectionsQ_eq (L : List (List ℚ)) : sectionsQ L = L.sections := by
  induction L with
  | nil => rfl
  | cons l L ih => simp [sectionsQ, List.sections, ih]

/-- The checker's `repsQ` (over `ℚ`, in `Defs`, written by hand) is `reps`. -/
theorem repsQ_eq (E : List ℚ) : repsQ E = reps E := by
  simp only [repsQ, reps, dedupQ_eq]

/-- The checker's `gridQ` (over `ℚ`, in `Defs`, written by hand) is `grid`. -/
theorem gridQ_eq (box : Array (Interval ℚ)) (cases : List (List Cond)) :
    gridQ box cases = grid box cases := by
  simp only [gridQ, grid, sectionsQ_eq, repsQ_eq]

/-- The checker's `countQ` (over `ℚ`, in `Defs`, written by hand) is `count`. -/
theorem countQ_eq (cases : List (List Cond)) (l : List ℚ) : countQ cases l = count cases l := by
  simp [countQ, count, Fin.univ_def, Finset.card, Finset.filter_val]

/-- **The check**: every condition is on an input of the box, and exactly one case applies at
every point of the grid in the box. -/
def partitionOk (box : Array (Interval ℚ)) (cases : List (List Cond)) : Bool :=
  (cases.all fun cs => cs.all fun c => c.input < box.size) &&
    (grid box cases).all fun l => !inBoxQ box l || count cases l == 1

/-- The checker's `partitionOkQ` (over `ℚ`, in `Defs`) is `partitionOk`. -/
theorem partitionOkQ_eq (box : Array (Interval ℚ)) (cases : List (List Cond)) :
    partitionOkQ box cases = partitionOk box cases :=
  by simp only [partitionOkQ, partitionOk, countQ_eq, gridQ_eq]

/-- `y` lies on the same side as `x` of every end in `E`. -/
def SameSide (E : List ℚ) (x y : ℝ) : Prop :=
  ∀ e ∈ E, ((e : ℝ) < x ↔ (e : ℝ) < y) ∧ (x < e ↔ y < e)

/-- **For a real `x` between two ends, one of the points checked lies on the same side of every
end.** -/
theorem exists_rep (E : List ℚ) (x : ℝ) (ha : ∃ a ∈ E, (a : ℝ) ≤ x)
    (hb : ∃ b ∈ E, x ≤ (b : ℝ)) : ∃ y ∈ reps E, SameSide E x y := by
  classical
  by_cases hx : ∃ e ∈ E, (e : ℝ) = x
  · obtain ⟨e, he, rfl⟩ := hx
    exact ⟨e, by simp [reps, he], fun _ _ => ⟨Iff.rfl, Iff.rfl⟩⟩
  simp only [not_exists, not_and] at hx
  set S := E.toFinset.filter fun e : ℚ => (e : ℝ) < x
  set T := E.toFinset.filter fun e : ℚ => x < (e : ℝ)
  have hS : S.Nonempty := by
    obtain ⟨a, ha, hax⟩ := ha
    exact ⟨a, by simpa [S, ha] using lt_of_le_of_ne hax (hx a ha)⟩
  have hT : T.Nonempty := by
    obtain ⟨b, hb, hxb⟩ := hb
    exact ⟨b, by simpa [T, hb] using lt_of_le_of_ne hxb fun h => hx b hb h.symm⟩
  have haS := Finset.max'_mem S hS
  have hbT := Finset.min'_mem T hT
  set a := S.max' hS
  set b := T.min' hT
  simp only [S, T, Finset.mem_filter, List.mem_toFinset] at haS hbT
  refine ⟨((a + b) / 2 : ℚ), ?_, fun e he => ?_⟩
  · simp only [reps, List.mem_dedup, List.mem_append, List.mem_flatMap, List.mem_map]
    exact Or.inr ⟨a, haS.1, b, hbT.1, rfl⟩
  have hy1 : (a : ℝ) < ((a + b) / 2 : ℚ) := by push_cast; linarith [haS.2, hbT.2]
  have hy2 : (((a + b) / 2 : ℚ) : ℝ) < b := by push_cast; linarith [haS.2, hbT.2]
  rcases lt_or_gt_of_ne (hx e he) with h | h
  · have : e ≤ a := Finset.le_max' S e (by simp [S, he, h])
    have : (e : ℝ) ≤ a := by exact_mod_cast this
    constructor <;> constructor <;> intro <;> linarith
  · have : b ≤ e := Finset.min'_le T e (by simp [T, he, h])
    have : (b : ℝ) ≤ e := by exact_mod_cast this
    constructor <;> constructor <;> intro <;> linarith

/-- On the same side of every end, the lower ends are passed alike. -/
theorem above_iff {E : List ℚ} {x y : ℝ} (h : SameSide E x y) {p : ℚ × Bool} (hp : p.1 ∈ E) :
    Above p x ↔ Above p y := by
  unfold Above
  have := h p.1 hp
  split_ifs
  · exact this.1
  · rw [← not_lt, ← not_lt, this.2]

/-- On the same side of every end, the upper ends are passed alike. -/
theorem below_iff {E : List ℚ} {x y : ℝ} (h : SameSide E x y) {p : ℚ × Bool} (hp : p.1 ∈ E) :
    Below p x ↔ Below p y := by
  unfold Below
  have := h p.1 hp
  split_ifs
  · exact this.2
  · rw [← not_lt, ← not_lt, this.1]

/-- The inputs `x` lie in the box (each within its range). -/
def InBox (box : Array (Interval ℚ)) (x : ℕ → ℝ) : Prop :=
  ∀ k < box.size, ((box.getD k ⟨0, 0⟩).lo : ℝ) ≤ x k ∧ x k ≤ (box.getD k ⟨0, 0⟩).hi

/-- **If the check passes, exactly one case applies at every real point of the box.** -/
theorem existsUnique_of_partitionOk {box : Array (Interval ℚ)} {cases : List (List Cond)}
    (h : partitionOk box cases = true) {x : ℕ → ℝ} (hx : InBox box x) :
    ∃! i : Fin cases.length, Applies cases[i] x := by
  classical
  simp only [partitionOk, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  obtain ⟨hin, hgrid⟩ := h
  have hrep : ∀ k < box.size, ∃ y ∈ reps (ends box cases k), SameSide (ends box cases k) (x k) y :=
    fun k hk => exists_rep _ _ ⟨_, List.mem_cons_self .., (hx k hk).1⟩
      ⟨_, List.mem_cons_of_mem _ (List.mem_cons_self ..), (hx k hk).2⟩
  choose! g hg using hrep
  set l : List ℚ := (List.range box.size).map g
  have hl : ∀ k < box.size, l.getD k 0 = g k := fun k hk => by
    simp [l, List.getD_eq_getElem?_getD, hk]
  have hmem : l ∈ grid box cases := by
    simp only [grid, List.mem_sections, l, List.forall₂_map_left_iff, List.forall₂_map_right_iff,
      List.forall₂_same]
    intro k hk
    exact (hg k (List.mem_range.1 hk)).1
  have side : ∀ k < box.size, SameSide (ends box cases k) (x k) (point l k) := fun k hk => by
    simp only [point, hl k hk]; exact (hg k hk).2
  have hbox : inBoxQ box l = true := by
    simp only [inBoxQ, List.all_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    intro k hk
    have s := side k hk
    have hlo := (s _ (List.mem_cons_self ..)).2
    have hhi := (s _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))).1
    have h1 : ((box.getD k ⟨0, 0⟩).lo : ℝ) ≤ point l k := by
      rw [← not_lt, ← hlo, not_lt]; exact (hx k hk).1
    have h2 : point l k ≤ ((box.getD k ⟨0, 0⟩).hi : ℝ) := by
      rw [← not_lt, ← hhi, not_lt]; exact (hx k hk).2
    simp only [point] at h1 h2
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  have hcount := hgrid l hmem
  simp only [hbox, Bool.not_true, Bool.false_or, beq_iff_eq] at hcount
  -- each case applies at `x` exactly when it applies at the point checked
  have heq : ∀ i : Fin cases.length, Applies cases[i] x ↔ appliesQ cases[i] l = true := by
    intro i
    rw [appliesQ_iff]
    refine forall₂_congr fun c hc => ?_
    have hk : c.input < box.size := hin _ (List.getElem_mem _) c hc
    have hE : ∀ p, (p ∈ c.lower ∨ p ∈ c.upper) → p.1 ∈ ends box cases c.input := by
      intro p hp
      refine List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ?_)
      simp only [List.mem_flatMap, List.mem_filter, List.mem_flatten, beq_iff_eq,
        List.mem_append, List.mem_map, Option.mem_toList]
      exact ⟨c, ⟨⟨_, List.getElem_mem _, hc⟩, rfl⟩, hp.elim (fun h => Or.inl ⟨p, h, rfl⟩)
        fun h => Or.inr ⟨p, h, rfl⟩⟩
    unfold Cond.Holds
    refine and_congr (forall₂_congr fun p hp => above_iff (side _ hk) (hE p (Or.inl hp)))
      (forall₂_congr fun p hp => below_iff (side _ hk) (hE p (Or.inr hp)))
  obtain ⟨i, hi⟩ := Finset.card_eq_one.1 hcount
  refine ⟨i, (heq i).2 ?_, fun j hj => ?_⟩
  · have : i ∈ ({i} : Finset _) := Finset.mem_singleton_self i
    rw [← hi] at this; simpa using this
  · have : j ∈ Finset.univ.filter fun i : Fin cases.length => appliesQ cases[i] l := by
      simpa using (heq j).1 hj
    rw [hi] at this; simpa using this

end CaseTable

end Englib
