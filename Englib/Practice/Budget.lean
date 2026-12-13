/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.Linarith

/-!
# Budgets: mass, power, cost added up over a tree of subsystems

A system is split into subsystems, and those into parts. A *budget* follows one quantity that
adds up (mass, electric power, heat, cost, delay along a chain) over this tree. Each item has
its *own* value (what is not in a sub-item: cables, brackets) with an optional *margin* for
what is not yet known (for example `1/5` for 20% more), and may have an *allocation*: the most
it may use.

Item `i`'s *total* is its own value with margin, plus the totals of its sub-items. The check:
every item's total is within its allocation, and the allocations of its sub-items, plus its own
value, fit within it.

## Main definitions

* `Budget.Tree n`: `n` items, each with a parent (or none, at the top), own value, margin and
  allocation.
* `Budget.Tree.weight`: own value with margin. `Budget.Tree.childSum`: sum over the sub-items.
* `Budget.Tree.Check`: the totals are right, within their allocations, and the shares fit.
* `Budget.Tree.check`: the same check, in one pass over the items (`check_iff`).

## Main statements

* `Budget.Tree.total_le`: every item's total is within its allocation.
* `Budget.Tree.shares_le`: the sub-items' allocations and own value fit within the item's.
* `Budget.Tree.top_sum`: **the totals of the top items add up to the sum of every item's own
  value with margin**: nothing is counted twice or missed.

## Implementation notes

A parent comes before its sub-items (`parent i < i`), so the tree has no loops. Values are
exact numbers in any unit; adding them up is only right for quantities that add up (mass,
power at the same voltage, cost), not for a temperature or an efficiency.

## Tags

budget, mass budget, power budget, allocation, margin, systems engineering

## Summary

- Contents: mass, power or cost over a tree of subsystems
- Results: **every total within its allocation; nothing counted twice or missed**

## Field

ANZSRC 2020 `401005`
-/

@[expose] public section

namespace Englib.Budget

open Finset

/-- A budget over `n` items. -/
structure Tree (n : ℕ) where
  /-- The item each item belongs to, if any (`none` for a top item). -/
  parent : Fin n → Option (Fin n)
  /-- Own value of each item, not counting its sub-items. -/
  own : Fin n → ℚ
  /-- Margin for what is not yet known, as a fraction of the own value (`1/5` = 20%). -/
  margin : Fin n → ℚ
  /-- The most each item may use, if it has a limit. -/
  alloc : Fin n → Option ℚ
  /-- The total of each item, as claimed by the producer (checked). -/
  total : Fin n → ℚ

namespace Tree

variable {n : ℕ} (b : Tree n)

/-- Own value with its margin. -/
def weight (i : Fin n) : ℚ := b.own i * (1 + b.margin i)

/-- The sum of `v` over the sub-items of `i`. -/
def childSum (v : Fin n → ℚ) (i : Fin n) : ℚ :=
  ∑ j, if b.parent j = some i then v j else 0

/-- What a sub-item counts for in its parent's shares: its allocation if it has one, its total
otherwise. -/
def share (i : Fin n) : ℚ := (b.alloc i).getD (b.total i)

/-- **Exact check.** Parents come first; own values and margins are not negative; each total
is the own value with margin plus the sub-items' totals; each total is within its allocation,
and so are the own value with margin and the sub-items' shares. -/
def Check : Prop :=
  ∀ i, (∀ p, b.parent i = some p → p < i) ∧ 0 ≤ b.own i ∧ 0 ≤ b.margin i ∧
    b.total i = b.weight i + b.childSum b.total i ∧
    ∀ a, b.alloc i = some a → b.total i ≤ a ∧ b.weight i + b.childSum b.share i ≤ a

/-! ### The check in one pass -/

/-- Adds `v j` to the slot of `j`'s parent, for each `j` of `l`. -/
def addToParents (v : Fin n → ℚ) (l : List (Fin n)) (acc : Array ℚ) : Array ℚ :=
  l.foldl (fun acc j => match b.parent j with
    | some i => acc.modify i (· + v j)
    | none => acc) acc

theorem size_addToParents (v : Fin n → ℚ) (l : List (Fin n)) (acc : Array ℚ) :
    (b.addToParents v l acc).size = acc.size := by
  induction l generalizing acc with
  | nil => rfl
  | cons j l ih =>
    simp only [addToParents, List.foldl_cons] at ih ⊢
    split <;> simp [ih]

theorem getD_modify_self (acc : Array ℚ) (k : ℕ) (hk : k < acc.size) (f : ℚ → ℚ) :
    (acc.modify k f).getD k 0 = f (acc.getD k 0) := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_modify, Array.getD_eq_getD_getElem?]
  simp [hk]

theorem getD_modify_ne (acc : Array ℚ) (k m : ℕ) (h : k ≠ m) (f : ℚ → ℚ) :
    (acc.modify k f).getD m 0 = acc.getD m 0 := by
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_modify, Array.getD_eq_getD_getElem?]
  simp [h]

theorem getD_addToParents (v : Fin n → ℚ) (l : List (Fin n)) (acc : Array ℚ)
    (h : acc.size = n) (i : Fin n) :
    (b.addToParents v l acc).getD i 0 =
      acc.getD i 0 + (l.map fun j => if b.parent j = some i then v j else 0).sum := by
  induction l generalizing acc with
  | nil => simp [addToParents]
  | cons j l ih =>
    have step := ih
    simp only [addToParents] at step
    simp only [addToParents, List.foldl_cons, List.map_cons, List.sum_cons]
    cases hp : b.parent j with
    | none =>
      simp only [reduceCtorEq, ite_false, zero_add]
      exact step acc h
    | some p =>
      simp only []
      rw [step _ (by simp [h])]
      by_cases hpi : p = i
      · subst hpi
        rw [getD_modify_self _ _ (by simp [h])]
        simp only [ite_true, add_assoc]
      · have hne : (p : ℕ) ≠ i := fun e => hpi (Fin.ext e)
        rw [getD_modify_ne _ _ _ hne]
        simp [hpi]

/-- The sums over the sub-items of every item, in one pass. -/
def childSums (v : Fin n → ℚ) : Array ℚ :=
  b.addToParents v (List.finRange n) (Array.replicate n 0)

theorem childSums_getD (v : Fin n → ℚ) (i : Fin n) :
    (b.childSums v).getD i 0 = b.childSum v i := by
  rw [childSums, getD_addToParents _ _ _ _ (by simp), childSum, ← Fin.sum_univ_def]
  simp [Array.getD_eq_getD_getElem?]

/-- The check of one item, given the sums over sub-items `cs` (totals) and `ss` (shares). -/
def itemOk (cs ss : Array ℚ) (i : Fin n) : Bool :=
  (match b.parent i with | some p => decide (p < i) | none => true) &&
    decide (0 ≤ b.own i) && decide (0 ≤ b.margin i) &&
    decide (b.total i = b.weight i + cs.getD i 0) &&
    (match b.alloc i with
      | some a => decide (b.total i ≤ a) && decide (b.weight i + ss.getD i 0 ≤ a)
      | none => true)

/-- **The check in one pass**: the sums over sub-items are built once, then each item is
checked. -/
def check : Bool :=
  let cs := b.childSums b.total
  let ss := b.childSums b.share
  (List.finRange n).all (b.itemOk cs ss)

theorem check_iff : b.check = true ↔ b.Check := by
  simp only [check, List.all_eq_true, List.mem_finRange, true_implies, Check, itemOk,
    childSums_getD, Bool.and_eq_true, decide_eq_true_eq]
  refine forall_congr' fun i => ?_
  constructor
  · rintro ⟨⟨⟨⟨hp, ho⟩, hm⟩, ht⟩, ha⟩
    refine ⟨fun p e => ?_, ho, hm, ht, fun a e => ?_⟩
    · simpa [e] using hp
    · simpa [e] using ha
  · rintro ⟨hp, ho, hm, ht, ha⟩
    refine ⟨⟨⟨⟨?_, ho⟩, hm⟩, ht⟩, ?_⟩
    · cases e : b.parent i with
      | none => rfl
      | some p => simpa using hp p e
    · cases e : b.alloc i with
      | none => rfl
      | some a => simpa using ha a e

instance : Decidable b.Check := decidable_of_iff _ b.check_iff

/-! ### What the check proves -/

variable {b}

/-- **Every item's total is within its allocation.** -/
theorem total_le (h : b.Check) {i : Fin n} {a : ℚ} (ha : b.alloc i = some a) :
    b.total i ≤ a := ((h i).2.2.2.2 a ha).1

/-- **The sub-items' shares and the own value with margin fit within the item's
allocation.** -/
theorem shares_le (h : b.Check) {i : Fin n} {a : ℚ} (ha : b.alloc i = some a) :
    b.weight i + b.childSum b.share i ≤ a := ((h i).2.2.2.2 a ha).2

/-- **Nothing counted twice or missed**: the totals of the top items add up to the sum of every
item's own value with margin. -/
theorem top_sum (h : b.Check) :
    (∑ i, if b.parent i = none then b.total i else 0) = ∑ i, b.weight i := by
  have e : ∀ i, b.total i = b.weight i + b.childSum b.total i := fun i => (h i).2.2.2.1
  have swap : (∑ i, b.childSum b.total i) = ∑ j, if b.parent j = none then 0 else b.total j := by
    simp only [childSum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    cases hp : b.parent j with
    | none => simp
    | some p => simp
  have tot : (∑ i, b.total i) = ∑ i, b.weight i + ∑ i, b.childSum b.total i := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => e i
  have split : (∑ i, b.total i) = (∑ i, if b.parent i = none then b.total i else 0) +
      ∑ i, if b.parent i = none then 0 else b.total i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split <;> simp
  linarith

end Tree

end Englib.Budget
