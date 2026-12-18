/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Building.Quantities.Defs
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Bill of quantities

## Main definitions

* `Quantities.Bill`, `Quantities.Bill.Check`: exact check of a cost against a budget.

## Main statements

* `Quantities.cost_le`: more quantity or a higher price never costs less.
* `Quantities.Bill.ok`: **any quantities and prices up to the largest ones stay in the budget**.

## Implementation notes

Cost is quantity times price for each item; no discounts for large orders.

## Tags

quantity surveying, cost, budget

## Summary

- Contents: bill of quantities
- Results: **stays in the budget**

## Field

ANZSRC 2020 `330207`
-/

@[expose] public section

open Finset

namespace Englib

namespace Quantities

/-- Cost of quantities `q` at prices `p`. -/
def cost {n : ℕ} {K : Type} [Field K] (q p : Fin n → K) : K := ∑ i, q i * p i

/-- The checker's `costQ` (over `ℚ`, in `Defs`, written by hand) is `cost`. -/
theorem costQ_eq {n : ℕ} (q p : Fin n → ℚ) : costQ q p = cost q p := by
  simp only [costQ, cost, Fin.sum_ofFn]

/-- **More quantity or a higher price never costs less.** -/
theorem cost_le {n : ℕ} {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {q p Q P : Fin n → K} (hq : ∀ i, 0 ≤ q i) (hp : ∀ i, 0 ≤ p i) (hQ : ∀ i, q i ≤ Q i)
    (hP : ∀ i, p i ≤ P i) : cost q p ≤ cost Q P :=
  sum_le_sum fun i _ => mul_le_mul (hQ i) (hP i) (hp i) ((hq i).trans (hQ i))

namespace Bill

variable {n : ℕ} (c : Bill n)

/-- **Exact check.** -/
def Check : Prop := (∀ i, 0 ≤ c.price i) ∧ cost c.quantity c.price ≤ c.budget

instance decidableCheck : Decidable c.Check := by unfold Check; infer_instance

/-- The checker's `CheckQ` (over `ℚ`, in `Defs`, written by hand) is `Check`. -/
theorem CheckQ_eq : c.CheckQ = c.Check := by simp only [CheckQ, Check, costQ_eq]

variable {c}

/-- **Any quantities and prices up to the largest ones stay in the budget.** -/
theorem ok (h : c.Check) {q p : Fin n → ℝ} (hq : ∀ i, 0 ≤ q i) (hp : ∀ i, 0 ≤ p i)
    (hQ : ∀ i, q i ≤ c.quantity i) (hP : ∀ i, p i ≤ c.price i) : cost q p ≤ c.budget := by
  refine (cost_le hq hp hQ hP).trans ?_
  have e : cost (fun i => (c.quantity i : ℝ)) (fun i => (c.price i : ℝ)) =
      ((cost c.quantity c.price : ℚ) : ℝ) := by
    unfold cost
    push_cast
    rfl
  rw [e]
  exact_mod_cast h.2

end Bill

end Quantities

end Englib
