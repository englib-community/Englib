/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Manufacturing.Inventory.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Economic order quantity

A stock is used at a steady rate `D`. Each order costs `S`; keeping one unit for a year costs `H`.
Large orders cost little in ordering but much in storage.

## Main definitions

* `Inventory.cost`: yearly cost `D S / Q + H Q / 2` for orders of size `Q`.

## Main statements

* `Inventory.cost_ge`: **no order size costs less than `q` with `H q² = 2 D S`**.
* `Inventory.cost_at`: and that cost is `H q`.

## Implementation notes

Steady demand, no shortage, instant delivery, no quantity discount.

## Tags

EOQ, inventory, Harris–Wilson

## Summary

- Contents: how much to order at once
- Results: **the economic order quantity has the lowest cost**

## Field

ANZSRC 2020 `401407`
-/

@[expose] public section

namespace Englib

namespace Inventory

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Yearly cost: demand `D` (units/year), cost `S` per order, cost `H` per unit and year, order
size `Q`. -/
def cost (D S H Q : K) : K := D * S / Q + H * Q / 2

/-- The checker's `costQ` (over `ℚ`, in `Defs`) is `cost`. -/
theorem costQ_eq (D S H Q : ℚ) :
    costQ D S H Q = cost D S H Q := rfl

/-- **The economic order quantity has the lowest cost.** -/
theorem cost_ge {D S H q Q : K} (hH : 0 < H) (hQ : 0 < Q)
    (he : H * q ^ 2 = 2 * D * S) : cost D S H q ≤ cost D S H Q := by
  unfold cost
  rw [show D * S = H * q ^ 2 / 2 by linarith]
  have e : H * q ^ 2 / 2 / Q + H * Q / 2 - (H * q ^ 2 / 2 / q + H * q / 2) =
      H * (Q - q) ^ 2 / (2 * Q) := by
    field_simp
    ring
  have : 0 ≤ H * (Q - q) ^ 2 / (2 * Q) := by positivity
  linarith

/-- The lowest cost is `H q`. -/
theorem cost_at {D S H q : K} (hq : q ≠ 0) (he : H * q ^ 2 = 2 * D * S) :
    cost D S H q = H * q := by
  unfold cost
  rw [show D * S = H * q ^ 2 / 2 by linarith]
  field_simp
  ring

end Inventory

end Englib
