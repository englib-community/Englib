/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Finance.CarbonPrice.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Is cutting emissions worth it at a carbon price

A project avoids `t` tonnes of CO₂ for a cost `C`. With a carbon price `p` per tonne it saves `p t`.

## Main definitions

* `CarbonPrice.abatementCost`: `C / t` per tonne.
* `CarbonPrice.net`: `p t - C`.

## Main statements

* `CarbonPrice.net_nonneg_iff`: **the project pays exactly when its cost per tonne is at most the
  price**.

## Implementation notes

One period; discounting of later savings is in `Finance.DiscountedCashFlow`.

## Tags

carbon price, abatement cost, climate finance

## Summary

- Contents: is cutting emissions worth it at a carbon price
- Results: **a project pays exactly when its cost per tonne is at most the carbon price**

## Field

ANZSRC 2020 `350201`
-/

@[expose] public section

namespace Englib

namespace CarbonPrice

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Cost per tonne avoided. -/
def abatementCost (C t : K) : K := C / t

/-- The checker's `abatementCostQ` (over `ℚ`, in `Defs`) is `abatementCost`. -/
theorem abatementCostQ_eq (C t : ℚ) :
    abatementCostQ C t = abatementCost C t := rfl

/-- Net gain at the price `p`. -/
def net (p t C : K) : K := p * t - C

/-- The checker's `netQ` (over `ℚ`, in `Defs`) is `net`. -/
theorem netQ_eq (p t C : ℚ) :
    netQ p t C = net p t C := rfl

/-- **The project pays exactly when its cost per tonne is at most the price.** -/
theorem net_nonneg_iff {p t C : K} (ht : 0 < t) : 0 ≤ net p t C ↔ abatementCost C t ≤ p := by
  unfold net abatementCost
  rw [div_le_iff₀ ht, sub_nonneg]

end CarbonPrice

end Englib
