/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Economic order quantity: definitions

The definitions of `Englib.Manufacturing.Inventory` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401407`
-/

@[expose] public section

namespace Englib

namespace Inventory

/-- Yearly cost: demand `D` (units/year), cost `S` per order, cost `H` per unit and year, order
size `Q`. Over `Rat`, the model's `cost` (`costQ_eq`). -/
def costQ (D S H Q : Rat) : Rat := D * S / Q + H * Q / 2

end Inventory

end Englib
