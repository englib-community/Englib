/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Uncertainty budgets of a measurement: definitions

The definitions of `Englib.Practice.UncertaintyBudget` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401005`
-/

@[expose] public section

namespace Englib.UncertaintyBudget

/-- The same sum as a plain list, fast to compute. -/
def sumSqL {n : Nat} (c u : Fin n → Rat) : Rat := (List.ofFn fun i => (c i * u i) ^ 2).sum

/-- The check as a plain loop, fast on long budgets. -/
def checkB {n : Nat} (c u : Fin n → Rat) (k Umax : Rat) : Bool :=
  decide (0 ≤ k) && decide (0 ≤ Umax) && decide (k ^ 2 * sumSqL c u ≤ Umax ^ 2)

end Englib.UncertaintyBudget
