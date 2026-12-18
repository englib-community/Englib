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

namespace Englib.UncertaintyBudget

/-- `Σ (cᵢ uᵢ)²` over `n` sources. Over `Rat`, the model's `sumSq` (`sumSqQ_eq`). -/
def sumSqQ {n : Nat} (c u : Fin n → Rat) : Rat := (List.ofFn fun i => (c i * u i) ^ 2).sum

/-- **The exact check**: `k² Σ (cᵢ uᵢ)² ≤ U_max²`, with `k` and `U_max` not negative.
Over `Rat`, the model's `Check` (`CheckQ_eq`). -/
def CheckQ {n : Nat} (c u : Fin n → Rat) (k Umax : Rat) : Prop :=
  0 ≤ k ∧ 0 ≤ Umax ∧ k ^ 2 * sumSqQ c u ≤ Umax ^ 2

instance {n : Nat} (c u : Fin n → Rat) (k Umax : Rat) : Decidable (CheckQ c u k Umax) := by
  unfold CheckQ; infer_instance

end Englib.UncertaintyBudget
