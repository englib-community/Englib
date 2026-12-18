/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Bill of quantities: definitions

The definitions of `Englib.Building.Quantities` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `330207`
-/

@[expose] public section

namespace Englib

namespace Quantities

/-- Bill to check. -/
structure Bill (n : Nat) where
  /-- Largest quantity of each item. -/
  quantity : Fin n → Rat
  /-- Largest price of each item. -/
  price : Fin n → Rat
  /-- Budget. -/
  budget : Rat

/-- Cost `∑ i, q i * p i` over `Rat`: the model's `cost` (`costQ_eq`); written by hand. -/
def costQ {n : Nat} (q p : Fin n → Rat) : Rat := (List.ofFn fun i => q i * p i).sum

/-- **Exact check**, over `Rat`: the model's `Bill.Check` (`Bill.CheckQ_eq`); written by hand. -/
def Bill.CheckQ {n : Nat} (c : Bill n) : Prop :=
  (∀ i, 0 ≤ c.price i) ∧ costQ c.quantity c.price ≤ c.budget

instance {n : Nat} (c : Bill n) : Decidable c.CheckQ := by unfold Bill.CheckQ; infer_instance

end Quantities

end Englib

