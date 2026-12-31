/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Core.FastRat

/-!
# Tolerances and measurement errors: definitions

The definitions of `Englib.Core.Uncertainty` (see there for what they mean), without its theorems,
so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace Uncertainty

/-- Parts with tolerances, and limits of their weighted sum (a gap, a length, ...). -/
structure Stack (n : Nat) where
  /-- Weight of each part (often 1 or -1). -/
  weight : Fin n → Rat
  /-- Nominal value. -/
  nominal : Fin n → Rat
  /-- Tolerance. -/
  tolerance : Fin n → Rat
  /-- Lowest allowed sum. -/
  low : Rat
  /-- Highest allowed sum. -/
  high : Rat

end Uncertainty

end Englib

namespace Englib

namespace Uncertainty

namespace Stack

variable {n : Nat} (c : Stack n)

/-- Nominal sum. Over `Rat`, the model's `middle` (`middleQ_eq`). -/
def middleQ : Rat := (List.ofFn fun i => c.weight i * c.nominal i).sum

/-- Worst error of the sum. Over `Rat`, the model's `worst` (`worstQ_eq`). -/
def worstQ : Rat := (List.ofFn fun i => (c.weight i).abs * c.tolerance i).sum

/-- **Exact check.** Over `Rat`, the model's `Check` (`CheckQ_eq`). -/
def CheckQ : Prop :=
  (∀ i, 0 ≤ c.tolerance i) ∧ c.low ≤ c.middleQ - c.worstQ ∧ c.middleQ + c.worstQ ≤ c.high

instance decidableCheckQ : Decidable c.CheckQ := by unfold CheckQ; infer_instance

variable {c}

end Stack

end Uncertainty

end Englib
