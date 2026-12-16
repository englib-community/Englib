/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Tolerances and measurement errors: definitions

The definitions of `Englib.Core.Uncertainty` (see there for what they mean), without its theorems,
so that the checker runs them without Mathlib.
-/

@[expose] public section

namespace Englib

namespace Uncertainty

section Field

end Field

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

namespace Stack

variable {n : Nat} (c : Stack n)

variable {c}

end Stack

end Uncertainty

end Englib
