/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Washing a solution out of solids: definitions

The definitions of `Englib.Resources.Washing` (see there for what they mean), without its theorems,
so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401903`
-/

@[expose] public section

namespace Englib

namespace Washing

/-- Share of the solute left after `n` washes with a ratio `r`.
Over `Rat`, the model's `left` (`leftQ_eq`). -/
def leftQ (r : Rat) (n : Nat) : Rat := (1 / (1 + r)) ^ n

end Washing

end Englib
