/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Voltage dividers with tolerances: definitions

The definitions of `Englib.Electronics.Divider` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400999`
-/

@[expose] public section

namespace Englib

namespace Divider

/-- Output (V): input `V`, top resistor `R₁`, bottom resistor `R₂` (Ω).
Over `Rat`, the model's `out` (`outQ_eq`). -/
def outQ (V R₁ R₂ : Rat) : Rat := V * R₂ / (R₁ + R₂)

end Divider

end Englib
