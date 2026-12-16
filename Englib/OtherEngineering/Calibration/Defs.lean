/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Two-point calibration: definitions

The definitions of `Englib.OtherEngineering.Calibration` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `409902`
-/

@[expose] public section

namespace Englib

namespace Calibration

/-- Calibrated value of the reading `r`: `y₁ + (y₂ − y₁)(r − r₁) / (r₂ − r₁)`.
Over `Rat`, the model's `value` (`valueQ_eq`). -/
def valueQ (r₁ y₁ r₂ y₂ r : Rat) : Rat := y₁ + (y₂ - y₁) * (r - r₁) / (r₂ - r₁)

end Calibration

end Englib
