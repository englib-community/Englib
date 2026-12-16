/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Long slopes (infinite slope): definitions

The definitions of `Englib.Resources.Geomechanics.Slope` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401902`
-/

@[expose] public section

namespace Englib

namespace Slope

/-- Factor of safety: cohesion `c` (kPa), unit weight `γ` (kN/m³), depth `z` (m), friction `μ`,
gradient `s`. Over `Rat`, the model's `safety` (`safetyQ_eq`). -/
def safetyQ (c γ z μ s : Rat) : Rat := (c + γ * z / (1 + s ^ 2) * μ) / (γ * z * s / (1 + s ^ 2))

end Slope

end Englib
