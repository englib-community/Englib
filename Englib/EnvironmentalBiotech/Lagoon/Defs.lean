/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Treatment lagoon: definitions

The definitions of `Englib.EnvironmentalBiotech.Lagoon` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `410303`
-/

@[expose] public section

namespace Englib

namespace Lagoon

/-- Outflow concentration `C₀ / (1 + k τ)`: inflow `C₀`, decay rate `k` (1/d), detention `τ` (d).
Over `Rat`, the model's `out` (`outQ_eq`). -/
def outQ (C₀ k τ : Rat) : Rat := C₀ / (1 + k * τ)

end Lagoon

end Englib
