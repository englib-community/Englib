/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Wheatstone bridge: definitions

The definitions of `Englib.OtherEngineering.Wheatstone` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `409902`
-/

@[expose] public section

namespace Englib

namespace Wheatstone

/-- Bridge output `E (R₁ / (R₁ + R₂) − R₄ / (R₃ + R₄))` (V), supply `E`.
Over `Rat`, the model's `out` (`outQ_eq`). -/
def outQ (E R₁ R₂ R₃ R₄ : Rat) : Rat := E * (R₁ / (R₁ + R₂) - R₄ / (R₃ + R₄))

end Wheatstone

end Englib
