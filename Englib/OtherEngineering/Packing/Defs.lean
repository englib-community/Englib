/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Packing of grains: definitions

The definitions of `Englib.OtherEngineering.Packing` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `409903`
-/

@[expose] public section

namespace Englib

namespace Packing

/-- Void ratio `n / (1 − n)` from the porosity `n`.
Over `Rat`, the model's `voidRatio` (`voidRatioQ_eq`). -/
def voidRatioQ (n : Rat) : Rat := n / (1 - n)

/-- Bulk density `ρₛ (1 − n)`. Over `Rat`, the model's `bulk` (`bulkQ_eq`). -/
def bulkQ (ρs n : Rat) : Rat := ρs * (1 - n)

end Packing

end Englib
