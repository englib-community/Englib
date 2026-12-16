/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Gliding: definitions

The definitions of `Englib.Aerospace.Glide` (see there for what they mean), without its theorems, so
that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400105`
-/

@[expose] public section

namespace Englib

namespace Glide

/-- Still-air glide distance `h E` (m): height `h` (m), lift-to-drag ratio `E`.
Over `Rat`, the model's `distance` (`distanceQ_eq`). -/
def distanceQ (h E : Rat) : Rat := h * E

end Glide

end Englib
