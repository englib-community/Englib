/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Submersibles and hovercraft: definitions

The definitions of `Englib.Maritime.Submersible` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401505`
-/

@[expose] public section

namespace Englib

namespace Submersible

/-- Ballast mass (kg) for neutral buoyancy. Over `Rat`, the model's `ballast` (`ballastQ_eq`). -/
def ballastQ (ρ V m : Rat) : Rat := ρ * V - m

/-- Cushion pressure (Pa). Over `Rat`, the model's `cushion` (`cushionQ_eq`). -/
def cushionQ (W A : Rat) : Rat := W / A

end Submersible

end Englib
