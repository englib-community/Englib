/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Diving depth of a pressure hull: definitions

The definitions of `Englib.Maritime.DiveDepth` (see there for what they mean), without its theorems,
so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401505`
-/

@[expose] public section

namespace Englib

namespace DiveDepth

/-- Pressure (Pa): density `ρ` (kg/m³), gravity `g` (m/s²), depth `d` (m).
Over `Rat`, the model's `pressure` (`pressureQ_eq`). -/
def pressureQ (ρ g d : Rat) : Rat := ρ * g * d

end DiveDepth

end Englib
