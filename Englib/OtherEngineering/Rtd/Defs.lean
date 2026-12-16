/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Resistance thermometers: definitions

The definitions of `Englib.OtherEngineering.Rtd` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `409902`
-/

@[expose] public section

namespace Englib

namespace Rtd

/-- Resistance (Ω): `R₀` (Ω), coefficient `α` (1/Rat), temperature above the reference `T` (Rat).
Over `Rat`, the model's `resistance` (`resistanceQ_eq`). -/
def resistanceQ (R₀ α T : Rat) : Rat := R₀ * (1 + α * T)

/-- Temperature above the reference read from the resistance `R`.
Over `Rat`, the model's `temperature` (`temperatureQ_eq`). -/
def temperatureQ (R₀ α R : Rat) : Rat := (R / R₀ - 1) / α

end Rtd

end Englib
