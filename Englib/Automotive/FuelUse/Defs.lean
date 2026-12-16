/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Engine efficiency and fuel use: definitions

The definitions of `Englib.Automotive.FuelUse` (see there for what they mean), without its theorems,
so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400201`
-/

@[expose] public section

namespace Englib

namespace FuelUse

/-- kJ in one kWh. -/
def kJPerkWh : Rat := 3600

/-- Efficiency: consumption `b` (g/kWh), heating value `H` (MJ/kg, that is kJ/g).
Over `Rat`, the model's `efficiency` (`efficiencyQ_eq`). -/
def efficiencyQ (b H : Rat) : Rat := 3600 / (b * H)

/-- Fuel per distance (g/km): consumption `b` (g/kWh), power `P` (kW), speed `v` (km/h).
Over `Rat`, the model's `perDistance` (`perDistanceQ_eq`). -/
def perDistanceQ (b P v : Rat) : Rat := b * P / v

end FuelUse

end Englib
