/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Thermal shock of glass: definitions

The definitions of `Englib.Materials.ThermalShock` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401606`
-/

@[expose] public section

namespace Englib

namespace ThermalShock

/-- Stress (Pa): modulus `E` (Pa), expansion `α` (1/Rat), Poisson ratio `ν`, jump `ΔT` (Rat).
Over `Rat`, the model's `stress` (`stressQ_eq`). -/
def stressQ (E α ν ΔT : Rat) : Rat := E * α * ΔT / (1 - ν)

/-- Largest jump (Rat) for a strength `σf` (Pa).
Over `Rat`, the model's `maxJump` (`maxJumpQ_eq`). -/
def maxJumpQ (σf ν E α : Rat) : Rat := σf * (1 - ν) / (E * α)

end ThermalShock

end Englib
