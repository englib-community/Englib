/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Burning a fuel in air: definitions

The definitions of `Englib.Chemical.Combustion` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400402`
-/

@[expose] public section

namespace Englib

namespace Combustion

/-- Flue gas, moles per mole of fuel. -/
structure Flue (K : Type) where
  /-- Carbon dioxide. -/
  co2 : K
  /-- Water. -/
  h2o : K
  /-- Oxygen left over. -/
  o2 : K
  /-- Nitrogen. -/
  n2 : K

end Combustion

end Englib

namespace Englib

namespace Combustion

/-- Moles of O₂ to burn one mole of `CₓHᵧO_z` completely.
Over `Rat`, the model's `oxygen` (`oxygenQ_eq`). -/
def oxygenQ (x y z : Rat) : Rat := x + y / 4 - z / 2

/-- Flue gas with `n` times the air needed and `r` moles of N₂ per mole of O₂ in the air.
Over `Rat`, the model's `flue` (`flueQ_eq`). -/
def flueQ (x y z n r : Rat) : Flue Rat :=
  ⟨x, y / 2, (n - 1) * oxygenQ x y z, n * r * oxygenQ x y z⟩

end Combustion

end Englib
