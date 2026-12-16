/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Capacitors and coils: definitions

The definitions of `Englib.Electrical.Electromagnetics` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400807`
-/

@[expose] public section

namespace Englib

namespace Electromagnetics

/-- Parallel-plate capacitor (F): permittivity `ε` (F/m), area `A` (m²), gap `d` (m).
Over `Rat`, the model's `plate` (`plateQ_eq`). -/
def plateQ (ε A d : Rat) : Rat := ε * A / d

/-- Two capacitors in series. Over `Rat`, the model's `series` (`seriesQ_eq`). -/
def seriesQ (C₁ C₂ : Rat) : Rat := C₁ * C₂ / (C₁ + C₂)

/-- Long coil (H): permeability `μ` (H/m), turns `N`, area `A` (m²), length `l` (m).
Over `Rat`, the model's `solenoid` (`solenoidQ_eq`). -/
def solenoidQ (μ N A l : Rat) : Rat := μ * N ^ 2 * A / l

/-- Stored energy (J) of a coil `L` with current `I`, or of a capacitor `C` with voltage `V`.
Over `Rat`, the model's `energy` (`energyQ_eq`). -/
def energyQ (L I : Rat) : Rat := L * I ^ 2 / 2

end Electromagnetics

end Englib
