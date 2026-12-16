/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Voltage drop in a cable: definitions

The definitions of `Englib.Electrical.Cable.VoltageDrop` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400899`
-/

@[expose] public section

namespace Englib

namespace VoltageDrop

/-- Drop (V): resistivity `ρ` (Ω mm²/m), length `L` (m), current `I` (A), section `A` (mm²).
Over `Rat`, the model's `drop` (`dropQ_eq`). -/
def dropQ (ρ L I A : Rat) : Rat := 2 * L * I * ρ / A

/-- Three-phase drop between phases; `r3` stands for `√3`.
Over `Rat`, the model's `dropThree` (`dropThreeQ_eq`). -/
def dropThreeQ (r3 ρ L I A : Rat) : Rat := r3 * L * I * ρ / A

/-- Smallest section (mm²) for a drop at most `ΔU` (V).
Over `Rat`, the model's `minSection` (`minSectionQ_eq`). -/
def minSectionQ (ρ L I ΔU : Rat) : Rat := 2 * L * I * ρ / ΔU

end VoltageDrop

end Englib
