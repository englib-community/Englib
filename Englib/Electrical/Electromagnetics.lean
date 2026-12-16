/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Electrical.Electromagnetics.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Capacitors and coils

## Main definitions

* `Electromagnetics.plate`: parallel-plate capacitor `ε A / d`.
* `Electromagnetics.series`: two capacitors in series.
* `Electromagnetics.solenoid`: long coil `μ N² A / l`.
* `Electromagnetics.energy`: stored energy `L I² / 2` (also `C V² / 2`).

## Main statements

* `Electromagnetics.series_le_left`: **two capacitors in series hold less than either**.
* `Electromagnetics.solenoid_turns`: `n` times the turns, `n²` times the inductance.
* `Electromagnetics.plate_gap`: half the gap, twice the capacitance.

## Implementation notes

Edge effects of the plates and the ends of the coil are neglected; materials are linear.

## Tags

capacitance, inductance, energy

## Summary

- Contents: capacitors and coils
- Results: two in series hold less than either; twice the turns, four times the inductance

## Field

ANZSRC 2020 `400807`
-/

@[expose] public section

namespace Englib

namespace Electromagnetics

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Parallel-plate capacitor (F): permittivity `ε` (F/m), area `A` (m²), gap `d` (m). -/
def plate (ε A d : K) : K := ε * A / d

/-- The checker's `plateQ` (over `ℚ`, in `Defs`) is `plate`. -/
theorem plateQ_eq (ε A d : ℚ) :
    plateQ ε A d = plate ε A d := rfl

/-- Two capacitors in series. -/
def series (C₁ C₂ : K) : K := C₁ * C₂ / (C₁ + C₂)

/-- The checker's `seriesQ` (over `ℚ`, in `Defs`) is `series`. -/
theorem seriesQ_eq (C₁ C₂ : ℚ) :
    seriesQ C₁ C₂ = series C₁ C₂ := rfl

/-- Long coil (H): permeability `μ` (H/m), turns `N`, area `A` (m²), length `l` (m). -/
def solenoid (μ N A l : K) : K := μ * N ^ 2 * A / l

/-- The checker's `solenoidQ` (over `ℚ`, in `Defs`) is `solenoid`. -/
theorem solenoidQ_eq (μ N A l : ℚ) :
    solenoidQ μ N A l = solenoid μ N A l := rfl

/-- Stored energy (J) of a coil `L` with current `I`, or of a capacitor `C` with voltage `V`. -/
def energy (L I : K) : K := L * I ^ 2 / 2

/-- The checker's `energyQ` (over `ℚ`, in `Defs`) is `energy`. -/
theorem energyQ_eq (L I : ℚ) :
    energyQ L I = energy L I := rfl

/-- **Two capacitors in series hold less than either.** -/
theorem series_le_left {C₁ C₂ : K} (h1 : 0 < C₁) (h2 : 0 < C₂) : series C₁ C₂ ≤ C₁ := by
  unfold series
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- `n` times the turns, `n²` times the inductance. -/
theorem solenoid_turns (μ N A l n : K) :
    solenoid μ (n * N) A l = n ^ 2 * solenoid μ N A l := by
  unfold solenoid
  ring

/-- Half the gap, twice the capacitance. -/
theorem plate_gap (ε A d : K) : plate ε A (d / 2) = 2 * plate ε A d := by
  unfold plate
  ring

/-- Twice the current, four times the energy. -/
theorem energy_double (L I : K) : energy L (2 * I) = 4 * energy L I := by
  unfold energy
  ring

end Electromagnetics

end Englib
