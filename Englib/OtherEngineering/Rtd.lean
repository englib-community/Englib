/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.OtherEngineering.Rtd.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Resistance thermometers

A resistance thermometer with the resistance `R₀` at the reference temperature and the
coefficient `α` reads `R₀ (1 + α T)` at `T` above it; the temperature read from `R` is
`(R / R₀ − 1) / α`, which grows with `R`.

## Main definitions

* `Rtd.resistance`.
* `Rtd.temperature`.

## Main statements

* `Rtd.temperature_resistance`: **reading back gives the temperature**.
* `Rtd.temperature_mono`: **more resistance, a higher reading**.

## Implementation notes

The linear law; over wide ranges the real curve is not linear and the standard curve of the
sensor's class applies.

## Tags

resistance thermometer, RTD, temperature coefficient, instrumentation

## Summary

- Contents: temperature from a resistance thermometer
- Results: **more resistance, a higher reading**

## Field

ANZSRC 2020 `409902`
-/

@[expose] public section

namespace Englib

namespace Rtd

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Resistance (Ω): `R₀` (Ω), coefficient `α` (1/K), temperature above the reference `T` (K). -/
def resistance (R₀ α T : K) : K := R₀ * (1 + α * T)

/-- The checker's `resistanceQ` (over `ℚ`, in `Defs`) is `resistance`. -/
theorem resistanceQ_eq (R₀ α T : ℚ) :
    resistanceQ R₀ α T = resistance R₀ α T := rfl

/-- Temperature above the reference read from the resistance `R`. -/
def temperature (R₀ α R : K) : K := (R / R₀ - 1) / α

/-- The checker's `temperatureQ` (over `ℚ`, in `Defs`) is `temperature`. -/
theorem temperatureQ_eq (R₀ α R : ℚ) :
    temperatureQ R₀ α R = temperature R₀ α R := rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **Reading back gives the temperature.** -/
theorem temperature_resistance {R₀ α T : K} (hR : R₀ ≠ 0) (hα : α ≠ 0) :
    temperature R₀ α (resistance R₀ α T) = T := by
  unfold temperature resistance
  field_simp
  ring

/-- **More resistance, a higher reading.** -/
theorem temperature_mono {R₀ α R R' : K} (hR : 0 < R₀) (hα : 0 < α) (h : R ≤ R') :
    temperature R₀ α R ≤ temperature R₀ α R' := by
  unfold temperature
  apply div_le_div_of_nonneg_right _ hα.le
  have := div_le_div_of_nonneg_right h hR.le
  linarith

end Rtd

end Englib
