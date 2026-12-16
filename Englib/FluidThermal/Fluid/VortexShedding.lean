/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.FluidThermal.Fluid.VortexShedding.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Wind making structures vibrate (vortex shedding)

Wind of speed `U` past a cylinder of diameter `D` sheds vortices at `f = St U / D` (Strouhal
number `St`, about 0.2). Near the natural frequency of the structure, it can vibrate strongly.

## Main definitions

* `VortexShedding.frequency`.
* `VortexShedding.criticalSpeed`: `fn D / St`.

## Main statements

* `VortexShedding.frequency_critical`: **at the critical speed the shedding frequency is the
  natural frequency**.
* `VortexShedding.frequency_lt`: below it, the shedding is slower.

## Implementation notes

The Strouhal number depends on the Reynolds number and the shape.

## Tags

vortex shedding, Strouhal, fluid-structure interaction, wind

## Summary

- Contents: wind making chimneys and cables vibrate
- Results: **at the critical wind speed the vortices shed exactly at the natural frequency**

## Field

ANZSRC 2020 `401206`
-/

@[expose] public section

namespace Englib

namespace VortexShedding

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Shedding frequency (Hz): Strouhal number `St`, wind `U` (m/s), diameter `D` (m). -/
def frequency (St U D : K) : K := St * U / D

/-- The checker's `frequencyQ` (over `ℚ`, in `Defs`) is `frequency`. -/
theorem frequencyQ_eq (St U D : ℚ) :
    frequencyQ St U D = frequency St U D := rfl

/-- Critical wind speed (m/s) for a natural frequency `fn` (Hz). -/
def criticalSpeed (fn D St : K) : K := fn * D / St

/-- The checker's `criticalSpeedQ` (over `ℚ`, in `Defs`) is `criticalSpeed`. -/
theorem criticalSpeedQ_eq (fn D St : ℚ) :
    criticalSpeedQ fn D St = criticalSpeed fn D St := rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **At the critical speed, shedding at the natural frequency.** -/
theorem frequency_critical {St fn D : K} (hS : St ≠ 0) (hD : D ≠ 0) :
    frequency St (criticalSpeed fn D St) D = fn := by
  unfold frequency criticalSpeed
  field_simp

/-- Below it, slower shedding. -/
theorem frequency_lt {St fn D U : K} (hS : 0 < St) (hD : 0 < D) (h : U < criticalSpeed fn D St) :
    frequency St U D < fn := by
  unfold frequency
  unfold criticalSpeed at h
  rw [lt_div_iff₀ hS] at h
  rw [div_lt_iff₀ hD]
  linarith

end VortexShedding

end Englib
