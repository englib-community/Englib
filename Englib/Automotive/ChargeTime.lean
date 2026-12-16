/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Automotive.ChargeTime.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Charging time

Charging the energy `E` at the power `P` with the efficiency `η` takes `E / (P η)`. A more
powerful charger never takes longer.

## Main definitions

* `ChargeTime.time`.

## Main statements

* `ChargeTime.time_anti`: **more power, less time**.

## Implementation notes

Constant power: real charging slows down near full, so the time to full charge is longer than
this; it fits the bulk of a charge.

## Tags

charging, electric vehicle, charger power

## Summary

- Contents: time to charge a battery
- Results: **more power, less time**

## Field

ANZSRC 2020 `400205`
-/

@[expose] public section

namespace Englib

namespace ChargeTime

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Time (h): energy `E` (kWh), power `P` (kW), efficiency `η`. -/
def time (E P η : K) : K := E / (P * η)

/-- The checker's `timeQ` (over `ℚ`, in `Defs`) is `time`. -/
theorem timeQ_eq (E P η : ℚ) :
    timeQ E P η = time E P η := rfl

/-- **More power, less time.** -/
theorem time_anti {E P P' η : K} (hE : 0 ≤ E) (hP : 0 < P) (hη : 0 < η) (h : P ≤ P') :
    time E P' η ≤ time E P η :=
  div_le_div_of_nonneg_left hE (mul_pos hP hη) (mul_le_mul_of_nonneg_right h hη.le)

end ChargeTime

end Englib
