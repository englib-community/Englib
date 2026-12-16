/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.FluidThermal.Fluid.LapseRate.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# When the air is stable

A parcel of dry air lifted by `dz` cools at the dry adiabatic rate `Γd = g / cp`. The air around it
cools at its own lapse rate `Γ`. If the parcel ends colder (denser), it sinks back: stable air, poor
mixing of pollution.

## Main definitions

* `LapseRate.dryAdiabatic`: `g / cp`.

## Main statements

* `LapseRate.stable_iff`: **the lifted parcel is no warmer than the air around it exactly when
  `Γ ≤ Γd`**.

## Implementation notes

Dry air; moist air cools more slowly once it condenses.

## Tags

lapse rate, atmospheric stability, dry adiabatic

## Summary

- Contents: when the air is stable
- Results: **a lifted parcel of air falls back exactly when the air cools slower than the dry
  adiabatic rate**

## Field

ANZSRC 2020 `401208`
-/

@[expose] public section

namespace Englib

namespace LapseRate

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Dry adiabatic lapse rate (K/m): gravity `g` (m/s²), heat capacity `cp` (J/(kg K)). -/
def dryAdiabatic (g cp : K) : K := g / cp

/-- The checker's `dryAdiabaticQ` (over `ℚ`, in `Defs`) is `dryAdiabatic`. -/
theorem dryAdiabaticQ_eq (g cp : ℚ) :
    dryAdiabaticQ g cp = dryAdiabatic g cp := rfl

/-- **The lifted parcel is no warmer than the air around it exactly when `Γ ≤ Γd`.** -/
theorem stable_iff {T₀ Γ Γd dz : K} (hz : 0 < dz) : T₀ - Γd * dz ≤ T₀ - Γ * dz ↔ Γ ≤ Γd := by
  constructor
  · intro h
    exact le_of_mul_le_mul_right (by linarith) hz
  · intro h
    nlinarith

end LapseRate

end Englib
