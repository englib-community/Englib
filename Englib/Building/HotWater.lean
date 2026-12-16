/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Building.HotWater.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Domestic hot water energy

Heating the mass `m` of water by `ΔT` with the specific heat `c` takes `m c ΔT`, and the heater
with the efficiency `η` uses `m c ΔT / η`. A better heater uses less.

## Main definitions

* `HotWater.energy`.

## Main statements

* `HotWater.energy_anti`: **a more efficient heater uses less energy**.

## Implementation notes

Storage and distribution losses are not counted; they are often large for small draws.

## Tags

domestic hot water, energy, efficiency

## Summary

- Contents: energy to heat water
- Results: **a more efficient heater uses less energy**

## Field

ANZSRC 2020 `330206`
-/

@[expose] public section

namespace Englib

namespace HotWater

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Energy used (J): mass `m` (kg), specific heat `c` (J/(kg K)), rise `dT` (K), efficiency `η`. -/
def energy (m c dT η : K) : K := m * c * dT / η

/-- The checker's `energyQ` (over `ℚ`, in `Defs`) is `energy`. -/
theorem energyQ_eq (m c dT η : ℚ) :
    energyQ m c dT η = energy m c dT η := rfl

/-- **A more efficient heater uses less energy.** -/
theorem energy_anti {m c dT η η' : K} (hq : 0 ≤ m * c * dT) (hη : 0 < η) (h : η ≤ η') :
    energy m c dT η' ≤ energy m c dT η :=
  div_le_div_of_nonneg_left hq hη h

end HotWater

end Englib
