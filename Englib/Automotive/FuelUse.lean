/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Automotive.FuelUse.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Engine efficiency and fuel use

Engines are rated by their specific fuel consumption `b` (grams of fuel per kWh of work).

## Main definitions

* `FuelUse.kJPerkWh`: 3600 kJ in one kWh.
* `FuelUse.efficiency`: `3600 / (b H)` for a heating value `H` (MJ/kg).
* `FuelUse.perDistance`: fuel per km at a power `P` (kW) and a speed `v` (km/h).

## Main statements

* `FuelUse.efficiency_mul`: **efficiency × consumption × heating value = 3600**.
* `FuelUse.efficiency_anti`: lower consumption, higher efficiency.

## Tags

BSFC, engine efficiency, fuel consumption

## Summary

- Contents: engine efficiency and fuel use
- Results: **efficiency × consumption × heating value = 3600**

## Field

ANZSRC 2020 `400201`
-/

@[expose] public section

namespace Englib

namespace FuelUse

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Efficiency: consumption `b` (g/kWh), heating value `H` (MJ/kg, that is kJ/g). -/
def efficiency (b H : K) : K := 3600 / (b * H)

/-- The checker's `efficiencyQ` (over `ℚ`, in `Defs`) is `efficiency`. -/
theorem efficiencyQ_eq (b H : ℚ) :
    efficiencyQ b H = efficiency b H := rfl

/-- Fuel per distance (g/km): consumption `b` (g/kWh), power `P` (kW), speed `v` (km/h). -/
def perDistance (b P v : K) : K := b * P / v

/-- The checker's `perDistanceQ` (over `ℚ`, in `Defs`) is `perDistance`. -/
theorem perDistanceQ_eq (b P v : ℚ) :
    perDistanceQ b P v = perDistance b P v := rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **Efficiency × consumption × heating value = 3600.** -/
theorem efficiency_mul {b H : K} (hb : b ≠ 0) (hH : H ≠ 0) : efficiency b H * b * H = 3600 := by
  unfold efficiency
  field_simp

/-- Lower consumption, higher efficiency. -/
theorem efficiency_anti {b b' H : K} (hb : 0 < b) (hH : 0 < H) (h : b ≤ b') :
    efficiency b' H ≤ efficiency b H :=
  div_le_div_of_nonneg_left (by norm_num) (mul_pos hb hH) (mul_le_mul_of_nonneg_right h hH.le)

end FuelUse

end Englib
