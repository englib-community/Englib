/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Electronics.SolarCell.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Efficiency of a solar cell

## Main definitions

* `SolarCell.fillFactor`: `Pmax / (Voc Isc)`.
* `SolarCell.efficiency`: `Pmax / (G A)` for an irradiance `G` and an area `A`.

## Main statements

* `SolarCell.efficiency_eq`: **efficiency = fill factor × `Voc Isc / (G A)`**.
* `SolarCell.fillFactor_le_one`: the fill factor is at most 1, because the power at any point is at
  most `Voc Isc`.

## Implementation notes

Test conditions (irradiance, temperature) are those of the datasheet.

## Tags

solar cell, fill factor, efficiency, photovoltaic devices

## Summary

- Contents: efficiency of a solar cell
- Results: **efficiency = fill factor × Voc × Isc / (G A)**; the fill factor is at most 1

## Field

ANZSRC 2020 `400910`
-/

@[expose] public section

namespace Englib

namespace SolarCell

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Fill factor: maximum power `Pmax` (W), open-circuit voltage `Voc` (V), short-circuit current
`Isc` (A). -/
def fillFactor (Pmax Voc Isc : K) : K := Pmax / (Voc * Isc)

/-- The checker's `fillFactorQ` (over `ℚ`, in `Defs`) is `fillFactor`. -/
theorem fillFactorQ_eq (Pmax Voc Isc : ℚ) :
    fillFactorQ Pmax Voc Isc = fillFactor Pmax Voc Isc := rfl

/-- Efficiency for an irradiance `G` (W/m²) and an area `A` (m²). -/
def efficiency (Pmax G A : K) : K := Pmax / (G * A)

/-- The checker's `efficiencyQ` (over `ℚ`, in `Defs`) is `efficiency`. -/
theorem efficiencyQ_eq (Pmax G A : ℚ) :
    efficiencyQ Pmax G A = efficiency Pmax G A := rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **Efficiency = fill factor × `Voc Isc / (G A)`.** -/
theorem efficiency_eq {Pmax Voc Isc G A : K} (hV : Voc ≠ 0) (hI : Isc ≠ 0) :
    efficiency Pmax G A = fillFactor Pmax Voc Isc * (Voc * Isc) / (G * A) := by
  unfold efficiency fillFactor
  field_simp

/-- The fill factor is at most 1. -/
theorem fillFactor_le_one {Pmax Voc Isc : K} (h0 : 0 < Voc * Isc) (h : Pmax ≤ Voc * Isc) :
    fillFactor Pmax Voc Isc ≤ 1 := by
  unfold fillFactor
  rwa [div_le_one h0]

end SolarCell

end Englib
