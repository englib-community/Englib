/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Electrowinning (Faraday's law)

A current `I` for a time `t` plates `e I t M / (z F)` of metal: molar mass `M`, charge `z` per ion,
current efficiency `e`.

## Main definitions

* `Electrowinning.faraday`: Faraday constant `N_A e` (C/mol), exact in the SI since 2019.
* `Electrowinning.mass`, `Electrowinning.time`, `Electrowinning.energyPerMass`.

## Main statements

* `Electrowinning.mass_time`: **plating for `time m` gives the mass `m`**.
* `Electrowinning.energyPerMass_eq`: the energy per kilogram is `U z F / (e M)`, whatever the
  current.

## Tags

electrowinning, electrometallurgy, Faraday's law, current efficiency

## Summary

- Contents: metal plated by a current
- Results: Faraday: the time found gives the mass asked; **energy per kilogram does not depend on
  the current**

## Field

ANZSRC 2020 `401901`
-/

@[expose] public section

namespace Englib

namespace Electrowinning

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Faraday constant (C/mol): Avogadro constant `6.02214076 × 10²³` times the elementary charge
`1.602176634 × 10⁻¹⁹` C, both exact in the SI since 2019. -/
def faraday : ℚ := 602214076 * 1602176634 / 10 ^ 13

/-- Mass plated (g): efficiency `e`, current `I` (A), time `t` (s), molar mass `M` (g/mol), charge
`z`, Faraday constant `F`. -/
def mass (e I t M z F : K) : K := e * I * t * M / (z * F)

/-- Time (s) to plate a mass `m`. -/
def time (e I M z F m : K) : K := m * z * F / (e * I * M)

/-- Electrical energy per mass (J/g) at a cell voltage `U` (V). -/
def energyPerMass (U e I t M z F : K) : K := U * I * t / mass e I t M z F

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **Plating for that time gives the mass asked.** -/
theorem mass_time {e I M z F : K} (he : e ≠ 0) (hI : I ≠ 0) (hM : M ≠ 0) (hz : z ≠ 0) (hF : F ≠ 0)
    (m : K) : mass e I (time e I M z F m) M z F = m := by
  unfold mass time
  field_simp

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **The energy per mass does not depend on the current or the time.** -/
theorem energyPerMass_eq {U e I t M z F : K} (he : e ≠ 0) (hI : I ≠ 0) (ht : t ≠ 0) (hM : M ≠ 0)
    (hz : z ≠ 0) (hF : F ≠ 0) : energyPerMass U e I t M z F = U * z * F / (e * M) := by
  unfold energyPerMass mass
  field_simp

end Electrowinning

end Englib
