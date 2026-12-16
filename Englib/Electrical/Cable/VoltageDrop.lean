/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Electrical.Cable.VoltageDrop.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Voltage drop in a cable

A single-phase circuit of length `L` carries `I` out and back through conductors of section `A` and
resistivity `ρ`: the drop is `2 L I ρ / A`.

## Main definitions

* `VoltageDrop.drop`: the drop (V).
* `VoltageDrop.minSection`: smallest section for a limit `ΔU`.
* `VoltageDrop.dropThree`: three-phase drop `√3 L I ρ / A`, written with `r3 = √3` as a parameter.

## Main statements

* `VoltageDrop.drop_le_iff`: **within the limit exactly when `A ≥ minSection`**.
* `VoltageDrop.drop_double`: twice the length, twice the drop.

## Implementation notes

Resistance only (power factor 1, no reactance), conductor at its working temperature (use `ρ` at
that temperature). The limit (for example a few % of the voltage) comes from the rules of the
country.

## Tags

voltage drop, cable sizing, conductor

## Summary

- Contents: voltage drop in a cable
- Results: **the cable is within the drop limit exactly when its section is at least `minSection`**

## Field

ANZSRC 2020 `400899`
-/

@[expose] public section

namespace Englib

namespace VoltageDrop

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Drop (V): resistivity `ρ` (Ω mm²/m), length `L` (m), current `I` (A), section `A` (mm²). -/
def drop (ρ L I A : K) : K := 2 * L * I * ρ / A

/-- The checker's `dropQ` (over `ℚ`, in `Defs`) is `drop`. -/
theorem dropQ_eq (ρ L I A : ℚ) :
    dropQ ρ L I A = drop ρ L I A := rfl

/-- Three-phase drop between phases; `r3` stands for `√3`. -/
def dropThree (r3 ρ L I A : K) : K := r3 * L * I * ρ / A

/-- The checker's `dropThreeQ` (over `ℚ`, in `Defs`) is `dropThree`. -/
theorem dropThreeQ_eq (r3 ρ L I A : ℚ) :
    dropThreeQ r3 ρ L I A = dropThree r3 ρ L I A := rfl

/-- Smallest section (mm²) for a drop at most `ΔU` (V). -/
def minSection (ρ L I ΔU : K) : K := 2 * L * I * ρ / ΔU

/-- The checker's `minSectionQ` (over `ℚ`, in `Defs`) is `minSection`. -/
theorem minSectionQ_eq (ρ L I ΔU : ℚ) :
    minSectionQ ρ L I ΔU = minSection ρ L I ΔU := rfl

/-- **Within the limit exactly when the section is at least `minSection`.** -/
theorem drop_le_iff {ρ L I A ΔU : K} (hA : 0 < A) (hU : 0 < ΔU) :
    drop ρ L I A ≤ ΔU ↔ minSection ρ L I ΔU ≤ A := by
  unfold drop minSection
  rw [div_le_iff₀ hA, div_le_iff₀ hU]
  constructor <;> intro h <;> linarith

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Twice the length, twice the drop. -/
theorem drop_double (ρ L I A : K) : drop ρ (2 * L) I A = 2 * drop ρ L I A := by
  unfold drop
  ring

end VoltageDrop

end Englib
