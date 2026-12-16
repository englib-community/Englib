/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Aerospace.Stagnation.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Heating of very fast flight

Air brought to rest on the nose of a vehicle flying at Mach `M` reaches the stagnation temperature
`T₀ = T (1 + (γ - 1) M² / 2)`.

## Main definitions

* `Stagnation.temp`.

## Main statements

* `Stagnation.le_temp`: the stagnation temperature is never below the air temperature.
* `Stagnation.temp_mono`: faster, hotter.
* `Stagnation.mach5`: **at Mach 5 with `γ = 1.4`, `T₀ = 6 T`**.

## Implementation notes

Perfect gas with constant `γ`; at very high speeds the air dissociates and `γ` changes.

## Tags

stagnation temperature, Mach number, hypersonic, aerothermodynamics

## Summary

- Contents: heating of very fast flight
- Results: **at Mach 5 the air stopped on the nose is six times hotter** (in kelvin)

## Field

ANZSRC 2020 `400106`
-/

@[expose] public section

namespace Englib

namespace Stagnation

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Stagnation temperature (K): air temperature `T` (K), ratio of heat capacities `γ`, Mach `M`. -/
def temp (T γ M : K) : K := T * (1 + (γ - 1) * M ^ 2 / 2)

/-- The checker's `tempQ` (over `ℚ`, in `Defs`) is `temp`. -/
theorem tempQ_eq (T γ M : ℚ) :
    tempQ T γ M = temp T γ M := rfl

/-- Never below the air temperature. -/
theorem le_temp {T γ M : K} (hT : 0 ≤ T) (hγ : 1 ≤ γ) : T ≤ temp T γ M := by
  unfold temp
  have : 0 ≤ (γ - 1) * M ^ 2 / 2 := by
    have := sq_nonneg M
    have : 0 ≤ γ - 1 := by linarith
    positivity
  nlinarith

/-- Faster, hotter. -/
theorem temp_mono {T γ M M' : K} (hT : 0 ≤ T) (hγ : 1 ≤ γ) (hM : 0 ≤ M) (h : M ≤ M') :
    temp T γ M ≤ temp T γ M' := by
  unfold temp
  have h2 : M ^ 2 ≤ M' ^ 2 := pow_le_pow_left₀ hM h 2
  have : (γ - 1) * M ^ 2 ≤ (γ - 1) * M' ^ 2 := mul_le_mul_of_nonneg_left h2 (by linarith)
  nlinarith

/-- **At Mach 5 with `γ = 1.4`, six times hotter.** -/
theorem mach5 (T : K) : temp T (7 / 5) 5 = 6 * T := by
  unfold temp
  ring

end Stagnation

end Englib
