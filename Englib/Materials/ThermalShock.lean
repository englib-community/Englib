/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Materials.ThermalShock.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Thermal shock of glass

A plate quenched by `ΔT`, unable to shrink, gets the stress `E α ΔT / (1 - ν)`. It breaks if that
exceeds its strength `σf`.

## Main definitions

* `ThermalShock.stress`, `ThermalShock.maxJump`.

## Main statements

* `ThermalShock.survives_iff`: **the plate survives exactly when `ΔT ≤ σf (1 - ν) / (E α)`**.
* `ThermalShock.maxJump_anti`: a glass that expands less takes bigger jumps (why oven glass is
  borosilicate).

## Implementation notes

Sudden quench with an infinite heat transfer coefficient; real jumps are milder, so this is
conservative for the stress.

## Tags

thermal shock, glass, thermal stress

## Summary

- Contents: glass under sudden temperature change
- Results: **a plate survives a jump exactly up to `σf (1 − ν) / (E α)`**

## Field

ANZSRC 2020 `401606`
-/

@[expose] public section

namespace Englib

namespace ThermalShock

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Stress (Pa): modulus `E` (Pa), expansion `α` (1/K), Poisson ratio `ν`, jump `ΔT` (K). -/
def stress (E α ν ΔT : K) : K := E * α * ΔT / (1 - ν)

/-- The checker's `stressQ` (over `ℚ`, in `Defs`) is `stress`. -/
theorem stressQ_eq (E α ν ΔT : ℚ) :
    stressQ E α ν ΔT = stress E α ν ΔT := rfl

/-- Largest jump (K) for a strength `σf` (Pa). -/
def maxJump (σf ν E α : K) : K := σf * (1 - ν) / (E * α)

/-- The checker's `maxJumpQ` (over `ℚ`, in `Defs`) is `maxJump`. -/
theorem maxJumpQ_eq (σf ν E α : ℚ) :
    maxJumpQ σf ν E α = maxJump σf ν E α := rfl

/-- **The plate survives exactly when the jump is at most `maxJump`.** -/
theorem survives_iff {E α ν ΔT σf : K} (hEα : 0 < E * α) (hν : ν < 1) :
    stress E α ν ΔT ≤ σf ↔ ΔT ≤ maxJump σf ν E α := by
  unfold stress maxJump
  rw [div_le_iff₀ (by linarith), le_div_iff₀ hEα]
  constructor <;> intro h <;> linarith

/-- A glass that expands less takes bigger jumps. -/
theorem maxJump_anti {σf ν E α α' : K} (hσ : 0 ≤ σf * (1 - ν)) (hE : 0 < E) (hα : 0 < α)
    (h : α ≤ α') : maxJump σf ν E α' ≤ maxJump σf ν E α :=
  div_le_div_of_nonneg_left hσ (mul_pos hE hα) (mul_le_mul_of_nonneg_left h hE.le)

end ThermalShock

end Englib
