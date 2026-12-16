/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Aerospace.LightTie.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The lightest tie

A tie of length `L` carries a force `F`. Its area must be `F / σ`, so its mass is `ρ L F / σ`.

## Main definitions

* `LightTie.mass`: `ρ L F / σ`.

## Main statements

* `LightTie.mass_eq`: the mass is `L F / (σ / ρ)`: only the specific strength `σ / ρ` matters.
* `LightTie.mass_le`: **the material with the higher specific strength gives the lighter tie**.

## Implementation notes

Tension only; for parts in bending or buckling other indices apply (`E^(1/2) / ρ`, ...).

## Tags

material selection, specific strength, Ashby, aerospace materials

## Summary

- Contents: choosing the lightest material
- Results: **the material with the higher strength per weight gives the lighter part**

## Field

ANZSRC 2020 `400101`
-/

@[expose] public section

namespace Englib

namespace LightTie

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Mass (kg) of a tie: density `ρ` (kg/m³), allowed stress `σ` (Pa), length `L` (m), force
`F` (N). -/
def mass (ρ σ L F : K) : K := ρ * L * F / σ

/-- The checker's `massQ` (over `ℚ`, in `Defs`) is `mass`. -/
theorem massQ_eq (ρ σ L F : ℚ) :
    massQ ρ σ L F = mass ρ σ L F := rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- Only the specific strength `σ / ρ` matters. -/
theorem mass_eq {ρ σ : K} (hρ : ρ ≠ 0) (hσ : σ ≠ 0) (L F : K) :
    mass ρ σ L F = L * F / (σ / ρ) := by
  unfold mass
  field_simp

/-- **The higher specific strength gives the lighter tie.** -/
theorem mass_le {ρ₁ σ₁ ρ₂ σ₂ L F : K} (hLF : 0 ≤ L * F) (h1 : 0 < ρ₁) (h1' : 0 < σ₁) (h2 : 0 < ρ₂)
    (h2' : 0 < σ₂) (h : σ₂ / ρ₂ ≤ σ₁ / ρ₁) : mass ρ₁ σ₁ L F ≤ mass ρ₂ σ₂ L F := by
  rw [mass_eq h1.ne' h1'.ne', mass_eq h2.ne' h2'.ne']
  exact div_le_div_of_nonneg_left hLF (div_pos h2' h2) h

end LightTie

end Englib
