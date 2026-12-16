/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Civil.Timber.Joist.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# How far a floor joist can span

A joist on two supports under a uniform load `w` bends by `5 w L⁴ / (384 E I)`. Floors are often
limited to a deflection of `L / n` (for example `n = 300`).

## Main definitions

* `Joist.deflection`: midspan deflection.
* `Joist.maxSpanCube`: cube of the longest span for the limit.

## Main statements

* `Joist.deflection_le_iff`: **the deflection is within `L / n` exactly when `L³ ≤ maxSpanCube`**.
* `Joist.maxSpanCube_mono`: a stiffer joist spans further.

## Implementation notes

Deflection only: strength, vibration and the creep of timber (which codes add as factors) must be
checked too. The limit `n` comes from the code of the country.

## Tags

joist, span, deflection, timber

## Summary

- Contents: how far a floor joist can span
- Results: **the joist bends less than `L/n` exactly when `L³ ≤ 384 E I / (5 w n)`**

## Field

ANZSRC 2020 `400511`
-/

@[expose] public section

namespace Englib

namespace Joist

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Midspan deflection (m): load `w` (N/m), span `L` (m), modulus `E` (Pa), second moment `I` (m⁴).
-/
def deflection (w L E I : K) : K := 5 * w * L ^ 4 / (384 * E * I)

/-- The checker's `deflectionQ` (over `ℚ`, in `Defs`) is `deflection`. -/
theorem deflectionQ_eq (w L E I : ℚ) :
    deflectionQ w L E I = deflection w L E I := rfl

/-- Cube of the longest span for a limit `L / n`. -/
def maxSpanCube (w E I n : K) : K := 384 * E * I / (5 * w * n)

/-- The checker's `maxSpanCubeQ` (over `ℚ`, in `Defs`) is `maxSpanCube`. -/
theorem maxSpanCubeQ_eq (w E I n : ℚ) :
    maxSpanCubeQ w E I n = maxSpanCube w E I n := rfl

/-- **The deflection is within `L / n` exactly when `L³ ≤ maxSpanCube`.** -/
theorem deflection_le_iff {w L E I n : K} (hw : 0 < w) (hL : 0 < L) (hE : 0 < E) (hI : 0 < I)
    (hn : 0 < n) : deflection w L E I ≤ L / n ↔ L ^ 3 ≤ maxSpanCube w E I n := by
  unfold deflection maxSpanCube
  rw [div_le_div_iff₀ (by positivity) hn, le_div_iff₀ (by positivity),
    show 5 * w * L ^ 4 * n = L * (L ^ 3 * (5 * w * n)) by ring]
  exact ⟨fun h => le_of_mul_le_mul_left h hL, fun h => mul_le_mul_of_nonneg_left h hL.le⟩

/-- A stiffer joist spans further. -/
theorem maxSpanCube_mono {w E I I' n : K} (hw : 0 < w) (hE : 0 ≤ E) (hn : 0 < n) (h : I ≤ I') :
    maxSpanCube w E I n ≤ maxSpanCube w E I' n := by
  unfold maxSpanCube
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith

end Joist

end Englib
