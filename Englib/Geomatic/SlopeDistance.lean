/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Slope distance reduction

A total station measures the slope distance `s` to a target and the height difference `h`. The
horizontal distance is `√(s² − h²)` (Pythagoras).

## Main definitions

* `SlopeDistance.horizontal`: `√(s² − h²)`.

## Main statements

* `SlopeDistance.horizontal_sq`: **the square of the horizontal distance is `s² − h²`**.
* `SlopeDistance.horizontal_le`: the horizontal distance is never longer than the slope distance.

## Implementation notes

Straight line of sight over a short distance: no refraction and no Earth curvature, which matter
over long lines.

## Tags

surveying, total station, slope distance, horizontal distance

## Summary

- Contents: reducing a slope distance to the horizontal
- Results: **the horizontal distance is `√(s² − h²)`**, never longer than the slope distance

## Field

ANZSRC 2020 `401306`
-/

@[expose] public section

namespace Englib

namespace SlopeDistance

/-- Horizontal distance `√(s² − h²)` from the slope distance `s` and the height difference `h`. -/
noncomputable def horizontal (s h : ℝ) : ℝ := Real.sqrt (s ^ 2 - h ^ 2)

/-- **The square of the horizontal distance is `s² − h²`**, when the height difference is not
longer than the slope distance. -/
theorem horizontal_sq {s h : ℝ} (hh : h ^ 2 ≤ s ^ 2) : horizontal s h ^ 2 = s ^ 2 - h ^ 2 :=
  Real.sq_sqrt (sub_nonneg.2 hh)

/-- The horizontal distance is never longer than the slope distance. -/
theorem horizontal_le {s h : ℝ} (hs : 0 ≤ s) : horizontal s h ≤ s := by
  unfold horizontal
  refine Real.sqrt_le_iff.2 ⟨hs, ?_⟩
  nlinarith [sq_nonneg h]

end SlopeDistance

end Englib
