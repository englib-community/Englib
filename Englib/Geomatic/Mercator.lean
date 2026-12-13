/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# How a Mercator map stretches

On a Mercator map, lengths near latitude `φ` are enlarged by `k = 1 / cos φ` in every direction, so
areas by `k²`.

## Main definitions

* `Mercator.scale`: `1 / cos φ`.

## Main statements

* `Mercator.one_le_scale`: **a Mercator map never shrinks**.
* `Mercator.scale_zero`: true scale on the equator.

## Implementation notes

Sphere; on the ellipsoid the factor differs slightly.

## Tags

Mercator, map projection, scale factor, cartography

## Summary

- Contents: how maps stretch
- Results: **a Mercator map never shrinks**: it enlarges away from the equator, areas by the square

## Field

ANZSRC 2020 `401301`
-/

@[expose] public section

namespace Englib

namespace Mercator

/-- Scale factor at latitude `φ` (radians). -/
noncomputable def scale (φ : ℝ) : ℝ := 1 / Real.cos φ

/-- **A Mercator map never shrinks.** -/
theorem one_le_scale {φ : ℝ} (h1 : -(Real.pi / 2) < φ) (h2 : φ < Real.pi / 2) : 1 ≤ scale φ := by
  unfold scale
  have hc : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨h1, h2⟩
  rw [le_div_iff₀ hc, one_mul]
  exact Real.cos_le_one φ

/-- True scale on the equator. -/
theorem scale_zero : scale 0 = 1 := by
  simp [scale]

end Mercator

end Englib
