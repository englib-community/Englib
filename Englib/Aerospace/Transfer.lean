/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Changing orbit

## Main definitions

* `Transfer.IsEllipse`: lowest and highest points of an orbit.
* `Transfer.circular`, `lowSpeed`, `highSpeed`, `deltaV`: speeds and total push of the two-burn
  (Hohmann) transfer between round orbits.

## Main statements

* `Transfer.IsEllipse.speed_low`, `speed_high`: **speeds on the way** (Hohmann transfer).
* `Transfer.IsEllipse.faster`: an engine push is needed to leave the low orbit.
* `Transfer.IsEllipse.low_eq`, `high_eq`: the speeds of any such orbit are `lowSpeed` and
  `highSpeed`, so `deltaV` is the push the transfer needs.

## Implementation notes

One round planet, short engine pushes in the direction of flight.

## Tags

orbit, Hohmann transfer

## Summary

- Contents: changing orbit
- Results: speeds on the way

## Field

ANZSRC 2020 `400107`
-/

@[expose] public section

namespace Englib

namespace Transfer

variable {K : Type} [Field K]

/-- Orbit between the distances `r` (speed `v`) and `R` (speed `u`) from the centre of a planet with
gravity parameter `μ`. -/
structure IsEllipse (μ r R v u : K) : Prop where
  /-- Spin is kept. -/
  spin : r * v = R * u
  /-- Energy is kept. -/
  energy : v ^ 2 / 2 - μ / r = u ^ 2 / 2 - μ / R

namespace IsEllipse

variable {μ r R v u : K} [LinearOrder K] [IsStrictOrderedRing K]

/-- **Speed at the low point.** -/
theorem speed_low (h : IsEllipse μ r R v u) (hr : 0 < r) (hR : r < R) :
    v ^ 2 = 2 * μ * R / (r * (r + R)) := by
  have hR0 : 0 < R := hr.trans hR
  have e : u = r * v / R := by
    rw [eq_div_iff hR0.ne', mul_comm u, h.spin]
  have k := h.energy
  rw [e] at k
  have hd : R - r ≠ 0 := (sub_pos.mpr hR).ne'
  rw [eq_div_iff (by positivity)]
  field_simp at k
  refine mul_left_cancel₀ hd ?_
  linear_combination k

/-- **Speed at the high point.** -/
theorem speed_high (h : IsEllipse μ r R v u) (hr : 0 < r) (hR : r < R) :
    u ^ 2 = 2 * μ * r / (R * (r + R)) := by
  have hR0 : 0 < R := hr.trans hR
  have e : u = r * v / R := by
    rw [eq_div_iff hR0.ne', mul_comm u, h.spin]
  rw [e, div_pow, mul_pow, h.speed_low hr hR]
  field_simp

/-- **A push is needed**: the speed is above the one of the round orbit, `μ / r`. -/
theorem faster (h : IsEllipse μ r R v u) (hμ : 0 < μ) (hr : 0 < r) (hR : r < R) :
    μ / r < v ^ 2 := by
  have hR0 : 0 < R := hr.trans hR
  rw [h.speed_low hr hR, div_lt_div_iff₀ hr (by positivity)]
  nlinarith [mul_pos (mul_pos hμ hr) (sub_pos.mpr hR)]

end IsEllipse

/-! ### The two-burn (Hohmann) transfer -/

/-- Speed on a round orbit of radius `r`: `√(μ / r)` (m/s for `μ` in m³/s², `r` in m). -/
noncomputable def circular (μ r : ℝ) : ℝ := √(μ / r)

/-- Speed at the low point `r` of the ellipse reaching `R`: `√(2 μ R / (r (r + R)))`. -/
noncomputable def lowSpeed (μ r R : ℝ) : ℝ := √(2 * μ * R / (r * (r + R)))

/-- Speed at the high point `R` of the ellipse from `r`: `√(2 μ r / (R (r + R)))`. -/
noncomputable def highSpeed (μ r R : ℝ) : ℝ := √(2 * μ * r / (R * (r + R)))

/-- Total push of the transfer from the round orbit `r` to the round orbit `R` (`r < R`): speed
up from `circular μ r` to `lowSpeed`, coast to `R`, speed up from `highSpeed` to
`circular μ R`. Two short pushes, no losses (gravity, steering), one round planet. -/
noncomputable def deltaV (μ r R : ℝ) : ℝ :=
  (lowSpeed μ r R - circular μ r) + (circular μ R - highSpeed μ r R)

/-- The speed at the low point of any such orbit is `lowSpeed`. -/
theorem IsEllipse.low_eq {μ r R v u : ℝ} (h : IsEllipse μ r R v u) (hr : 0 < r) (hR : r < R)
    (hv : 0 ≤ v) : v = lowSpeed μ r R := by
  rw [lowSpeed, ← h.speed_low hr hR, Real.sqrt_sq hv]

/-- The speed at the high point of any such orbit is `highSpeed`. -/
theorem IsEllipse.high_eq {μ r R v u : ℝ} (h : IsEllipse μ r R v u) (hr : 0 < r) (hR : r < R)
    (hu : 0 ≤ u) : u = highSpeed μ r R := by
  rw [highSpeed, ← h.speed_high hr hR, Real.sqrt_sq hu]

end Transfer

end Englib
