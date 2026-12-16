/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Nanotechnology.Deposition.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Film deposition

A film growing at the rate `g` for the time `t` reaches the thickness `g t`. A longer run never
gives a thinner film.

## Main definitions

* `Deposition.thickness`.

## Main statements

* `Deposition.thickness_mono`: **longer, thicker**.

## Implementation notes

A constant rate; nucleation delay, rate drift and uniformity over the wafer are measured
separately.

## Tags

thin film, deposition rate, sputtering, evaporation

## Summary

- Contents: thickness of a deposited film
- Results: **longer, thicker**

## Field

ANZSRC 2020 `401805`
-/

@[expose] public section

namespace Englib

namespace Deposition

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Thickness (nm): rate `g` (nm/s), time `t` (s). -/
def thickness (g t : K) : K := g * t

/-- The checker's `thicknessQ` (over `ℚ`, in `Defs`) is `thickness`. -/
theorem thicknessQ_eq (g t : ℚ) :
    thicknessQ g t = thickness g t := rfl

/-- **Longer, thicker.** -/
theorem thickness_mono {g t t' : K} (hg : 0 ≤ g) (h : t ≤ t') : thickness g t ≤ thickness g t' :=
  mul_le_mul_of_nonneg_left h hg

end Deposition

end Englib
