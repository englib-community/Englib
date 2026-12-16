/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Environmental.BoxModel.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Box model of urban air

Air over a city of length `L` along the wind `u`, mixed up to the height `H`, receiving the
emission flux `q` per unit area on top of the background `Cb`, has the steady concentration
`Cb + q L / (u H)`. A deeper mixed layer dilutes more.

## Main definitions

* `BoxModel.concentration`.

## Main statements

* `BoxModel.concentration_anti`: **a deeper mixed layer, cleaner air**.

## Implementation notes

One well-mixed box with steady wind and emissions; hot spots near sources are far above the
box average.

## Tags

box model, air quality, mixing height, urban air

## Summary

- Contents: steady concentration over a city
- Results: **a deeper mixed layer, cleaner air**

## Field

ANZSRC 2020 `401101`
-/

@[expose] public section

namespace Englib

namespace BoxModel

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Concentration (g/m³): background `Cb`, emission flux `q` (g/(m² s)), length `L` (m), wind `u`
(m/s), mixing height `H` (m). -/
def concentration (Cb q L u H : K) : K := Cb + q * L / (u * H)

/-- The checker's `concentrationQ` (over `ℚ`, in `Defs`) is `concentration`. -/
theorem concentrationQ_eq (Cb q L u H : ℚ) :
    concentrationQ Cb q L u H = concentration Cb q L u H := rfl

/-- **A deeper mixed layer, cleaner air.** -/
theorem concentration_anti {Cb q L u H H' : K} (hqL : 0 ≤ q * L) (hu : 0 < u) (hH : 0 < H)
    (h : H ≤ H') : concentration Cb q L u H' ≤ concentration Cb q L u H := by
  unfold concentration
  have := div_le_div_of_nonneg_left hqL (mul_pos hu hH) (mul_le_mul_of_nonneg_left h hu.le)
  linarith

end BoxModel

end Englib
