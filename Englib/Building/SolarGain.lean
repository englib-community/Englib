/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Building.SolarGain.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Solar gain through windows

A window of area `A` with the total solar energy transmittance `g`, under the irradiance `I` and
with a shading factor `f` (1 without shading), lets in the solar gain `f g A I`. Shading never adds
gain.

## Main definitions

* `SolarGain.gain`.

## Main statements

* `SolarGain.gain_shaded_le`: **shading never adds gain**.

## Implementation notes

Instantaneous gain; the cooling load it causes is delayed by the thermal mass, another check.

## Tags

solar gain, window, g-value, shading, cooling load

## Summary

- Contents: solar gain through a window
- Results: **shading never adds gain**

## Field

ANZSRC 2020 `330206`
-/

@[expose] public section

namespace Englib

namespace SolarGain

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Solar gain (W): shading factor `f`, transmittance `g`, area `A` (m²), irradiance `I` (W/m²). -/
def gain (f g A I : K) : K := f * g * A * I

/-- The checker's `gainQ` (over `ℚ`, in `Defs`) is `gain`. -/
theorem gainQ_eq (f g A I : ℚ) :
    gainQ f g A I = gain f g A I := rfl

/-- **Shading never adds gain**: with `f ≤ 1` the gain is at most the unshaded one. -/
theorem gain_shaded_le {f g A I : K} (hgAI : 0 ≤ g * A * I) (hf : f ≤ 1) :
    gain f g A I ≤ gain 1 g A I := by
  unfold gain
  nlinarith

end SolarGain

end Englib
