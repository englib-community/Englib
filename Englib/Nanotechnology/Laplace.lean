/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Nanotechnology.Laplace.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Laplace pressure in nanodroplets

Inside a droplet or bubble of radius `r` with the surface tension `γ` the pressure is higher by
`2 γ / r` (Young–Laplace). Smaller droplets are squeezed harder.

## Main definitions

* `Laplace.pressure`.

## Main statements

* `Laplace.pressure_anti`: **smaller, higher pressure**.

## Implementation notes

A sphere and a constant surface tension; at a few nanometres the surface tension itself
changes with size.

## Tags

Laplace pressure, nanodroplet, nanobubble, surface tension

## Summary

- Contents: pressure jump across a curved surface
- Results: **smaller, higher pressure**

## Field

ANZSRC 2020 `401807`
-/

@[expose] public section

namespace Englib

namespace Laplace

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Pressure jump (Pa): surface tension `γ` (N/m), radius `r` (m). -/
def pressure (γ r : K) : K := 2 * γ / r

/-- The checker's `pressureQ` (over `ℚ`, in `Defs`) is `pressure`. -/
theorem pressureQ_eq (γ r : ℚ) :
    pressureQ γ r = pressure γ r := rfl

/-- **Smaller, higher pressure.** -/
theorem pressure_anti {γ r r' : K} (hγ : 0 ≤ γ) (hr : 0 < r) (h : r ≤ r') :
    pressure γ r' ≤ pressure γ r :=
  div_le_div_of_nonneg_left (by linarith) hr h

end Laplace

end Englib
