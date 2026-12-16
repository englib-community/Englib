/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Maritime.DiveDepth.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Diving depth of a pressure hull

At the depth `d` in water of density `ρ` with gravity `g`, a hull carries the outside pressure
`ρ g d`. A shallower dive never loads it more.

## Main definitions

* `DiveDepth.pressure`.

## Main statements

* `DiveDepth.pressure_mono`: **deeper, more pressure**.

## Implementation notes

Hydrostatic pressure only, above the surface pressure; the allowable pressure comes from the
hull's own design and the rules used, not from this module.

## Tags

submersible, pressure hull, diving depth, hydrostatics

## Summary

- Contents: outside pressure at a depth
- Results: **deeper, more pressure**

## Field

ANZSRC 2020 `401505`
-/

@[expose] public section

namespace Englib

namespace DiveDepth

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Pressure (Pa): density `ρ` (kg/m³), gravity `g` (m/s²), depth `d` (m). -/
def pressure (ρ g d : K) : K := ρ * g * d

/-- The checker's `pressureQ` (over `ℚ`, in `Defs`) is `pressure`. -/
theorem pressureQ_eq (ρ g d : ℚ) :
    pressureQ ρ g d = pressure ρ g d := rfl

/-- **Deeper, more pressure.** -/
theorem pressure_mono {ρ g d d' : K} (hρg : 0 ≤ ρ * g) (h : d ≤ d') :
    pressure ρ g d ≤ pressure ρ g d' :=
  mul_le_mul_of_nonneg_left h hρg

end DiveDepth

end Englib
