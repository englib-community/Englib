/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Maritime.Submersible.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Submersibles and hovercraft

A submersible of mass `m` and volume `V` hangs still in water of density `ρ` when its total mass
equals the mass of water it displaces. A hovercraft of weight `W` rides on a cushion of area `A`
at the pressure `W / A`.

## Main definitions

* `Submersible.ballast`: `ρ V - m`.
* `Submersible.cushion`: `W / A`.

## Main statements

* `Submersible.neutral`: **with the ballast, the craft weighs exactly the water it displaces**.
* `Submersible.ballast_mono`: denser (saltier, colder) water needs more ballast.
* `Submersible.cushion_anti`: a larger cushion needs less pressure.

## Implementation notes

Rigid hull (no compression with depth).

## Tags

special vehicles, submersible, buoyancy, hovercraft

## Summary

- Contents: ballast of submersibles and hovercraft cushions
- Results: **with the ballast `ρ V - m`, the craft hangs still under water**

## Field

ANZSRC 2020 `401505`
-/

@[expose] public section

namespace Englib

namespace Submersible

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Ballast mass (kg) for neutral buoyancy. -/
def ballast (ρ V m : K) : K := ρ * V - m

/-- The checker's `ballastQ` (over `ℚ`, in `Defs`) is `ballast`. -/
theorem ballastQ_eq (ρ V m : ℚ) :
    ballastQ ρ V m = ballast ρ V m := rfl

/-- Cushion pressure (Pa). -/
def cushion (W A : K) : K := W / A

/-- The checker's `cushionQ` (over `ℚ`, in `Defs`) is `cushion`. -/
theorem cushionQ_eq (W A : ℚ) :
    cushionQ W A = cushion W A := rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
/-- **With the ballast, the craft weighs exactly the water it displaces.** -/
theorem neutral (ρ V m : K) : m + ballast ρ V m = ρ * V := by
  unfold ballast
  ring

/-- Denser water needs more ballast. -/
theorem ballast_mono {ρ ρ' V m : K} (hV : 0 ≤ V) (h : ρ ≤ ρ') : ballast ρ V m ≤ ballast ρ' V m := by
  unfold ballast
  nlinarith

/-- A larger cushion needs less pressure. -/
theorem cushion_anti {W A A' : K} (hW : 0 ≤ W) (hA : 0 < A) (h : A ≤ A') :
    cushion W A' ≤ cushion W A :=
  div_le_div_of_nonneg_left hW hA h

end Submersible

end Englib
