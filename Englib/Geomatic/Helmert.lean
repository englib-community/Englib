/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Geomatic.Helmert.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Moving coordinates between systems (2D Helmert)

Two survey systems differ by a rotation, a scale `k` and a shift. With `p = k cos θ` and
`q = k sin θ`, a point `(x, y)` goes to `(p x - q y + tx, q x + p y + ty)`.

## Main definitions

* `Helmert.transform`.
* `Helmert.distSq`: squared distance.

## Main statements

* `Helmert.distSq_transform`: **every squared distance is multiplied by `p² + q² = k²`**, so shapes
  are kept.

## Implementation notes

Four parameters (plane); the 3D version has seven.

## Tags

Helmert transformation, similarity, coordinate transformation, surveying

## Summary

- Contents: moving coordinates between two systems (Helmert)
- Results: **the transformation multiplies every distance by the same scale**: shapes are kept

## Field

ANZSRC 2020 `401399`
-/

@[expose] public section

namespace Englib

namespace Helmert

variable {K : Type} [Field K]

/-- The transformation. -/
def transform (p q tx ty : K) (u : K × K) : K × K :=
    (p * u.1 - q * u.2 + tx, q * u.1 + p * u.2 + ty)

/-- The checker's `transformQ` (over `ℚ`, in `Defs`) is `transform`. -/
theorem transformQ_eq (p q tx ty : ℚ) (u : ℚ × ℚ) :
    transformQ p q tx ty u = transform p q tx ty u := rfl

/-- Squared distance. -/
def distSq (u v : K × K) : K := (u.1 - v.1) ^ 2 + (u.2 - v.2) ^ 2

/-- The checker's `distSqQ` (over `ℚ`, in `Defs`) is `distSq`. -/
theorem distSqQ_eq (u v : ℚ × ℚ) :
    distSqQ u v = distSq u v := rfl

/-- **Every squared distance is multiplied by `p² + q²`.** -/
theorem distSq_transform (p q tx ty : K) (u v : K × K) :
    distSq (transform p q tx ty u) (transform p q tx ty v) = (p ^ 2 + q ^ 2) * distSq u v := by
  simp only [distSq, transform]
  ring

end Helmert

end Englib
