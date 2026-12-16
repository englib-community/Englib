/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.OtherEngineering.Similitude.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Scale models (Froude similarity)

A model at the scale `λ` (model length over real length) of a ship, a spillway or a wave flume
behaves alike when its Froude number `v² / (g L)` is the same. Then speeds scale with `√λ`, so
their squares with `λ`.

## Main definitions

* `Similitude.froudeSq`: `v² / (g L)`, given the square of the speed.

## Main statements

* `Similitude.froude_same`: **with `vm² = λ vp²` and `Lm = λ Lp`, the Froude numbers are equal**.
* `Similitude.time_scale`: times then scale with `√λ` too (their squares with `λ`).

## Implementation notes

Viscous effects (Reynolds number) do not scale alike; that is the scale effect of models.

## Tags

similitude, Froude number, scale model, dimensional analysis

## Summary

- Contents: scale models (Froude similarity)
- Results: **the model speed found gives the same Froude number as the full-size flow**

## Field

ANZSRC 2020 `409999`
-/

@[expose] public section

namespace Englib

namespace Similitude

variable {K : Type} [Field K]

/-- Square of the Froude number, from the square of the speed `vSq`. -/
def froudeSq (vSq g L : K) : K := vSq / (g * L)

/-- The checker's `froudeSqQ` (over `ℚ`, in `Defs`) is `froudeSq`. -/
theorem froudeSqQ_eq (vSq g L : ℚ) :
    froudeSqQ vSq g L = froudeSq vSq g L := rfl

/-- **The model has the same Froude number.** -/
theorem froude_same {vp Lp g s : K} (hs : s ≠ 0) :
    froudeSq (s * vp ^ 2) g (s * Lp) = froudeSq (vp ^ 2) g Lp := by
  unfold froudeSq
  rw [mul_left_comm g s Lp, mul_div_mul_left _ _ hs]

/-- Times scale alike: `(Lm / vm)² = λ (Lp / vp)²` when `vm² = λ vp²` and `Lm = λ Lp`. -/
theorem time_scale {Lp vp vm s : K} (hv : vm ^ 2 = s * vp ^ 2) (hs : s ≠ 0) (hp : vp ≠ 0) :
    (s * Lp) ^ 2 / vm ^ 2 = s * (Lp ^ 2 / vp ^ 2) := by
  rw [hv]
  field_simp

end Similitude

end Englib
