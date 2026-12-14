/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Level turns

An aircraft in a steady level turn at the speed `v` with the load factor `n` (lift over weight)
turns on the radius `v² / (g √(n² − 1))`: the horizontal part of the lift, `W √(n² − 1)`, holds the
aircraft on its circle.

## Main definitions

* `TurnRadius.radius`.

## Main statements

* `TurnRadius.radius_anti`: **a higher load factor gives a tighter turn**.

## Implementation notes

Steady, level and coordinated; the load factor the structure and the pilot accept, and the
stall speed rising with `√n`, are other checks.

## Tags

flight dynamics, level turn, load factor, turn radius

## Summary

- Contents: radius of a level turn
- Results: **a higher load factor gives a tighter turn**

## Field

ANZSRC 2020 `400105`
-/

@[expose] public section

namespace Englib

namespace TurnRadius

/-- Radius (m) of a level turn: speed `v` (m/s), gravity `g` (m/s²), load factor `n`. -/
noncomputable def radius (v g n : ℝ) : ℝ := v ^ 2 / (g * √(n ^ 2 - 1))

/-- **A higher load factor gives a tighter turn.** -/
theorem radius_anti {v g n n' : ℝ} (hg : 0 < g) (hn : 1 < n) (h : n ≤ n') :
    radius v g n' ≤ radius v g n := by
  unfold radius
  have h1 : 0 < n ^ 2 - 1 := by nlinarith
  have h2 : n ^ 2 - 1 ≤ n' ^ 2 - 1 := by nlinarith
  exact div_le_div_of_nonneg_left (sq_nonneg v) (mul_pos hg (Real.sqrt_pos.2 h1))
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h2) hg.le)

end TurnRadius

end Englib
