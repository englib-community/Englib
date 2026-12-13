/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Rate limiter

A rate limiter moves its output `y` toward the target `u` by at most `d` per step (to protect a
valve, a motor or a process).

## Main definitions

* `RateLimiter.step`.

## Main statements

* `RateLimiter.step_change`: **each step moves by at most `d`**.
* `RateLimiter.step_reach`: a target within `d` is reached in one step.

## Tags

rate limiter, slew rate, control

## Summary

- Contents: rate limiter
- Results: **each step moves by at most `d`; a target within `d` is reached at once**

## Field

ANZSRC 2020 `400799`
-/

@[expose] public section

namespace Englib

namespace RateLimiter

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- One step toward `u`, by at most `d`. -/
def step (d y u : K) : K := y + max (-d) (min d (u - y))

/-- **Each step moves by at most `d`.** -/
theorem step_change {d y u : K} (hd : 0 ≤ d) : |step d y u - y| ≤ d := by
  unfold step
  rw [add_sub_cancel_left, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

/-- A target within `d` is reached in one step. -/
theorem step_reach {d y u : K} (h : |u - y| ≤ d) : step d y u = u := by
  unfold step
  rw [min_eq_right (abs_le.mp h).2, max_eq_right (abs_le.mp h).1]
  ring

end RateLimiter

end Englib
