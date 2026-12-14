/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# Pure ALOHA

Stations sending whenever they have a frame, at the offered load `G` frames per frame time, get
the throughput `S = G e^(−2G)` (pure ALOHA). It never exceeds `1 / (2e)`, reached at `G = 1/2`.

## Main definitions

* `Aloha.throughput`.

## Main statements

* `Aloha.throughput_le`: **never more than `1 / (2e)`**.

## Implementation notes

Poisson offered load, collisions destroy both frames, no capture.

## Tags

ALOHA, random access, throughput, collisions

## Summary

- Contents: throughput of pure ALOHA
- Results: **never more than `1 / (2e)`**

## Field

ANZSRC 2020 `400602`
-/

@[expose] public section

namespace Englib

namespace Aloha

/-- Throughput (frames per frame time) at the offered load `G`. -/
noncomputable def throughput (G : ℝ) : ℝ := G * Real.exp (-(2 * G))

/-- **Never more than `1 / (2e)`.** -/
theorem throughput_le (G : ℝ) : throughput G ≤ 1 / (2 * Real.exp 1) := by
  unfold throughput
  have he := Real.exp_pos 1
  have h1 := Real.add_one_le_exp (2 * G - 1)
  have e : Real.exp (2 * G - 1) * Real.exp (-(2 * G)) * Real.exp 1 = 1 := by
    rw [← Real.exp_add, ← Real.exp_add, show 2 * G - 1 + -(2 * G) + 1 = 0 by ring,
      Real.exp_zero]
  rw [le_div_iff₀ (by positivity)]
  have hx := Real.exp_pos (-(2 * G))
  nlinarith [mul_le_mul_of_nonneg_right h1 (le_of_lt (mul_pos hx he))]

end Aloha

end Englib
