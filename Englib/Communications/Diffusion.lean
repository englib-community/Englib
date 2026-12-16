/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Communications.Diffusion.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Molecules as messengers

In molecular communication (between cells, in microfluidic chips), a messenger molecule diffuses: it
takes about `x² / (2 D)` to travel `x` in one direction.

## Main definitions

* `Diffusion.time`.

## Main statements

* `Diffusion.time_double`: **twice the distance, four times the time**: diffusion is fast over
  micrometres and very slow over centimetres.

## Implementation notes

One-dimensional mean square displacement; a typical time, not a guaranteed one.

## Tags

molecular communication, diffusion, mean square displacement

## Summary

- Contents: molecules as messengers (diffusion)
- Results: **twice the distance, four times the time**

## Field

ANZSRC 2020 `400603`
-/

@[expose] public section

namespace Englib

namespace Diffusion

variable {K : Type} [Field K]

/-- Typical time (s) to travel `x` (m) with a diffusivity `D` (m²/s). -/
def time (x D : K) : K := x ^ 2 / (2 * D)

/-- The checker's `timeQ` (over `ℚ`, in `Defs`) is `time`. -/
theorem timeQ_eq (x D : ℚ) :
    timeQ x D = time x D := rfl

/-- **Twice the distance, four times the time.** -/
theorem time_double (x D : K) : time (2 * x) D = 4 * time x D := by
  unfold time
  ring

end Diffusion

end Englib
