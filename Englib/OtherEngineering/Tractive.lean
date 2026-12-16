/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.OtherEngineering.Tractive.Defs
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Drawbar power

A tractor pulling the drawbar force `F` at the speed `v` delivers the power `F v`; with the
tractive efficiency `η` the engine must give `F v / η`, never less than the drawbar power.

## Main definitions

* `Tractive.drawbar`.
* `Tractive.engine`.

## Main statements

* `Tractive.drawbar_le_engine`: **the engine gives at least the drawbar power**.

## Implementation notes

Steady pull on level ground; the tractive efficiency depends on the soil and the tyres and is
measured or taken from the method used.

## Tags

tractor, drawbar power, tractive efficiency, agricultural engineering

## Summary

- Contents: engine power for a drawbar pull
- Results: **the engine gives at least the drawbar power**

## Field

ANZSRC 2020 `409901`
-/

@[expose] public section

namespace Englib

namespace Tractive

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Drawbar power (W): force `F` (N), speed `v` (m/s). -/
def drawbar (F v : K) : K := F * v

/-- The checker's `drawbarQ` (over `ℚ`, in `Defs`) is `drawbar`. -/
theorem drawbarQ_eq (F v : ℚ) :
    drawbarQ F v = drawbar F v := rfl

/-- Engine power (W): tractive efficiency `η`. -/
def engine (F v η : K) : K := drawbar F v / η

/-- The checker's `engineQ` (over `ℚ`, in `Defs`) is `engine`. -/
theorem engineQ_eq (F v η : ℚ) :
    engineQ F v η = engine F v η := by simp only [engineQ, engine, drawbarQ_eq]

/-- **The engine gives at least the drawbar power.** -/
theorem drawbar_le_engine {F v η : K} (hP : 0 ≤ drawbar F v) (hη : 0 < η) (h1 : η ≤ 1) :
    drawbar F v ≤ engine F v η := by
  unfold engine
  rw [le_div_iff₀ hη]
  nlinarith

end Tractive

end Englib
