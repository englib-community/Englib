/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Biological pest control (Lotka–Volterra): definitions

The definitions of `Englib.EnvironmentalBiotech.PredatorPrey` (see there for what they mean),
without its theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `410302`
-/

@[expose] public section

namespace Englib

namespace PredatorPrey

/-- Rate of change of the pest. Over `Rat`, the model's `dx` (`dxQ_eq`). -/
def dxQ (a b x y : Rat) : Rat := a * x - b * x * y

/-- Rate of change of the enemy. Over `Rat`, the model's `dy` (`dyQ_eq`). -/
def dyQ (b c d x y : Rat) : Rat := c * b * x * y - d * y

/-- Pest at the balance point. Over `Rat`, the model's `pestStar` (`pestStarQ_eq`). -/
def pestStarQ (b c d : Rat) : Rat := d / (c * b)

/-- Enemy at the balance point. Over `Rat`, the model's `enemyStar` (`enemyStarQ_eq`). -/
def enemyStarQ (a b : Rat) : Rat := a / b

end PredatorPrey

end Englib
