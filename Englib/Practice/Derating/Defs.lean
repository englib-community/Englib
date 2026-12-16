/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Derating: using parts well below their rating: definitions

The definitions of `Englib.Practice.Derating` (see there for what they mean), without its theorems,
so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401005`
-/

@[expose] public section

namespace Englib.Derating

/-- One rated quantity of a part. -/
structure Part where
  /-- The rating from the datasheet. -/
  rating : Rat
  /-- The worst load in the design. -/
  load : Rat
  /-- The derating factor: the share of the rating allowed (`1/2` = 50%). -/
  factor : Rat
  deriving DecidableEq, Repr

namespace Part

variable (p : Part)

/-- **The check**: the factor is from 0 (excluded) to 1, the load is not negative, and it is at
most the factor times the rating. -/
def Ok : Prop := 0 < p.factor ∧ p.factor ≤ 1 ∧ 0 ≤ p.load ∧ p.load ≤ p.factor * p.rating

instance : Decidable p.Ok := by unfold Ok; infer_instance

/-- The share of the derated rating used (1 = all of it). -/
def usage : Rat := p.load / (p.factor * p.rating)

variable {p}

end Part

end Englib.Derating
