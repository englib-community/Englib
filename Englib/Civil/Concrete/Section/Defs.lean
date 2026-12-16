/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Reinforced concrete beams: definitions

The definitions of `Englib.Civil.Concrete.Section` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400510`
-/

@[expose] public section

namespace Englib

namespace Concrete

/-- A rectangular section with steel on the tension side, in consistent units. -/
structure Section where
  /-- Width. -/
  width : Rat
  /-- Depth of the steel. -/
  depth : Rat
  /-- Area of steel. -/
  steel : Rat
  /-- Yield stress of the steel. -/
  yield : Rat
  /-- Modulus of the steel. -/
  modulus : Rat
  /-- Uniform stress of the concrete block. -/
  stress : Rat
  /-- Depth of the block over the depth of the compressed zone. -/
  ratio : Rat
  /-- Strain at which concrete fails. -/
  strain : Rat
  /-- Moment to carry. -/
  moment : Rat

namespace Section

variable (c : Section)

/-- Depth of the compressed zone. -/
def axis : Rat := c.steel * c.yield / (c.ratio * c.width * c.stress)

/-- Moment that the section can carry. -/
def capacity : Rat := c.steel * c.yield * (c.depth - c.ratio * c.axis / 2)

/-- Strain of the steel when the concrete fails (plane section). -/
def steelStrain : Rat := c.strain * (c.depth - c.axis) / c.axis

/-- Physically meaningful data. -/
def Sound : Prop :=
  0 < c.width ∧ 0 < c.depth ∧ 0 < c.steel ∧ 0 < c.yield ∧ 0 < c.modulus ∧ 0 < c.stress ∧
    0 < c.ratio ∧ c.ratio ≤ 1 ∧ 0 < c.strain

instance decidableSound : Decidable c.Sound := by unfold Sound; infer_instance

/-- **Exact check.** -/
def Check : Prop :=
  c.Sound ∧ c.yield / c.modulus ≤ c.steelStrain ∧ c.moment ≤ c.capacity

instance decidableCheck : Decidable c.Check := by unfold Check; infer_instance

variable {c}

end Section

end Concrete

end Englib
