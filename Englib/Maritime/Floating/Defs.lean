/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Floating boxes (barges): definitions

The definitions of `Englib.Maritime.Floating` (see there for what they mean), without its theorems,
so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401502`
-/

@[expose] public section

namespace Englib

namespace Floating

/-- A barge, in consistent units. -/
structure Barge where
  /-- Length. -/
  length : Rat
  /-- Breadth. -/
  breadth : Rat
  /-- Height of the deck above the bottom. -/
  deck : Rat
  /-- Mass. -/
  mass : Rat
  /-- Height of the centre of mass above the bottom. -/
  centre : Rat
  /-- Density of the water. -/
  water : Rat
  /-- Largest tilt (tangent). -/
  tilt : Rat
  /-- Smallest allowed metacentric height. -/
  margin : Rat

namespace Barge

variable (b : Barge)

/-- Draft: the water displaced weighs as much as the barge. -/
def draft : Rat := b.mass / (b.water * b.length * b.breadth)

/-- Metacentric height. -/
def metacentric : Rat := b.draft / 2 + b.breadth ^ 2 / (12 * b.draft) - b.centre

/-- Physically meaningful data. -/
def Sound : Prop :=
  0 < b.length ∧ 0 < b.breadth ∧ 0 < b.mass ∧ 0 < b.water ∧ 0 ≤ b.tilt ∧ 0 < b.margin

instance decidableSound : Decidable b.Sound := by unfold Sound; infer_instance

/-- **Exact check**: dry deck, wet bottom, stability. -/
def Check : Prop :=
  b.Sound ∧ b.draft + b.breadth / 2 * b.tilt ≤ b.deck ∧ b.breadth / 2 * b.tilt ≤ b.draft ∧
    b.margin ≤ b.metacentric

instance decidableCheck : Decidable b.Check := by unfold Check; infer_instance

variable {b}

end Barge

end Floating

end Englib
