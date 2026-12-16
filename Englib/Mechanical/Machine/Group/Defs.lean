/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Joint groups: definitions over the rationals

The joint of `Englib.Mechanical.Machine.Group`, and its check over `Rat` computed without Mathlib,
for the checker. The model defines the same quantities over any field with Mathlib's sums;
`Group.Joint.checkQ_iff` (there) proves that the two checks agree.

## Field

ANZSRC 2020 `401707`
-/

@[expose] public section

namespace Englib

namespace Group

/-- Joint of `n` pieces under a force `(fx, fy)` at the centre and a moment `m`. -/
structure Joint (n : Nat) (K : Type) where
  /-- Area of each piece. -/
  area : Fin n → K
  /-- Position of each piece, from the centre. -/
  x : Fin n → K
  /-- Position of each piece, from the centre. -/
  y : Fin n → K
  /-- Force. -/
  fx : K
  /-- Force. -/
  fy : K
  /-- Moment. -/
  m : K

namespace Joint

variable {n : Nat} (c : Joint n Rat)

/-- Total area. -/
def totalQ : Rat := (List.ofFn c.area).sum

/-- Polar moment of the areas. -/
def polarQ : Rat := (List.ofFn fun i => c.area i * (c.x i ^ 2 + c.y i ^ 2)).sum

/-- The positions are measured from the centre of the areas. -/
def CentredQ : Prop :=
  (List.ofFn fun i => c.area i * c.x i).sum = 0 ∧ (List.ofFn fun i => c.area i * c.y i).sum = 0

/-- Stress of a piece. -/
def sxQ (i : Fin n) : Rat := c.fx / c.totalQ - c.m / c.polarQ * c.y i

/-- Stress of a piece. -/
def syQ (i : Fin n) : Rat := c.fy / c.totalQ + c.m / c.polarQ * c.x i

/-- **Exact check**: the stress of every piece is at most `allowed`. -/
def CheckQ (allowed : Rat) : Prop :=
  (∀ i, 0 < c.area i) ∧ 0 < c.polarQ ∧ 0 < c.totalQ ∧ c.CentredQ ∧ 0 ≤ allowed ∧
    ∀ i, c.sxQ i ^ 2 + c.syQ i ^ 2 ≤ allowed ^ 2

instance decidableCentredQ : Decidable c.CentredQ := by
  unfold CentredQ; infer_instance

instance decidableCheckQ (allowed : Rat) : Decidable (c.CheckQ allowed) := by
  unfold CheckQ; infer_instance

end Joint

end Group

end Englib
