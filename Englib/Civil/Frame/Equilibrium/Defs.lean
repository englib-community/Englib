/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Plane frames: beams joined rigidly: definitions

The definitions of `Englib.Civil.Frame.Equilibrium` (see there for what they mean), without its
theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400510`
-/

@[expose] public section

namespace Englib

/-- A plane frame with `n` nodes and `m` members. -/
structure Frame (n m : Nat) where
  /-- Horizontal coordinates. -/
  x : Fin n → Rat
  /-- Vertical coordinates. -/
  y : Fin n → Rat
  /-- Start node of each member. -/
  start : Fin m → Fin n
  /-- End node of each member. -/
  stop : Fin m → Fin n

namespace Frame

variable {n m : Nat} (F : Frame n m)

/-- Forces on the members: `(fx, fy)` at the start (opposite at the end), and the moments
at the start and at the end, all acting on the member. -/
structure State (n m : Nat) where
  /-- Horizontal force at the start. -/
  fx : Fin m → Rat
  /-- Vertical force at the start. -/
  fy : Fin m → Rat
  /-- Moment at the start. -/
  ms : Fin m → Rat
  /-- Moment at the end. -/
  me : Fin m → Rat
  /-- Horizontal load plus reaction at each node. -/
  px : Fin n → Rat
  /-- Vertical load plus reaction at each node. -/
  py : Fin n → Rat
  /-- Moment load plus reaction at each node. -/
  pm : Fin n → Rat

/-- Horizontal extent of a member. -/
def dx (j : Fin m) : Rat := F.x (F.stop j) - F.x (F.start j)

/-- Vertical extent of a member. -/
def dy (j : Fin m) : Rat := F.y (F.stop j) - F.y (F.start j)

/-- Squared length. -/
def lenSq (j : Fin m) : Rat := F.dx j ^ 2 + F.dy j ^ 2

/-- Strength of each member, and a bound of its axial force. -/
structure Capacity (m : Nat) where
  /-- Axial strength. -/
  axial : Fin m → Rat
  /-- Shear strength. -/
  shear : Fin m → Rat
  /-- Bending strength. -/
  bending : Fin m → Rat
  /-- Claimed bound of the axial force (checked). -/
  bound : Fin m → Rat

end Frame

end Englib

namespace Englib

namespace Frame

variable {n m : Nat} (F : Frame n m)

/-- What the members take at a node: `a` at their start, `b` at their end.
Over `Rat`, the model's `taken` (`takenQ_eq`). -/
def takenQ (a b : Fin m → Rat) (i : Fin n) : Rat :=
  (List.ofFn fun j => ((if F.start j = i then a j else 0) + if F.stop j = i then b j else 0)).sum

/-- Balance of every member (moments) and every node (forces and moments). Over `Rat`, the
model's `Equilibrium` (`EquilibriumQ_iff`); written by hand. -/
def EquilibriumQ (s : State n m) : Prop :=
  (∀ j, s.ms j + s.me j = F.dx j * s.fy j - F.dy j * s.fx j) ∧
    (∀ i, F.takenQ s.fx (fun j => -s.fx j) i = s.px i) ∧
    (∀ i, F.takenQ s.fy (fun j => -s.fy j) i = s.py i) ∧
    ∀ i, F.takenQ s.ms s.me i = s.pm i

instance decidableEquilibriumQ (s : State n m) : Decidable (F.EquilibriumQ s) := by
  unfold EquilibriumQ; infer_instance

/-- Exact strength check of one member: axial force and bending together, and shear.
Over `Rat`, the model's `MemberOK` (`MemberOKQ_eq`). -/
def MemberOKQ (s : State n m) (c : Capacity m) (j : Fin m) : Prop :=
  (0 < F.lenSq j ∧ 0 < c.axial j ∧ 0 ≤ c.shear j ∧ 0 < c.bending j ∧ 0 ≤ c.bound j) ∧
  (s.fx j * F.dx j + s.fy j * F.dy j) ^ 2 ≤ c.bound j ^ 2 * F.lenSq j ∧
  (F.dx j * s.fy j - F.dy j * s.fx j) ^ 2 ≤ c.shear j ^ 2 * F.lenSq j ∧
  c.bound j * c.bending j + (s.ms j).abs * c.axial j ≤ c.axial j * c.bending j ∧
  c.bound j * c.bending j + (s.me j).abs * c.axial j ≤ c.axial j * c.bending j

instance decidableMemberOKQ (s : State n m) (c : Capacity m) (j : Fin m) :
    Decidable (F.MemberOKQ s c j) := by
  unfold MemberOKQ; infer_instance

/-- Every member passes. Over `Rat`, the model's `StrengthOK` (`StrengthOKQ_eq`). -/
def StrengthOKQ (s : State n m) (c : Capacity m) : Prop := ∀ j, F.MemberOKQ s c j

instance decidableStrengthOKQ (s : State n m) (c : Capacity m) :
    Decidable (F.StrengthOKQ s c) := by
  unfold StrengthOKQ; infer_instance

end Frame

end Englib
