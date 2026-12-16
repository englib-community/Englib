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

namespace Equilibrium

variable {F} {s : State n m}

end Equilibrium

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
