/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Space frames: beams joined rigidly in three dimensions: definitions

The definitions of `Englib.Civil.Frame.Space` (see there for what they mean), without its theorems,
so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `400510`
-/

@[expose] public section

namespace Englib

/-- A vector of three exact components. -/
abbrev Vec3 := Fin 3 → Rat

namespace Vec3

/-- Dot product. -/
def dot (u v : Vec3) : Rat := u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- Squared length. -/
def normSq (u : Vec3) : Rat := dot u u

end Vec3

open Vec3

/-- A space frame with `n` nodes and `m` members. -/
structure SpaceFrame (n m : Nat) where
  /-- Position of each node. -/
  pos : Fin n → Vec3
  /-- Start node of each member. -/
  start : Fin m → Fin n
  /-- End node of each member. -/
  stop : Fin m → Fin n
  /-- Second axis `e₂` of each member's cross-section (perpendicular to the member; checked). -/
  orient : Fin m → Vec3

namespace SpaceFrame

variable {n m : Nat} (F : SpaceFrame n m)

/-- Forces on the members and at the nodes, in the global axes. -/
structure State (n m : Nat) where
  /-- Force at the start of each member, acting on it (the force at its end is the opposite). -/
  f : Fin m → Vec3
  /-- Moment at the start of each member, acting on it. -/
  ms : Fin m → Vec3
  /-- Moment at the end of each member, acting on it. -/
  me : Fin m → Vec3
  /-- Force load plus reaction at each node. -/
  p : Fin n → Vec3
  /-- Moment load plus reaction at each node. -/
  pm : Fin n → Vec3

/-- A member, from its start to its end: the first axis `e₁`. -/
def d (j : Fin m) : Vec3 := fun k => F.pos (F.stop j) k - F.pos (F.start j) k

/-- What the members take at a node: `a` at their start, `b` at their end.
Over `Rat`, the model's `taken` (`takenQ_eq`). -/
def takenQ (a b : Fin m → Rat) (i : Fin n) : Rat :=
  (List.ofFn fun j => ((if F.start j = i then a j else 0) + if F.stop j = i then b j else 0)).sum

/-- Strengths of each member, and the bounds the solver claims for its axial force and its
bending moments (all checked). -/
structure Capacity (m : Nat) where
  /-- Axial strength. -/
  axial : Fin m → Rat
  /-- Shear strength along `e₂`. -/
  shear2 : Fin m → Rat
  /-- Shear strength along `e₃`. -/
  shear3 : Fin m → Rat
  /-- Torsional strength. -/
  torsion : Fin m → Rat
  /-- Bending strength about `e₂`. -/
  bending2 : Fin m → Rat
  /-- Bending strength about `e₃`. -/
  bending3 : Fin m → Rat
  /-- Claimed bound of the axial force. -/
  boundN : Fin m → Rat
  /-- Claimed bound of the bending moment about `e₂`. -/
  bound2 : Fin m → Rat
  /-- Claimed bound of the bending moment about `e₃`. -/
  bound3 : Fin m → Rat

/-- `(v · e)² ≤ b² |e|²`: the component of `v` along `e` is at most `b` in size. -/
def CompLE (v e : Vec3) (b : Rat) : Prop := dot v e ^ 2 ≤ b ^ 2 * normSq e

instance (v e : Vec3) (b : Rat) : Decidable (CompLE v e b) := by unfold CompLE; infer_instance

end SpaceFrame

end Englib
