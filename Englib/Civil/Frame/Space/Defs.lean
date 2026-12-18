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

/-- Cross product (right-handed). The model's `cross` (`crossQ_eq`); written by hand. -/
def crossQ (u v : Vec3) : Vec3 := fun k =>
  if k.val = 0 then u 1 * v 2 - u 2 * v 1
  else if k.val = 1 then u 2 * v 0 - u 0 * v 2
  else u 0 * v 1 - u 1 * v 0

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

/-- The third axis `e₃ = d × e₂` of a member. The model's `e3` (`e3Q_eq`); written by hand. -/
def e3Q (j : Fin m) : Vec3 := crossQ (F.d j) (F.orient j)

/-- Balance of every member (moments about its start) and every node (forces and moments),
component by component. Over `Rat`, the model's `Equilibrium` (`EquilibriumQ_iff`); written by
hand. -/
def EquilibriumQ (s : State n m) : Prop :=
  (∀ j k, s.ms j k + s.me j k = crossQ (F.d j) (s.f j) k) ∧
    (∀ i k, F.takenQ (fun j => s.f j k) (fun j => -s.f j k) i = s.p i k) ∧
    ∀ i k, F.takenQ (fun j => s.ms j k) (fun j => s.me j k) i = s.pm i k

instance decidableEquilibriumQ (s : State n m) : Decidable (F.EquilibriumQ s) := by
  unfold EquilibriumQ; infer_instance

/-- Exact strength check of one member: its axes, the force components, the moment components
at both ends, and the interaction of axial force and bending. Over `Rat`, the model's `MemberOK`
(`MemberOKQ_eq`); written by hand. -/
def MemberOKQ (s : State n m) (c : Capacity m) (j : Fin m) : Prop :=
  (0 < normSq (F.d j) ∧ dot (F.d j) (F.orient j) = 0 ∧ 0 < normSq (F.orient j) ∧
    0 < normSq (F.e3Q j)) ∧
  (0 < c.axial j ∧ 0 ≤ c.shear2 j ∧ 0 ≤ c.shear3 j ∧ 0 ≤ c.torsion j ∧ 0 < c.bending2 j ∧
    0 < c.bending3 j ∧ 0 ≤ c.boundN j ∧ 0 ≤ c.bound2 j ∧ 0 ≤ c.bound3 j) ∧
  CompLE (s.f j) (F.d j) (c.boundN j) ∧ CompLE (s.f j) (F.orient j) (c.shear2 j) ∧
  CompLE (s.f j) (F.e3Q j) (c.shear3 j) ∧
  CompLE (s.ms j) (F.d j) (c.torsion j) ∧ CompLE (s.me j) (F.d j) (c.torsion j) ∧
  CompLE (s.ms j) (F.orient j) (c.bound2 j) ∧ CompLE (s.me j) (F.orient j) (c.bound2 j) ∧
  CompLE (s.ms j) (F.e3Q j) (c.bound3 j) ∧ CompLE (s.me j) (F.e3Q j) (c.bound3 j) ∧
  c.boundN j / c.axial j + c.bound2 j / c.bending2 j + c.bound3 j / c.bending3 j ≤ 1

instance decidableMemberOKQ (s : State n m) (c : Capacity m) (j : Fin m) :
    Decidable (F.MemberOKQ s c j) := by
  unfold MemberOKQ; infer_instance

/-- Every member passes. Over `Rat`, the model's `StrengthOK` (`StrengthOKQ_eq`); written by
hand. -/
def StrengthOKQ (s : State n m) (c : Capacity m) : Prop := ∀ j, F.MemberOKQ s c j

instance decidableStrengthOKQ (s : State n m) (c : Capacity m) :
    Decidable (F.StrengthOKQ s c) := by
  unfold StrengthOKQ; infer_instance

end SpaceFrame

end Englib
