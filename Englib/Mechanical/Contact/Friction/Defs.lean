/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

/-!
# Rigid bodies in contact with dry friction: definitions

The definitions of `Englib.Mechanical.Contact.Friction` that the checker runs (see there for what
they mean), over `Rat` and without its theorems, so that the checker runs them without Mathlib.

## Field

ANZSRC 2020 `401707`
-/

@[expose] public section

namespace Englib

namespace DryContact

/-- A vector with three rational components. -/
structure Vec where
  /-- Along x. -/
  x : Rat
  /-- Along y. -/
  y : Rat
  /-- Along z. -/
  z : Rat
  deriving DecidableEq, Repr, Inhabited

namespace Vec

/-- The zero vector. -/
def zero : Vec := ⟨0, 0, 0⟩

/-- Sum. -/
def add (a b : Vec) : Vec := ⟨a.x + b.x, a.y + b.y, a.z + b.z⟩

/-- Difference. -/
def sub (a b : Vec) : Vec := ⟨a.x - b.x, a.y - b.y, a.z - b.z⟩

/-- Dot product. -/
def dot (a b : Vec) : Rat := a.x * b.x + a.y * b.y + a.z * b.z

/-- Cross product (right-handed). -/
def cross (a b : Vec) : Vec :=
  ⟨a.y * b.z - a.z * b.y, a.z * b.x - a.x * b.z, a.x * b.y - a.y * b.x⟩

end Vec

/-- A force and a moment about the origin; also a velocity and a rotation rate. -/
structure Pair where
  /-- The force (or the velocity of the origin of the axes, carried by the body). -/
  force : Vec
  /-- The moment about the origin (or the rotation rate). -/
  moment : Vec
  deriving DecidableEq, Repr, Inhabited

namespace Pair

/-- Nothing. -/
def zero : Pair := ⟨Vec.zero, Vec.zero⟩

/-- Sum. -/
def add (a b : Pair) : Pair := ⟨a.force.add b.force, a.moment.add b.moment⟩

/-- Difference. -/
def sub (a b : Pair) : Pair := ⟨a.force.sub b.force, a.moment.sub b.moment⟩

/-- The force `F` acting at the point `x`. -/
def ofForce (x F : Vec) : Pair := ⟨F, x.cross F⟩

/-- Power of a force and moment on a motion. -/
def power (w m : Pair) : Rat := w.force.dot m.force + w.moment.dot m.moment

/-- Velocity of the point `x` of a body that moves with `m`: `u + ω × x`. -/
def velocity (m : Pair) (x : Vec) : Vec := m.force.add (m.moment.cross x)

end Pair

/-- A flat contact between `body` and `other` (`none`: the ground), touching inside the convex
hull of `corners` (one corner: a point contact). `normal`, of any length above 0, points into
`body`; `mu` is the friction coefficient. -/
structure Patch (n : Nat) where
  /-- The body that the normal points into. -/
  body : Fin n
  /-- The body on the other side, or the ground. -/
  other : Option (Fin n)
  /-- A vector normal to the contact, pointing into `body` (any length above 0). -/
  normal : Vec
  /-- Coefficient of friction. -/
  mu : Rat
  /-- The corners of the contact area. -/
  corners : List Vec

/-- A usable patch: a normal that is not 0, a friction coefficient that is not negative, at
least one corner, and two different sides. -/
def Patch.Valid {n : Nat} (p : Patch n) : Prop :=
  0 < p.normal.dot p.normal ∧ 0 ≤ p.mu ∧ p.corners ≠ [] ∧ p.other ≠ some p.body

instance {n : Nat} (p : Patch n) : Decidable p.Valid := by unfold Patch.Valid; infer_instance

/-- The force `F` lies in the friction cone (`coneQ_iff`): it presses (`F · N ≥ 0`), and
`|N|² |F|² ≤ (1 + μ²) (F · N)²`, which says that its part along the contact is at most `μ` times
its part along the normal. -/
def ConeQ (N : Vec) (mu : Rat) (F : Vec) : Prop :=
  0 ≤ F.dot N ∧ N.dot N * F.dot F ≤ (1 + mu * mu) * (F.dot N * F.dot N)

instance (N : Vec) (mu : Rat) (F : Vec) : Decidable (ConeQ N mu F) := by
  unfold ConeQ; infer_instance

/-- The velocity `v` opens the contact at least `μ` times as fast as it slides (`opensQ_iff`):
`v · N ≥ 0` and `μ² |N|² |v|² ≤ (1 + μ²) (v · N)²`. -/
def OpensQ (N : Vec) (mu : Rat) (v : Vec) : Prop :=
  0 ≤ v.dot N ∧ mu * mu * (N.dot N * v.dot v) ≤ (1 + mu * mu) * (v.dot N * v.dot N)

instance (N : Vec) (mu : Rat) (v : Vec) : Decidable (OpensQ N mu v) := by
  unfold OpensQ; infer_instance

/-- A load on a body: a force at a point and a couple. -/
structure Load (n : Nat) where
  /-- The body it acts on. -/
  body : Fin n
  /-- The point where the force acts. -/
  point : Vec
  /-- The force. -/
  force : Vec
  /-- The couple. -/
  couple : Vec

/-- The force and the moment about the origin of a load. -/
def Load.pair {n : Nat} (l : Load n) : Pair := ⟨l.force, (l.point.cross l.force).add l.couple⟩

/-- A contact force: the patch, the point, and the force on the patch's `body` (its `other` side
receives the opposite). -/
structure Push (k : Nat) where
  /-- The patch. -/
  patch : Fin k
  /-- The point. -/
  point : Vec
  /-- The force on the patch's `body`. -/
  force : Vec

variable {n k : Nat}

/-- Add a load to the totals of the bodies. -/
def addLoad (t : Array Pair) (l : Load n) : Array Pair := t.modify l.body.val (·.add l.pair)

/-- Add a contact force to the totals of the bodies on both sides. -/
def addPush (P : Fin k → Patch n) (t : Array Pair) (s : Push k) : Array Pair :=
  let w := Pair.ofForce s.point s.force
  let t := t.modify (P s.patch).body.val (·.add w)
  match (P s.patch).other with
  | none => t
  | some o => t.modify o.val (·.sub w)

/-- Total force and moment on every body from the loads and the contact forces. -/
def totals (P : Fin k → Patch n) (loads : List (Load n)) (pushes : List (Push k)) : Array Pair :=
  pushes.foldl (addPush P) (loads.foldl addLoad (Array.replicate n Pair.zero))

/-- The contact forces are at corners of their patches and inside the friction cones, and they
balance the loads on every body. -/
def BalanceQ (P : Fin k → Patch n) (loads : List (Load n)) (pushes : List (Push k)) : Prop :=
  (∀ s ∈ pushes, s.point ∈ (P s.patch).corners ∧
    ConeQ (P s.patch).normal (P s.patch).mu s.force) ∧
  ∀ w ∈ (totals P loads pushes).toList, w = Pair.zero

instance (P : Fin k → Patch n) (loads : List (Load n)) (pushes : List (Push k)) :
    Decidable (BalanceQ P loads pushes) := by unfold BalanceQ; infer_instance

/-- The velocity of the `body` side of a patch relative to its `other` side, at `x`. -/
def relVelocity (m : Fin n → Pair) (p : Patch n) (x : Vec) : Vec :=
  match p.other with
  | none => (m p.body).velocity x
  | some o => ((m p.body).velocity x).sub ((m o).velocity x)

/-- Power of the loads on a motion of the bodies. -/
def loadPower (m : Fin n → Pair) (loads : List (Load n)) : Rat :=
  (loads.map fun l => l.pair.power (m l.body)).sum

/-- A virtual motion that shows that no contact forces balance the loads: at every corner of every
patch it opens the contact at least `μ` times as fast as it slides, and the loads do positive
work. -/
def EscapeQ (P : Fin k → Patch n) (loads : List (Load n)) (m : Fin n → Pair) : Prop :=
  (∀ j, ∀ x ∈ (P j).corners, OpensQ (P j).normal (P j).mu (relVelocity m (P j) x)) ∧
  0 < loadPower m loads

instance (P : Fin k → Patch n) (loads : List (Load n)) (m : Fin n → Pair) :
    Decidable (EscapeQ P loads m) := by unfold EscapeQ; infer_instance

/-- The unit loads of one body whose non-negative combinations are every force and couple: along
each axis, both ways. In the plane (`planar`) the forces along x and y and the couple about z. -/
def unitLoads (planar : Bool) (b : Fin n) : List (Load n) :=
  let o := Vec.zero
  let ex : Vec := ⟨1, 0, 0⟩
  let ey : Vec := ⟨0, 1, 0⟩
  let ez : Vec := ⟨0, 0, 1⟩
  let mx : Vec := ⟨-1, 0, 0⟩
  let my : Vec := ⟨0, -1, 0⟩
  let mz : Vec := ⟨0, 0, -1⟩
  let inPlane : List (Load n) := [⟨b, o, ex, o⟩, ⟨b, o, mx, o⟩, ⟨b, o, ey, o⟩, ⟨b, o, my, o⟩,
    ⟨b, o, o, ez⟩, ⟨b, o, o, mz⟩]
  if planar then inPlane else
    inPlane ++ [⟨b, o, ez, o⟩, ⟨b, o, mz, o⟩, ⟨b, o, o, ex⟩, ⟨b, o, o, mx⟩, ⟨b, o, o, ey⟩,
      ⟨b, o, o, my⟩]

end DryContact

end Englib
