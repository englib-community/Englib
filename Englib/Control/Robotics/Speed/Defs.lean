/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Control.Robotics.Motion.Defs

/-!
# How fast the points of a robot move: definitions

What the checker runs; the theorems are in `Englib.Control.Robotics.Speed`.

## Field

ANZSRC 2020 `400711`
-/

@[expose] public section

namespace Englib

namespace Robot

/-- The sum of two polynomials (coefficients by rising powers). -/
def addP : List Rat → List Rat → List Rat
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: addP p q

/-- The derivative of a polynomial: `(c + t l)' = l + t l'`. -/
def diffP : List Rat → List Rat
  | [] => []
  | _ :: l => addP l (0 :: diffP l)

/-- The speed of a joint, between `w - d` and `w + d`, in `1 / 2 ^ trigBits` per unit of time. -/
structure Rate where
  /-- The middle. -/
  w : Int
  /-- The error. -/
  d : Int
  deriving Repr, Inhabited

/-- The rate of a speed within `h` of `m`. -/
def readRate (m h : Rat) : Rate :=
  let T : Rat := ((2 ^ trigBits : Nat) : Rat)
  ⟨(m * T).floor, (h * T).ceil + 1⟩

/-- The error of `Spot.spin` for a point with coordinates `u`, `v` across the axis. -/
def spinCost (r : Rate) (p : Spot) (u v : Int) : Int :=
  cut (((r.w.natAbs : Int) + r.d) * p.e + r.d * rootUp (u * u + v * v)) + 3

/-- Adds to a velocity what the speed `r` of a hinge gives to a point `p`: speed times distance
from the axis, across both. -/
def Spot.spin (v : Spot) (a : Axis) (r : Rate) (p : Spot) : Spot :=
  match a with
  | .x => ⟨⟨v.p.x, v.p.y + cut (-(r.w * p.p.z)), v.p.z + cut (r.w * p.p.y)⟩,
      v.e + spinCost r p p.p.y p.p.z⟩
  | .y => ⟨⟨v.p.x + cut (r.w * p.p.z), v.p.y, v.p.z + cut (-(r.w * p.p.x))⟩,
      v.e + spinCost r p p.p.z p.p.x⟩
  | .z => ⟨⟨v.p.x + cut (-(r.w * p.p.y)), v.p.y + cut (r.w * p.p.x), v.p.z⟩,
      v.e + spinCost r p p.p.x p.p.y⟩

/-- The speed of a slide, as the reading of a length. -/
def Rate.along (r : Rate) : Reading :=
  { c := 0, s := 0, d := 0, mid := cut (r.w * grid), off := cut (r.d * grid) + 2 }

/-- One change of frame for a point and its velocity. -/
def Step.applyRate (q : Nat → Reading) (w : Nat → Rate) (m : Step) (s : Spot × Spot) :
    Spot × Spot :=
  let p := m.apply q s.1
  (p, match m with
    | .shift _ => s.2
    | .turn a r => s.2.turn a r
    | .hinge a j => (s.2.turn a (q j)).spin a (w j) p
    | .slide a j => s.2.slide a (w j).along)

/-- The speed of a joint that the motion does not name. -/
def stillRate : Rate := readRate 0 0

/-- The speed of every joint over a part, per unit of the time of the piece. -/
def Part.rates (t : Part) : Array Rate :=
  (t.joints.map fun p => let r := around t.m t.h (diffP p); readRate r.1 r.2).toArray

/-- A point that the joints carry, prepared once. -/
structure Carried where
  /-- The changes of frame. -/
  steps : List Step
  /-- The point on the grid. -/
  point : V3 Int
  deriving Inhabited

/-- Prepares a point. -/
def carry (moves : List Move) (point : V3 Rat) : Carried := ⟨moves.map Move.prepare, onGrid point⟩

/-- A bound of the speed of a point, in grid units per unit of time. -/
def Carried.speed (q : Nat → Reading) (w : Nat → Rate) (c : Carried) : Int :=
  let v := (c.steps.foldr (fun m s => m.applyRate q w s) (⟨c.point, 2⟩, ⟨⟨0, 0, 0⟩, 0⟩)).2
  rootUp (dot v.p v.p) + v.e

/-- Whether every point stays within its speed over a part: `limits` are in lengths per unit of
the time of the piece. -/
def Part.slow (points : List (Carried × Rat)) (t : Part) : Bool :=
  let q := t.readings
  let w := t.rates
  points.all fun c =>
    decide ((c.1.speed (fun j => q.getD j still) (fun j => w.getD j stillRate) : Rat) ≤ c.2 * grid)

/-- Whether the derivative of every joint, or the derivative of the derivative (`twice`), is at most
its limit in size over a part, per unit of the time of the piece. -/
def Part.bounded (twice : Bool) (limits : List Rat) (t : Part) : Bool :=
  (t.joints.zip limits).all fun e =>
    let r := around t.m t.h (if twice then diffP (diffP e.1) else diffP e.1)
    decide (r.1.abs + r.2 ≤ e.2)

end Robot

end Englib
