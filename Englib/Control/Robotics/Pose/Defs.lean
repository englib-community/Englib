/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Control.Robotics.Motion.Defs

/-!
# Where a robot can put its tool, with errors in every joint: definitions

What the checker runs; the theorems are in `Englib.Control.Robotics.Pose`.

## Field

ANZSRC 2020 `400711`
-/

@[expose] public section

namespace Englib

namespace Robot

/-- A point that the joints carry, and where it should be. -/
structure Aim where
  /-- The changes of frame, from the base towards the point. -/
  moves : List Move
  /-- The point, in its frame. -/
  point : V3 Rat
  /-- Where it should be, from the base. -/
  target : V3 Rat
  deriving Inhabited

/-- The readings of joints at `values`, each within its error: computed once for a pose. -/
def readAll (values errors : List Rat) : Array Reading :=
  ((values.zip errors).map fun p => read p.1 p.2).toArray

/-- The farthest that the point can be from its target, in grid units: from the target to the point
computed with the joints at their values, and its error. Joints without a reading stay at 0. -/
def Aim.reach (r : Array Reading) (a : Aim) : Int :=
  let at_ := fun j => r.getD j still
  let s := (a.moves.map Move.prepare).foldr (fun m s => m.apply at_ s) ⟨onGrid a.point, 2⟩
  let t := onGrid a.target
  let d : V3 Int := ⟨s.p.x - t.x, s.p.y - t.y, s.p.z - t.z⟩
  rootUp (dot d d) + s.e + 2

/-- Whether the point is within `tolerance` of its target for every error of the joints. -/
def Aim.ok (r : Array Reading) (tolerance : Rat) (a : Aim) : Bool :=
  decide ((a.reach r : Rat) ≤ tolerance * grid)

end Robot

end Englib
