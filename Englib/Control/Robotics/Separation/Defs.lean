/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Init.Data.Rat

/-!
# The distance between a robot and a person: definitions

What the checker runs; the theorems are in `Englib.Control.Robotics.Separation`.

## Field

ANZSRC 2020 `400711`
-/

@[expose] public section

namespace Englib

namespace Robot

/-- A field around a robot. While nobody is measured nearer than `distance`, the robot may move at
`speed`. When somebody is, it slows to the speed of the next field (the last one: it stops); this is
done within `time`, and the robot moves by at most `travel` until then. -/
structure Field where
  /-- The measured distance at which the robot starts to slow. -/
  distance : Rat
  /-- The largest speed of any point of the robot until then. -/
  speed : Rat
  /-- From the moment the person is that near until the robot is slow enough. -/
  time : Rat
  /-- The farthest that a point of the robot moves in this time. -/
  travel : Rat
  deriving Repr, Inhabited

/-- The time to slow from `v` to `w`: the reaction, then braking. -/
def slowTime (reaction deceleration v w : Rat) : Rat := reaction + (v - w) / deceleration

/-- How far a point moves while it slows from `v` to `w`. -/
def slowTravel (reaction deceleration v w : Rat) : Rat :=
  v * reaction + (v * v - w * w) / (2 * deceleration)

/-- How much nearer the two can come while the robot slows. -/
def Field.loss (person : Rat) (f : Field) : Rat := person * f.time + f.travel

/-- Whether the robot has slowed down before the person reaches the next field, and has stopped
before the person is nearer than `clearance`. The measured distance is within `error` of the true
one, both when the robot starts to slow and when the next field is reached. -/
def fieldsOk (person error clearance : Rat) : List Field → Bool
  | [] => true
  | [f] => decide (0 ≤ f.time) && decide (clearance + error + f.loss person ≤ f.distance)
  | f :: g :: l => decide (0 ≤ f.time) &&
      decide (g.distance + 2 * error + f.loss person ≤ f.distance) &&
      fieldsOk person error clearance (g :: l)

end Robot

end Englib
