/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Control.RobotClearance
public import Englib.Control.Robotics.Speed.Defs

/-!
# Speeds of a robot over a motion (JSON)

A `robot-speed` certificate: the `frames` and the joints of a robot as in `robot-clearance`, some
`points` with the largest `speed` of each, and a motion given as `pieces` with the `time` that each
takes. If wanted, the largest speed and acceleration of each joint.

```json
{ "kind": "robot-speed", "unit": "m", "joints": ["shoulder"],
  "frames": [ { "name": "arm", "moves": [ { "hinge": { "axis": "z", "joint": 0 } } ] } ],
  "points": [ { "name": "tip", "frame": "arm", "at": [1, 0, 0], "speed": "1/4" } ],
  "pieces": [ { "joints": [[0, 1]], "time": 5, "cuts": [0] } ],
  "jointSpeeds": [1] }
```

## Main definitions

* `Cert.RobotSpeedLit`, `Cert.VerifiedRobotSpeed`, `Cert.verifyRobotSpeedJson`.

## Main statements

In `Englib.Cert.Control.RobotSpeed.Meaning`:

* `Cert.VerifiedRobotSpeed.speed_le`: **at every time of every piece, each point has a velocity, and
  it is at most its limit**.
* `Cert.VerifiedRobotSpeed.joint_speed_le`, `Cert.VerifiedRobotSpeed.joint_acceleration_le`.

## Tags

certificate, JSON, robot, speed, acceleration, trajectory
-/

@[expose] public section

open Englib.Run Englib.Robot

namespace Englib.Cert

/-- A point with its largest speed. -/
structure RobotSpeedPointLit where
  /-- Its name. -/
  name : String
  /-- The frame that carries it; the base if absent. -/
  frame : Option String := none
  /-- Its coordinates in that frame. -/
  «at» : Array RatLit
  /-- The largest speed. -/
  speed : RatLit
  deriving FromJson, ToJson

/-- A piece of the motion, with its time. -/
structure RobotTimedPieceLit where
  /-- For each joint, the coefficients of its polynomial, by rising powers. -/
  joints : Array (Array RatLit)
  /-- How long the piece takes. -/
  time : RatLit
  /-- How often the piece is halved to get each part, in the order of time. -/
  cuts : Array Nat
  deriving FromJson, ToJson

/-- Raw (untrusted) certificate. -/
structure RobotSpeedLit where
  /-- Must be `"robot-speed"`. -/
  kind : String
  /-- Unit of length, for the messages. -/
  unit : Option String := none
  /-- Unit of time, for the messages (default `s`). -/
  timeUnit : Option String := none
  /-- The names of the joints. -/
  joints : Array String
  /-- The frames. -/
  frames : Array RobotFrameLit
  /-- The points. -/
  points : Array RobotSpeedPointLit
  /-- The motion. -/
  pieces : Array RobotTimedPieceLit
  /-- The largest speed of each joint. -/
  jointSpeeds : Option (Array RatLit) := none
  /-- The largest acceleration of each joint. -/
  jointAccelerations : Option (Array RatLit) := none
  /-- The largest jump of a joint from one piece to the next (default 0). -/
  jump : Option RatLit := none
  /-- The largest jump of the speed of a joint from one piece to the next (default 0), when
  accelerations are limited. -/
  speedJump : Option RatLit := none
  deriving FromJson, ToJson

/-- A point with its largest speed. -/
structure RobotSpeedPoint where
  /-- The name. -/
  name : String
  /-- The changes of frame from the base. -/
  moves : List Move
  /-- The coordinates. -/
  point : V3 Rat
  /-- The largest speed. -/
  speed : Rat

/-- A piece: the polynomials of the joints, its time, and how it is halved. -/
structure RobotTimedPiece where
  /-- The polynomial of each joint; the piece goes from 0 to 1. -/
  joints : List (List Rat)
  /-- How long the piece takes. -/
  time : Rat
  /-- The depth of each part. -/
  cuts : List Nat

/-- The parts of a piece. -/
def RobotTimedPiece.parts (p : RobotTimedPiece) : Option (List Part) :=
  pieceParts p.joints (p.cuts.map fun d => (d, []))

/-- Whether a part passes, in a piece that takes the time `T`. -/
def robotSpeedPart (points : List RobotSpeedPoint) (speeds accelerations : List Rat) (T : Rat)
    (t : Part) : Bool :=
  t.slow (points.map fun p => (carry p.moves p.point, p.speed * T)) &&
    t.bounded false (speeds.map (· * T)) && t.bounded true (accelerations.map (· * (T * T)))

/-- Whether a piece passes: it takes some time, its parts fill it, and every part passes. -/
def robotSpeedPiece (points : List RobotSpeedPoint) (speeds accelerations : List Rat)
    (p : RobotTimedPiece) : Bool :=
  decide (0 < p.time) && match p.parts with
    | none => false
    | some l => l.all (robotSpeedPart points speeds accelerations p.time)

/-- Whether the speeds of the joints follow each other from piece to piece, with jumps of at most
`jump`. -/
def robotSmooth (jump : Rat) : List RobotTimedPiece → Bool
  | p :: q :: l => ((p.joints.zip q.joints).all fun e => decide
      ((robotAtOne (diffP e.1) / p.time - (diffP e.2).headD 0 / q.time).abs ≤ jump)) &&
        robotSmooth jump (q :: l)
  | _ => true

/-- A verified `robot-speed` certificate. -/
structure VerifiedRobotSpeed where
  /-- The points. -/
  points : List RobotSpeedPoint
  /-- The largest speed of each joint; empty if not checked. -/
  speeds : List Rat
  /-- The largest acceleration of each joint; empty if not checked. -/
  accelerations : List Rat
  /-- The pieces. -/
  pieces : List RobotTimedPiece
  /-- The largest jump between pieces. -/
  jump : Rat
  /-- The largest jump of a speed between pieces. -/
  speedJump : Rat
  /-- **Proof**: every piece passes. -/
  ok : ((Par.map 1 (robotSpeedPiece points speeds accelerations) pieces).all id) = true
  /-- **Proof**: the pieces follow each other. -/
  joined : robotFollows jump (pieces.map (·.joints)) = true
  /-- **Proof**: so do the speeds, when accelerations are limited. -/
  smooth : (accelerations.isEmpty || robotSmooth speedJump pieces) = true

/-- A bound of the speed of a point over a part of a piece that takes the time `T`. -/
def robotSpeedBound (T : Rat) (t : Part) (p : RobotSpeedPoint) : Rat :=
  let q := t.readings
  let w := t.rates
  ((carry p.moves p.point).speed (fun j => q.getD j still) (fun j => w.getD j stillRate) : Rat) /
    grid / T

/-- Why a piece fails, for the refusal. `start` is the time at which it begins. -/
def robotSpeedMiss (joints : Array String) (unit per : String) (points : List RobotSpeedPoint)
    (speeds accelerations : List Rat) (k : Nat) (start : Rat) (p : RobotTimedPiece) : String :=
  if p.time ≤ 0 then s!"pieces[{k}]: the time must be positive" else
  match p.parts with
  | none => s!"pieces[{k}].cuts: the depths do not fill the piece"
  | some l => match l.find? fun t => !robotSpeedPart points speeds accelerations p.time t with
    | none => s!"pieces[{k}]: not proved"
    | some t =>
      let when_ := s!"pieces[{k}], times {robotTime (start + p.time * (t.m - t.h))} to \
        {robotTime (start + p.time * (t.m + t.h))}{per}"
      let joint := fun (twice : Bool) (limits : List Rat) =>
        (t.joints.zip limits).zipIdx.find? fun e =>
          !(⟨[e.1.1], t.m, t.h, []⟩ : Part).bounded twice [e.1.2]
      match joint false (speeds.map (· * p.time)) with
      | some e => s!"{when_}: joint \"{joints.getD e.2 ""}\" may be faster than its limit"
      | none => match joint true (accelerations.map (· * (p.time * p.time))) with
        | some e => s!"{when_}: joint \"{joints.getD e.2 ""}\" may accelerate more than its limit"
        | none =>
          match points.find? fun x => x.speed < robotSpeedBound p.time t x with
          | some x => s!"{when_}: \"{x.name}\" may move at \
              {showShortUp (robotSpeedBound p.time t x)}{unit}, more than {showShort x.speed}. It \
              may be too fast, or this part may need more cuts"
          | none => s!"{when_}: not proved"

/-- `robotSpeedMiss` of the first piece that fails; `k` is the number of the first piece in the list,
and `start` the time at which it begins. -/
def robotSpeedFirst (joints : Array String) (unit per : String) (points : List RobotSpeedPoint)
    (speeds accelerations : List Rat) (k : Nat) (start : Rat) : List RobotTimedPiece → String
  | [] => "pieces: not proved"
  | p :: l =>
    if robotSpeedPiece points speeds accelerations p then
      robotSpeedFirst joints unit per points speeds accelerations (k + 1) (start + p.time) l
    else robotSpeedMiss joints unit per points speeds accelerations k start p

/-- Limits of the joints: one for each. -/
def robotLimits (what : String) (n : Nat) : Option (Array RatLit) → Except String (List Rat)
  | none => pure []
  | some l => do
    unless l.size == n do throw s!"{what}: give one for each of {n} joints"
    l.toList.mapM (robotRat what)

/-- Validate a raw `robot-speed` certificate. -/
def verifyRobotSpeed (c : RobotSpeedLit) : Except String VerifiedRobotSpeed := do
  unless c.kind = "robot-speed" do throw s!"kind: expected \"robot-speed\", got \"{c.kind}\""
  let n := c.joints.size
  let frames ← robotFrames n c.frames
  let points ← c.points.toList.mapM fun p => do
    let moves ← match p.frame with
      | none => pure []
      | some f => match frames.lookup f with
        | some ms => pure ms
        | none => throw s!"points: no frame is called \"{f}\""
    pure (⟨p.name, moves, ← robotPoint "points" p.at, ← robotRat "points" p.speed⟩ :
      RobotSpeedPoint)
  let speeds ← robotLimits "jointSpeeds" n c.jointSpeeds
  let accelerations ← robotLimits "jointAccelerations" n c.jointAccelerations
  if points.isEmpty && speeds.isEmpty && accelerations.isEmpty then
    throw "points: give a limit to check"
  if c.pieces.isEmpty then throw "pieces: give at least one"
  let pieces ← c.pieces.toList.mapM fun p => do
    unless p.joints.size == n do throw s!"pieces: each needs one polynomial for each of {n} joints"
    pure (⟨← p.joints.toList.mapM fun l => l.toList.mapM (robotRat "pieces"),
      ← robotRat "pieces" p.time, p.cuts.toList⟩ : RobotTimedPiece)
  let jump ← (c.jump.mapM (robotRat "jump")).map (·.getD 0)
  let speedJump ← (c.speedJump.mapM (robotRat "speedJump")).map (·.getD 0)
  if h : ((Par.map 1 (robotSpeedPiece points speeds accelerations) pieces).all id) = true then
    if hj : robotFollows jump (pieces.map (·.joints)) = true then
      if hs : (accelerations.isEmpty || robotSmooth speedJump pieces) = true then
        pure { points, speeds, accelerations, pieces, jump, speedJump
               ok := h, joined := hj, smooth := hs }
      else throw "pieces: the speed of a joint jumps from one piece to the next by more than \
        `speedJump`: no acceleration is large enough for this"
    else throw "pieces: a joint jumps from one piece to the next by more than `jump`"
  else
    let time := " " ++ c.timeUnit.getD "s"
    let unit := (c.unit.map (" " ++ ·)).getD "" ++ "/" ++ c.timeUnit.getD "s"
    throw (robotSpeedFirst c.joints unit time points speeds accelerations 0 0 pieces)

/-- `verifyRobotSpeed` of a certificate's JSON value. -/
def verifyRobotSpeedOfJson (j : Json) : Except String VerifiedRobotSpeed := do
  verifyRobotSpeed (← fromJson? (α := RobotSpeedLit) j)

/-- Parse a JSON string and `verifyRobotSpeed` it. -/
def verifyRobotSpeedJson (s : String) : Except String VerifiedRobotSpeed := do
  let j ← Json.parse s
  verifyRobotSpeedOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ControlRobotSpeed

open Englib.Run Englib.Cert Englib.Robot

/-- Checks `robot-speed` certificates. -/
def checkRobotSpeed : KindCheck := .json fun j => do
  let c ← fromJson? (α := RobotSpeedLit) j
  let V ← verifyRobotSpeed c
  let time := c.timeUnit.getD "s"
  let unit := (c.unit.map (" " ++ ·)).getD "" ++ "/" ++ time
  let total := V.pieces.foldl (fun s p => s + p.time) 0
  let parts := V.pieces.foldl (fun s p => s + p.cuts.length) 0
  let limits := V.points.map (fun p => s!"{p.name} {showShort p.speed}{unit}") ++
    (if V.speeds.isEmpty then [] else ["the speed of every joint"]) ++
    (if V.accelerations.isEmpty then [] else ["the acceleration of every joint"])
  pure ("speed-within-limits",
    s!"  (within the limits at every time of {showShort total} {time}: {", ".intercalate limits}; \
      proved in {parts} parts; ",
    ["the robot follows the path: the speed of the real one can be higher while it catches up"] ++
      (if V.jump = 0 then [] else
        [s!"a joint may jump by at most {showShort V.jump} from one piece to the next"]) ++
      (if V.accelerations.isEmpty || V.speedJump = 0 then [] else
        [s!"the speed of a joint may jump by at most {showShort V.speedJump} between pieces"]))

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "robot-speed", check := checkRobotSpeed }]

end Englib.Cert.Kinds.ControlRobotSpeed
