/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Control.RobotClearance
public import Englib.Control.Robotics.Pose.Defs

/-!
# Accuracy of a robot (JSON)

A `robot-pose` certificate: the `frames` and the joints of a robot as in `robot-clearance`, the
largest error of each joint (`errors`), some `points` of the tool, and `poses`: the value of each
joint and where each point should be (`targets`), within `tolerance`.

```json
{ "kind": "robot-pose", "unit": "mm", "joints": ["shoulder", "length"],
  "errors": ["1/10000", "1/20"],
  "frames": [ { "name": "arm", "moves": [ { "hinge": { "axis": "z", "joint": 0 } },
                                          { "slide": { "axis": "x", "joint": 1 } } ] } ],
  "points": [ { "name": "tip", "frame": "arm", "at": [500, 0, 0] } ],
  "poses": [ { "joints": [0, 0], "targets": [[500, 0, 0]] } ],
  "tolerance": "1/5" }
```

## Main definitions

* `Cert.RobotPoseLit`, `Cert.VerifiedRobotPose`, `Cert.verifyRobotPoseJson`.

## Main statements

In `Englib.Cert.Control.RobotPose.Meaning`:

* `Cert.VerifiedRobotPose.near`: **in every pose, for every combination of the errors, every point
  is within the tolerance of its target**.

## Tags

certificate, JSON, robot, accuracy, tolerance, calibration
-/

@[expose] public section

open Englib.Run Englib.Robot

namespace Englib.Cert

/-- A point of the tool. -/
structure RobotPointLit where
  /-- Its name. -/
  name : String
  /-- The frame that carries it; the base if absent. -/
  frame : Option String := none
  /-- Its coordinates in that frame. -/
  «at» : Array RatLit
  deriving FromJson, ToJson

/-- A pose. -/
structure RobotPoseItemLit where
  /-- The value of each joint. -/
  joints : Array RatLit
  /-- Where each point should be. -/
  targets : Array (Array RatLit)
  deriving FromJson, ToJson

/-- Raw (untrusted) certificate. -/
structure RobotPoseLit where
  /-- Must be `"robot-pose"`. -/
  kind : String
  /-- Unit of length, for the messages. -/
  unit : Option String := none
  /-- The names of the joints. -/
  joints : Array String
  /-- The largest error of each joint. -/
  errors : Array RatLit
  /-- The frames. -/
  frames : Array RobotFrameLit
  /-- The points. -/
  points : Array RobotPointLit
  /-- The poses. -/
  poses : Array RobotPoseItemLit
  /-- The largest distance allowed between a point and its target. -/
  tolerance : RatLit
  deriving FromJson, ToJson

/-- A point: its name, its frame and its coordinates. -/
structure RobotPoint where
  /-- The name. -/
  name : String
  /-- The changes of frame from the base. -/
  moves : List Move
  /-- The coordinates. -/
  point : V3 Rat

/-- The points of a pose with their targets. -/
def robotAims (points : List RobotPoint) (targets : List (V3 Rat)) : List Aim :=
  points.zipWith (fun p t => ⟨p.moves, p.point, t⟩) targets

/-- Whether a pose passes: one value per joint, one target per point, all within the tolerance. -/
def robotPoseOk (points : List RobotPoint) (errors : List Rat) (tolerance : Rat)
    (p : List Rat × List (V3 Rat)) : Bool :=
  decide (p.1.length = errors.length) && decide (p.2.length = points.length) &&
    let r := readAll p.1 errors
    (robotAims points p.2).all fun a => a.ok r tolerance

/-- A verified `robot-pose` certificate. -/
structure VerifiedRobotPose where
  /-- The points. -/
  points : List RobotPoint
  /-- The errors. -/
  errors : List Rat
  /-- The tolerance. -/
  tolerance : Rat
  /-- The poses: the values of the joints, and the targets. -/
  poses : List (List Rat × List (V3 Rat))
  /-- **Proof**: every pose passes. -/
  ok : ((Par.map 1 (robotPoseOk points errors tolerance) poses).all id) = true

/-- A length in grid units as a fraction. -/
def offGrid (n : Int) : Rat := (n : Rat) / grid

/-- The worst point of some poses: its name, how far it can be, and what the errors of each joint
add to it, the largest first. -/
def robotWorst (joints : Array String) (points : List RobotPoint) (errors : List Rat)
    (poses : List (List Rat × List (V3 Rat))) : Option (String × Rat × List (String × Rat)) :=
  let all := poses.flatMap fun p =>
    let r := readAll p.1 errors
    (points.zip (robotAims points p.2)).map fun e => (e.1.name, p.1, e.2, e.2.reach r)
  let worst := all.foldl (fun m e => match m with
    | none => some e
    | some w => if w.2.2.2 < e.2.2.2 then some e else m) none
  worst.map fun (name, values, aim, d) =>
    let shares := joints.toList.zipIdx.map fun (n, j) =>
      (n, offGrid (d - aim.reach (readAll values (errors.set j 0))))
    (name, offGrid d, shares.mergeSort fun x y => decide (y.2 ≤ x.2))

/-- Three significant digits, rounded up, for the messages. -/
def shortLength (q : Rat) : String :=
  if q ≤ 0 then "0" else
  let digits := (List.range 7).find? fun k => 100 ≤ q * 10 ^ k
  let k := digits.getD 6
  let n := (q * 10 ^ k).ceil.toNat
  let d := toString (n % 10 ^ k)
  if k = 0 then toString n else
    s!"{n / 10 ^ k}.{"".pushn '0' (k - d.length)}{d}"

/-- How many joints are named in a message. -/
def namedShares : Nat := 3

/-- The largest shares, in words. -/
def robotShares (unit : String) (l : List (String × Rat)) : String :=
  ", ".intercalate ((l.take namedShares).map fun e => s!"{e.1} {shortLength e.2}{unit}")

/-- Validate a raw `robot-pose` certificate. -/
def verifyRobotPose (c : RobotPoseLit) : Except String VerifiedRobotPose := do
  unless c.kind = "robot-pose" do throw s!"kind: expected \"robot-pose\", got \"{c.kind}\""
  let n := c.joints.size
  let frames ← robotFrames n c.frames
  let errors ← c.errors.toList.mapM (robotRat "errors")
  unless errors.length = n do throw s!"errors: give one for each of {n} joints"
  if errors.any (· < 0) then throw "errors: negative"
  let tolerance ← robotRat "tolerance" c.tolerance
  if c.points.isEmpty then throw "points: give at least one"
  let points ← c.points.toList.mapM fun p => do
    let moves ← match p.frame with
      | none => pure []
      | some f => match frames.lookup f with
        | some ms => pure ms
        | none => throw s!"points: no frame is called \"{f}\""
    pure (⟨p.name, moves, ← robotPoint "points" p.at⟩ : RobotPoint)
  if c.poses.isEmpty then throw "poses: give at least one"
  let poses ← c.poses.toList.mapM fun p => do
    unless p.joints.size = n do throw s!"poses: each needs a value for each of {n} joints"
    unless p.targets.size = points.length do throw "poses: each needs one target for each point"
    pure (← p.joints.toList.mapM (robotRat "poses"), ← p.targets.toList.mapM (robotPoint "poses"))
  if h : ((Par.map 1 (robotPoseOk points errors tolerance) poses).all id) = true then
    pure { points, errors, tolerance, poses, ok := h }
  else
    let unit := (c.unit.map (" " ++ ·)).getD ""
    match poses.zipIdx.find? fun e => !robotPoseOk points errors tolerance e.1 with
    | none => throw "poses: not proved"
    | some (p, k) => match robotWorst c.joints points errors [p] with
      | none => throw s!"poses[{k}]: not proved"
      | some (name, d, l) => throw s!"poses[{k}]: \"{name}\" may be {shortLength d}{unit} from \
          its target, more than {showShort tolerance}{unit}. Largest shares: {robotShares unit l}"

/-- `verifyRobotPose` of a certificate's JSON value. -/
def verifyRobotPoseOfJson (j : Json) : Except String VerifiedRobotPose := do
  verifyRobotPose (← fromJson? (α := RobotPoseLit) j)

/-- Parse a JSON string and `verifyRobotPose` it. -/
def verifyRobotPoseJson (s : String) : Except String VerifiedRobotPose := do
  let j ← Json.parse s
  verifyRobotPoseOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ControlRobotPose

open Englib.Run Englib.Cert Englib.Robot

/-- Checks `robot-pose` certificates. -/
def checkRobotPose : KindCheck := .json fun j => do
  let c ← fromJson? (α := RobotPoseLit) j
  let V ← verifyRobotPose c
  let unit := (c.unit.map (" " ++ ·)).getD ""
  let worst := robotWorst c.joints V.points V.errors V.poses
  let detail := match worst with
    | none => ""
    | some (name, d, l) =>
      s!"worst: {name}, at most {shortLength d}{unit}, with {robotShares unit l}; "
  pure ("pose-within-tolerance",
    s!"  ({V.points.length} points in {V.poses.length} poses stay within \
      {showShort V.tolerance}{unit} of their targets for every combination of the errors; {detail}",
    ["no joint or length has an error larger than stated, and bending, play and heat are in them"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "robot-pose", check := checkRobotPose }]

end Englib.Cert.Kinds.ControlRobotPose
