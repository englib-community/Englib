/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Control.RobotInertia
public import Englib.Cert.Control.RobotSpeed
public import Englib.Control.Robotics.Torque.Defs

/-!
# The torques that a robot needs for a motion (JSON)

A `robot-torque` certificate: the `frames` and the joints of a robot as in `robot-clearance`, its
`links` with mass, centre and inertia as in `robot-inertia`, `gravity`, a motion given as `pieces`
with the `time` that each takes as in `robot-speed`, and the largest torque of each joint.

```json
{ "kind": "robot-torque", "joints": ["shoulder"],
  "frames": [ { "name": "arm", "moves": [ { "hinge": { "axis": "y", "joint": 0 } } ] } ],
  "links": [ { "name": "arm", "frame": "arm", "mass": 2, "centre": ["1/2", 0, 0],
    "inertia": { "xx": "1/100", "yy": "1/6", "zz": "1/6", "xy": 0, "xz": 0, "yz": 0 } } ],
  "gravity": [0, 0, "-981/100"], "torques": [11],
  "pieces": [ { "joints": [[0, 1]], "time": 5, "cuts": [1, 1] } ] }
```

## Main definitions

* `Cert.RobotTorqueLit`, `Cert.VerifiedRobotTorque`, `Cert.verifyRobotTorqueJson`.

## Main statements

In `Englib.Cert.Control.RobotTorque.Meaning`:

* `Cert.VerifiedRobotTorque.torque_le`: **at every time of every piece, the torque that each joint
  needs to move the links against gravity is within its limit**.
* `Cert.RobotMassLink.masses_mass`, `Cert.RobotMassLink.masses_moments`: the masses used for a link
  have its mass, its centre and its inertia.

## Tags

certificate, JSON, robot, torque, inverse dynamics, trajectory
-/

@[expose] public section

open Englib.Run Englib.Robot

namespace Englib.Cert

/-- A link that a frame carries. -/
structure RobotMassLinkLit where
  /-- Its name. -/
  name : String
  /-- The frame that carries it; the base if absent. -/
  frame : Option String := none
  /-- Its mass. -/
  mass : RatLit
  /-- Its centre of mass, in that frame. -/
  centre : Array RatLit
  /-- Its inertia matrix about the centre of mass, along the axes of that frame. -/
  inertia : RobotLinkInertiaLit
  deriving FromJson, ToJson

/-- Raw (untrusted) certificate. -/
structure RobotTorqueLit where
  /-- Must be `"robot-torque"`. -/
  kind : String
  /-- Unit of torque, for the messages (default `N m`). -/
  unit : Option String := none
  /-- Unit of time, for the messages (default `s`). -/
  timeUnit : Option String := none
  /-- The names of the joints. -/
  joints : Array String
  /-- The frames. -/
  frames : Array RobotFrameLit
  /-- The links. -/
  links : Array RobotMassLinkLit
  /-- The acceleration of gravity, along the axes of the base. -/
  gravity : Array RatLit
  /-- The largest torque of each joint (the largest force of a slide). -/
  torques : Array RatLit
  /-- The motion. -/
  pieces : Array RobotTimedPieceLit
  /-- The largest jump of a joint from one piece to the next (default 0). -/
  jump : Option RatLit := none
  /-- The largest jump of the speed of a joint from one piece to the next (default 0). -/
  speedJump : Option RatLit := none
  deriving FromJson, ToJson

/-- A link that a frame carries, with exact numbers. -/
structure RobotMassLink where
  /-- The name. -/
  name : String
  /-- The changes of frame from the base. -/
  moves : List Move
  /-- The mass. -/
  mass : Rat
  /-- The centre of mass. -/
  centre : V3 Rat
  /-- The inertia matrix about the centre of mass. -/
  inertia : Sym3

/-- The masses at points that stand for a link, with the changes of frame. -/
def RobotMassLink.masses (l : RobotMassLink) : List (Rat × List Move × V3 Rat) :=
  (linkMasses l.mass l.centre l.inertia).map fun e => (e.1, l.moves, e.2)

/-- Whether a body can have the mass and the inertia of a link. -/
def RobotMassLink.ok (l : RobotMassLink) : Bool := decide (0 < l.mass) && l.inertia.spread.psd

/-- Whether a piece passes: it takes some time, its parts fill it, and every part passes. -/
def robotTorquePiece (masses : List (Rat × Carried)) (gravity : V3 Rat) (limits : List Rat)
    (p : RobotTimedPiece) : Bool :=
  decide (0 < p.time) && match p.parts with
    | none => false
    | some l => l.all (Part.strong masses gravity limits p.time)

/-- The masses of all links, prepared for the grid. -/
def robotCarried (links : List RobotMassLink) : List (Rat × Carried) :=
  (links.flatMap (·.masses)).map fun c => (c.1, carry c.2.1 c.2.2)

/-- A verified `robot-torque` certificate. -/
structure VerifiedRobotTorque where
  /-- The links. -/
  links : List RobotMassLink
  /-- The acceleration of gravity. -/
  gravity : V3 Rat
  /-- The largest torque of each joint. -/
  limits : List Rat
  /-- The pieces. -/
  pieces : List RobotTimedPiece
  /-- The largest jump between pieces. -/
  jump : Rat
  /-- The largest jump of a speed between pieces. -/
  speedJump : Rat
  /-- **Proof**: a body can have the inertia of each link. -/
  real : links.all RobotMassLink.ok = true
  /-- **Proof**: every piece passes. -/
  ok : (let masses := robotCarried links
    (Par.map 1 (robotTorquePiece masses gravity limits) pieces).all id) = true
  /-- **Proof**: the pieces follow each other. -/
  joined : robotFollows jump (pieces.map (·.joints)) = true
  /-- **Proof**: so do the speeds. -/
  smooth : robotSmooth speedJump pieces = true

/-- A bound of the torque of joint `j` over a part of a piece that takes the time `T`. -/
def robotTorqueOf (masses : List (Rat × Carried)) (gravity : V3 Rat) (T : Rat) (t : Part)
    (j : Nat) : Rat :=
  let q := t.readings
  torqueBound (fun j => q.getD j still) (t.pulls masses gravity T) j / (grid * grid)

/-- Why a piece fails, for the refusal. `start` is the time at which it begins. -/
def robotTorqueMiss (joints : Array String) (unit per : String) (masses : List (Rat × Carried))
    (gravity : V3 Rat) (limits : List Rat) (k : Nat) (start : Rat) (p : RobotTimedPiece) :
    String :=
  if p.time ≤ 0 then s!"pieces[{k}]: the time must be positive" else
  match p.parts with
  | none => s!"pieces[{k}].cuts: the depths do not fill the piece"
  | some l => match l.find? fun t => !t.strong masses gravity limits p.time with
    | none => s!"pieces[{k}]: not proved"
    | some t =>
      let bounds := limits.zipIdx.map fun e => (e, robotTorqueOf masses gravity p.time t e.2)
      match bounds.find? fun e => e.1.1 < e.2 with
      | none => s!"pieces[{k}]: not proved"
      | some ((limit, j), b) =>
        s!"pieces[{k}], times {robotTime (start + p.time * (t.m - t.h))} to \
          {robotTime (start + p.time * (t.m + t.h))}{per}: joint \"{joints.getD j ""}\" may need \
          {showShortUp b}{unit}, more than {showShort limit}. It may be too weak, or this part may \
          need more cuts"

/-- `robotTorqueMiss` of the first piece that fails; `k` is the number of the first piece in the
list, and `start` the time at which it begins. -/
def robotTorqueFirst (joints : Array String) (unit per : String) (masses : List (Rat × Carried))
    (gravity : V3 Rat) (limits : List Rat) (k : Nat) (start : Rat) :
    List RobotTimedPiece → String
  | [] => "pieces: not proved"
  | p :: l =>
    if robotTorquePiece masses gravity limits p then
      robotTorqueFirst joints unit per masses gravity limits (k + 1) (start + p.time) l
    else robotTorqueMiss joints unit per masses gravity limits k start p

/-- Validate a raw `robot-torque` certificate. -/
def verifyRobotTorque (c : RobotTorqueLit) : Except String VerifiedRobotTorque := do
  unless c.kind = "robot-torque" do throw s!"kind: expected \"robot-torque\", got \"{c.kind}\""
  let n := c.joints.size
  if n == 0 then throw "joints: give at least one"
  let frames ← robotFrames n c.frames
  let links ← c.links.toList.mapM fun l => do
    let moves ← match l.frame with
      | none => pure []
      | some f => match frames.lookup f with
        | some ms => pure ms
        | none => throw s!"links: no frame is called \"{f}\""
    let what := s!"links: \"{l.name}\""
    let r := robotRat what
    let i := l.inertia
    pure (⟨l.name, moves, ← r l.mass, ← robotPoint what l.centre,
      ⟨← r i.xx, ← r i.xy, ← r i.xz, ← r i.yy, ← r i.yz, ← r i.zz⟩⟩ : RobotMassLink)
  let gravity ← robotPoint "gravity" c.gravity
  let limits ← robotLimits "torques" n (some c.torques)
  if c.pieces.isEmpty then throw "pieces: give at least one"
  let pieces ← c.pieces.toList.mapM fun p => do
    unless p.joints.size == n do throw s!"pieces: each needs one polynomial for each of {n} joints"
    pure (⟨← p.joints.toList.mapM fun l => l.toList.mapM (robotRat "pieces"),
      ← robotRat "pieces" p.time, p.cuts.toList⟩ : RobotTimedPiece)
  let jump ← (c.jump.mapM (robotRat "jump")).map (·.getD 0)
  let speedJump ← (c.speedJump.mapM (robotRat "speedJump")).map (·.getD 0)
  if hr : links.all RobotMassLink.ok = true then
    if h : (let masses := robotCarried links
        (Par.map 1 (robotTorquePiece masses gravity limits) pieces).all id) = true then
      if hj : robotFollows jump (pieces.map (·.joints)) = true then
        if hs : robotSmooth speedJump pieces = true then
          pure { links, gravity, limits, pieces, jump, speedJump
                 real := hr, ok := h, joined := hj, smooth := hs }
        else throw "pieces: the speed of a joint jumps from one piece to the next by more than \
          `speedJump`: no torque is large enough for this"
      else throw "pieces: a joint jumps from one piece to the next by more than `jump`"
    else
      throw (robotTorqueFirst c.joints (" " ++ c.unit.getD "N m") (" " ++ c.timeUnit.getD "s")
        (robotCarried links) gravity limits 0 0 pieces)
  else throw (((links.find? fun l => !l.ok).map fun l => s!"links: \"{l.name}\": the mass must be \
    positive, and a real body must be able to have this inertia (see `robot-inertia`)").getD
      "links: not proved")

/-- `verifyRobotTorque` of a certificate's JSON value. -/
def verifyRobotTorqueOfJson (j : Json) : Except String VerifiedRobotTorque := do
  verifyRobotTorque (← fromJson? (α := RobotTorqueLit) j)

/-- Parse a JSON string and `verifyRobotTorque` it. -/
def verifyRobotTorqueJson (s : String) : Except String VerifiedRobotTorque := do
  let j ← Json.parse s
  verifyRobotTorqueOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ControlRobotTorque

open Englib.Run Englib.Cert Englib.Robot

/-- Checks `robot-torque` certificates. -/
def checkRobotTorque : KindCheck := .json fun j => do
  let c ← fromJson? (α := RobotTorqueLit) j
  let V ← verifyRobotTorque c
  let time := c.timeUnit.getD "s"
  let total := V.pieces.foldl (fun s p => s + p.time) 0
  let parts := V.pieces.foldl (fun s p => s + p.cuts.length) 0
  let mass := V.links.foldl (fun s l => s + l.mass) 0
  pure ("torque-within-limits",
    s!"  (no joint needs more than its largest torque to move {V.links.length} links, total mass \
      {showShort mass}, at any time of {showShort total} {time}; proved in {parts} parts; ",
    ["the links are rigid, and the masses and inertias are right",
      "friction and the inertia of the motors are not included: the limits must leave room for them",
      "nothing touches the robot, and the load is one of the links"] ++
      (if V.jump = 0 then [] else
        [s!"a joint may jump by at most {showShort V.jump} from one piece to the next"]) ++
      (if V.speedJump = 0 then [] else
        [s!"the speed of a joint may jump by at most {showShort V.speedJump} between pieces"]))

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "robot-torque", check := checkRobotTorque }]

end Englib.Cert.Kinds.ControlRobotTorque
