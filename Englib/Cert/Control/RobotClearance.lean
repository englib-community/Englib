/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Control.Robotics.Motion.Defs
public import Englib.Core.Parallel.Defs
public import Std.Data.HashMap.Basic
public import Std.Data.HashSet.Basic

/-!
# Robot clearance certificates (JSON)

A `robot-clearance` certificate: a tree of `frames` joined by fixed shifts and turns and by joints,
the `bodies` they carry (the convex hull of some `points`, with a `radius` around it), a motion
given as `pieces` (for each joint a polynomial of the time, which runs from 0 to 1 in each piece),
and the `clearance` to keep. Each piece comes with its `cuts`: how the checker halves it, and the
planes between bodies that the checker does not find by itself.

```json
{ "kind": "robot-clearance", "unit": "m", "joints": ["shoulder"],
  "frames": [ { "name": "arm", "moves": [ { "hinge": { "axis": "z", "joint": 0 } } ] } ],
  "bodies": [ { "name": "arm", "frame": "arm", "points": [[0,0,0],[1,0,0]], "radius": "1/20" },
              { "name": "post", "points": [[0,-1,0]], "radius": "1/10" } ],
  "pieces": [ { "joints": [[0, 1]], "cuts": [ { "depth": 0 } ] } ],
  "clearance": "1/10" }
```

## Main definitions

* `Cert.RobotClearanceLit`, `Cert.VerifiedRobotClearance`, `Cert.verifyRobotClearanceJson`.

## Main statements

In `Englib.Cert.Control.RobotClearance.Meaning`:

* `Cert.VerifiedRobotClearance.apart`: **at every time of every piece, every pair of bodies that is
  listed keeps the clearance**.
* `Cert.VerifiedRobotClearance.within`: **every joint stays within its limits at every time**.

## Tags

certificate, JSON, robot, collision, clearance, trajectory
-/

@[expose] public section

open Englib.Run Englib.Robot

namespace Englib.Cert

/-- A fixed turn. -/
structure RobotTurnLit where
  /-- `"x"`, `"y"` or `"z"`. -/
  axis : String
  /-- The angle, in radians. -/
  angle : RatLit
  deriving FromJson, ToJson

/-- A joint of a frame. -/
structure RobotJointLit where
  /-- `"x"`, `"y"` or `"z"`. -/
  axis : String
  /-- The number of the joint. -/
  joint : Nat
  deriving FromJson, ToJson

/-- One change of frame: exactly one of the four. -/
structure RobotMoveLit where
  /-- A fixed shift. -/
  shift : Option (Array RatLit) := none
  /-- A fixed turn. -/
  turn : Option RobotTurnLit := none
  /-- A joint that turns. -/
  hinge : Option RobotJointLit := none
  /-- A joint that slides. -/
  slide : Option RobotJointLit := none
  deriving FromJson, ToJson

/-- A frame. -/
structure RobotFrameLit where
  /-- Its name. -/
  name : String
  /-- The frame that it starts from, one of those before it; the base if absent. -/
  on : Option String := none
  /-- The changes of frame, in order. -/
  moves : Array RobotMoveLit
  deriving FromJson, ToJson

/-- A body. -/
structure RobotBodyLit where
  /-- Its name. -/
  name : String
  /-- The frame that carries it; the base if absent. -/
  frame : Option String := none
  /-- The corners, in that frame. -/
  points : Array (Array RatLit)
  /-- The radius around their hull. -/
  radius : RatLit
  deriving FromJson, ToJson

/-- A plane between two bodies. -/
structure RobotPlaneLit where
  /-- Number of the first body. -/
  a : Nat
  /-- Number of the second body. -/
  b : Nat
  /-- A direction from the second towards the first. -/
  n : Array Int
  deriving FromJson, ToJson

/-- A part of a piece. -/
structure RobotCutLit where
  /-- How often the piece is halved to get this part. -/
  depth : Nat
  /-- The planes that the checker does not find by itself. -/
  planes : Option (Array RobotPlaneLit) := none
  deriving FromJson, ToJson

/-- A piece of the motion. -/
structure RobotPieceLit where
  /-- For each joint, the coefficients of its polynomial, by rising powers. -/
  joints : Array (Array RatLit)
  /-- The parts, in the order of time. -/
  cuts : Array RobotCutLit
  deriving FromJson, ToJson

/-- Raw (untrusted) certificate. -/
structure RobotClearanceLit where
  /-- Must be `"robot-clearance"`. -/
  kind : String
  /-- Unit of length, for the messages. -/
  unit : Option String := none
  /-- The names of the joints. -/
  joints : Array String
  /-- The frames. -/
  frames : Array RobotFrameLit
  /-- The bodies. -/
  bodies : Array RobotBodyLit
  /-- The pairs of bodies that are not checked. -/
  mayTouch : Option (Array (Array String)) := none
  /-- The motion. -/
  pieces : Array RobotPieceLit
  /-- The distance to keep. -/
  clearance : RatLit
  /-- The least and the greatest value of each joint. -/
  limits : Option (Array (Array RatLit)) := none
  /-- The largest jump of a joint from one piece to the next (default 0). -/
  jump : Option RatLit := none
  /-- How far each joint can be from its path at any time (default 0). -/
  jointErrors : Option (Array RatLit) := none
  deriving FromJson, ToJson

/-- A number of a certificate, with a nonzero denominator. -/
def robotRat (what : String) (q : RatLit) : Except String Rat := do
  if q.den == 0 then throw s!"{what}: zero denominator"
  pure q.toRat

/-- Three coordinates. -/
def robotPoint (what : String) (p : Array RatLit) : Except String (V3 Rat) := do
  unless p.size == 3 do throw s!"{what}: a point needs three coordinates"
  pure ⟨← robotRat what (p.getD 0 default), ← robotRat what (p.getD 1 default),
    ← robotRat what (p.getD 2 default)⟩

/-- An axis by its name. -/
def robotAxis (what : String) : String → Except String Axis
  | "x" => pure .x
  | "y" => pure .y
  | "z" => pure .z
  | a => throw s!"{what}: axis \"{a}\"; use \"x\", \"y\" or \"z\""

/-- A change of frame of a certificate, for `n` joints. -/
def robotMove (what : String) (n : Nat) (m : RobotMoveLit) : Except String Move := do
  let joint := fun (j : RobotJointLit) => do
    unless j.joint < n do throw s!"{what}: joint {j.joint}, but there are only {n} (from 0)"
    pure (← robotAxis what j.axis, j.joint)
  match m.shift, m.turn, m.hinge, m.slide with
  | some v, none, none, none => .shift <$> robotPoint what v
  | none, some t, none, none =>
    pure (.turn (← robotAxis what t.axis) (← robotRat what t.angle))
  | none, none, some j, none => let (a, j) ← joint j; pure (.hinge a j)
  | none, none, none, some j => let (a, j) ← joint j; pure (.slide a j)
  | _, _, _, _ => throw s!"{what}: a move is exactly one of shift, turn, hinge and slide"

/-- The frames with their moves from the base. -/
def robotFrames (n : Nat) (fs : Array RobotFrameLit) :
    Except String (List (String × List Move)) := do
  let mut done : List (String × List Move) := []
  for f in fs do
    if (done.lookup f.name).isSome then throw s!"frames: two are called \"{f.name}\""
    let start ← match f.on with
      | none => pure []
      | some g => match done.lookup g with
        | some ms => pure ms
        | none => throw s!"frames: \"{f.name}\" starts from \"{g}\", which is not before it"
    let ms ← f.moves.toList.mapM (robotMove s!"frames: \"{f.name}\"" n)
    done := (f.name, start ++ ms) :: done
  pure done

/-- A body of a certificate. -/
def robotBody (frames : List (String × List Move)) (b : RobotBodyLit) : Except String Body := do
  let what := s!"bodies: \"{b.name}\""
  let moves ← match b.frame with
    | none => pure []
    | some f => match frames.lookup f with
      | some ms => pure ms
      | none => throw s!"{what}: no frame is called \"{f}\""
  if b.points.isEmpty then throw s!"{what}: give at least one point"
  let radius ← robotRat what b.radius
  if radius < 0 then throw s!"{what}: negative radius"
  pure { name := b.name, moves, points := ← b.points.toList.mapM (robotPoint what), radius }

/-- The gap between two hulls that keeps the clearance, in grid units, rounded up. -/
def robotGap (clearance : Rat) (a b : Body) : Int :=
  ((a.radius + b.radius + clearance) * grid).ceil

/-- Whether a pair needs a check: one of the two moves, they are not carried by the same frame, and
the pair is not listed in `mayTouch`. -/
def robotNeedsCheck (free : List (String × String)) (a b : Body) : Bool :=
  (a.moving || b.moving) && a.moves != b.moves &&
    !(free.contains (a.name, b.name) || free.contains (b.name, a.name))

/-- The pairs to check. -/
def robotPairs (clearance : Rat) (free : List (String × String)) (bodies : List Body) :
    List Pair :=
  bodies.zipIdx.flatMap fun (a, i) => (bodies.zipIdx.drop (i + 1)).filterMap fun (b, j) =>
    if robotNeedsCheck free a b then some ⟨i, j, robotGap clearance a b⟩ else none

/-- A piece of a certificate: its polynomials, and its cuts with planes by number of pair. -/
def robotPiece (n : Nat) (number : Std.HashMap (Nat × Nat) Nat) (p : RobotPieceLit) :
    Except String (List (List Rat) × Cuts) := do
  unless p.joints.size == n do throw s!"pieces: each needs one polynomial for each of {n} joints"
  let joints ← p.joints.toList.mapM fun c => c.toList.mapM (robotRat "pieces")
  let cuts ← p.cuts.toList.mapM fun c => do
    let planes ← (c.planes.getD #[]).toList.mapM fun (l : RobotPlaneLit) => do
      unless l.n.size == 3 do throw "planes: a direction needs three numbers"
      let v : V3 Int := ⟨l.n.getD 0 0, l.n.getD 1 0, l.n.getD 2 0⟩
      match number[(l.a, l.b)]?, number[(l.b, l.a)]? with
      | some k, _ => pure (k, v)
      | _, some k => pure (k, ⟨-v.x, -v.y, -v.z⟩)
      | _, _ => throw s!"planes: bodies {l.a} and {l.b} are not a pair to check"
    pure (c.depth, planes)
  pure (joints, cuts)

/-- The value of a polynomial at 1. -/
def robotAtOne (p : List Rat) : Rat := p.foldr (· + ·) 0

/-- Whether the pieces follow each other, with jumps of at most `jump`. -/
def robotFollows (jump : Rat) : List (List (List Rat)) → Bool
  | p :: q :: l => ((p.zip q).all fun e => decide ((robotAtOne e.1 - e.2.headD 0).abs ≤ jump)) &&
      robotFollows jump (q :: l)
  | _ => true

/-- Whether a piece passes: its cuts fit, and every part is clear and within the limits. -/
def robotPieceOk (bodies : List Ready) (pairs : List Pair) (limits : List (Rat × Rat))
    (errors : List Rat) (p : List (List Rat) × Cuts) : Bool :=
  match pieceParts p.1 p.2 with
  | none => false
  | some l => decide (errors.length ≤ p.1.length) &&
      l.all fun t => t.within limits && t.clear bodies pairs errors

/-- A verified `robot-clearance` certificate. -/
structure VerifiedRobotClearance where
  /-- The bodies. -/
  bodies : List Body
  /-- The clearance. -/
  clearance : Rat
  /-- The pairs that may touch, by name. -/
  free : List (String × String)
  /-- The limits of the joints. -/
  limits : List (Rat × Rat)
  /-- The pieces: a polynomial per joint, and how each piece was halved. -/
  pieces : List (List (List Rat) × Cuts)
  /-- The largest jump between pieces. -/
  jump : Rat
  /-- How far each joint can be from its path. -/
  errors : List Rat
  /-- **Proof**: every piece passes. -/
  ok : ((Par.map 1 (robotPieceOk (bodies.map Body.prepare)
    (robotPairs clearance free bodies) limits errors) pieces).all id) = true
  /-- **Proof**: the pieces follow each other. -/
  joined : robotFollows jump (pieces.map (·.1)) = true

/-- A short decimal number, for the messages. -/
def robotTime (q : Rat) : String :=
  let n := (q * 1000).floor.toNat
  let d := toString (n % 1000)
  s!"{n / 1000}.{"".pushn '0' (3 - d.length)}{d}"

/-- Why a piece fails, for the refusal. -/
def robotMiss (names : List String) (joints : Array String) (bodies : List Body)
    (pairs : List Pair) (limits : List (Rat × Rat)) (errors : List Rat) (k : Nat)
    (p : List (List Rat) × Cuts) : String :=
  match pieceParts p.1 p.2 with
  | none => s!"pieces[{k}].cuts: the depths do not fill the piece"
  | some l =>
    let ready := bodies.map Body.prepare
    match l.find? fun t => !(t.within limits && t.clear ready pairs errors) with
    | none => s!"pieces[{k}]: not proved"
    | some t =>
      let when_ := s!"pieces[{k}], times {robotTime (t.m - t.h)} to {robotTime (t.m + t.h)}"
      match (t.joints.zip limits).zipIdx.find? fun e =>
          !({ t with joints := [e.1.1] } : Part).within [e.1.2] with
      | some e => s!"{when_}: joint \"{joints.getD e.2 ""}\" may leave its limits"
      | none =>
        let alone := fun (k : Nat) => t.planes.filterMap fun q => if q.1 = k then some (0, q.2)
          else none
        match pairs.zipIdx.find? fun e =>
            !(⟨t.joints, t.m, t.h, alone e.2⟩ : Part).clear ready [e.1] errors with
        | some e => s!"{when_}: no plane keeps \"{names.getD e.1.a ""}\" and \
            \"{names.getD e.1.b ""}\" apart by the clearance. They may be too near, or this part \
            of the motion may need more cuts"
        | none => s!"{when_}: not proved"

/-- Validate a raw `robot-clearance` certificate. -/
def verifyRobotClearance (c : RobotClearanceLit) : Except String VerifiedRobotClearance := do
  unless c.kind = "robot-clearance" do
    throw s!"kind: expected \"robot-clearance\", got \"{c.kind}\""
  let n := c.joints.size
  let frames ← robotFrames n c.frames
  let bodies ← c.bodies.toList.mapM (robotBody frames)
  let names := bodies.map (·.name)
  let set : Std.HashSet String := .ofList names
  unless set.size == names.length do throw "bodies: two have the same name"
  let clearance ← robotRat "clearance" c.clearance
  if clearance < 0 then throw "clearance: negative"
  let free ← (c.mayTouch.getD #[]).toList.mapM fun p => do
    unless p.size == 2 && p.all set.contains do throw "mayTouch: give the names of two bodies"
    pure (p.getD 0 "", p.getD 1 "")
  let limits ← match c.limits with
    | none => pure []
    | some l => do
      unless l.size == n do throw "limits: give two values for each joint"
      l.toList.mapM fun p => do
        unless p.size == 2 do throw "limits: give two values for each joint"
        pure (← robotRat "limits" (p.getD 0 default), ← robotRat "limits" (p.getD 1 default))
  let pairs := robotPairs clearance free bodies
  if pairs.isEmpty then throw "bodies: no pair to check"
  let number : Std.HashMap (Nat × Nat) Nat :=
    .ofList (pairs.zipIdx.map fun e => ((e.1.a, e.1.b), e.2))
  if c.pieces.isEmpty then throw "pieces: give at least one"
  let pieces ← c.pieces.toList.mapM (robotPiece n number)
  let jump ← (c.jump.mapM (robotRat "jump")).map (·.getD 0)
  let errors ← match c.jointErrors with
    | none => pure []
    | some l => do
      unless l.size == n do throw s!"jointErrors: give one for each of {n} joints"
      l.toList.mapM (robotRat "jointErrors")
  if errors.any (· < 0) then throw "jointErrors: negative"
  let ready := bodies.map Body.prepare
  if h : ((Par.map 1 (robotPieceOk ready pairs limits errors) pieces).all id) = true then
    if hj : robotFollows jump (pieces.map (·.1)) = true then
      pure { bodies, clearance, free, limits, pieces, jump, errors
             ok := h, joined := hj }
    else throw "pieces: a joint jumps from one piece to the next by more than `jump`"
  else
    match pieces.zipIdx.find? fun e => !robotPieceOk ready pairs limits errors e.1 with
    | some e => throw (robotMiss names c.joints bodies pairs limits errors e.2 e.1)
    | none => throw "pieces: not proved"

/-- `verifyRobotClearance` of a certificate's JSON value. -/
def verifyRobotClearanceOfJson (j : Json) : Except String VerifiedRobotClearance := do
  verifyRobotClearance (← fromJson? (α := RobotClearanceLit) j)

/-- Parse a JSON string and `verifyRobotClearance` it. -/
def verifyRobotClearanceJson (s : String) : Except String VerifiedRobotClearance := do
  let j ← Json.parse s
  verifyRobotClearanceOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ControlRobotClearance

open Englib.Run Englib.Cert Englib.Robot

/-- Checks `robot-clearance` certificates. -/
def checkRobotClearance : KindCheck := .json fun j => do
  let c ← fromJson? (α := RobotClearanceLit) j
  let V ← verifyRobotClearance c
  let unit := (c.unit.map (" " ++ ·)).getD ""
  let pairs := (robotPairs V.clearance V.free V.bodies).length
  let parts := V.pieces.foldl (fun s p => s + p.2.length) 0
  pure ("motion-clear",
    s!"  ({pairs} pairs of bodies stay at least {showShort V.clearance}{unit} apart at every time \
      of {V.pieces.length} pieces, proved in {parts} parts; ",
    ["the bodies hold the real parts",
      if V.errors.any (· ≠ 0) then "at every time, each joint is as near to its path as \
        `jointErrors` says: this covers delays too"
      else "every joint follows its path exactly and on time: how far it can be from it belongs in \
        `jointErrors`"] ++
      (if V.free.isEmpty then [] else
        [s!"{V.free.length} pairs that may touch are not checked: {", ".intercalate
          (V.free.map fun p => s!"{p.1}/{p.2}")}"]) ++
      (if V.jump = 0 then [] else
        [s!"a joint may jump by at most {showShort V.jump} from one piece to the next"]))

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "robot-clearance", check := checkRobotClearance }]

end Englib.Cert.Kinds.ControlRobotClearance
