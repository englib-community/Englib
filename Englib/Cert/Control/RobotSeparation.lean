/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Control.Robotics.Separation.Defs

/-!
# Distance between a robot and a person (JSON)

A `robot-separation` certificate: the `fields` around a robot, from the widest to the nearest, each
with the `distance` at which the robot starts to slow and its `speed` until then; the largest
speed of a person; the reaction time and the deceleration of the robot; the `error` of the measured
distance; and the `clearance` to keep until the robot stands still.

```json
{ "kind": "robot-separation", "unit": "m", "personSpeed": 2, "reaction": "1/10",
  "deceleration": 5, "error": "1/20", "clearance": "1/10",
  "fields": [ { "distance": 2, "speed": "3/2" }, { "distance": "4/5", "speed": "1/2" } ] }
```

## Main definitions

* `Cert.RobotSeparationLit`, `Cert.VerifiedRobotSeparation`, `Cert.verifyRobotSeparationJson`.

## Main statements

In `Englib.Cert.Control.RobotSeparation.Meaning`:

* `Cert.VerifiedRobotSeparation.stops`: **from the nearest field, the robot stands still before the
  person is nearer than the clearance**.
* `Cert.VerifiedRobotSeparation.slows`: **from every other field, the robot has the speed of the next
  one before the person is measured there**.

## Tags

certificate, JSON, robot, person, separation, stopping
-/

@[expose] public section

open Englib.Run Englib.Robot

namespace Englib.Cert

/-- How the robot slows, measured: for one field. -/
structure RobotSlowingLit where
  /-- From the moment the person is that near until the robot is slow enough, reaction included. -/
  time : RatLit
  /-- The farthest that a point of the robot moves in this time. -/
  travel : RatLit
  deriving FromJson, ToJson

/-- A field. -/
structure RobotFieldLit where
  /-- The measured distance at which the robot starts to slow. -/
  distance : RatLit
  /-- The largest speed of any point of the robot until then. -/
  speed : RatLit
  /-- Measured time and travel, instead of `reaction` and `deceleration`. -/
  measured : Option RobotSlowingLit := none
  deriving FromJson, ToJson

/-- Raw (untrusted) certificate. -/
structure RobotSeparationLit where
  /-- Must be `"robot-separation"`. -/
  kind : String
  /-- Unit of length, for the messages. -/
  unit : Option String := none
  /-- The largest speed of a person. -/
  personSpeed : RatLit
  /-- From the moment the person is near until the robot starts to brake. -/
  reaction : Option RatLit := none
  /-- The least deceleration of a point of the robot while it brakes. -/
  deceleration : Option RatLit := none
  /-- The largest error of the measured distance. -/
  error : RatLit
  /-- The distance to keep until the robot stands still. -/
  clearance : RatLit
  /-- The fields, from the widest to the nearest. -/
  fields : Array RobotFieldLit
  deriving FromJson, ToJson

/-- How the robot slows: as measured, or with a reaction time and a deceleration. -/
structure RobotSlowing where
  /-- The reaction time and the deceleration; `none` when measured. -/
  brakes : Option (Rat × Rat)
  /-- The field. -/
  field : Field

/-- Whether the time and the travel of each field are those of its braking, from its speed to
that of the next field. -/
def robotBraking : List RobotSlowing → Bool
  | [] => true
  | s :: l =>
    let next := match l with
      | [] => 0
      | t :: _ => t.field.speed
    decide (0 ≤ next) && decide (next ≤ s.field.speed) && (match s.brakes with
      | none => true
      | some (r, a) => decide (0 ≤ r) && decide (0 < a) &&
          decide (s.field.time = slowTime r a s.field.speed next) &&
          decide (s.field.travel = slowTravel r a s.field.speed next)) && robotBraking l

/-- A verified `robot-separation` certificate. -/
structure VerifiedRobotSeparation where
  /-- The largest speed of a person. -/
  person : Rat
  /-- The largest error of the measured distance. -/
  error : Rat
  /-- The clearance. -/
  clearance : Rat
  /-- The fields. -/
  fields : List RobotSlowing
  /-- **Proof**: there is a field. -/
  some_field : fields ≠ []
  /-- **Proof**: a speed is not negative. -/
  person_nonneg : 0 ≤ person
  /-- **Proof**: time and travel are those of the braking. -/
  braking : robotBraking fields = true
  /-- **Proof**: the fields are wide enough. -/
  ok : fieldsOk person error clearance (fields.map (·.field)) = true

/-- A number of a certificate, with a nonzero denominator. -/
def separationRat (what : String) (q : RatLit) : Except String Rat := do
  if q.den == 0 then throw s!"{what}: zero denominator"
  pure q.toRat

/-- What a field needs, in words, or `none` if it is wide enough. -/
def separationMiss (unit : String) (person error clearance : Rat) (k : Nat) :
    List Field → Option String
  | [] => none
  | f :: l =>
    let (to, what, errors) := match l with
      | [] => (clearance, "the clearance", error)
      | g :: _ => (g.distance, "the next field", 2 * error)
    let need := to + errors + f.loss person
    if need ≤ f.distance then separationMiss unit person error clearance (k + 1) l
    else some s!"fields[{k}]: {showShort f.distance}{unit} is too near for a speed of \
      {showShort f.speed}: the robot needs {showShortUp need}{unit} ({what} {showShort to}, the \
      person moves {showShort (person * f.time)}, the robot {showShort f.travel}, errors \
      {showShort errors})"

/-- Validate a raw `robot-separation` certificate. -/
def verifyRobotSeparation (c : RobotSeparationLit) : Except String VerifiedRobotSeparation := do
  unless c.kind = "robot-separation" do
    throw s!"kind: expected \"robot-separation\", got \"{c.kind}\""
  let person ← separationRat "personSpeed" c.personSpeed
  let error ← separationRat "error" c.error
  let clearance ← separationRat "clearance" c.clearance
  if error < 0 then throw "error: negative"
  if clearance < 0 then throw "clearance: negative"
  let reaction ← c.reaction.mapM (separationRat "reaction")
  let deceleration ← c.deceleration.mapM (separationRat "deceleration")
  if reaction.any (· < 0) then throw "reaction: negative"
  if deceleration.any (· ≤ 0) then throw "deceleration: must be positive"
  let raw ← c.fields.toList.mapM fun f => do
    pure (← separationRat "fields" f.distance, ← separationRat "fields" f.speed,
      ← f.measured.mapM fun m => do
        pure (← separationRat "fields" m.time, ← separationRat "fields" m.travel))
  let nexts := (raw.drop 1).map (·.2.1) ++ [0]
  let fields ← (raw.zip nexts).mapM fun ((distance, speed, measured), next) => do
    if speed < next || speed < 0 then
      throw "fields: give them from the widest to the nearest, with speeds that do not grow"
    match measured, reaction, deceleration with
    | some (time, travel), _, _ => pure (⟨none, ⟨distance, speed, time, travel⟩⟩ : RobotSlowing)
    | none, some r, some a => pure ⟨some (r, a),
        ⟨distance, speed, slowTime r a speed next, slowTravel r a speed next⟩⟩
    | none, _, _ => throw "fields: give `reaction` and `deceleration`, or `measured` in each field"
  if h0 : fields ≠ [] then
    if hp : 0 ≤ person then
      if hb : robotBraking fields = true then
        if h : fieldsOk person error clearance (fields.map (·.field)) = true then
          pure { person, error, clearance, fields
                 some_field := h0, person_nonneg := hp, braking := hb, ok := h }
        else
          let unit := (c.unit.map (" " ++ ·)).getD ""
          throw ((separationMiss unit person error clearance 0 (fields.map (·.field))).getD
            "fields: a time is negative")
      else throw "fields: time and travel do not fit the braking"
    else throw "personSpeed: negative"
  else throw "fields: give at least one"

/-- `verifyRobotSeparation` of a certificate's JSON value. -/
def verifyRobotSeparationOfJson (j : Json) : Except String VerifiedRobotSeparation := do
  verifyRobotSeparation (← fromJson? (α := RobotSeparationLit) j)

/-- Parse a JSON string and `verifyRobotSeparation` it. -/
def verifyRobotSeparationJson (s : String) : Except String VerifiedRobotSeparation := do
  let j ← Json.parse s
  verifyRobotSeparationOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ControlRobotSeparation

open Englib.Run Englib.Cert Englib.Robot

/-- Checks `robot-separation` certificates. -/
def checkRobotSeparation : KindCheck := .json fun j => do
  let c ← fromJson? (α := RobotSeparationLit) j
  let V ← verifyRobotSeparation c
  let unit := (c.unit.map (" " ++ ·)).getD ""
  let measured := V.fields.any (·.brakes.isNone)
  pure ("separation-kept",
    (if V.fields.length = 1 then "  (the robot " else
      s!"  (the robot has slowed down before the person reaches the next of {V.fields.length} \
        fields, and ") ++
      s!"stands still before the person is nearer than {showShort V.clearance}{unit}; ",
    [s!"nobody is faster than {showShort V.person}, every person is detected at the distance of \
        the field, and the robot reacts and brakes as stated in every position and with every load",
      "this is the physics, not the formula of a standard"] ++
      (if measured then ["the measured times and travels are the largest that can happen"] else []))

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "robot-separation", check := checkRobotSeparation }]

end Englib.Cert.Kinds.ControlRobotSeparation
