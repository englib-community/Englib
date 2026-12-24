/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Automotive.Braking.Defs

/-!
# Braking certificates (JSON)

A `braking` certificate claims that a car stops within a free distance.

```json
{ "kind": "braking", "speed": {}, "reaction": {}, "slowing": {}, "distance": {} }
```

## Main definitions

* `Cert.BrakingLit`, `Cert.VerifiedBraking`, `Cert.verifyBrakingJson`.

## Main statements

* `Cert.VerifiedBraking.stops` (in `Englib.Cert.Automotive.Braking.Meaning`): what is proved.

## Implementation notes

Straight, flat road; the same grip all along.

## Tags

certificate, JSON, braking
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure BrakingLit where
  /-- Must be `"braking"`. -/
  kind : String
  /-- Largest speed. -/
  speed : RatLit
  /-- Longest reaction time. -/
  reaction : RatLit
  /-- Smallest slowing down. -/
  slowing : RatLit
  /-- Free distance. -/
  distance : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified braking certificate. -/
structure VerifiedBraking where
  /-- The data. -/
  data : Braking.Design
  /-- **Proof** of the check. -/
  ok : data.Check

/-- The stopping distance of the design with speed, reaction time and slowing given as `xs`,
and the inputs by name, for advice (`adviseOk`, `adviseFail`). -/
def brakingModel (p : Braking.Design) :
    (Array Rat → Rat) × Array (String × Rat) :=
  (fun xs => (⟨xs.getD 0 0, xs.getD 1 0, xs.getD 2 0, p.distance⟩ : Braking.Design).stopping,
    #[("speed", p.speed), ("reaction time", p.reaction), ("slowing", p.slowing)])

/-- Validate a raw `braking` certificate. -/
def verifyBraking (c : BrakingLit) : Except String VerifiedBraking := do
  unless c.kind = "braking" do throw s!"kind: expected \"braking\", got \"{c.kind}\""
  checkVector "data" #[c.speed, c.reaction, c.slowing, c.distance] 4
  let p : Braking.Design :=
    ⟨c.speed.toRat, c.reaction.toRat, c.slowing.toRat, c.distance.toRat⟩
  if h : p.Check then pure ⟨p, h⟩
  else
    unless decide (0 ≤ p.speed ∧ 0 ≤ p.reaction ∧ 0 < p.slowing) do
      throw "data: a value has the wrong sign"
    let (f, xs) := brakingModel p
    throw s!"the car needs {showShort p.stopping} to stop, more than {showShort p.distance}\
      {beyondText p.stopping p.distance}.{adviseFail f xs p.distance true}"

/-- `verifyBraking` of a certificate's JSON value. -/
def verifyBrakingOfJson (j : Json) : Except String VerifiedBraking := do
  let c ← fromJson? (α := BrakingLit) j
  verifyBraking c

/-- Parse a JSON string and `verifyBraking` it. -/
def verifyBrakingJson (s : String) : Except String VerifiedBraking := do
  let j ← Json.parse s
  verifyBrakingOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.AutomotiveBraking

open Englib.Run Englib.Cert

/-- Checks `braking` certificates. -/
def checkBraking : KindCheck := .custom fun kind contents report => do
  match verifyBrakingJson contents with
  | .ok V =>
    let evidence := ["grip, reaction time and speed"]
    report true [("kind", kind), ("verdict", "stops"), ("evidenceNeeded", toJson evidence)]
      (s!"  (stops within {showShort V.data.distance}; \
        {(fun (f, xs) => adviseOk f xs V.data.distance true "stopping distance")
          (brakingModel V.data)}; " ++
        s!"evidence still needed: {evidence})")
  | .error e =>
    report false [("kind", kind), ("error", e)] s!": {e}"

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "braking", check := checkBraking }]

end Englib.Cert.Kinds.AutomotiveBraking
