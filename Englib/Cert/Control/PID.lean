/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Control.PID.Defs

/-!
# Controller certificates (JSON)

A `pid` certificate claims that a controller with three actions keeps a mass with damper and spring
stable.

```json
{ "kind": "pid", "massLow": {}, "massHigh": {}, "damping": {}, "stiffness": {}, "kp": {},
  "ki": {}, "kd": {} }
```

## Main definitions

* `Cert.PIDLit`, `Cert.VerifiedPID`, `Cert.verifyPIDJson`.

## Main statements

* `Cert.VerifiedPID.stable` (in `Englib.Cert.Control.PID.Meaning`): what is proved.

## Implementation notes

No delay, no limit of the actuator, no noise.

## Tags

certificate, JSON, PID
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure PIDLit where
  /-- Must be `"pid"`. -/
  kind : String
  /-- Smallest mass. -/
  massLow : RatLit
  /-- Largest mass. -/
  massHigh : RatLit
  /-- Smallest damping of the plant. -/
  damping : RatLit
  /-- Smallest stiffness of the plant. -/
  stiffness : RatLit
  /-- Gain on the error. -/
  kp : RatLit
  /-- Gain on the sum of the error. -/
  ki : RatLit
  /-- Gain on the rate of the error. -/
  kd : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified pid certificate. -/
structure VerifiedPID where
  /-- The data. -/
  data : PID.Loop
  /-- **Proof** of the check. -/
  ok : data.Check

/-- Validate a raw `pid` certificate. -/
def verifyPID (c : PIDLit) : Except String VerifiedPID := do
  unless c.kind = "pid" do throw s!"kind: expected \"pid\", got \"{c.kind}\""
  checkVector "data" #[c.massLow, c.massHigh, c.damping, c.stiffness, c.kp, c.ki, c.kd] 7
  let p : PID.Loop := ⟨c.massLow.toRat, c.massHigh.toRat, c.damping.toRat, c.stiffness.toRat,
    c.kp.toRat, c.ki.toRat, c.kd.toRat⟩
  if h : p.Check then pure ⟨p, h⟩
  else
    unless decide (0 < p.massLow ∧ p.massLow ≤ p.massHigh) do throw "mass: not a positive range"
    if p.damping + p.kd ≤ 0 then throw "the total damping is not positive"
    if p.stiffness + p.kp ≤ 0 then throw "the total stiffness is not positive"
    if p.ki ≤ 0 then throw "ki is not positive: the error may stay"
    throw "the loop may be unstable: ki is too large"

/-- `verifyPID` of a certificate's JSON value. -/
def verifyPIDOfJson (j : Json) : Except String VerifiedPID := do
  let c ← fromJson? (α := PIDLit) j
  verifyPID c

/-- Parse a JSON string and `verifyPID` it. -/
def verifyPIDJson (s : String) : Except String VerifiedPID := do
  let j ← Json.parse s
  verifyPIDOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ControlPID

open Englib.Run Englib.Cert

/-- Checks `pid` certificates. -/
def checkPid : KindCheck := .custom fun kind contents report => do
  match verifyPIDJson contents with
  | .ok V =>
    let evidence :=
      ["model of the plant", "delays, limits and noise"]
    report true [("kind", kind), ("verdict", "stable"),
      ("evidenceNeeded", toJson evidence)]
      (s!"  (mass from {V.data.massLow} to {V.data.massHigh}; " ++
        s!"evidence still needed: {evidence})")
  | .error e =>
    report false [("kind", kind), ("error", e)] s!": {e}"

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "pid", check := checkPid }]

end Englib.Cert.Kinds.ControlPID
