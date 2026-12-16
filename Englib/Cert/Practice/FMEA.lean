/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Std.Data.HashMap.Basic
public import Englib.Cert.Basic
public import Englib.Practice.FMEA

/-!
# FMEA certificates (JSON)

An `fmea` certificate claims that a table of failure modes is complete and follows its own
rules: every part has a mode, ratings are on the scale, and every mode at or above the action
levels has an action that brings its risk below the level.

```json
{ "kind": "fmea", "method": "the method or standard followed",
  "scale": 10, "severityLevel": 9, "rpnLevel": 100,
  "parts": ["pump", "valve"],
  "modes": [ { "part": "pump", "mode": "stops", "effect": "no cooling",
               "severity": 9, "occurrence": 3, "detection": 4,
               "action": "a second pump", "after": { "severity": 9, "occurrence": 1,
               "detection": 4 } } ] }
```

## Main definitions

* `Cert.FmeaLit`, `Cert.VerifiedFmea`, `Cert.verifyFmeaJson`.

## Main statements

* `Cert.VerifiedFmea.every_part`, `Cert.VerifiedFmea.actions`, `Cert.VerifiedFmea.after`.

## Tags

certificate, JSON, FMEA, failure mode, risk priority number
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Ratings (raw). -/
structure RatingsLit where
  /-- How bad the effect is. -/
  severity : Nat
  /-- How likely the failure is. -/
  occurrence : Nat
  /-- How hard it is to detect in time. -/
  detection : Nat
  deriving FromJson, ToJson, Repr, Inhabited

/-- One failure mode (raw). -/
structure ModeLit where
  /-- The part that fails. -/
  part : String
  /-- How it fails. -/
  mode : String
  /-- What happens then. -/
  effect : String
  /-- How bad the effect is. -/
  severity : Nat
  /-- How likely the failure is. -/
  occurrence : Nat
  /-- How hard it is to detect in time. -/
  detection : Nat
  /-- The action taken, if any. -/
  action : Option String := none
  /-- The ratings expected after the action, if given. -/
  after : Option RatingsLit := none
  deriving FromJson, ToJson, Repr, Inhabited

/-- Raw (untrusted) certificate. -/
structure FmeaLit where
  /-- Must be `"fmea"`. -/
  kind : String
  /-- The method or standard followed (for the report). -/
  method : Option String := none
  /-- The top of the rating scale. -/
  scale : Nat
  /-- A severity at or above this needs an action. -/
  severityLevel : Nat
  /-- A risk priority number at or above this needs an action. -/
  rpnLevel : Nat
  /-- The parts. -/
  parts : Array String
  /-- The failure modes. -/
  modes : Array ModeLit
  deriving FromJson, ToJson, Repr

/-- A verified FMEA certificate. -/
structure VerifiedFmea where
  /-- Number of parts. -/
  n : ℕ
  /-- Number of modes. -/
  m : ℕ
  /-- The table. -/
  data : FMEA.Table n m
  /-- **Proof** of the check. -/
  ok : data.Check
  /-- The modes, for the report. -/
  modes : Array ModeLit

/-- **Every part has at least one failure mode.** -/
theorem VerifiedFmea.every_part (V : VerifiedFmea) (p : Fin V.n) : ∃ k, V.data.part k = p :=
  FMEA.Table.every_part V.ok p

/-- **Every mode at or above the levels has an action.** -/
theorem VerifiedFmea.actions (V : VerifiedFmea) {k : Fin V.m}
    (h : V.data.NeedsAction (V.data.ratings k)) : V.data.action k = true :=
  FMEA.Table.action_of_needs V.ok h

/-- **The risk priority number expected after an action is below its level.** -/
theorem VerifiedFmea.after (V : VerifiedFmea) {k : Fin V.m} {r : FMEA.Ratings}
    (h : V.data.after k = some r) : r.rpn < V.data.rpnLevel := FMEA.Table.after_ok V.ok h

/-- How many problems a refusal lists at most. -/
def fmeaShown : ℕ := 5

/-- Ratings from their raw form. -/
def RatingsLit.toRatings (r : RatingsLit) : FMEA.Ratings := ⟨r.severity, r.occurrence, r.detection⟩

/-- The ratings of a mode. -/
def ModeLit.ratings (x : ModeLit) : FMEA.Ratings := ⟨x.severity, x.occurrence, x.detection⟩

/-- Validate a raw `fmea` certificate. -/
def verifyFmea (c : FmeaLit) : Except String VerifiedFmea := do
  unless c.kind = "fmea" do throw s!"kind: expected \"fmea\", got \"{c.kind}\""
  let n := c.parts.size
  let m := c.modes.size
  if n = 0 then throw "parts: none given"
  if c.scale = 0 then throw "scale: must be at least 1"
  let mut index : Std.HashMap String ℕ := {}
  for p in c.parts do
    if index.contains p then throw s!"parts: \"{p}\" is listed twice"
    index := index.insert p index.size
  let mut partOf : Array ℕ := #[]
  for x in c.modes do
    match index.get? x.part with
    | some q => partOf := partOf.push q
    | none => throw s!"mode \"{x.mode}\": there is no part \"{x.part}\" in \"parts\""
  let rpnOf (r : FMEA.Ratings) := r.rpn
  let onScale (r : FMEA.Ratings) := decide (1 ≤ r.severity ∧ r.severity ≤ c.scale ∧
    1 ≤ r.occurrence ∧ r.occurrence ≤ c.scale ∧ 1 ≤ r.detection ∧ r.detection ≤ c.scale)
  let needs (r : FMEA.Ratings) := decide (c.severityLevel ≤ r.severity ∨ c.rpnLevel ≤ r.rpn)
  -- the problems, in the order of the table
  let mut bad : Array String := #[]
  let mut seen := Array.replicate n false
  for q in partOf do seen := seen.set! q true
  for p in c.parts, k in [0:n] do
    unless seen.getD k false do bad := bad.push s!"the part \"{p}\" has no failure mode"
  for x in c.modes do
    let r := x.ratings
    let who := s!"\"{x.part}\" {x.mode}"
    if !onScale r then
      bad := bad.push s!"{who}: a rating is outside 1 to {c.scale}"
    else if needs r && x.action.isNone then
      let why := if c.severityLevel ≤ r.severity then
        s!"severity {r.severity} (level {c.severityLevel})" else
        s!"risk number {rpnOf r} (level {c.rpnLevel})"
      bad := bad.push s!"{who} needs an action: {why}"
    else if let some a := x.after then
      let ra := a.toRatings
      if x.action.isNone then bad := bad.push s!"{who}: ratings after an action, but no action"
      else if !onScale ra then bad := bad.push s!"{who}: a rating after the action is outside \
        1 to {c.scale}"
      else if c.rpnLevel ≤ ra.rpn then
        bad := bad.push s!"{who}: after the action the risk number is still {ra.rpn} (level \
          {c.rpnLevel}): the action is not enough"
  unless bad.isEmpty do
    let more := if bad.size > fmeaShown then s!" (and {bad.size - fmeaShown} more)" else ""
    throw s!"{bad.size} problem{if bad.size = 1 then "" else "s"} in the FMEA: \
      {"; ".intercalate (bad.toList.take fmeaShown)}{more}"
  -- the exact check
  if hn : 0 < n then
    let t : FMEA.Table n m :=
      { part := fun k => let q := partOf.getD k 0; if h : q < n then ⟨q, h⟩ else ⟨0, hn⟩
        ratings := fun k => (c.modes.getD k default).ratings
        action := fun k => (c.modes.getD k default).action.isSome
        after := fun k => (c.modes.getD k default).after.map (·.toRatings)
        scale := c.scale
        severityLevel := c.severityLevel
        rpnLevel := c.rpnLevel }
    if h : t.check = true then pure ⟨n, m, t, (t.check_iff).1 h, c.modes⟩
    else throw "fmea: the check does not close (a problem in the checker: please report)"
  else throw "parts: none given"

/-- The modes with the highest risk numbers (after their actions, where given), in words. -/
def fmeaAdvice (V : VerifiedFmea) : String :=
  let risk := fun (x : ModeLit) => ((x.after.map (·.toRatings)).getD x.ratings).rpn
  let top := (V.modes.toList.mergeSort fun a b => decide (risk b ≤ risk a)).take 3
  let actions := (V.modes.filter (·.action.isSome)).size
  s!"{V.n} parts, {V.m} failure modes, {actions} with an action; highest risk numbers \
    (after actions): {", ".intercalate (top.map fun x => s!"\"{x.part}\" {x.mode} {risk x}")}"

/-- Parse a JSON string and `verifyFmea` it. -/
def verifyFmeaJson (s : String) : Except String VerifiedFmea := do
  let j ← Json.parse s
  let c ← fromJson? (α := FmeaLit) j
  verifyFmea c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.PracticeFMEA

open Englib.Run Englib.Cert

/-- Checks `fmea` certificates. -/
def checkFmea : KindCheck := .simple fun contents => do
  let V ← verifyFmeaJson contents
  pure ("complete-fmea", s!"  ({fmeaAdvice V}; ",
    ["every way each part can fail is listed", "the ratings are right",
      "each action works as rated"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "fmea", check := checkFmea }]

end Englib.Cert.Kinds.PracticeFMEA
