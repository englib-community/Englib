/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Std.Data.HashMap.Basic
public import Englib.Cert.Basic
public import Englib.Practice.OperatingRange.Defs

/-!
# Operating-range certificates (JSON)

An `operating-range` certificate claims that every part is rated for the conditions of the
place where it is used, for every condition listed for that place.

```json
{ "kind": "operating-range",
  "zones": [ { "name": "inside the box",
               "conditions": [ { "condition": "temperature", "unit": "°C",
                                 "lo": {}, "hi": {} } ] } ],
  "parts": [ { "name": "U1", "zone": "inside the box",
               "ratings": [ { "condition": "temperature", "lo": {}, "hi": {} } ] } ] }
```

A part must have a rating for every condition of its zone. Ratings for other conditions are
ignored.

## Main definitions

* `Cert.OperatingRangeLit`, `Cert.VerifiedOperatingRange`, `Cert.verifyOperatingRangeJson`.

## Main statements

* `Cert.VerifiedOperatingRange.fit` (in `Englib.Cert.Practice.OperatingRange.Meaning`): for each
  (part, condition) pair checked, every value the
  zone reaches is within the part's rating.

## Tags

certificate, JSON, operating range, environment, rating
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- A range for one condition (raw). -/
structure ConditionLit where
  /-- The condition, such as `temperature`. -/
  condition : String
  /-- Its unit (in zones; ratings use the zone's). -/
  unit : Option String := none
  /-- Lowest value. -/
  lo : RatLit
  /-- Highest value. -/
  hi : RatLit
  deriving FromJson, ToJson, Repr, Inhabited

/-- A place with its conditions (raw). -/
structure ZoneLit where
  /-- Its name. -/
  name : String
  /-- The range of each condition there. -/
  conditions : Array ConditionLit
  deriving FromJson, ToJson, Repr, Inhabited

/-- A part with its rated ranges (raw). -/
structure RatedPartLit where
  /-- Its name. -/
  name : String
  /-- The zone where it is used. -/
  zone : String
  /-- Its rated range for each condition. -/
  ratings : Array ConditionLit
  deriving FromJson, ToJson, Repr, Inhabited

/-- Raw (untrusted) certificate. -/
structure OperatingRangeLit where
  /-- Must be `"operating-range"`. -/
  kind : String
  /-- The places and their conditions. -/
  zones : Array ZoneLit
  /-- The parts and their ratings. -/
  parts : Array RatedPartLit
  deriving FromJson, ToJson, Repr

/-- A verified operating-range certificate. -/
structure VerifiedOperatingRange where
  /-- The (part, condition) pairs checked, with the rated and the environment ranges. -/
  pairs : List (String × String × OperatingRange.Range × OperatingRange.Range)
  /-- **Proof**: each rated range covers its environment range. -/
  ok : ∀ p ∈ pairs, p.2.2.1.Covers p.2.2.2
  /-- Number of parts. -/
  parts : Nat
  /-- The pair with the least room, in words. -/
  tightest : String

/-- How many problems a refusal lists at most. -/
def rangeShown : Nat := 5

/-- A range from its raw form. -/
def ConditionLit.range (c : ConditionLit) : OperatingRange.Range := ⟨c.lo.toRat, c.hi.toRat⟩

/-- Validate a raw `operating-range` certificate. -/
def verifyOperatingRange (c : OperatingRangeLit) : Except String VerifiedOperatingRange := do
  unless c.kind = "operating-range" do
    throw s!"kind: expected \"operating-range\", got \"{c.kind}\""
  if c.parts.isEmpty then throw "parts: none given"
  let mut zones : Std.HashMap String (Array ConditionLit) := {}
  for z in c.zones do
    if zones.contains z.name then throw s!"zones: \"{z.name}\" is listed twice"
    for e in z.conditions do
      if e.lo.den == 0 || e.hi.den == 0 then throw s!"zone {z.name}: zero denominator"
      unless e.lo.toRat ≤ e.hi.toRat do
        throw s!"zone {z.name}, {e.condition}: the lowest value is above the highest"
    zones := zones.insert z.name z.conditions
  let mut pairs : Array (String × String × OperatingRange.Range × OperatingRange.Range) := #[]
  let mut bad : Array String := #[]
  -- the pair with the least room, as a share of the environment's span (or absolute)
  let mut tight : Option (Rat × String) := none
  for p in c.parts do
    let rated := p.ratings.toList.map (·.condition)
    unless rated.eraseDups.length = rated.length do
      throw s!"{p.name}: a condition is rated twice"
    let some env := zones.get? p.zone
      | throw s!"{p.name}: there is no zone \"{p.zone}\""
    for e in env do
      let unit := e.unit.getD ""
      match p.ratings.find? (·.condition == e.condition) with
      | none => bad := bad.push s!"{p.name} has no {e.condition} rating ({p.zone} goes from \
          {showShort e.lo.toRat} to {showShort e.hi.toRat} {unit})"
      | some r =>
        if r.lo.den == 0 || r.hi.den == 0 then throw s!"{p.name}: zero denominator"
        if let (some u, some v) := (e.unit, r.unit) then
          unless u = v do
            throw s!"{p.name}, {e.condition}: rated in {v}, but {p.zone} is given in {u}"
        let rr := r.range
        let er := e.range
        if decide (rr.Covers er) then
          pairs := pairs.push (p.name, e.condition, rr, er)
          let room := min (er.lo - rr.lo) (rr.hi - er.hi)
          if tight.all (room < ·.1) then
            tight := some (room, s!"{p.name} {e.condition}: {showShort room} {unit} to spare")
        else
          let side := if er.lo < rr.lo then
            s!"{p.zone} goes down to {showShort er.lo} {unit}, below its rated \
              {showShort rr.lo} {unit}" else
            s!"{p.zone} goes up to {showShort er.hi} {unit}, above its rated \
              {showShort rr.hi} {unit}"
          bad := bad.push s!"{p.name} ({e.condition}): {side}. Fix: a part rated from \
            {showShort (min rr.lo er.lo)} to {showShort (max rr.hi er.hi)} {unit}, or a \
            milder place"
  unless bad.isEmpty do
    let more := if bad.size > rangeShown then s!" (and {bad.size - rangeShown} more)" else ""
    throw s!"{"; ".intercalate (bad.toList.take rangeShown)}{more}"
  let l := pairs.toList
  needSome "zones.conditions" "condition" l.length
  if h : ∀ p ∈ l, p.2.2.1.Covers p.2.2.2 then
    pure ⟨l, h, c.parts.size, (tight.map (·.2)).getD ""⟩
  else throw "operating range: the check does not close (a problem in the checker: please report)"

/-- `verifyOperatingRange` of a certificate's JSON value. -/
def verifyOperatingRangeOfJson (j : Json) : Except String VerifiedOperatingRange := do
  let c ← fromJson? (α := OperatingRangeLit) j
  verifyOperatingRange c

/-- Parse a JSON string and `verifyOperatingRange` it. -/
def verifyOperatingRangeJson (s : String) : Except String VerifiedOperatingRange := do
  let j ← Json.parse s
  verifyOperatingRangeOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.PracticeOperatingRange

open Englib.Run Englib.Cert

/-- Checks `operating-range` certificates. -/
def checkOperatingRange : KindCheck := .json fun j => do
  let V ← verifyOperatingRangeOfJson j
  pure ("rated-for-environment", s!"  ({V.parts} parts, {V.pairs.length} ratings checked, each \
    covering its place; least room: {V.tightest}; ",
    ["ratings from the datasheets", "the conditions of each place (measured or specified)"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "operating-range", check := checkOperatingRange }]

end Englib.Cert.Kinds.PracticeOperatingRange
