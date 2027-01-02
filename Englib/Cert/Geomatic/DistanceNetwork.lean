/-
Copyright (c) 2027 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Geomatic.DistanceNetwork.Defs
public import Englib.Cert.Core.Optimization.LinearRange

/-!
# Distance network certificates (JSON)

A `distance-network` certificate: `points` with their positions on the drawing and how far each
coordinate may be from them (`within`), the measured `distances` with their limits, optionally
`rounds` of multipliers that narrow `within`, and either `ranges`, limits on distances between
points, or a `conflict`, multipliers showing that no positions meet all the distances.

```json
{ "kind": "distance-network", "dimension": 2,
  "points": [ { "name": "A", "at": [0, 0], "within": [0, 0] },
              { "name": "B", "at": [4000, 0], "within": [20, 0] } ],
  "distances": [ { "name": "AB", "from": "A", "to": "B", "low": 3998, "high": 4002 } ],
  "ranges": [ { "from": "A", "to": "B", "low": 3997, "high": 4003,
                "lowFrom": [[0, 1]], "highFrom": [[0, -1]] } ] }
```

## Main definitions

* `Cert.DistanceNetworkLit`, `Cert.VerifiedDistanceNetwork`, `Cert.verifyDistanceNetworkJson`.

## Main statements

In `Englib.Cert.Geomatic.DistanceNetwork.Meaning`:

* `Cert.VerifiedDistanceNetwork.sound`: **every placement within the stated bounds that meets all
  the distances meets the ranges**, and with a conflict there is none.

## Implementation notes

Any multipliers give a true bound, so a producer may compute them approximately.

## Tags

certificate, JSON, survey, distances, trilateration, interval
-/

@[expose] public section

open Englib.Run Englib.LinearRange Englib.DistanceNetwork

namespace Englib.Cert

/-- A point of the drawing. -/
structure NetworkPointLit where
  /-- Its name. -/
  name : String
  /-- Its position on the drawing. -/
  at_ : Array RatLit
  /-- How far each coordinate may be from it. -/
  within : Array RatLit
  deriving Repr

instance : FromJson NetworkPointLit where
  fromJson? j := do
    pure { name := ← j.getObjValAs? _ "name", at_ := ← j.getObjValAs? _ "at"
           within := ← j.getObjValAs? _ "within" }

instance : ToJson NetworkPointLit where
  toJson p := Json.mkObj [("name", toJson p.name), ("at", toJson p.at_),
    ("within", toJson p.within)]

/-- A measured distance. -/
structure NetworkDistanceLit where
  /-- Its name. -/
  name : String
  /-- The first point. -/
  «from» : String
  /-- The second point. -/
  to : String
  /-- The least distance. -/
  low : RatLit
  /-- The greatest distance. -/
  high : RatLit
  deriving FromJson, ToJson, Repr

/-- A tightening of one coordinate. -/
structure NetworkTightenLit where
  /-- The point. -/
  point : String
  /-- The coordinate, from 0. -/
  axis : Nat
  /-- Multipliers for the lower side, as `[distance, y]`. -/
  low : Option (Array (Nat × RatLit)) := none
  /-- Multipliers for the upper side. -/
  high : Option (Array (Nat × RatLit)) := none
  deriving FromJson, ToJson, Repr

/-- Claimed limits on the distance between two points. -/
structure NetworkRangeLit where
  /-- The first point. -/
  «from» : String
  /-- The second point. -/
  to : String
  /-- The least distance. -/
  low : RatLit
  /-- The greatest distance. -/
  high : RatLit
  /-- Multipliers for the lower limit. -/
  lowFrom : Array (Nat × RatLit) := #[]
  /-- Multipliers for the upper limit. -/
  highFrom : Array (Nat × RatLit) := #[]
  deriving FromJson, ToJson, Repr

/-- Raw (untrusted) certificate. -/
structure DistanceNetworkLit where
  /-- Must be `"distance-network"`. -/
  kind : String
  /-- The number of coordinates, 2 or 3. -/
  dimension : Nat
  /-- The points. -/
  points : Array NetworkPointLit
  /-- The measured distances. -/
  distances : Array NetworkDistanceLit
  /-- Rounds that narrow the bounds. -/
  rounds : Option (Array (Array NetworkTightenLit)) := none
  /-- The limits claimed. -/
  ranges : Option (Array NetworkRangeLit) := none
  /-- Or the proof that the distances do not fit. -/
  conflict : Option (Array (Nat × RatLit)) := none
  deriving FromJson, ToJson, Repr

/-- A range, read. -/
structure NetworkRange where
  /-- The first point. -/
  i : Nat
  /-- The second point. -/
  j : Nat
  /-- The least distance. -/
  low : Rat
  /-- The greatest distance. -/
  high : Rat
  /-- Multipliers for the lower limit. -/
  lowFrom : List (Nat × Rat)
  /-- Multipliers for the upper limit. -/
  highFrom : List (Nat × Rat)

/-- Whether the multipliers prove the limits of a range. -/
def NetworkRange.ok (at0 : Array Rat) (dim : Nat) (rs : Array Row) (box : Box)
    (r : NetworkRange) : Bool :=
  let c := along at0 dim r.i r.j
  decide (0 ≤ r.low) && decide (0 ≤ r.high) &&
  (match lower rs box c r.lowFrom with
    | some b => decide (r.low * r.low ≤ drawn at0 dim r.i r.j + 2 * b)
    | none => false) &&
  (match lower rs box (negate c) r.highFrom with
    | some b => decide (drawn at0 dim r.i r.j + 2 * (-b) + slack box dim r.i r.j ≤ r.high * r.high)
    | none => false)

/-- Whether the multipliers show that no placement in the box meets the distances. -/
def conflictOk (rs : Array Row) (box : Box) (y : List (Nat × Rat)) : Bool :=
  match lower rs box [] y with
  | some b => decide (0 < b)
  | none => false

/-- A verified `distance-network` certificate. -/
structure VerifiedDistanceNetwork where
  /-- The number of coordinates. -/
  dim : Nat
  /-- The names of the points. -/
  names : Array String
  /-- The drawing positions. -/
  at0 : Array Rat
  /-- The stated bounds on the displacements. -/
  box : Box
  /-- The distances. -/
  distances : Array Dist
  /-- Their names. -/
  labels : Array String
  /-- The rounds that narrow the bounds. -/
  rounds : List (List Tighten)
  /-- The ranges. -/
  ranges : List NetworkRange
  /-- The proof that nothing fits, if claimed. -/
  conflict : Option (List (Nat × Rat))
  /-- **Proof**: each range follows. -/
  valid : ∀ r ∈ ranges, r.ok at0 dim (rows at0 dim (narrowed at0 dim distances box rounds)
    distances) (narrowed at0 dim distances box rounds) = true
  /-- **Proof**: a claimed conflict is one. -/
  refuted : ∀ y, conflict = some y → conflictOk (rows at0 dim
    (narrowed at0 dim distances box rounds) distances)
    (narrowed at0 dim distances box rounds) y = true

/-- A number of a certificate, with a nonzero denominator. -/
def networkRat (what : String) (q : RatLit) : Except String Rat := do
  if q.den == 0 then throw s!"{what}: zero denominator"
  pure q.toRat

/-- Validate a raw `distance-network` certificate. -/
def verifyDistanceNetwork (c : DistanceNetworkLit) : Except String VerifiedDistanceNetwork := do
  unless c.kind = "distance-network" do
    throw s!"kind: expected \"distance-network\", got \"{c.kind}\""
  let dim := c.dimension
  unless dim = 2 ∨ dim = 3 do throw "dimension: must be 2 or 3"
  let names := c.points.map (·.name)
  let mut index : Std.HashMap String Nat := {}
  for i in [0:names.size] do
    let name := names.getD i ""
    if index.contains name then throw s!"points: two points are named \"{name}\""
    index := index.insert name i
  let mut at0 : Array Rat := #[]
  let mut box : Box := #[]
  for p in c.points do
    unless p.at_.size = dim ∧ p.within.size = dim do
      throw s!"point \"{p.name}\": at and within need {dim} values"
    for x in p.at_ do at0 := at0.push (← networkRat s!"point \"{p.name}\": at" x)
    for x in p.within do
      let w ← networkRat s!"point \"{p.name}\": within" x
      if w < 0 then throw s!"point \"{p.name}\": within is negative"
      box := box.push (-w, w)
  let find (what name : String) : Except String Nat :=
    match index[name]? with
    | some i => pure i
    | none => throw s!"{what}: there is no point named \"{name}\""
  let labels := c.distances.map (·.name)
  let distances ← c.distances.mapM fun d => do
    let what := s!"distance \"{d.name}\""
    let i ← find what d.from
    let j ← find what d.to
    if i = j then throw s!"{what}: the two points are the same"
    let low ← networkRat what d.low
    let high ← networkRat what d.high
    unless 0 ≤ low ∧ low ≤ high do throw s!"{what}: need 0 ≤ low ≤ high"
    pure ({ i, j, low, high } : Dist)
  let multipliers (what : String) (a : Array (Nat × RatLit)) :=
    linearTerms what distances.size a "distance"
  let rounds ← (c.rounds.getD #[]).toList.mapM fun ts => ts.toList.mapM fun t => do
    let p ← find "rounds" t.point
    unless t.axis < dim do throw s!"rounds: point \"{t.point}\" has no axis {t.axis}"
    let low ← t.low.mapM (multipliers "rounds")
    let high ← t.high.mapM (multipliers "rounds")
    pure ({ k := p * dim + t.axis, low, high } : Tighten)
  let ranges ← (c.ranges.getD #[]).toList.mapM fun r => do
    let what := s!"range \"{r.from}\" to \"{r.to}\""
    pure ({ i := ← find what r.from, j := ← find what r.to, low := ← networkRat what r.low
            high := ← networkRat what r.high, lowFrom := ← multipliers what r.lowFrom
            highFrom := ← multipliers what r.highFrom } : NetworkRange)
  let conflict ← c.conflict.mapM (multipliers "conflict")
  if ranges.isEmpty && conflict.isNone then throw "give ranges or a conflict"
  let final := narrowed at0 dim distances box rounds
  let rs := rows at0 dim final distances
  if h : ranges.all (·.ok at0 dim rs final) = true then
    if hc : (match conflict with
        | some y => conflictOk rs final y
        | none => true) = true then
      pure { dim, names, at0, box, distances, labels, rounds, ranges, conflict
             valid := List.all_eq_true.mp h
             refuted := fun y e => by rw [e] at hc; exact hc }
    else throw "conflict: the multipliers do not show that the distances cannot all hold"
  else
    let bad := (ranges.filter fun r => !r.ok at0 dim rs final).take 3
    throw ("; ".intercalate (bad.map fun r =>
      s!"range \"{names.getD r.i "?"}\" to \"{names.getD r.j "?"}\": \
        [{showShort r.low}, {showShort r.high}] does not follow"))

/-- `verifyDistanceNetwork` of a certificate's JSON value. -/
def verifyDistanceNetworkOfJson (j : Json) : Except String VerifiedDistanceNetwork := do
  verifyDistanceNetwork (← fromJson? (α := DistanceNetworkLit) j)

/-- Parse a JSON string and `verifyDistanceNetwork` it. -/
def verifyDistanceNetworkJson (s : String) : Except String VerifiedDistanceNetwork := do
  let j ← Json.parse s
  verifyDistanceNetworkOfJson j

/-- The result in words. -/
def VerifiedDistanceNetwork.describe (V : VerifiedDistanceNetwork) : String :=
  let name (i : Nat) := V.names.getD i "?"
  match V.conflict with
  | some y =>
    let used := (y.filter fun p => p.2 ≠ 0).map fun p => s!"\"{V.labels.getD p.1 "?"}\""
    s!"no positions within the stated bounds meet all of {", ".intercalate (used.take 8)}\
      {if 8 < used.length then ", …" else ""}"
  | none =>
    let shown := (V.ranges.take 4).map fun r =>
      s!"\"{name r.i}\" to \"{name r.j}\" in [{showShort r.low}, {showShort r.high}]"
    let more := if 4 < V.ranges.length then s!"; and {V.ranges.length - 4} more" else ""
    s!"{"; ".intercalate shown}{more}"

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.GeomaticDistanceNetwork

open Englib.Run Englib.Cert

/-- Checks `distance-network` certificates. -/
def checkDistanceNetwork : KindCheck := .json fun j => do
  let V ← verifyDistanceNetworkOfJson j
  pure (if V.conflict.isSome then "limits-in-conflict" else "distances-bounded",
    s!"  ({V.describe}; ",
    ["every point is within the stated bounds of its drawing position",
      "the limits of the distances are right, and measured between these points"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "distance-network", check := checkDistanceNetwork }]

end Englib.Cert.Kinds.GeomaticDistanceNetwork
