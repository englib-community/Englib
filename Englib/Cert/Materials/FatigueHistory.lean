/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Materials.FatigueHistory.Defs

/-!
# Certificates: the fatigue damage of a load history (JSON)

A `fatigue-history` certificate gives the loads that a part sees, in order, the stress for one unit
of load with its range, a curve of cycles to failure, a correction for the mean stress, and the
largest damage allowed:

```json
{ "kind": "fatigue-history", "loads": [0, 100, 20, 80, 0], "repeats": 1000,
  "scale": ["9/10", "11/10"],
  "curve": {"stress": "range", "constant": 2000000000000, "slope": 3, "range": [40, 400]},
  "belowCurve": "as-least", "meanStress": "goodman", "strength": 500, "limit": 1 }
```

or, for the curve, `"points": [[40, 31250000], [400, 31250]]`. With `repeats` the
history repeats end to start; without it, it happens once. The checker counts the cycles by the
four-point rainflow method and adds their damages (Miner's rule).

## Main definitions

* `Cert.FatigueHistoryLit`, `Cert.VerifiedFatigueHistory`, `Cert.verifyFatigueHistoryJson`.

## Main statements

* `Cert.VerifiedFatigueHistory.damage_le`, `Cert.VerifiedFatigueHistory.inside`,
  `Cert.VerifiedFatigueHistory.cycles_ne_nil` (in `Englib.Cert.Materials.FatigueHistory.Meaning`).

## Tags

certificate, JSON, fatigue, rainflow, Miner, S-N curve, Goodman
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

open Englib.FatigueHistory

/-- Raw (untrusted) curve of cycles to failure. -/
structure LifeCurveLit where
  /-- `"range"` (greatest minus least stress of a cycle) or `"amplitude"` (half of it). -/
  stress : String
  /-- `C` of the life `C / S ^ m`. -/
  constant : Option RatLit := none
  /-- `m` of the life `C / S ^ m`. -/
  slope : Option Nat := none
  /-- The least and the greatest stress of the power law. -/
  range : Option (Array RatLit) := none
  /-- Points `[stress, life]`, with rising stress. -/
  points : Option (Array (Array RatLit)) := none
  deriving FromJson, ToJson, Repr

/-- Raw (untrusted) `fatigue-history` certificate. -/
structure FatigueHistoryLit where
  /-- Must be `"fatigue-history"`. -/
  kind : String
  /-- The loads, in order. -/
  loads : Array RatLit
  /-- How many times the history repeats, end to start; left out, it happens once. -/
  repeats : Option Nat := none
  /-- The least and the greatest stress for one unit of load (1 and 1 if left out). -/
  scale : Option (Array RatLit) := none
  /-- The curve. -/
  curve : LifeCurveLit
  /-- Cycles below the curve: `"as-least"` or `"no-damage"`. -/
  belowCurve : String
  /-- `"none"` or `"goodman"`. -/
  meanStress : String
  /-- The strength of the Goodman line. -/
  strength : Option RatLit := none
  /-- The largest damage allowed. -/
  limit : RatLit
  /-- The unit of the stresses, for the messages. -/
  unit : Option String := none
  /-- Name of the part (for the report). -/
  name : Option String := none
  deriving FromJson, ToJson, Repr

/-- A verified `fatigue-history` certificate. -/
structure VerifiedFatigueHistory where
  /-- The history and what it is compared with. -/
  data : Data
  /-- **Proof** of the test. -/
  ok : data.Check
  /-- The history has at least one half cycle. -/
  changes : (Rainflow.cycles data.repeating data.ints).2 ≠ []

/-- Read a curve. -/
def readCurve (c : LifeCurveLit) : Except String (Curve × Bool) := do
  let isRange ← match c.stress with
    | "range" => pure true
    | "amplitude" => pure false
    | t => throw s!"curve.stress: \"range\" (greatest minus least stress of a cycle) or \
        \"amplitude\" (half of it), got \"{t}\""
  match c.points, c.constant, c.slope, c.range with
  | some p, none, none, none =>
    let mut l : List (Rat × Rat) := []
    for x in p, i in [0:p.size] do
      checkVector s!"curve.points[{i}]" x 2
      l := (vecEntry x 0, vecEntry x 1) :: l
    pure (.points l.reverse, isRange)
  | none, some k, some m, some r =>
    checkVector "curve.range" r 2
    checkVector "curve.constant" #[k] 1
    pure (.basquin k.toRat m (vecEntry r 0) (vecEntry r 1), isRange)
  | _, _, _, _ => throw "curve: either points, or constant, slope and range"

/-- Why a curve has no meaning. -/
def curveWhy : Curve → String
  | .basquin C m lo hi =>
    if ¬ 0 < C then "curve.constant: a number above 0 expected"
    else if m = 0 then "curve.slope: at least 1"
    else if ¬ 0 < lo then "curve.range: stresses above 0 expected"
    else s!"curve.range: the least stress {showShort lo} is above the greatest {showShort hi}"
  | .points l =>
    if l.length < 2 then "curve.points: at least two points" else
    match (l.zip l.tail).zipIdx.find? fun (p, _) => !pointsOk [p.1, p.2] with
    | none => "curve.points: stresses and lives above 0 expected"
    | some ((p, q), i) => s!"curve.points[{i}] and [{i + 1}]: from ({showShort p.1}, \
        {showShort p.2}) to ({showShort q.1}, {showShort q.2}); stresses and lives must be \
        above 0, the stress must rise, and the life fall at least as fast as 1 / stress"

/-- The damage over the largest allowed, at the greatest stress for one unit of load. -/
def damageShare (d : Data) (T : List (Rat × List (Rat × Rat)) := d.curve.lines) : Option Rat :=
  (d.twiceWith T).map fun n => mkRat n (2 * fineness)

/-- The first cycle outside the curve, in words. -/
def outsideText (d : Data) (unit : String) : String :=
  let r := Rainflow.cycles d.repeating d.ints
  let c := d.coeffs
  match (r.1 ++ r.2).find? fun x => (level c x.1 x.2).isNone with
  | none => "internal: a cycle outside the curve"
  | some (x, y) =>
    let s (z : Int) : Rat := z * d.scaleHi / d.den
    let a := s (Rainflow.gap x y) / 2
    let m := (s x + s y) / 2
    let what := s!"the cycle between the stresses {showShort (min (s x) (s y))} and \
      {showShort (max (s x) (s y))}{unit}"
    let show_ (a : Rat) : String :=
      let v := if d.isRange then 2 * a else a
      s!"{what} has the {if d.isRange then "range" else "amplitude"} {showShort v}{unit}, \
        corrected for its mean stress, above the greatest stress {showShort d.curve.hi}{unit} \
        of the curve, which says nothing there"
    match d.mean with
    | .none => show_ a
    | .goodman u =>
      if u ≤ m then s!"{what} has the mean stress {showShort m}{unit}, not below the strength \
        {showShort u}{unit}"
      else show_ (if 0 < m then a / (1 - m / u) else a)

/-- The histories longer than this get no advice on the scale, which counts them again many
times. -/
def adviceLoads : Nat := 20000

/-- Validate a raw `fatigue-history` certificate. -/
def verifyFatigueHistory (c : FatigueHistoryLit) : Except String VerifiedFatigueHistory := do
  unless c.kind = "fatigue-history" do
    throw s!"kind: expected \"fatigue-history\", got \"{c.kind}\""
  unless 0 < c.loads.size do throw "loads: at least two different values"
  checkVector "loads" c.loads c.loads.size
  checkVector "limit" #[c.limit] 1
  let (lo, hi) ← match c.scale with
    | none => pure ((1 : Rat), (1 : Rat))
    | some r => do checkVector "scale" r 2; pure (vecEntry r 0, vecEntry r 1)
  unless 0 < lo ∧ lo ≤ hi do
    throw s!"scale: two numbers above 0, the least first, got {showShort lo} and {showShort hi}"
  let (curve, isRange) ← readCurve c.curve
  unless curve.Valid do throw (curveWhy curve)
  let below ← match c.belowCurve with
    | "as-least" => pure Below.asLeast
    | "no-damage" => pure Below.none
    | t => throw s!"belowCurve: \"as-least\" (the damage of the least stress of the curve) or \
        \"no-damage\" (an endurance limit), got \"{t}\""
  let mean ← match c.meanStress, c.strength with
    | "none", none => pure Mean.none
    | "none", some _ => throw "strength: only for the law \"goodman\""
    | "goodman", some s =>
      checkVector "strength" #[s] 1
      unless 0 < s.toRat do throw "strength: a number above 0 expected"
      pure (.goodman s.toRat)
    | "goodman", none => throw "strength: required for the law \"goodman\""
    | t, _ => throw s!"meanStress: \"none\" or \"goodman\", got \"{t}\""
  unless 0 < c.limit.toRat do throw "limit: a number above 0 expected"
  let n := c.repeats.getD 1
  unless 0 < n do throw "repeats: at least 1"
  let d : Data := ⟨c.loads.toList.map RatLit.toRat, c.repeats.isSome, n, lo, hi, curve, isRange,
    below, mean, c.limit.toRat⟩
  if hc : (Rainflow.cycles d.repeating d.ints).2 ≠ [] then
    if h : d.Check then pure ⟨d, h, hc⟩
    else
      let unit := (c.unit.map (" " ++ ·)).getD ""
      let T := d.curve.lines
      match damageShare d T with
      | none => throw (outsideText d unit)
      | some u =>
        let more := if d.repeating then
            s!"at most {(((d.repeats : Rat) / u).floor)} repeats, or " else ""
        let ok (t : Rat) : Bool :=
          match damageShare { d with scaleHi := hi * (1 - t) } T with
          | some v => v ≤ 1
          | none => false
        let less := if adviceLoads < c.loads.size then "smaller loads" else
          match firstOk ok adviceShrink with
          | some t =>
            s!"loads or a scale multiplied by at most {showShort (roundSig (1 - t) false)}"
          | none => "much smaller loads"
        throw s!"the damage {showShort (u * d.limit)} is above the limit {showShort d.limit}\
          {beyondText (u * d.limit) d.limit}. Fix: {more}{less}"
  else throw "loads: at least two different values"

/-- `verifyFatigueHistory` of a certificate's JSON value. -/
def verifyFatigueHistoryOfJson (j : Json) : Except String VerifiedFatigueHistory := do
  let c ← fromJson? (α := FatigueHistoryLit) j
  verifyFatigueHistory c

/-- Parse a JSON string and `verifyFatigueHistory` it. -/
def verifyFatigueHistoryJson (s : String) : Except String VerifiedFatigueHistory := do
  let j ← Json.parse s
  verifyFatigueHistoryOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.MaterialsFatigueHistory

open Englib.Run Englib.Cert Englib.FatigueHistory

/-- Checks `fatigue-history` certificates. -/
def checkFatigueHistory : KindCheck := .json fun j => do
  let V ← verifyFatigueHistoryOfJson j
  let d := V.data
  let r := Rainflow.cycles d.repeating d.ints
  let u := (damageShare d).getD 0
  let count (n : Nat) (one : String) := s!"{n} {one}{if n = 1 then "" else "s"}"
  let scale := if d.scaleLo = d.scaleHi then "" else
    s!" for every scale from {showShort d.scaleLo} to {showShort d.scaleHi}"
  let more := if !d.repeating then "" else if u = 0 then "; any number of repeats" else
    s!"; the limit allows {((d.repeats : Rat) / u).floor} repeats"
  pure ("damage-within-limit",
    s!"  ({count d.loads.length "load"}, {count r.1.length "full cycle"} and \
      {count r.2.length "half cycle"}\
      {if d.repeating then s!" in each of {count d.repeats "repeat"}" else ""}; damage at most \
      {showShortUp (u * d.limit)}, limit {showShort d.limit}{scale}{more}; ",
    ["the curve holds for the part: its surface, welds, notches, size, environment, and the \
        scatter of the tests",
      "the history holds every load, and the stress is proportional to it",
      "Miner's rule and its limit: a model that adds the damages whatever the order of the cycles"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "fatigue-history", check := checkFatigueHistory }]

end Englib.Cert.Kinds.MaterialsFatigueHistory
