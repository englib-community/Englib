/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Practice.EndOfLife.Defs

/-!
# End-of-life certificates (JSON)

An `end-of-life` certificate lists the parts of a product with their mass and where each goes at
the end of its life. It claims the share of the mass going the ways that count is at least the
target.

```json
{ "kind": "end-of-life", "unit": "kg", "target": {}, "counts": ["reuse", "recycle"],
  "parts": [ { "name": "steel frame", "mass": {}, "route": "recycle" } ] }
```

`route`: `reuse`, `recycle`, `energy` (burnt for energy) or `landfill`. `counts`: the routes the
target counts. `target`: a share between 0 and 1.

## Main definitions

* `Cert.EndOfLifeLit`, `Cert.VerifiedEndOfLife`, `Cert.verifyEndOfLifeJson`.

## Main statements

* `Cert.VerifiedEndOfLife.target_le` (in `Englib.Cert.Practice.EndOfLife.Meaning`): the share that
  counts is at least the target.

## Tags

certificate, JSON, end of life, recycling, design for recycling
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- A part (raw). -/
structure EolPartLit where
  /-- Its name. -/
  name : String
  /-- Its mass. -/
  mass : RatLit
  /-- `reuse`, `recycle`, `energy` or `landfill`. -/
  route : String
  deriving FromJson, ToJson, Repr, Inhabited

/-- Raw (untrusted) certificate. -/
structure EndOfLifeLit where
  /-- Must be `"end-of-life"`. -/
  kind : String
  /-- Unit of mass. -/
  unit : String
  /-- The share wanted, between 0 and 1. -/
  target : RatLit
  /-- The routes that count. -/
  counts : Array String
  /-- The parts. -/
  parts : Array EolPartLit
  deriving FromJson, ToJson, Repr

/-- A verified end-of-life certificate. -/
structure VerifiedEndOfLife where
  /-- Number of parts. -/
  n : Nat
  /-- Masses. -/
  mass : Fin n → Rat
  /-- Whether each part counts. -/
  counts : Fin n → Bool
  /-- The target. -/
  target : Rat
  /-- **Proof** of the check. -/
  ok : EndOfLife.Check mass counts target
  /-- The report. -/
  text : String

/-- The end-of-life routes, in words. -/
def routeWords : List (String × String) :=
  [("reuse", "reused"), ("recycle", "recycled"), ("energy", "burnt for energy"),
    ("landfill", "thrown away")]

/-- How many parts a message names at most. -/
def eolShown : Nat := 5

/-- Validate a raw `end-of-life` certificate. -/
def verifyEndOfLife (c : EndOfLifeLit) : Except String VerifiedEndOfLife := do
  unless c.kind = "end-of-life" do throw s!"kind: expected \"end-of-life\", got \"{c.kind}\""
  let n := c.parts.size
  if n = 0 then throw "parts: none given"
  checkVector "target" #[c.target] 1
  let target := c.target.toRat
  unless 0 ≤ target ∧ target ≤ 1 do throw "target: must be a share between 0 and 1"
  let known := routeWords.map (·.1)
  let routeList := ", ".intercalate (known.map fun r => s!"\"{r}\"")
  for r in c.counts do
    unless known.contains r do throw s!"counts: \"{r}\" is not a route ({routeList})"
  if c.counts.isEmpty then throw "counts: give the routes that count, such as \"recycle\""
  let mut total : Rat := 0
  let mut good : Rat := 0
  for p in c.parts do
    checkVector p.name #[p.mass] 1
    unless 0 ≤ p.mass.toRat do throw s!"\"{p.name}\": a mass cannot be negative"
    unless known.contains p.route do
      throw s!"\"{p.name}\": the route \"{p.route}\" is not one of {routeList}"
    total := total + p.mass.toRat
    if c.counts.contains p.route then good := good + p.mass.toRat
  unless 0 < total do throw "parts: the total mass is zero"
  let countText := " or ".intercalate (c.counts.toList.map fun r =>
    ((routeWords.find? (·.1 == r)).map (·.2)).getD r)
  let pct (q : Rat) : String := showShort (roundSig (q * 100) false)
  let u := c.unit
  -- the parts that do not count, heaviest first
  let others := ((c.parts.filter fun p => !c.counts.contains p.route).toList.mergeSort
    fun a b => decide (b.mass.toRat ≤ a.mass.toRat)).toArray
  if good < target * total then
    let gap := target * total - good
    -- the fewest of them, heaviest first, that close the gap
    let mut picked : Array String := #[]
    let mut got : Rat := 0
    for p in others do
      if got < gap then
        picked := picked.push s!"\"{p.name}\" ({showShort p.mass.toRat} {u}, now \
          {((routeWords.find? (·.1 == p.route)).map (·.2)).getD p.route})"
        got := got + p.mass.toRat
    let more := if picked.size > eolShown then
      s!" (and {picked.size - eolShown} more)" else ""
    throw s!"only {pct (good / total)}% of the mass is {countText}, less than the \
      {pct target}% target: {showShort gap} {u} short. Fix: send these parts a way that \
      counts, or redesign them so they can be: \
      {", ".intercalate (picked.toList.take eolShown)}{more}"
  let mass : Fin n → Rat := fun i => (c.parts.getD i default).mass.toRat
  let counts : Fin n → Bool := fun i => c.counts.contains (c.parts.getD i default).route
  if h : EndOfLife.Check mass counts target then
    let big := match others[0]? with
      | some p => s!"; the heaviest part that does not count: \"{p.name}\" \
          ({showShort p.mass.toRat} {u})"
      | none => ""
    pure ⟨n, mass, counts, target, h, s!"{pct (good / total)}% of the {showShort total} {u} \
      is {countText} (target {pct target}%){big}"⟩
  else throw "end-of-life: the check does not close (a problem in the checker: please report)"

/-- `verifyEndOfLife` of a certificate's JSON value. -/
def verifyEndOfLifeOfJson (j : Json) : Except String VerifiedEndOfLife := do
  let c ← fromJson? (α := EndOfLifeLit) j
  verifyEndOfLife c

/-- Parse a JSON string and `verifyEndOfLife` it. -/
def verifyEndOfLifeJson (s : String) : Except String VerifiedEndOfLife := do
  let j ← Json.parse s
  verifyEndOfLifeOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.PracticeEndOfLife

open Englib.Run Englib.Cert

/-- Checks `end-of-life` certificates. -/
def checkEndOfLife : KindCheck := .json fun j => do
  let V ← verifyEndOfLifeOfJson j
  pure ("target-met", s!"  ({V.text}; ",
    ["each part's mass at the end of life", "each part really goes the way given (a \
      recycler takes it)", "which routes count, from whoever sets the target"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "end-of-life", check := checkEndOfLife }]

end Englib.Cert.Kinds.PracticeEndOfLife
