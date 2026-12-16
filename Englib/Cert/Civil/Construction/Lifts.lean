/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Civil.Construction.Lifts
public import Std.Data.HashMap

/-!
# Lift certificates (JSON)

A `lifts` certificate gives cranes with their load charts, and lifts, each with its crane,
radius and load. It claims every lift is within the chart, read at the next larger listed
radius.

```json
{ "kind": "lifts", "radiusUnit": "m", "loadUnit": "t", "share": {},
  "cranes": [ { "name": "mobile crane A", "chart": [ { "radius": {}, "capacity": {} } ] } ],
  "lifts": [ { "name": "pump skid", "crane": "mobile crane A", "radius": {}, "load": {} } ] }
```

`share` (optional, default 1): the share of the chart allowed, such as 3/4 for a critical lift.
The load includes the hook block and the rigging.

## Main definitions

* `Cert.LiftsLit`, `Cert.VerifiedLifts`, `Cert.verifyLiftsJson`.

## Main statements

* `Cert.VerifiedLifts.within_chart`: every lift is within its crane's chart.

## Tags

certificate, JSON, crane, lifting, load chart
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- A chart row (raw). -/
structure ChartRowLit where
  /-- The radius. -/
  radius : RatLit
  /-- The largest load at that radius. -/
  capacity : RatLit
  deriving FromJson, ToJson, Repr, Inhabited

/-- A crane (raw). -/
structure CraneLit where
  /-- Its name. -/
  name : String
  /-- Its load chart, by increasing radius. -/
  chart : Array ChartRowLit
  deriving FromJson, ToJson, Repr, Inhabited

/-- A lift (raw). -/
structure LiftLit where
  /-- Its name. -/
  name : String
  /-- The crane. -/
  crane : String
  /-- The radius. -/
  radius : RatLit
  /-- The load, with hook block and rigging. -/
  load : RatLit
  deriving FromJson, ToJson, Repr, Inhabited

/-- Raw (untrusted) certificate. -/
structure LiftsLit where
  /-- Must be `"lifts"`. -/
  kind : String
  /-- Unit of the radii. -/
  radiusUnit : String
  /-- Unit of the loads. -/
  loadUnit : String
  /-- The share of the chart allowed (default 1). -/
  share : Option RatLit := none
  /-- The cranes. -/
  cranes : Array CraneLit
  /-- The lifts. -/
  lifts : Array LiftLit
  deriving FromJson, ToJson, Repr

/-- A verified lifts certificate. -/
structure VerifiedLifts where
  /-- The charts. -/
  charts : Array (Array (ℚ × ℚ))
  /-- The share allowed. -/
  share : ℚ
  /-- Number of lifts. -/
  m : ℕ
  /-- Each lift's crane. -/
  crane : ℕ → ℕ
  /-- Radii. -/
  r : ℕ → ℚ
  /-- Loads. -/
  w : ℕ → ℚ
  /-- Each lift's chart row. -/
  row : ℕ → ℕ
  /-- **Proof** of the check. -/
  ok : Lifts.Check charts share m crane r w row
  /-- The report. -/
  text : String

/-- **Every lift is within its crane's chart**, read at the next larger listed radius. -/
theorem VerifiedLifts.within_chart (V : VerifiedLifts) {k : ℕ} (hk : k < V.m) :
    let chart := V.charts.getD (V.crane k) #[]
    V.r k ≤ Lifts.rad chart (V.row k) ∧ (∀ i < V.row k, Lifts.rad chart i < V.r k) ∧
      V.w k ≤ V.share * Lifts.cap chart (V.row k) :=
  Lifts.within_chart V.ok hk

/-- How many problems a refusal lists at most. -/
def liftsShown : ℕ := 5

/-- The first row whose radius is at least `r` (binary search), or the chart's size. -/
def nextRow (chart : Array (ℚ × ℚ)) (r : ℚ) : ℕ := Id.run do
  let mut lo := 0
  let mut hi := chart.size
  for _ in [0:64] do
    if lo < hi then
      let mid := (lo + hi) / 2
      if Lifts.rad chart mid < r then lo := mid + 1 else hi := mid
  return lo

/-- Validate a raw `lifts` certificate. -/
def verifyLifts (c : LiftsLit) : Except String VerifiedLifts := do
  unless c.kind = "lifts" do throw s!"kind: expected \"lifts\", got \"{c.kind}\""
  if c.lifts.isEmpty then throw "lifts: none given"
  let share ← match c.share with
    | some s =>
      checkVector "share" #[s] 1
      unless 0 < s.toRat ∧ s.toRat ≤ 1 do throw "share: must be above 0 and at most 1"
      pure s.toRat
    | none => pure 1
  let ru := c.radiusUnit
  let lu := c.loadUnit
  let mut index : Std.HashMap String ℕ := {}
  let mut charts : Array (Array (ℚ × ℚ)) := #[]
  for cr in c.cranes do
    if index.contains cr.name then throw s!"cranes: \"{cr.name}\" is listed twice"
    index := index.insert cr.name index.size
    if cr.chart.isEmpty then throw s!"crane \"{cr.name}\": its chart is empty"
    let mut rows : Array (ℚ × ℚ) := #[]
    for row in cr.chart do
      checkVector cr.name #[row.radius, row.capacity] 2
      if let some (pr, _) := rows.back? then
        unless pr < row.radius.toRat do
          throw s!"crane \"{cr.name}\": the chart's radii must increase \
            ({showShort row.radius.toRat} {ru} comes after {showShort pr} {ru})"
      rows := rows.push (row.radius.toRat, row.capacity.toRat)
    charts := charts.push rows
  let shareText := if share = 1 then "" else s!" ({showShort (share * 100)}% of the chart)"
  let mut craneA : Array ℕ := #[]
  let mut rows : Array ℕ := #[]
  let mut bad : Array String := #[]
  let mut tight : Option (ℚ × String) := none
  for l in c.lifts do
    checkVector l.name #[l.radius, l.load] 2
    let some ci := index.get? l.crane
      | throw s!"lift \"{l.name}\": there is no crane \"{l.crane}\" in \"cranes\""
    let chart := charts.getD ci #[]
    let r := l.radius.toRat
    let w := l.load.toRat
    let j := nextRow chart r
    craneA := craneA.push ci
    rows := rows.push j
    -- other cranes that can make this lift at this radius
    let others := (List.range charts.size).filter fun o => o != ci &&
      let ch := charts.getD o #[]
      let jo := nextRow ch r
      decide (jo < ch.size) && decide (w ≤ share * Lifts.cap ch jo)
    let otherText := match others with
      | [] => ""
      | os => s!", or use {", ".intercalate ((os.take liftsShown).map fun o =>
          s!"\"{(c.cranes.getD o default).name}\"")}, which can"
    if chart.size ≤ j then
      bad := bad.push s!"\"{l.name}\": {showShort r} {ru} is beyond the chart of \
        \"{l.crane}\" (up to {showShort (Lifts.rad chart (chart.size - 1))} {ru}). Fix: bring \
        the crane closer{otherText}"
    else
      let allowed := share * Lifts.cap chart j
      if allowed < w then
        -- the largest radius where the chart allows this load
        let ok := (List.range chart.size).filter fun i =>
          decide (w ≤ share * Lifts.cap chart i)
        let closer := match ok.getLast? with
          | some i => s!"bring it within {showShort (Lifts.rad chart i)} {ru} of the crane"
          | none => "no radius on this chart takes it"
        bad := bad.push s!"\"{l.name}\": {showShort w} {lu} at {showShort r} {ru} is more than \
          the {showShort allowed} {lu} \"{l.crane}\" may lift there{shareText}, read at \
          {showShort (Lifts.rad chart j)} {ru}{beyondText w allowed}. Fix: {closer}{otherText}"
      else
        let used := if allowed = 0 then 1 else w / allowed
        if (tight.map fun (q, _) => decide (q < used)).getD true then
          tight := some (used, s!"\"{l.name}\", {showShort w} of {showShort allowed} {lu} \
            ({showShort (roundSig (used * 100) true)}% used)")
  unless bad.isEmpty do
    let more := if bad.size > liftsShown then s!" (and {bad.size - liftsShown} more)" else ""
    throw s!"{"; ".intercalate (bad.toList.take liftsShown)}{more}"
  let m := c.lifts.size
  let crane : ℕ → ℕ := fun k => craneA.getD k 0
  let rF : ℕ → ℚ := fun k => (c.lifts.getD k default).radius.toRat
  let wF : ℕ → ℚ := fun k => (c.lifts.getD k default).load.toRat
  let row : ℕ → ℕ := fun k => rows.getD k 0
  if h : Lifts.Check charts share m crane rF wF row then
    let t := match tight with | some (_, txt) => s!"; closest to its limit: {txt}" | none => ""
    pure ⟨charts, share, m, crane, rF, wF, row, h, s!"{m} lifts, each within its crane's chart\
      {shareText}, read at the next larger listed radius{t}"⟩
  else throw "lifts: the check does not close (a problem in the checker: please report)"

/-- Parse a JSON string and `verifyLifts` it. -/
def verifyLiftsJson (s : String) : Except String VerifiedLifts := do
  let j ← Json.parse s
  let c ← fromJson? (α := LiftsLit) j
  verifyLifts c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CivilConstructionLifts

open Englib.Run Englib.Cert

/-- Checks `lifts` certificates. -/
def checkLifts : KindCheck := .simple fun contents => do
  let V ← verifyLiftsJson contents
  pure ("within-load-chart", s!"  ({V.text}; ",
    ["each crane's load chart, for its set-up (from the maker)", "each load, with hook block \
      and rigging", "each radius, at its largest during the lift"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "lifts", check := checkLifts }]

end Englib.Cert.Kinds.CivilConstructionLifts
