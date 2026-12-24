/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Electrical.Power.DCPowerFlow
public import Englib.Electrical.Power.Cascade.Defs

/-!
# Cascading outages of a power grid (JSON)

A `grid-cascade` certificate: after the lines `initial` are lost, the cascade of trips stops.
Each stage gives the injections (after any load shed or generation cut) and the bus angles;
the checker works out which lines are out in each stage (those lost, then every line over its
limit in an earlier stage), checks each stage's power flow, and that the last stage has no line
over its limit, with at most `maxShed` of load shed and the slack within its range.

```json
{ "kind": "grid-cascade",
  "lines": [{"u": 0, "v": 1, "susceptance": {}, "limit": {}}],
  "slack": 0, "injections": [], "initial": [2],
  "slackMin": {}, "slackMax": {}, "maxShed": {},
  "stages": [{"injections": [], "angles": []}] }
```

## Main definitions

* `Cert.GridCascadeLit`, `Cert.VerifiedGridCascade`, `Cert.verifyGridCascadeJson`.

## Main statements

In `Englib.Cert.Electrical.Power.Cascade.Meaning`:

* `Cert.VerifiedGridCascade.cascade`: **the stages are a cascade from the lines lost that
  stops**, within the slack range and with at most `maxShed` of load shed.
* `Cert.VerifiedGridCascade.flow_unique`: the flows of each stage are the only ones for its
  lines out and injections, so the lines that trip do not depend on the solver.

## Implementation notes

The check is linear in the number of stages times the size of the grid.

## Tags

certificate, power grid, cascade, blackout, contingency, load shedding, JSON
-/

@[expose] public section

open Englib.Run Englib.DCGrid

namespace Englib.Cert

/-- A stage (raw). -/
structure CascadeStageLit where
  /-- Injection at each bus after any load shed or generation cut. -/
  injections : Array RatLit
  /-- Bus angles. -/
  angles : Array RatLit
  deriving FromJson, ToJson, Repr, Inhabited

/-- Raw (untrusted) `grid-cascade` certificate. -/
structure GridCascadeLit where
  /-- Must be `"grid-cascade"`. -/
  kind : String
  /-- Lines. -/
  lines : Array LineLit
  /-- Slack bus. -/
  slack : Nat
  /-- Base injection at each bus (generation minus load); slack entry ignored. -/
  injections : Array RatLit
  /-- Indices of the lines lost at the start. -/
  initial : Array Nat
  /-- Least injection of the slack bus. -/
  slackMin : RatLit
  /-- Greatest injection of the slack bus. -/
  slackMax : RatLit
  /-- Greatest load shed in the last stage. -/
  maxShed : RatLit
  /-- The stages. -/
  stages : Array CascadeStageLit
  deriving FromJson, ToJson, Repr

/-- A verified `grid-cascade` certificate. -/
structure VerifiedGridCascade where
  /-- Number of buses. -/
  n : Nat
  /-- The grid. -/
  grid : DCGrid n Rat
  /-- Lines lost at the start. -/
  init : Fin grid.graph.numEdges → Bool
  /-- Slack range. -/
  smin : Rat
  /-- Slack range. -/
  smax : Rat
  /-- Greatest load shed. -/
  maxShed : Rat
  /-- The stages. -/
  stages : List (Stage grid)
  /-- **Proof** of the check. -/
  ok : cascadeBQ grid init smin smax maxShed stages = true

/-- Validate a raw `grid-cascade` certificate. -/
def verifyGridCascade (c : GridCascadeLit) : Except String VerifiedGridCascade := do
  unless c.kind = "grid-cascade" do
    throw s!"kind: expected \"grid-cascade\", got \"{c.kind}\""
  let n := c.injections.size
  checkVector "injections" c.injections n
  checkVector "slack range and maxShed" #[c.slackMin, c.slackMax, c.maxShed] 3
  let some slack := (List.finRange n).find? (·.val = c.slack)
    | throw s!"slack: bus {c.slack} out of range (n = {n})"
  let edges ← (c.lines.toList.zip (List.range c.lines.size)).mapM fun (l, j) => do
    checkVector s!"lines[{j}]" #[l.susceptance, l.limit] 2
    unless decide (0 < l.susceptance.toRat) do throw s!"lines[{j}].susceptance must be > 0"
    if hu : l.u < n then
      if hv : l.v < n then
        match Edge.mk? ⟨l.u, hu⟩ ⟨l.v, hv⟩ with
        | some e => pure e
        | none => throw s!"lines[{j}]: endpoints coincide ({l.u})"
      else throw s!"lines[{j}]: bus {l.v} out of range (n = {n})"
    else throw s!"lines[{j}]: bus {l.u} out of range (n = {n})"
  let graph : FinGraph n := ⟨edges⟩
  let b : Fin graph.numEdges → Rat := fun j => (c.lines.getD j default).susceptance.toRat
  if hpos : ∀ j, 0 < b j then
    let grid : DCGrid n Rat :=
      { graph, susceptance := b, susceptance_pos := hpos,
        limit := fun j => (c.lines.getD j default).limit.toRat,
        slack, injection := fun i => vecEntry c.injections i }
    let m := c.lines.size
    let E := grid.graph.edges.toArray
    let mut lost : Array Bool := Array.replicate m false
    for j in c.initial do
      unless j < m do throw s!"initial: line {j} out of range ({m} lines)"
      lost := lost.set! j true
    let init := lost
    if c.stages.size = 0 then throw "stages: none given"
    let smin := c.slackMin.toRat
    let smax := c.slackMax.toRat
    -- the stages, with the lines out of each worked out from the previous one
    let mut stages : Array (Stage grid) := #[]
    for st in c.stages, k in [0:c.stages.size] do
      checkVector s!"stages[{k}].injections" st.injections n
      checkVector s!"stages[{k}].angles" st.angles n
      let out := lost
      let t : Stage grid := ⟨fun j => out.getD j false, fun i => vecEntry st.injections i,
        ⟨fun i => vecEntry st.angles i⟩⟩
      stages := stages.push t
      lost := ((List.finRange grid.graph.numEdges).map fun j =>
        out.getD j.val false || t.tripsQ E j).toArray
    let initF : Fin grid.graph.numEdges → Bool := fun j => init.getD j false
    let maxShed := c.maxShed.toRat
    if h : cascadeBQ grid initF smin smax maxShed stages.toList = true then
      pure ⟨n, grid, initF, smin, smax, maxShed, stages.toList, h⟩
    else
      -- why not
      for t in stages, k in [0:stages.size] do
        let w := s!"stages[{k}]"
        unless decide (t.S.angle slack = 0) do throw s!"{w}: the slack angle must be 0"
        unless grid.kclBQ (t.flowQ E) t.P do
          throw s!"{w}: the angles are not a power flow of the injections with the lines out \
            ({(List.finRange grid.graph.numEdges).filter (t.out ·) |>.map (·.val)})"
        unless Stage.reducedB grid t.P do
          throw s!"{w}: an injection went up or changed sign: only load shed and generation \
            cut are allowed"
        let sl := t.slackQ E
        unless decide (smin ≤ sl ∧ sl ≤ smax) do
          throw s!"{w}: the slack bus injects {showShort sl}, outside [{showShort smin}, \
            {showShort smax}]"
      let some last := stages.back? | throw "stages: none given"
      let k := stages.size - 1
      if let some j := (List.finRange grid.graph.numEdges).find? (last.tripsQ E ·) then
        throw s!"stages[{k}]: line {j.val} carries {showShort (last.flowQ E j)}, over its \
          limit {showShort (grid.limit j)}: the cascade has not stopped (add a stage)"
      let shed := Stage.shedQ grid last
      throw s!"stages[{k}]: {showShort shed} of load shed, above maxShed {showShort maxShed}"
  else throw "lines: every susceptance must be > 0"

/-- `verifyGridCascade` of a certificate's JSON value. -/
def verifyGridCascadeOfJson (j : Json) : Except String VerifiedGridCascade := do
  let c ← fromJson? (α := GridCascadeLit) j
  verifyGridCascade c

/-- Parse a JSON string and `verifyGridCascade` it. -/
def verifyGridCascadeJson (s : String) : Except String VerifiedGridCascade := do
  let j ← Json.parse s
  verifyGridCascadeOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ElectricalPowerCascade

open Englib.Run Englib.Cert

/-- Checks `grid-cascade` certificates. -/
def checkGridCascade : KindCheck := .json fun j => do
  let V ← verifyGridCascadeOfJson j
  let lostAt (t : DCGrid.Stage V.grid) : Nat :=
    ((List.finRange V.grid.graph.numEdges).filter (t.out ·)).length
  let (lines, shed) := match V.stages.getLast? with
    | some l => (lostAt l, DCGrid.Stage.shedQ V.grid l)
    | none => (0, 0)
  pure ("stops",
    s!"  (the cascade stops after {V.stages.length} stages with {lines} lines out and \
      {showShort shed} of load shed, every line in service within its limit; ",
    ["the DC model: no losses, voltages 1 p.u., no reactive power or stability",
      "the trip rule: a line over its limit trips at the end of a stage (cite the settings)",
      "the load shed and generation cut of each stage: an operator's plan or a scheme"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "grid-cascade", check := checkGridCascade }]

end Englib.Cert.Kinds.ElectricalPowerCascade
