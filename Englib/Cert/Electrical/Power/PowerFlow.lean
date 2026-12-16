/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Core.Equations.Systems
public import Englib.Cert.Electrical.Power.ACGrid
public import Englib.Electrical.Power.PowerFlow

/-!
# AC power-flow certificates (JSON)

An `ac-power-flow` certificate claims that, for every load in its range, exactly one set of bus
voltages in a box around a solver's answer solves the power-flow equations of a grid
(`Englib.Electrical.Power.PowerFlow`):

```json
{ "kind": "ac-power-flow",
  "buses": [ { "type": "slack", "voltage": {"re": {...}, "im": {...}},
               "re": [{...}, {...}], "im": [{...}, {...}], "guess": [{...}, {...}] },
             { "type": "pq", "active": [{...}, {...}], "reactive": [{...}, {...}], ... },
             { "type": "pv", "active": [{...}, {...}], "magnitude": [{...}, {...}], ... } ],
  "lines": [ { "u": 0, "v": 1, "r": {...}, "x": {...} } ],
  "inverse": [[...]] }
```

Each bus gives its kind and what is given: the voltage (`slack`), the active and reactive
power sent into the grid (`pq`, ranges `[lo, hi]`; a load sends a negative power), or the
active power and the voltage magnitude (`pv`, ranges). It also gives its box (`re`, `im`: ranges
of the real and imaginary parts of its voltage) and the solver's `guess` `[re, im]`. `inverse`
is an approximate inverse of the Jacobian at the guess, `2n × 2n`, the unknowns being the real
parts of the buses, then their imaginary parts, and the equations the first of each bus, then
the second. Nothing but the grid and the given values is trusted: the checker builds the
equations itself and runs the Krawczyk test.

## Main definitions

* `Cert.PowerFlowLit`, `Cert.VerifiedPowerFlow`, `Cert.verifyPowerFlowJson`.

## Main statements

* `Cert.VerifiedPowerFlow.existsUnique`: for every given values in their ranges, exactly one
  voltage vector in the box solves the power-flow equations.

## Tags

certificate, JSON, power flow, existence, uniqueness
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- A complex voltage (raw). -/
structure PFVoltageLit where
  /-- Real part. -/
  re : RatLit
  /-- Imaginary part. -/
  im : RatLit
  deriving FromJson, ToJson, Repr, Inhabited

/-- A bus of a power-flow certificate (raw). -/
structure PFBusLit where
  /-- `"slack"`, `"pq"` or `"pv"`. -/
  type : String
  /-- The voltage of a slack bus. -/
  voltage : Option PFVoltageLit := none
  /-- The range of the active power sent into the grid (pq, pv). -/
  active : Option (Array RatLit) := none
  /-- The range of the reactive power sent into the grid (pq). -/
  reactive : Option (Array RatLit) := none
  /-- The range of the voltage magnitude (pv). -/
  magnitude : Option (Array RatLit) := none
  /-- The range of the real part of the voltage. -/
  re : Array RatLit
  /-- The range of the imaginary part of the voltage. -/
  im : Array RatLit
  /-- The solver's voltage `[re, im]`. -/
  guess : Array RatLit
  deriving FromJson, ToJson, Repr, Inhabited

/-- A line of a power-flow certificate (raw). -/
structure PFLineLit where
  /-- First bus. -/
  u : Nat
  /-- Second bus. -/
  v : Nat
  /-- Resistance. -/
  r : RatLit
  /-- Reactance. -/
  x : RatLit
  deriving FromJson, ToJson, Repr, Inhabited

/-- Raw (untrusted) AC power-flow certificate. -/
structure PowerFlowLit where
  /-- `"ac-power-flow"`. -/
  kind : String
  /-- The buses. -/
  buses : Array PFBusLit
  /-- The lines. -/
  lines : Array PFLineLit
  /-- Approximate inverse of the Jacobian at the guess, `2n × 2n`. -/
  inverse : Array (Array RatLit)
  deriving FromJson, ToJson, Repr

/-- A verified AC power-flow certificate. -/
structure VerifiedPowerFlow where
  /-- Number of buses. -/
  n : ℕ
  /-- The grid. -/
  grid : ACGrid n ℚ
  /-- The kind of each bus. -/
  kind : Fin n → PowerFlow.BusKind
  /-- The box, the guess and the inverse. -/
  sys : Krawczyk.System (2 * n)
  /-- **Proof** that its equations are those of the grid. -/
  hF : sys.F = PowerFlow.equations grid kind
  /-- **Proof** that the Krawczyk test passes. -/
  ok : sys.check = true

/-- **Exactly one solution in the box, for every given values in their ranges.** -/
theorem VerifiedPowerFlow.existsUnique (V : VerifiedPowerFlow) {p : ℕ → ℝ} (hp : V.sys.InP p) :
    ∃! x : Fin (2 * V.n) → ℝ, V.sys.InX x ∧
      PowerFlow.Solves V.grid V.kind (PowerFlow.stateOf x) p :=
  PowerFlow.existsUnique_of_check V.hF V.ok hp

/-- Read a range `[lo, hi]`. -/
def pfRange (name : String) (a : Array RatLit) : Except String (Interval ℚ) := do
  checkVector name a 2
  let lo := vecEntry a 0
  let hi := vecEntry a 1
  unless lo ≤ hi do throw s!"{name}: the low end {showShort lo} is above the high end \
    {showShort hi}"
  pure ⟨lo, hi⟩

/-- Read the kind and the two given ranges of a bus. -/
def pfGiven (i : ℕ) (b : PFBusLit) :
    Except String (PowerFlow.BusKind × Interval ℚ × Interval ℚ) := do
  let need {α : Type} (o : Option α) (f : String) : Except String α :=
    match o with
    | some a => pure a
    | none => throw s!"buses[{i}]: a {b.type} bus needs \"{f}\""
  match b.type with
  | "slack" =>
    let v ← need b.voltage "voltage"
    checkVector s!"buses[{i}].voltage" #[v.re, v.im] 2
    pure (.slack, Interval.const v.re.toRat, Interval.const v.im.toRat)
  | "pq" =>
    pure (.pq, ← pfRange s!"buses[{i}].active" (← need b.active "active"),
      ← pfRange s!"buses[{i}].reactive" (← need b.reactive "reactive"))
  | "pv" =>
    let m ← pfRange s!"buses[{i}].magnitude" (← need b.magnitude "magnitude")
    unless 0 ≤ m.lo do throw s!"buses[{i}].magnitude: a magnitude cannot be negative"
    pure (.pv, ← pfRange s!"buses[{i}].active" (← need b.active "active"),
      ⟨m.lo ^ 2, m.hi ^ 2⟩)
  | t => throw s!"buses[{i}].type: \"{t}\" is not slack, pq or pv"

/-- Validate a raw AC power-flow certificate. -/
def verifyPowerFlow (c : PowerFlowLit) : Except String VerifiedPowerFlow := do
  unless c.kind = "ac-power-flow" do
    throw s!"kind: expected \"ac-power-flow\", got \"{c.kind}\""
  let n := c.buses.size
  if n = 0 then throw "buses: none given"
  let mut kinds : Array PowerFlow.BusKind := #[]
  let mut g₁ : Array (Interval ℚ) := #[]
  let mut g₂ : Array (Interval ℚ) := #[]
  for b in c.buses, i in [0:n] do
    let (k, a, d) ← pfGiven i b
    kinds := kinds.push k
    g₁ := g₁.push a
    g₂ := g₂.push d
    checkVector s!"buses[{i}].guess" b.guess 2
    let re ← pfRange s!"buses[{i}].re" b.re
    let im ← pfRange s!"buses[{i}].im" b.im
    unless re.lo ≤ vecEntry b.guess 0 ∧ vecEntry b.guess 0 ≤ re.hi ∧
        im.lo ≤ vecEntry b.guess 1 ∧ vecEntry b.guess 1 ≤ im.hi do
      throw s!"buses[{i}]: the guess is outside the box"
  unless kinds.contains .slack do
    throw "buses: no slack bus, so the angles are not fixed and solutions are never unique"
  if c.lines.isEmpty then throw "lines: none given"
  let edges ← (c.lines.toList.zip (List.range c.lines.size)).mapM fun (b, j) => do
    checkVector s!"lines[{j}]" #[b.r, b.x] 2
    if b.r.toRat = 0 ∧ b.x.toRat = 0 then throw s!"lines[{j}]: r and x are both zero"
    if hu : b.u < n then
      if hv : b.v < n then
        match Edge.mk? ⟨b.u, hu⟩ ⟨b.v, hv⟩ with
        | some e => pure e
        | none => throw s!"lines[{j}]: both ends are bus {b.u}"
      else throw s!"lines[{j}]: there is no bus {b.v}"
    else throw s!"lines[{j}]: there is no bus {b.u}"
  checkMatrix "inverse" c.inverse (2 * n) (2 * n)
  let graph : FinGraph n := ⟨edges⟩
  let line (j : Fin graph.numEdges) : PFLineLit := c.lines.getD j.val default
  let grid : ACGrid n ℚ := ⟨graph, fun j => (line j).r.toRat, fun j => (line j).x.toRat⟩
  let kind : Fin n → PowerFlow.BusKind := fun i => kinds.getD i .slack
  let bus (i : ℕ) : PFBusLit := c.buses.getD i default
  let unknowns : Array (Interval ℚ) :=
    (Array.range n).map (fun i => ⟨vecEntry (bus i).re 0, vecEntry (bus i).re 1⟩) ++
    (Array.range n).map (fun i => ⟨vecEntry (bus i).im 0, vecEntry (bus i).im 1⟩)
  let params : Array (Interval ℚ) :=
    (Array.range n).flatMap fun i => #[g₁.getD i ⟨0, 0⟩, g₂.getD i ⟨0, 0⟩]
  let guess (k : Fin (2 * n)) : ℚ :=
    if k.val < n then vecEntry (bus k).guess 0 else vecEntry (bus (k - n)).guess 1
  let sys : Krawczyk.System (2 * n) :=
    { F := PowerFlow.equations grid kind, box := unknowns ++ params, c := guess,
      Y := fun i j => entry c.inverse i j }
  if h : sys.check = true then
    pure ⟨n, grid, kind, sys, rfl, h⟩
  else
    let names := (Array.range n).map (s!"the real part of the voltage of bus {·}") ++
      (Array.range n).map (s!"the imaginary part of the voltage of bus {·}")
    diagnose (2 * n) sys names ""
    throw "the Krawczyk test fails on the box"

/-- Parse a JSON string and `verifyPowerFlow` it. -/
def verifyPowerFlowJson (s : String) : Except String VerifiedPowerFlow := do
  let j ← Json.parse s
  let c ← fromJson? (α := PowerFlowLit) j
  verifyPowerFlow c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ElectricalPowerPowerFlow

open Englib.Run Englib.Cert

/-- Checks `ac-power-flow` certificates. -/
def checkPowerFlow : KindCheck := .custom fun kind contents report => do
  match verifyPowerFlowJson contents with
  | .ok V =>
    let evidence := ["the line data (resistance, reactance)",
      "every bus kind (a generator within its reactive limits stays pv)",
      "the loads and generations within the ranges given"]
    report true [("kind", kind), ("verdict", "unique-solution-in-box"), ("buses", V.n),
      ("lines", V.grid.graph.numEdges), ("evidenceNeeded", toJson evidence)]
      (s!"  (for every load in its range, exactly one set of voltages in the box solves the " ++
        s!"power-flow equations; buses = {V.n}, lines = {V.grid.graph.numEdges}; " ++
        s!"evidence still needed: {evidence})")
  | .error e =>
    report false [("kind", kind), ("error", e)] s!": {e}"

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "ac-power-flow", check := checkPowerFlow,
    help :=
      "  kind = ac-power-flow: for every load in its range, exactly one set of voltages in a\n" ++
      "                          box around a solver's answer solves the power flow\n" }]

end Englib.Cert.Kinds.ElectricalPowerPowerFlow
