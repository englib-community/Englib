/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Manufacturing.Capability.Defs
public import Std.Data.HashMap

/-!
# Machine certificates (JSON)

A `machines` certificate lists machines with their limits, and parts with the machine that
makes each and the values it needs. It claims every value is within the machine's limits.

```json
{ "kind": "machines",
  "machines": [ { "name": "press brake PB-100",
                  "limits": [ { "property": "length", "unit": "mm", "max": {} },
                              { "property": "inside bend radius", "unit": "mm", "min": {} } ] } ],
  "parts": [ { "name": "bracket", "machine": "press brake PB-100",
               "needs": [ { "property": "length", "value": {} } ] } ] }
```

Each need's value is in the unit of the machine's limit for that property.

## Main definitions

* `Cert.MachinesLit`, `Cert.VerifiedMachines`, `Cert.verifyMachinesJson`.

## Main statements

* `Cert.VerifiedMachines.within` (in `Englib.Cert.Manufacturing.Capability.Meaning`): every value a
  part needs is within its machine's limits.

## Tags

certificate, JSON, machine capability, design for manufacture
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- A machine's limit for one property (raw). -/
structure LimitLit where
  /-- The property, such as `length`. -/
  property : String
  /-- Its unit. -/
  unit : Option String := none
  /-- The smallest value the machine can do, if any. -/
  min : Option RatLit := none
  /-- The largest value the machine can do, if any. -/
  max : Option RatLit := none
  deriving FromJson, ToJson, Repr, Inhabited

/-- A machine (raw). -/
structure MachineLit where
  /-- Its name. -/
  name : String
  /-- Its limits. -/
  limits : Array LimitLit
  deriving FromJson, ToJson, Repr, Inhabited

/-- A value a part needs (raw). -/
structure NeedLit where
  /-- The property. -/
  property : String
  /-- The value. -/
  value : RatLit
  deriving FromJson, ToJson, Repr, Inhabited

/-- A part (raw). -/
structure MadePartLit where
  /-- Its name. -/
  name : String
  /-- The machine that makes it. -/
  machine : String
  /-- What it needs. -/
  needs : Array NeedLit
  deriving FromJson, ToJson, Repr, Inhabited

/-- Raw (untrusted) certificate. -/
structure MachinesLit where
  /-- Must be `"machines"`. -/
  kind : String
  /-- The machines. -/
  machines : Array MachineLit
  /-- The parts. -/
  parts : Array MadePartLit
  deriving FromJson, ToJson, Repr

/-- A verified machines certificate. -/
structure VerifiedMachines where
  /-- Every need, with its machine's limits. -/
  needs : Array Capability.Need
  /-- **Proof** of the check. -/
  ok : Capability.Check needs
  /-- The report. -/
  text : String

/-- How many problems a refusal lists at most. -/
def machinesShown : Nat := 5

/-- A machine's limits, by property. -/
def limitTable (m : MachineLit) : Std.HashMap String LimitLit :=
  m.limits.foldl (fun t l => t.insert l.property l) {}

/-- The need with the machine's limits for it, or why it cannot be checked. -/
def needWith (t : Std.HashMap String LimitLit) (mName : String) (nd : NeedLit) :
    Except String (Capability.Need × String) := do
  let some l := t.get? nd.property
    | throw s!"\"{mName}\" has no limit for {nd.property}"
  let unit := match l.unit with | some u => s!" {u}" | none => ""
  pure (⟨nd.value.toRat, l.min.map (·.toRat), l.max.map (·.toRat)⟩, unit)

/-- What is wrong with one need, in words, or nothing. -/
def needProblem (x : Capability.Need) (prop unit : String) : Option String :=
  match x.lo, x.hi with
  | some l, _ => if x.value < l then
      some s!"{prop} {showShort x.value}{unit} is below its smallest, {showShort l}{unit}"
    else match x.hi with
      | some h => if h < x.value then
          some s!"{prop} {showShort x.value}{unit} is above its largest, {showShort h}{unit}"
        else none
      | none => none
  | none, some h => if h < x.value then
      some s!"{prop} {showShort x.value}{unit} is above its largest, {showShort h}{unit}"
    else none
  | none, none => none

/-- Validate a raw `machines` certificate. -/
def verifyMachines (c : MachinesLit) : Except String VerifiedMachines := do
  unless c.kind = "machines" do throw s!"kind: expected \"machines\", got \"{c.kind}\""
  if c.parts.isEmpty then throw "parts: none given"
  let mut tables : Std.HashMap String (Std.HashMap String LimitLit) := {}
  for m in c.machines do
    if tables.contains m.name then throw s!"machines: \"{m.name}\" is listed twice"
    for l in m.limits do
      if l.min.isNone && l.max.isNone then
        throw s!"{m.name}: {l.property}: give a min or a max"
      for q in [l.min, l.max] do
        if let some v := q then checkVector s!"{m.name}: {l.property}" #[v] 1
    let table := limitTable m
    unless table.size = m.limits.size do
      throw s!"machines: \"{m.name}\" has two limits for the same property"
    tables := tables.insert m.name table
  let mut needs : Array Capability.Need := #[]
  let mut bad : Array String := #[]
  for p in c.parts do
    let some t := tables.get? p.machine
      | throw s!"part \"{p.name}\": there is no machine \"{p.machine}\" in \"machines\""
    let mut probs : Array String := #[]
    for nd in p.needs do
      checkVector s!"{p.name}: {nd.property}" #[nd.value] 1
      match needWith t p.machine nd with
      | .error e => probs := probs.push e
      | .ok (x, unit) =>
        needs := needs.push x
        if let some e := needProblem x nd.property unit then probs := probs.push e
    unless probs.isEmpty do
      -- other machines that can make it
      let others := c.machines.toList.filter fun m => m.name != p.machine &&
        p.needs.all fun nd => match needWith (limitTable m) m.name nd with
          | .ok (x, _) => decide (Capability.Within x)
          | .error _ => false
      let fix := match others with
        | [] => "Fix: change the design, or find a machine that can do it"
        | ms =>
          let names := (ms.take machinesShown).map fun (m : MachineLit) => s!"\"{m.name}\""
          s!"Fix: make it on {", ".intercalate names}, which can, or change the design"
      bad := bad.push s!"\"{p.name}\" cannot be made on \"{p.machine}\": \
        {"; ".intercalate probs.toList}. {fix}"
  unless bad.isEmpty do
    let more := if bad.size > machinesShown then s!" (and {bad.size - machinesShown} more)"
      else ""
    throw s!"{" — ".intercalate (bad.toList.take machinesShown)}{more}"
  needSome "parts.needs" "need" needs.size
  if h : Capability.Check needs then
    pure ⟨needs, h, s!"{c.parts.size} parts, each within the limits of its machine \
      ({needs.size} values checked)"⟩
  else throw "machines: the check does not close (a problem in the checker: please report)"

/-- `verifyMachines` of a certificate's JSON value. -/
def verifyMachinesOfJson (j : Json) : Except String VerifiedMachines := do
  let c ← fromJson? (α := MachinesLit) j
  verifyMachines c

/-- Parse a JSON string and `verifyMachines` it. -/
def verifyMachinesJson (s : String) : Except String VerifiedMachines := do
  let j ← Json.parse s
  verifyMachinesOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ManufacturingCapability

open Englib.Run Englib.Cert

/-- Checks `machines` certificates. -/
def checkMachines : KindCheck := .json fun j => do
  let V ← verifyMachinesOfJson j
  pure ("within-machine-limits", s!"  ({V.text}; ",
    ["each machine's limits (from its maker or the shop)", "each part's values"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "machines", check := checkMachines }]

end Englib.Cert.Kinds.ManufacturingCapability
