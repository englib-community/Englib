/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.OtherEngineering.Conveyor.Defs

/-!
# Conveyor certificates (JSON)

A `conveyor` certificate claims that a belt conveyor carries at least a required mass flow.

```json
{ "kind": "conveyor", "density": {}, "area": {}, "speed": {}, "demand": {} }
```

Units: kg/m³ (bulk density), m² (filled cross-section), m/s, kg/s. The filled cross-section
depends on the belt and the material and is an input.

## Main definitions

* `Cert.ConveyorLit`, `Cert.VerifiedConveyor`, `Cert.verifyConveyorJson`.

## Main statements

* `Cert.VerifiedConveyor.fast_enough` (in `Englib.Cert.OtherEngineering.Conveyor.Meaning`): **the
  belt runs at least at `Q / (ρ A)`**.

## Tags

certificate, JSON, conveyor, bulk material
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure ConveyorLit where
  /-- Must be `"conveyor"`. -/
  kind : String
  /-- Bulk density (kg/m³). -/
  density : RatLit
  /-- Filled cross-section (m²). -/
  area : RatLit
  /-- Belt speed (m/s). -/
  speed : RatLit
  /-- Mass flow required (kg/s). -/
  demand : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified conveyor certificate. -/
structure VerifiedConveyor where
  /-- Bulk density. -/
  ρ : Rat
  /-- Filled cross-section. -/
  A : Rat
  /-- Speed. -/
  v : Rat
  /-- Demand. -/
  Q : Rat
  /-- **Proof** of the check. -/
  ok : 0 < ρ ∧ 0 < A ∧ Q ≤ Conveyor.flowQ ρ A v

/-- Validate a raw `conveyor` certificate. -/
def verifyConveyor (c : ConveyorLit) : Except String VerifiedConveyor := do
  unless c.kind = "conveyor" do throw s!"kind: expected \"conveyor\", got \"{c.kind}\""
  checkVector "data" #[c.density, c.area, c.speed, c.demand] 4
  let ρ := c.density.toRat
  let A := c.area.toRat
  let v := c.speed.toRat
  let Q := c.demand.toRat
  if h : 0 < ρ ∧ 0 < A ∧ Q ≤ Conveyor.flowQ ρ A v then pure ⟨ρ, A, v, Q, h⟩
  else
    unless decide (0 < ρ ∧ 0 < A) do throw "density, area: must be positive"
    throw s!"the belt carries {showDec (Conveyor.flowQ ρ A v) 2} kg/s; a speed of at least {
      showDecUp (Q / (ρ * A)) 3} m/s is needed"

/-- `verifyConveyor` of a certificate's JSON value. -/
def verifyConveyorOfJson (j : Json) : Except String VerifiedConveyor := do
  let c ← fromJson? (α := ConveyorLit) j
  verifyConveyor c

/-- Parse a JSON string and `verifyConveyor` it. -/
def verifyConveyorJson (s : String) : Except String VerifiedConveyor := do
  let j ← Json.parse s
  verifyConveyorOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.OtherEngineeringConveyor

open Englib.Run Englib.Cert

/-- Checks `conveyor` certificates. -/
def checkConveyor : KindCheck := .json fun j => do
  let V ← verifyConveyorOfJson j
  pure ("enough-flow",
    s!"  ({V.v} m/s; ",
    ["bulk density of the material", "filled cross-section of the belt"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "conveyor", check := checkConveyor }]

end Englib.Cert.Kinds.OtherEngineeringConveyor
