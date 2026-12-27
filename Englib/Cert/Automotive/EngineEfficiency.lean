/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Automotive.FuelUse.Defs

/-!
# Engine efficiency certificates (JSON)

An `engine-efficiency` certificate claims that an engine with a specific fuel consumption `b`
(g/kWh) on a fuel of heating value `H` (MJ/kg) has at least a given efficiency, and so does every
engine that burns less fuel per kWh (`Englib.Automotive.FuelUse`): the efficiency is `3600 / (b H)`.

```json
{ "kind": "engine-efficiency", "consumption": {...}, "heatingValue": {...}, "minEfficiency": {...}
  }
```

Units: g/kWh, MJ/kg (that is kJ/g), a fraction.

## Main definitions

* `Cert.EngineEfficiencyLit`, `Cert.VerifiedEngineEfficiency`, `Cert.verifyEngineEfficiencyJson`.

## Main statements

* `Cert.VerifiedEngineEfficiency.efficiency_ge` (in
  `Englib.Cert.Automotive.EngineEfficiency.Meaning`): **the efficiency is at least the claim**, for
  this consumption and any lower one.

## Tags

certificate, JSON, engine efficiency, specific fuel consumption
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure EngineEfficiencyLit where
  /-- Must be `"engine-efficiency"`. -/
  kind : String
  /-- Specific fuel consumption (g/kWh). -/
  consumption : RatLit
  /-- Lower heating value (MJ/kg). -/
  heatingValue : RatLit
  /-- Smallest efficiency claimed. -/
  minEfficiency : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: positive data and the efficiency at least the claim. -/
def EngineEfficiencyCheck (b H eta : Rat) : Prop :=
  0 < b ∧ 0 < H ∧ eta ≤ FuelUse.efficiencyQ b H

instance (b H eta : Rat) : Decidable (EngineEfficiencyCheck b H eta) := by
  unfold EngineEfficiencyCheck; infer_instance

/-- A verified `engine-efficiency` certificate. -/
structure VerifiedEngineEfficiency where
  /-- Specific fuel consumption (g/kWh). -/
  b : Rat
  /-- Lower heating value (MJ/kg). -/
  H : Rat
  /-- Smallest efficiency claimed. -/
  eta : Rat
  /-- **Proof** of the check. -/
  ok : EngineEfficiencyCheck b H eta
  /-- **Proof** that the inputs are possible: no amount is negative, every share is in `[0, 1]`. -/
  possible : Possible [] [("efficiency computed", FuelUse.efficiencyQ b H)]

/-- Validate a raw `engine-efficiency` certificate. -/
def verifyEngineEfficiency (c : EngineEfficiencyLit) : Except String VerifiedEngineEfficiency := do
  unless c.kind = "engine-efficiency" do
    throw s!"kind: expected \"engine-efficiency\", got \"{c.kind}\""
  checkVector "data" #[c.consumption, c.heatingValue, c.minEfficiency] 3
  let b := c.consumption.toRat
  let H := c.heatingValue.toRat
  let eta := c.minEfficiency.toRat
  let hs ← possible? [] [("efficiency computed", FuelUse.efficiencyQ b H)]
  if h : EngineEfficiencyCheck b H eta then
    pure ⟨b, H, eta, h, hs.down⟩
  else
    unless decide (0 < b ∧ 0 < H) do throw "consumption, heatingValue: must be positive"
    let got := FuelUse.efficiencyQ b H
    let need := if eta ≤ 0 then "" else
      s!" A consumption of {showShort (3600 / (eta * H))} g/kWh reaches it"
    throw s!"efficiency: {showShort (got * 100)}%, less than the {showShort (eta * 100)}% \
      claimed.{need}"

/-- `verifyEngineEfficiency` of a certificate's JSON value. -/
def verifyEngineEfficiencyOfJson (j : Json) : Except String VerifiedEngineEfficiency := do
  let c ← fromJson? (α := EngineEfficiencyLit) j
  verifyEngineEfficiency c

/-- Parse a JSON string and `verifyEngineEfficiency` it. -/
def verifyEngineEfficiencyJson (s : String) : Except String VerifiedEngineEfficiency := do
  let j ← Json.parse s
  verifyEngineEfficiencyOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.AutomotiveEngineEfficiency

open Englib.Run Englib.Cert

/-- Checks `engine-efficiency` certificates. -/
def checkEngineEfficiency : KindCheck := .json fun j => do
  let V ← verifyEngineEfficiencyOfJson j
  pure ("efficiency-ok",
    s!"  ({showShort (FuelUse.efficiencyQ V.b V.H * 100)}%; ",
    ["consumption measured at one operating point",
      "lower heating value of the fuel used"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "engine-efficiency", check := checkEngineEfficiency }]

end Englib.Cert.Kinds.AutomotiveEngineEfficiency
