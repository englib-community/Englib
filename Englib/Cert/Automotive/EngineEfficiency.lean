/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Automotive.FuelUse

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

* `Cert.VerifiedEngineEfficiency.efficiency_ge`: **the efficiency is at least the claim**, for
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
def EngineEfficiencyCheck (b H eta : ℚ) : Prop :=
  0 < b ∧ 0 < H ∧ eta ≤ FuelUse.efficiency b H

instance (b H eta : ℚ) : Decidable (EngineEfficiencyCheck b H eta) := by
  unfold EngineEfficiencyCheck; infer_instance

/-- A verified `engine-efficiency` certificate. -/
structure VerifiedEngineEfficiency where
  /-- Specific fuel consumption (g/kWh). -/
  b : ℚ
  /-- Lower heating value (MJ/kg). -/
  H : ℚ
  /-- Smallest efficiency claimed. -/
  eta : ℚ
  /-- **Proof** of the check. -/
  ok : EngineEfficiencyCheck b H eta

/-- **The efficiency is at least the claim**, for this consumption and any lower one. -/
theorem VerifiedEngineEfficiency.efficiency_ge (V : VerifiedEngineEfficiency) {b' : ℚ}
    (hb : 0 < b') (h : b' ≤ V.b) : V.eta ≤ FuelUse.efficiency b' V.H :=
  V.ok.2.2.trans (FuelUse.efficiency_anti hb V.ok.2.1 h)

/-- Validate a raw `engine-efficiency` certificate. -/
def verifyEngineEfficiency (c : EngineEfficiencyLit) : Except String VerifiedEngineEfficiency := do
  unless c.kind = "engine-efficiency" do
    throw s!"kind: expected \"engine-efficiency\", got \"{c.kind}\""
  checkVector "data" #[c.consumption, c.heatingValue, c.minEfficiency] 3
  let b := c.consumption.toRat
  let H := c.heatingValue.toRat
  let eta := c.minEfficiency.toRat
  if h : EngineEfficiencyCheck b H eta then
    pure ⟨b, H, eta, h⟩
  else
    unless decide (0 < b ∧ 0 < H) do throw "consumption, heatingValue: must be positive"
    let got := FuelUse.efficiency b H
    let need := if eta ≤ 0 then "" else
      s!" A consumption of {showShort (3600 / (eta * H))} g/kWh reaches it"
    throw s!"efficiency: {showShort (got * 100)}%, less than the {showShort (eta * 100)}% \
      claimed.{need}"

/-- Parse a JSON string and `verifyEngineEfficiency` it. -/
def verifyEngineEfficiencyJson (s : String) : Except String VerifiedEngineEfficiency := do
  let j ← Json.parse s
  let c ← fromJson? (α := EngineEfficiencyLit) j
  verifyEngineEfficiency c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.AutomotiveEngineEfficiency

open Englib.Run Englib.Cert

/-- Checks `engine-efficiency` certificates. -/
def checkEngineEfficiency : KindCheck := .simple fun contents => do
  let V ← verifyEngineEfficiencyJson contents
  pure ("efficiency-ok",
    s!"  ({showShort (FuelUse.efficiency V.b V.H * 100)}%; ",
    ["consumption measured at one operating point",
      "lower heating value of the fuel used"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "engine-efficiency", check := checkEngineEfficiency }]

end Englib.Cert.Kinds.AutomotiveEngineEfficiency
