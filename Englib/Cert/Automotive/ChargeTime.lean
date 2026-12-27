/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Automotive.ChargeTime.Defs

/-!
# Charging time certificates (JSON)

A `charge-time` certificate claims that charging an energy at a power takes at most a time, and so
with any more powerful charger (`Englib.Automotive.ChargeTime`): `E / (P η)`.

```json
{ "kind": "charge-time", "energy": {...}, "power": {...}, "efficiency": {...}, "maxTime": {...} }
```

Units: kWh, kW, h.

## Main definitions

* `Cert.ChargeTimeLit`, `Cert.VerifiedChargeTime`, `Cert.verifyChargeTimeJson`.

## Main statements

* `Cert.VerifiedChargeTime.within` (in `Englib.Cert.Automotive.ChargeTime.Meaning`): **the charge
  takes at most the time claimed**.

## Tags

certificate, JSON, charging, electric vehicle, charger
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure ChargeTimeLit where
  /-- Must be `"charge-time"`. -/
  kind : String
  /-- Energy to charge (kWh). -/
  energy : RatLit
  /-- Charger power (kW). -/
  power : RatLit
  /-- Charging efficiency. -/
  efficiency : RatLit
  /-- Longest time claimed (h). -/
  maxTime : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: energy not negative, positive power and efficiency, and the time at most the claim.
-/
def ChargeTimeCheck (E P eta T : Rat) : Prop :=
  0 ≤ E ∧ 0 < P ∧ 0 < eta ∧ ChargeTime.timeQ E P eta ≤ T

instance (E P eta T : Rat) : Decidable (ChargeTimeCheck E P eta T) := by
  unfold ChargeTimeCheck; infer_instance

/-- A verified `charge-time` certificate. -/
structure VerifiedChargeTime where
  /-- Energy to charge (kWh). -/
  E : Rat
  /-- Charger power (kW). -/
  P : Rat
  /-- Charging efficiency. -/
  eta : Rat
  /-- Longest time claimed (h). -/
  T : Rat
  /-- **Proof** of the check. -/
  ok : ChargeTimeCheck E P eta T
  /-- **Proof** that the inputs are possible: no amount is negative, every share is in `[0, 1]`. -/
  possible : Possible [] [("efficiency", eta)]

/-- Validate a raw `charge-time` certificate. -/
def verifyChargeTime (cert : ChargeTimeLit) : Except String VerifiedChargeTime := do
  unless cert.kind = "charge-time" do
    throw s!"kind: expected \"charge-time\", got \"{cert.kind}\""
  checkVector "data" #[cert.energy, cert.power, cert.efficiency, cert.maxTime] 4
  let E := cert.energy.toRat
  let P := cert.power.toRat
  let eta := cert.efficiency.toRat
  let T := cert.maxTime.toRat
  let hs ← possible? [] [("efficiency", eta)]
  if hok : ChargeTimeCheck E P eta T then
    pure ⟨E, P, eta, T, hok, hs.down⟩
  else
    unless decide (0 ≤ E) do throw "energy: must not be negative"
    unless decide (0 < P ∧ 0 < eta) do throw "power, efficiency: must be positive"
    throw s!"time: {showShort (ChargeTime.timeQ E P eta)} h, more than the {showShort T} h \
      claimed. \
      {showShort (E / (T * eta))} kW does it"

/-- `verifyChargeTime` of a certificate's JSON value. -/
def verifyChargeTimeOfJson (j : Json) : Except String VerifiedChargeTime := do
  let cert ← fromJson? (α := ChargeTimeLit) j
  verifyChargeTime cert

/-- Parse a JSON string and `verifyChargeTime` it. -/
def verifyChargeTimeJson (s : String) : Except String VerifiedChargeTime := do
  let j ← Json.parse s
  verifyChargeTimeOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.AutomotiveChargeTime

open Englib.Run Englib.Cert

/-- Checks `charge-time` certificates. -/
def checkChargeTime : KindCheck := .json fun j => do
  let V ← verifyChargeTimeOfJson j
  pure ("within",
    s!"  ({showShort (ChargeTime.timeQ V.E V.P V.eta)} h; ",
    ["constant power: charging slows near full, so the bulk of a charge only",
      "the charger and the car both limit the power"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "charge-time", check := checkChargeTime }]

end Englib.Cert.Kinds.AutomotiveChargeTime
