/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Automotive.ChargeTime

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

* `Cert.VerifiedChargeTime.within`: **the charge takes at most the time claimed**.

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
def ChargeTimeCheck (E P eta T : ℚ) : Prop :=
  0 ≤ E ∧ 0 < P ∧ 0 < eta ∧ ChargeTime.time E P eta ≤ T

instance (E P eta T : ℚ) : Decidable (ChargeTimeCheck E P eta T) := by
  unfold ChargeTimeCheck; infer_instance

/-- A verified `charge-time` certificate. -/
structure VerifiedChargeTime where
  /-- Energy to charge (kWh). -/
  E : ℚ
  /-- Charger power (kW). -/
  P : ℚ
  /-- Charging efficiency. -/
  eta : ℚ
  /-- Longest time claimed (h). -/
  T : ℚ
  /-- **Proof** of the check. -/
  ok : ChargeTimeCheck E P eta T

/-- **The charge takes at most the time claimed**, and so with any more powerful charger. -/
theorem VerifiedChargeTime.within (V : VerifiedChargeTime) {P' : ℚ} (h : V.P ≤ P') :
    ChargeTime.time V.E P' V.eta ≤ V.T := by
  obtain ⟨hE, hP, hη, hT⟩ := V.ok
  exact (ChargeTime.time_anti hE hP hη h).trans hT

/-- Validate a raw `charge-time` certificate. -/
def verifyChargeTime (cert : ChargeTimeLit) : Except String VerifiedChargeTime := do
  unless cert.kind = "charge-time" do
    throw s!"kind: expected \"charge-time\", got \"{cert.kind}\""
  checkVector "data" #[cert.energy, cert.power, cert.efficiency, cert.maxTime] 4
  let E := cert.energy.toRat
  let P := cert.power.toRat
  let eta := cert.efficiency.toRat
  let T := cert.maxTime.toRat
  if hok : ChargeTimeCheck E P eta T then
    pure ⟨E, P, eta, T, hok⟩
  else
    unless decide (0 ≤ E) do throw "energy: must not be negative"
    unless decide (0 < P ∧ 0 < eta) do throw "power, efficiency: must be positive"
    throw s!"time: {showShort (ChargeTime.time E P eta)} h, more than the {showShort T} h claimed. \
      {showShort (E / (T * eta))} kW does it"

/-- Parse a JSON string and `verifyChargeTime` it. -/
def verifyChargeTimeJson (s : String) : Except String VerifiedChargeTime := do
  let j ← Json.parse s
  let cert ← fromJson? (α := ChargeTimeLit) j
  verifyChargeTime cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.AutomotiveChargeTime

open Englib.Run Englib.Cert

/-- Checks `charge-time` certificates. -/
def checkChargeTime : KindCheck := .simple fun contents => do
  let V ← verifyChargeTimeJson contents
  pure ("within",
    s!"  ({showShort (ChargeTime.time V.E V.P V.eta)} h; ",
    ["constant power: charging slows near full, so the bulk of a charge only",
      "the charger and the car both limit the power"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "charge-time", check := checkChargeTime }]

end Englib.Cert.Kinds.AutomotiveChargeTime
