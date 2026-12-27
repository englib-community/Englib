/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Automotive.Regen.Defs

/-!
# Regenerative braking certificates (JSON)

A `regen-energy` certificate claims that regenerative braking returns at least an energy when a
vehicle slows down, never more than the kinetic energy released (`Englib.Automotive.Regen`): `η m
(v₁² − v₂²) / 2`.

```json
{ "kind": "regen-energy", "efficiency": {...}, "mass": {...}, "fromSpeed": {...}, "toSpeed":
  {...}, "minEnergy": {...} }
```

Units: kg, m/s, J.

## Main definitions

* `Cert.RegenEnergyLit`, `Cert.VerifiedRegenEnergy`, `Cert.verifyRegenEnergyJson`.

## Main statements

* `Cert.VerifiedRegenEnergy.returns` (in `Englib.Cert.Automotive.Regen.Meaning`): **the battery gets
  at least the energy claimed**.

## Tags

certificate, JSON, regenerative braking, energy, electric vehicle
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure RegenEnergyLit where
  /-- Must be `"regen-energy"`. -/
  kind : String
  /-- Efficiency from wheel to battery. -/
  efficiency : RatLit
  /-- Vehicle mass (kg). -/
  mass : RatLit
  /-- Speed before (m/s). -/
  fromSpeed : RatLit
  /-- Speed after (m/s). -/
  toSpeed : RatLit
  /-- Smallest energy claimed (J). -/
  minEnergy : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: `η ≤ 1`, energy released not negative and the energy returned at least the claim. -/
def RegenEnergyCheck (eta m v1 v2 E : Rat) : Prop :=
  eta ≤ 1 ∧ 0 ≤ m * (v1 ^ 2 - v2 ^ 2) / 2 ∧ E ≤ Regen.recoveredQ eta m v1 v2

instance (eta m v1 v2 E : Rat) : Decidable (RegenEnergyCheck eta m v1 v2 E) := by
  unfold RegenEnergyCheck; infer_instance

/-- A verified `regen-energy` certificate. -/
structure VerifiedRegenEnergy where
  /-- Efficiency from wheel to battery. -/
  eta : Rat
  /-- Vehicle mass (kg). -/
  m : Rat
  /-- Speed before (m/s). -/
  v1 : Rat
  /-- Speed after (m/s). -/
  v2 : Rat
  /-- Smallest energy claimed (J). -/
  E : Rat
  /-- **Proof** of the check. -/
  ok : RegenEnergyCheck eta m v1 v2 E
  /-- **Proof** that the inputs are possible: no amount is negative, every share is in `[0, 1]`. -/
  possible : Possible [("mass", m)] [("efficiency", eta)]

/-- Validate a raw `regen-energy` certificate. -/
def verifyRegenEnergy (cert : RegenEnergyLit) : Except String VerifiedRegenEnergy := do
  unless cert.kind = "regen-energy" do
    throw s!"kind: expected \"regen-energy\", got \"{cert.kind}\""
  checkVector "data" #[cert.efficiency, cert.mass, cert.fromSpeed, cert.toSpeed, cert.minEnergy] 5
  let eta := cert.efficiency.toRat
  let m := cert.mass.toRat
  let v1 := cert.fromSpeed.toRat
  let v2 := cert.toSpeed.toRat
  let E := cert.minEnergy.toRat
  let hs ← possible? [("mass", m)] [("efficiency", eta)]
  if hok : RegenEnergyCheck eta m v1 v2 E then
    pure ⟨eta, m, v1, v2, E, hok, hs.down⟩
  else
    unless decide (eta ≤ 1) do throw "efficiency: at most 1"
    unless decide (0 ≤ m * (v1 ^ 2 - v2 ^ 2) / 2) do
      throw "fromSpeed, toSpeed: the vehicle must slow down"
    throw s!"energy: {showShort (Regen.recoveredQ eta m v1 v2)} J returned, less than the \
      {showShort E} \
      J claimed"

/-- `verifyRegenEnergy` of a certificate's JSON value. -/
def verifyRegenEnergyOfJson (j : Json) : Except String VerifiedRegenEnergy := do
  let cert ← fromJson? (α := RegenEnergyLit) j
  verifyRegenEnergy cert

/-- Parse a JSON string and `verifyRegenEnergy` it. -/
def verifyRegenEnergyJson (s : String) : Except String VerifiedRegenEnergy := do
  let j ← Json.parse s
  verifyRegenEnergyOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.AutomotiveRegen

open Englib.Run Englib.Cert

/-- Checks `regen-energy` certificates. -/
def checkRegenEnergy : KindCheck := .json fun j => do
  let V ← verifyRegenEnergyOfJson j
  pure ("returns",
    s!"  ({showShort (Regen.recoveredQ V.eta V.m V.v1 V.v2)} J; ",
    ["the efficiency covers motor, inverter and battery together",
      "drag, rolling and friction brakes take part of the energy first"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "regen-energy", check := checkRegenEnergy }]

end Englib.Cert.Kinds.AutomotiveRegen
