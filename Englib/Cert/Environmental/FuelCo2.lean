/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Environmental.Combustion.Defs

/-!
# Fuel CO₂ cap certificates (JSON)

A `fuel-co2` certificate claims that burning a mass of fuel emits at most a cap of CO₂, and so does
burning less (`Englib.Environmental.Combustion`): all the carbon becomes CO₂, so the emission is `m
c M_CO₂ / M_C`. The molar masses are inputs, with their source.

```json
{ "kind": "fuel-co2", "fuel": {...}, "carbonShare": {...}, "co2Molar": {...}, "carbonMolar":
  {...}, "cap": {...} }
```

Units: one mass unit for the fuel and the cap; the carbon share is a fraction; g/mol for both molar
masses.

## Main definitions

* `Cert.FuelCo2Lit`, `Cert.VerifiedFuelCo2`, `Cert.verifyFuelCo2Json`.

## Main statements

* `Cert.VerifiedFuelCo2.co2_le` (in `Englib.Cert.Environmental.FuelCo2.Meaning`): **the emission is
  at most the cap**, for this mass of fuel and
  any smaller one.

## Tags

certificate, JSON, CO2 emission, fuel, carbon content
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure FuelCo2Lit where
  /-- Must be `"fuel-co2"`. -/
  kind : String
  /-- Mass of fuel burnt. -/
  fuel : RatLit
  /-- Share of carbon in the fuel, by mass. -/
  carbonShare : RatLit
  /-- Molar mass of CO₂ (g/mol). -/
  co2Molar : RatLit
  /-- Molar mass of carbon (g/mol). -/
  carbonMolar : RatLit
  /-- Largest emission claimed. -/
  cap : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: physical data and the emission at most the cap. -/
def FuelCo2Check (m cs Mco2 Mc E : Rat) : Prop :=
  0 < cs ∧ 0 < Mco2 ∧ 0 < Mc ∧ Combustion.co2Q m cs Mco2 Mc ≤ E

instance (m cs Mco2 Mc E : Rat) : Decidable (FuelCo2Check m cs Mco2 Mc E) := by
  unfold FuelCo2Check; infer_instance

/-- A verified `fuel-co2` certificate. -/
structure VerifiedFuelCo2 where
  /-- Mass of fuel burnt. -/
  m : Rat
  /-- Share of carbon in the fuel, by mass. -/
  cs : Rat
  /-- Molar mass of CO₂ (g/mol). -/
  Mco2 : Rat
  /-- Molar mass of carbon (g/mol). -/
  Mc : Rat
  /-- Largest emission claimed. -/
  E : Rat
  /-- **Proof** of the check. -/
  ok : FuelCo2Check m cs Mco2 Mc E
  /-- **Proof** that the inputs are possible: no amount is negative, every share is in `[0, 1]`. -/
  possible : Possible [("fuel", m)]

/-- Validate a raw `fuel-co2` certificate. -/
def verifyFuelCo2 (c : FuelCo2Lit) : Except String VerifiedFuelCo2 := do
  unless c.kind = "fuel-co2" do
    throw s!"kind: expected \"fuel-co2\", got \"{c.kind}\""
  checkVector "data" #[c.fuel, c.carbonShare, c.co2Molar, c.carbonMolar, c.cap] 5
  let m := c.fuel.toRat
  let cs := c.carbonShare.toRat
  let Mco2 := c.co2Molar.toRat
  let Mc := c.carbonMolar.toRat
  let E := c.cap.toRat
  let hs ← possible? [("fuel", m)]
  if h : FuelCo2Check m cs Mco2 Mc E then
    pure ⟨m, cs, Mco2, Mc, E, h, hs.down⟩
  else
    unless decide (0 < cs ∧ 0 < Mco2 ∧ 0 < Mc) do
      throw "carbonShare, co2Molar, carbonMolar: must be positive"
    let got := Combustion.co2Q m cs Mco2 Mc
    throw s!"CO₂: {showShort got}, above the cap of {showShort E}{beyondText got E}. At most \
      {showShort (E * Mc / (cs * Mco2))} of fuel stays within it"

/-- `verifyFuelCo2` of a certificate's JSON value. -/
def verifyFuelCo2OfJson (j : Json) : Except String VerifiedFuelCo2 := do
  let c ← fromJson? (α := FuelCo2Lit) j
  verifyFuelCo2 c

/-- Parse a JSON string and `verifyFuelCo2` it. -/
def verifyFuelCo2Json (s : String) : Except String VerifiedFuelCo2 := do
  let j ← Json.parse s
  verifyFuelCo2OfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.EnvironmentalFuelCo2

open Englib.Run Englib.Cert

/-- Checks `fuel-co2` certificates. -/
def checkFuelCo2 : KindCheck := .json fun j => do
  let V ← verifyFuelCo2OfJson j
  pure ("within-cap",
    s!"  ({showShort (Combustion.co2Q V.m V.cs V.Mco2 V.Mc)} CO₂; ",
    ["all the carbon burnt to CO2: unburnt carbon and CO lower the figure",
      "the carbon share measured for this fuel"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "fuel-co2", check := checkFuelCo2 }]

end Englib.Cert.Kinds.EnvironmentalFuelCo2
