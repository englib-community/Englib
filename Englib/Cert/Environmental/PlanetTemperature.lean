/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.Constants.Defs
public import Englib.Environmental.PlanetBalance.Defs

/-!
# Planet temperature certificates (JSON)

A `planet-temperature` certificate claims that a planet (or a satellite, or a surface in the sun) in
radiative balance is at most at a given temperature, and so with any higher albedo
(`Englib.Environmental.PlanetBalance`): the sunlight absorbed `S (1 − a) / 4` equals the heat
radiated `ε σ T⁴`, with the exact Stefan–Boltzmann constant `Constants.stefanBoltzmann`; the check
uses its lower bound.

```json
{ "kind": "planet-temperature", "solar": {...}, "albedo": {...}, "emissivity": {...},
  "maxTemperature": {...} }
```

Units: W/m², fractions, K.

## Main definitions

* `Cert.PlanetTemperatureLit`, `Cert.VerifiedPlanetTemperature`, `Cert.verifyPlanetTemperatureJson`.

## Main statements

* `Cert.VerifiedPlanetTemperature.temperature_le` (in
  `Englib.Cert.Environmental.PlanetTemperature.Meaning`): **every balanced temperature is at most
  the
  claim**, with this albedo and any higher one.

## Tags

certificate, JSON, radiative balance, albedo, Stefan-Boltzmann
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure PlanetTemperatureLit where
  /-- Must be `"planet-temperature"`. -/
  kind : String
  /-- Sunlight arriving (W/m²). -/
  solar : RatLit
  /-- Share reflected. -/
  albedo : RatLit
  /-- Emissivity. -/
  emissivity : RatLit
  /-- Largest temperature claimed (K). -/
  maxTemperature : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: physical data and `S (1 − a) / 4 ≤ ε σ T_max⁴` with `σ` bounded below. -/
def PlanetTemperatureCheck (S a eps Tmax : Rat) : Prop :=
  0 ≤ S ∧ 0 < eps ∧ 0 ≤ Tmax ∧ S * (1 - a) / 4 ≤ eps * Constants.stefanLo * Tmax ^ 4

instance (S a eps Tmax : Rat) : Decidable (PlanetTemperatureCheck S a eps Tmax) := by
  unfold PlanetTemperatureCheck; infer_instance

/-- A verified `planet-temperature` certificate. -/
structure VerifiedPlanetTemperature where
  /-- Sunlight arriving (W/m²). -/
  S : Rat
  /-- Share reflected. -/
  a : Rat
  /-- Emissivity. -/
  eps : Rat
  /-- Largest temperature claimed (K). -/
  Tmax : Rat
  /-- **Proof** of the check. -/
  ok : PlanetTemperatureCheck S a eps Tmax
  /-- **Proof** that the inputs are possible: no amount is negative, every share is in `[0, 1]`. -/
  possible : Possible [] [("albedo", a), ("emissivity", eps)]

/-- Validate a raw `planet-temperature` certificate. -/
def verifyPlanetTemperature (cert : PlanetTemperatureLit) :
    Except String VerifiedPlanetTemperature := do
  unless cert.kind = "planet-temperature" do
    throw s!"kind: expected \"planet-temperature\", got \"{cert.kind}\""
  checkVector "data" #[cert.solar, cert.albedo, cert.emissivity, cert.maxTemperature] 4
  let S := cert.solar.toRat
  let a := cert.albedo.toRat
  let eps := cert.emissivity.toRat
  let Tmax := cert.maxTemperature.toRat
  let hs ← possible? [] [("albedo", a), ("emissivity", eps)]
  if hok : PlanetTemperatureCheck S a eps Tmax then
    pure ⟨S, a, eps, Tmax, hok, hs.down⟩
  else
    unless decide (0 ≤ S ∧ 0 ≤ Tmax) do throw "solar, maxTemperature: must not be negative"
    unless decide (0 < eps) do throw "emissivity: must be positive"
    throw s!"temperature: the sunlight absorbed, {showShort (S * (1 - a) / 4)} W/m², is more than \
      the {showShort (eps * Constants.stefanLo * Tmax ^ 4)} W/m² radiated at {showShort Tmax} K"

/-- `verifyPlanetTemperature` of a certificate's JSON value. -/
def verifyPlanetTemperatureOfJson (j : Json) : Except String VerifiedPlanetTemperature := do
  let cert ← fromJson? (α := PlanetTemperatureLit) j
  verifyPlanetTemperature cert

/-- Parse a JSON string and `verifyPlanetTemperature` it. -/
def verifyPlanetTemperatureJson (s : String) : Except String VerifiedPlanetTemperature := do
  let j ← Json.parse s
  verifyPlanetTemperatureOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.EnvironmentalPlanetTemperature

open Englib.Run Englib.Cert

/-- Checks `planet-temperature` certificates. -/
def checkPlanetTemperature : KindCheck := .json fun j => do
  let V ← verifyPlanetTemperatureOfJson j
  pure ("temperature-ok",
    s!"  (absorbed {showShort (V.S * (1 - V.a) / 4)} W/m²; ",
    ["a sphere at one uniform temperature: no atmosphere layers, no day and night",
      "albedo and emissivity averaged over the surface"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "planet-temperature", check := checkPlanetTemperature }]

end Englib.Cert.Kinds.EnvironmentalPlanetTemperature
