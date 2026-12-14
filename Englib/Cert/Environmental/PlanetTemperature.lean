/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Environmental.PlanetBalance

/-!
# Planet temperature certificates (JSON)

A `planet-temperature` certificate claims that a planet (or a satellite, or a surface in the sun) in
radiative balance is at most at a given temperature, and so with any higher albedo
(`Englib.Environmental.PlanetBalance`): the sunlight absorbed `S (1 − a) / 4` equals the heat
radiated `ε σ T⁴`. The Stefan–Boltzmann constant `σ` is an input, with its source.

```json
{ "kind": "planet-temperature", "solar": {...}, "albedo": {...}, "emissivity": {...}, "sigma":
  {...}, "maxTemperature": {...} }
```

Units: W/m², fractions, W/m²/K⁴, K.

## Main definitions

* `Cert.PlanetTemperatureLit`, `Cert.VerifiedPlanetTemperature`, `Cert.verifyPlanetTemperatureJson`.

## Main statements

* `Cert.VerifiedPlanetTemperature.temperature_le`: **every balanced temperature is at most the
  claim**, with this albedo and any higher one.

## Tags

certificate, JSON, radiative balance, albedo, Stefan-Boltzmann
-/

@[expose] public section

open Lean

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
  /-- Stefan–Boltzmann constant (W/m²/K⁴). -/
  sigma : RatLit
  /-- Largest temperature claimed (K). -/
  maxTemperature : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: physical data and `S (1 − a) / 4 ≤ ε σ T_max⁴`. -/
def PlanetTemperatureCheck (S a eps sigma Tmax : ℚ) : Prop :=
  0 ≤ S ∧ 0 < eps ∧ 0 < sigma ∧ 0 ≤ Tmax ∧ S * (1 - a) / 4 ≤ eps * sigma * Tmax ^ 4

instance (S a eps sigma Tmax : ℚ) : Decidable (PlanetTemperatureCheck S a eps sigma Tmax) := by
  unfold PlanetTemperatureCheck; infer_instance

/-- A verified `planet-temperature` certificate. -/
structure VerifiedPlanetTemperature where
  /-- Sunlight arriving (W/m²). -/
  S : ℚ
  /-- Share reflected. -/
  a : ℚ
  /-- Emissivity. -/
  eps : ℚ
  /-- Stefan–Boltzmann constant (W/m²/K⁴). -/
  sigma : ℚ
  /-- Largest temperature claimed (K). -/
  Tmax : ℚ
  /-- **Proof** of the check. -/
  ok : PlanetTemperatureCheck S a eps sigma Tmax

/-- **Every balanced temperature is at most the claim**, with this albedo and any higher one. -/
theorem VerifiedPlanetTemperature.temperature_le (V : VerifiedPlanetTemperature) {a' T : ℚ}
    (ha : V.a ≤ a') (hT : 0 ≤ T) (h : PlanetBalance.Balanced V.S a' V.eps V.sigma T) :
    T ≤ V.Tmax := by
  obtain ⟨hS, he, hs, hTm, hc⟩ := V.ok
  unfold PlanetBalance.Balanced at h
  have h1 : V.S * (1 - a') / 4 ≤ V.S * (1 - V.a) / 4 := by nlinarith
  have h4 : T ^ 4 ≤ V.Tmax ^ 4 := by
    have hes : 0 < V.eps * V.sigma := mul_pos he hs
    have : V.eps * V.sigma * T ^ 4 ≤ V.eps * V.sigma * V.Tmax ^ 4 := by linarith
    exact le_of_mul_le_mul_left this hes
  exact (pow_le_pow_iff_left₀ hT hTm (by norm_num)).1 h4

/-- Validate a raw `planet-temperature` certificate. -/
def verifyPlanetTemperature (c : PlanetTemperatureLit) :
    Except String VerifiedPlanetTemperature := do
  unless c.kind = "planet-temperature" do
    throw s!"kind: expected \"planet-temperature\", got \"{c.kind}\""
  checkVector "data" #[c.solar, c.albedo, c.emissivity, c.sigma, c.maxTemperature] 5
  let S := c.solar.toRat
  let a := c.albedo.toRat
  let eps := c.emissivity.toRat
  let sigma := c.sigma.toRat
  let Tmax := c.maxTemperature.toRat
  if h : PlanetTemperatureCheck S a eps sigma Tmax then
    pure ⟨S, a, eps, sigma, Tmax, h⟩
  else
    unless decide (0 ≤ S ∧ 0 ≤ Tmax) do throw "solar, maxTemperature: must not be negative"
    unless decide (0 < eps ∧ 0 < sigma) do throw "emissivity, sigma: must be positive"
    throw s!"temperature: the sunlight absorbed, {showShort (S * (1 - a) / 4)} W/m², is more than \
      the {showShort (eps * sigma * Tmax ^ 4)} W/m² radiated at {showShort Tmax} K"

/-- Parse a JSON string and `verifyPlanetTemperature` it. -/
def verifyPlanetTemperatureJson (s : String) : Except String VerifiedPlanetTemperature := do
  let j ← Json.parse s
  let c ← fromJson? (α := PlanetTemperatureLit) j
  verifyPlanetTemperature c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.EnvironmentalPlanetTemperature

open Lean Englib.Cert

/-- Checks `planet-temperature` certificates. -/
def checkPlanetTemperature : KindCheck := .simple fun contents => do
  let V ← verifyPlanetTemperatureJson contents
  pure ("temperature-ok",
    s!"  (absorbed {showShort (V.S * (1 - V.a) / 4)} W/m²; ",
    ["a sphere at one uniform temperature: no atmosphere layers, no day and night",
      "albedo and emissivity averaged over the surface"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "planet-temperature", check := checkPlanetTemperature }]

end Englib.Cert.Kinds.EnvironmentalPlanetTemperature
