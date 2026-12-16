/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.Constants
public import Englib.Environmental.PlanetBalance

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

* `Cert.VerifiedPlanetTemperature.temperature_le`: **every balanced temperature is at most the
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
def PlanetTemperatureCheck (S a eps Tmax : ℚ) : Prop :=
  0 ≤ S ∧ 0 < eps ∧ 0 ≤ Tmax ∧ S * (1 - a) / 4 ≤ eps * Constants.stefanLo * Tmax ^ 4

instance (S a eps Tmax : ℚ) : Decidable (PlanetTemperatureCheck S a eps Tmax) := by
  unfold PlanetTemperatureCheck; infer_instance

/-- A verified `planet-temperature` certificate. -/
structure VerifiedPlanetTemperature where
  /-- Sunlight arriving (W/m²). -/
  S : ℚ
  /-- Share reflected. -/
  a : ℚ
  /-- Emissivity. -/
  eps : ℚ
  /-- Largest temperature claimed (K). -/
  Tmax : ℚ
  /-- **Proof** of the check. -/
  ok : PlanetTemperatureCheck S a eps Tmax

/-- **Every balanced temperature is at most the claim**, with the exact `σ`, with this albedo and
any higher one. -/
theorem VerifiedPlanetTemperature.temperature_le (V : VerifiedPlanetTemperature) {a' T : ℝ}
    (ha : (V.a : ℝ) ≤ a') (hT : 0 ≤ T)
    (h : PlanetBalance.Balanced (V.S : ℝ) a' V.eps Constants.stefanBoltzmann T) :
    T ≤ V.Tmax := by
  obtain ⟨hS, he, hTm, hc⟩ := V.ok
  unfold PlanetBalance.Balanced at h
  have hS' : (0 : ℝ) ≤ V.S := by exact_mod_cast hS
  have he' : (0 : ℝ) < V.eps := by exact_mod_cast he
  have hTm' : (0 : ℝ) ≤ V.Tmax := by exact_mod_cast hTm
  have hc' : (V.S : ℝ) * (1 - V.a) / 4 ≤ V.eps * (Constants.stefanLo : ℝ) * (V.Tmax : ℝ) ^ 4 := by
    exact_mod_cast hc
  have hlo := Constants.stefanLo_lt
  have hσ := Constants.stefanBoltzmann_pos
  have h1 : (V.S : ℝ) * (1 - a') / 4 ≤ V.S * (1 - V.a) / 4 := by nlinarith
  have h2 : (V.eps : ℝ) * Constants.stefanLo * (V.Tmax : ℝ) ^ 4 ≤
      V.eps * Constants.stefanBoltzmann * (V.Tmax : ℝ) ^ 4 := by
    have : 0 ≤ (V.eps : ℝ) * (V.Tmax : ℝ) ^ 4 := by positivity
    nlinarith
  have h4 : T ^ 4 ≤ (V.Tmax : ℝ) ^ 4 := by
    have hes : 0 < (V.eps : ℝ) * Constants.stefanBoltzmann := mul_pos he' hσ
    have : (V.eps : ℝ) * Constants.stefanBoltzmann * T ^ 4 ≤
        V.eps * Constants.stefanBoltzmann * (V.Tmax : ℝ) ^ 4 := by linarith
    exact le_of_mul_le_mul_left this hes
  exact (pow_le_pow_iff_left₀ hT hTm' (by norm_num)).1 h4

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
  if hok : PlanetTemperatureCheck S a eps Tmax then
    pure ⟨S, a, eps, Tmax, hok⟩
  else
    unless decide (0 ≤ S ∧ 0 ≤ Tmax) do throw "solar, maxTemperature: must not be negative"
    unless decide (0 < eps) do throw "emissivity: must be positive"
    throw s!"temperature: the sunlight absorbed, {showShort (S * (1 - a) / 4)} W/m², is more than \
      the {showShort (eps * Constants.stefanLo * Tmax ^ 4)} W/m² radiated at {showShort Tmax} K"

/-- Parse a JSON string and `verifyPlanetTemperature` it. -/
def verifyPlanetTemperatureJson (s : String) : Except String VerifiedPlanetTemperature := do
  let j ← Json.parse s
  let cert ← fromJson? (α := PlanetTemperatureLit) j
  verifyPlanetTemperature cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.EnvironmentalPlanetTemperature

open Englib.Run Englib.Cert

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
