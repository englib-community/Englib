/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic

/-!
# Cooled reactor temperature certificates (JSON)

A `reactor-temperature` certificate claims that a steady, cooled, stirred tank reactor stays at most
at a temperature (`Englib.Chemical.HotReactor`): with the feed temperature `T₀`, the adiabatic rise
`J`, the conversion `X`, the cooling number `u` and the coolant temperature `Tc`, the heat balance
`J X = (T − T₀) + u (T − Tc)` gives `T = (T₀ + u Tc + J X) / (1 + u)`.

```json
{ "kind": "reactor-temperature", "feedTemperature": {...}, "coolantTemperature": {...},
  "adiabaticRise": {...}, "cooling": {...}, "conversion": {...}, "maxTemperature": {...} }
```

Units: K for the temperatures and the rise; the conversion and the cooling number have none.

## Main definitions

* `Cert.ReactorTemperatureLit`, `Cert.VerifiedReactorTemperature`,
  `Cert.verifyReactorTemperatureJson`.

## Main statements

* `Cert.VerifiedReactorTemperature.temperature_le` (in
  `Englib.Cert.Chemical.ReactorTemperature.Meaning`): **every steady state with these data is at
  most at the temperature claimed**.

## Tags

certificate, JSON, reactor, heat balance, cooling
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure ReactorTemperatureLit where
  /-- Must be `"reactor-temperature"`. -/
  kind : String
  /-- Feed temperature (K). -/
  feedTemperature : RatLit
  /-- Coolant temperature (K). -/
  coolantTemperature : RatLit
  /-- Adiabatic temperature rise at full conversion (K). -/
  adiabaticRise : RatLit
  /-- Cooling number `U A / (ṁ c_p)`. -/
  cooling : RatLit
  /-- Conversion. -/
  conversion : RatLit
  /-- Highest temperature claimed (K). -/
  maxTemperature : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: a cooling number not negative and the steady temperature at most the claim. -/
def ReactorTemperatureCheck (T0 Tc J u X Tmax : Rat) : Prop :=
  0 ≤ u ∧ (T0 + u * Tc + J * X) / (1 + u) ≤ Tmax

instance (T0 Tc J u X Tmax : Rat) : Decidable (ReactorTemperatureCheck T0 Tc J u X Tmax) := by
  unfold ReactorTemperatureCheck; infer_instance

/-- A verified `reactor-temperature` certificate. -/
structure VerifiedReactorTemperature where
  /-- Feed temperature (K). -/
  T0 : Rat
  /-- Coolant temperature (K). -/
  Tc : Rat
  /-- Adiabatic temperature rise at full conversion (K). -/
  J : Rat
  /-- Cooling number `U A / (ṁ c_p)`. -/
  u : Rat
  /-- Conversion. -/
  X : Rat
  /-- Highest temperature claimed (K). -/
  Tmax : Rat
  /-- **Proof** of the check. -/
  ok : ReactorTemperatureCheck T0 Tc J u X Tmax
  /-- **Proof** that the inputs are possible: no amount is negative, every share is in `[0, 1]`. -/
  possible : Possible [] [("conversion", X)]

/-- Validate a raw `reactor-temperature` certificate. -/
def verifyReactorTemperature (cert : ReactorTemperatureLit) :
    Except String VerifiedReactorTemperature := do
  unless cert.kind = "reactor-temperature" do
    throw s!"kind: expected \"reactor-temperature\", got \"{cert.kind}\""
  checkVector "data" #[cert.feedTemperature, cert.coolantTemperature, cert.adiabaticRise,
    cert.cooling, cert.conversion, cert.maxTemperature] 6
  let T0 := cert.feedTemperature.toRat
  let Tc := cert.coolantTemperature.toRat
  let J := cert.adiabaticRise.toRat
  let u := cert.cooling.toRat
  let X := cert.conversion.toRat
  let Tmax := cert.maxTemperature.toRat
  let hs ← possible? [] [("conversion", X)]
  if hok : ReactorTemperatureCheck T0 Tc J u X Tmax then
    pure ⟨T0, Tc, J, u, X, Tmax, hok, hs.down⟩
  else
    unless decide (0 ≤ u) do throw "cooling: must not be negative"
    throw s!"temperature: {showShort ((T0 + u * Tc + J * X) / (1 + u))} K, above the \
      {showShort Tmax} K claimed"

/-- `verifyReactorTemperature` of a certificate's JSON value. -/
def verifyReactorTemperatureOfJson (j : Json) : Except String VerifiedReactorTemperature := do
  let cert ← fromJson? (α := ReactorTemperatureLit) j
  verifyReactorTemperature cert

/-- Parse a JSON string and `verifyReactorTemperature` it. -/
def verifyReactorTemperatureJson (s : String) : Except String VerifiedReactorTemperature := do
  let j ← Json.parse s
  verifyReactorTemperatureOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ChemicalReactorTemperature

open Englib.Run Englib.Cert

/-- Checks `reactor-temperature` certificates. -/
def checkReactorTemperature : KindCheck := .json fun j => do
  let V ← verifyReactorTemperatureOfJson j
  pure ("temperature-ok",
    s!"  ({showShort ((V.T0 + V.u * V.Tc + V.J * V.X) / (1 + V.u))} K; ",
    ["a steady, well-mixed tank: start-up and runaway between steady states are other checks",
      "the conversion at this temperature comes from the kinetics, outside this check"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "reactor-temperature", check := checkReactorTemperature }]

end Englib.Cert.Kinds.ChemicalReactorTemperature
