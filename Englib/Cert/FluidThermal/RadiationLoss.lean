/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.Constants.Defs
public import Englib.FluidThermal.Heat.Radiation.Defs

/-!
# Radiation loss certificates (JSON)

A `radiation-loss` certificate claims that a hot surface loses at most a given heat flow by
radiation to cooler surroundings, and so at any lower surface temperature
(`Englib.FluidThermal.Heat.Radiation`): the net loss is `ε σ A (T₁⁴ − T₂⁴)`, with the exact
Stefan–Boltzmann constant `Constants.stefanBoltzmann`. The loss is linear in `σ`, so the checker
evaluates it at both rational bounds of `σ`.

```json
{ "kind": "radiation-loss", "emissivity": {...}, "area": {...}, "surface": {...}, "surroundings":
  {...}, "maxLoss": {...} }
```

Units: m², K, W.

## Main definitions

* `Cert.RadiationLossLit`, `Cert.VerifiedRadiationLoss`, `Cert.verifyRadiationLossJson`.

## Main statements

* `Cert.VerifiedRadiationLoss.loss_le` (in `Englib.Cert.FluidThermal.RadiationLoss.Meaning`): **the
  surface loses at most the claim**, with the exact
  `σ`, at this temperature and any lower one.

## Tags

certificate, JSON, radiation, Stefan-Boltzmann, heat loss
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure RadiationLossLit where
  /-- Must be `"radiation-loss"`. -/
  kind : String
  /-- Emissivity of the surface. -/
  emissivity : RatLit
  /-- Area (m²). -/
  area : RatLit
  /-- Temperature of the surface (K). -/
  surface : RatLit
  /-- Temperature of the surroundings (K). -/
  surroundings : RatLit
  /-- Largest heat loss claimed (W). -/
  maxLoss : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: physical data and the net loss at most the claim at both bounds of `σ`. -/
def RadiationLossCheck (eps A T1 T2 Qmax : Rat) : Prop :=
  0 ≤ eps ∧ 0 ≤ A ∧ 0 ≤ T1 ∧ Radiation.netQ eps Constants.stefanLo A T1 T2 ≤ Qmax ∧
    Radiation.netQ eps Constants.stefanHi A T1 T2 ≤ Qmax

instance (eps A T1 T2 Qmax : Rat) : Decidable (RadiationLossCheck eps A T1 T2 Qmax) := by
  unfold RadiationLossCheck; infer_instance

/-- A verified `radiation-loss` certificate. -/
structure VerifiedRadiationLoss where
  /-- Emissivity of the surface. -/
  eps : Rat
  /-- Area (m²). -/
  A : Rat
  /-- Temperature of the surface (K). -/
  T1 : Rat
  /-- Temperature of the surroundings (K). -/
  T2 : Rat
  /-- Largest heat loss claimed (W). -/
  Qmax : Rat
  /-- **Proof** of the check. -/
  ok : RadiationLossCheck eps A T1 T2 Qmax
  /-- **Proof** that the inputs are possible: no amount is negative, every share is in `[0, 1]`. -/
  possible : Possible [("surroundings", T2)]

/-- Validate a raw `radiation-loss` certificate. -/
def verifyRadiationLoss (cert : RadiationLossLit) : Except String VerifiedRadiationLoss := do
  unless cert.kind = "radiation-loss" do
    throw s!"kind: expected \"radiation-loss\", got \"{cert.kind}\""
  checkVector "data" #[cert.emissivity, cert.area, cert.surface, cert.surroundings, cert.maxLoss] 5
  let eps := cert.emissivity.toRat
  let A := cert.area.toRat
  let T1 := cert.surface.toRat
  let T2 := cert.surroundings.toRat
  let Qmax := cert.maxLoss.toRat
  let hs ← possible? [("surroundings", T2)]
  if hok : RadiationLossCheck eps A T1 T2 Qmax then
    pure ⟨eps, A, T1, T2, Qmax, hok, hs.down⟩
  else
    unless decide (0 ≤ eps ∧ 0 ≤ A ∧ 0 ≤ T1) do
      throw "emissivity, area, surface: must not be negative"
    let got := Radiation.netQ eps Constants.stefanHi A T1 T2
    throw s!"loss: up to {showShort got} W, above the {showShort Qmax} W \
      claimed{beyondText got Qmax}"

/-- `verifyRadiationLoss` of a certificate's JSON value. -/
def verifyRadiationLossOfJson (j : Json) : Except String VerifiedRadiationLoss := do
  let cert ← fromJson? (α := RadiationLossLit) j
  verifyRadiationLoss cert

/-- Parse a JSON string and `verifyRadiationLoss` it. -/
def verifyRadiationLossJson (s : String) : Except String VerifiedRadiationLoss := do
  let j ← Json.parse s
  verifyRadiationLossOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.FluidThermalRadiationLoss

open Englib.Run Englib.Cert

/-- Checks `radiation-loss` certificates. -/
def checkRadiationLoss : KindCheck := .json fun j => do
  let V ← verifyRadiationLossOfJson j
  pure ("loss-ok",
    s!"  ({showShort (Radiation.netQ V.eps Constants.stefanHi V.A V.T1 V.T2)} W; ",
    ["a grey surface seeing only large surroundings at one temperature",
      "convection is another heat loss, not counted here"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "radiation-loss", check := checkRadiationLoss }]

end Englib.Cert.Kinds.FluidThermalRadiationLoss
