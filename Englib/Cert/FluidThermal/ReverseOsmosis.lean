/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.Constants.Defs
public import Englib.FluidThermal.Fluid.Osmosis.Defs

/-!
# Reverse osmosis flux certificates (JSON)

A `reverse-osmosis` certificate claims that a membrane gives at least a water flux at an applied
pressure, and so at any higher pressure (`Englib.FluidThermal.Fluid.Osmosis`): the osmotic pressure
is `i c R T` (van 't Hoff), and the flux `A (Δp − Δπ)`. The gas constant is the exact SI value
`Constants.molarGas`.

```json
{ "kind": "reverse-osmosis", "permeability": {...}, "pressure": {...}, "vantHoff": {...},
  "concentration": {...}, "temperature": {...}, "minFlux": {...} }
```

Units: SI (m/(s·Pa) for the permeability, Pa, mol/m³, K, m/s).

## Main definitions

* `Cert.ReverseOsmosisLit`, `Cert.VerifiedReverseOsmosis`, `Cert.verifyReverseOsmosisJson`.

## Main statements

* `Cert.VerifiedReverseOsmosis.flux_ge` (in `Englib.Cert.FluidThermal.ReverseOsmosis.Meaning`):
  **the flux is at least the claim**, at this pressure and
  any higher one.

## Tags

certificate, JSON, reverse osmosis, osmotic pressure, membrane flux
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure ReverseOsmosisLit where
  /-- Must be `"reverse-osmosis"`. -/
  kind : String
  /-- Water permeability of the membrane. -/
  permeability : RatLit
  /-- Applied pressure difference (Pa). -/
  pressure : RatLit
  /-- Van 't Hoff factor. -/
  vantHoff : RatLit
  /-- Concentration difference (mol/m³). -/
  concentration : RatLit
  /-- Temperature (K). -/
  temperature : RatLit
  /-- Smallest flux claimed (m/s). -/
  minFlux : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: a non-negative permeability and the flux at least the claim. -/
def ReverseOsmosisCheck (Aw dp i c T J : Rat) : Prop :=
  0 ≤ Aw ∧ J ≤ Osmosis.permeateQ Aw dp (Osmosis.pressureQ i c Constants.molarGas T)

instance (Aw dp i c T J : Rat) : Decidable (ReverseOsmosisCheck Aw dp i c T J) := by
  unfold ReverseOsmosisCheck; infer_instance

/-- A verified `reverse-osmosis` certificate. -/
structure VerifiedReverseOsmosis where
  /-- Water permeability of the membrane. -/
  Aw : Rat
  /-- Applied pressure difference (Pa). -/
  dp : Rat
  /-- Van 't Hoff factor. -/
  i : Rat
  /-- Concentration difference (mol/m³). -/
  c : Rat
  /-- Temperature (K). -/
  T : Rat
  /-- Smallest flux claimed (m/s). -/
  J : Rat
  /-- **Proof** of the check. -/
  ok : ReverseOsmosisCheck Aw dp i c T J
  /-- **Proof** that the inputs are possible: no amount is negative, every share is in `[0, 1]`. -/
  possible : Possible [("pressure", dp), ("vantHoff", i), ("concentration", c), ("temperature", T)]

/-- Validate a raw `reverse-osmosis` certificate. -/
def verifyReverseOsmosis (cert : ReverseOsmosisLit) : Except String VerifiedReverseOsmosis := do
  unless cert.kind = "reverse-osmosis" do
    throw s!"kind: expected \"reverse-osmosis\", got \"{cert.kind}\""
  checkVector "data" #[cert.permeability, cert.pressure, cert.vantHoff, cert.concentration,
    cert.temperature, cert.minFlux] 6
  let Aw := cert.permeability.toRat
  let dp := cert.pressure.toRat
  let i := cert.vantHoff.toRat
  let c := cert.concentration.toRat
  let T := cert.temperature.toRat
  let J := cert.minFlux.toRat
  let hs ← possible? [("pressure", dp), ("vantHoff", i), ("concentration", c), ("temperature", T)]
  if hok : ReverseOsmosisCheck Aw dp i c T J then
    pure ⟨Aw, dp, i, c, T, J, hok, hs.down⟩
  else
    unless decide (0 ≤ Aw) do throw "permeability: must not be negative"
    let osm := Osmosis.pressureQ i c Constants.molarGas T
    let got := Osmosis.permeateQ Aw dp osm
    let need := if Aw ≤ 0 then "" else s!" A pressure of {showShort (osm + J / Aw)} Pa gives it"
    throw s!"flux: {showShort got} m/s against an osmotic pressure of {showShort osm} Pa, less \
      than the {showShort J} m/s claimed.{need}"

/-- `verifyReverseOsmosis` of a certificate's JSON value. -/
def verifyReverseOsmosisOfJson (j : Json) : Except String VerifiedReverseOsmosis := do
  let cert ← fromJson? (α := ReverseOsmosisLit) j
  verifyReverseOsmosis cert

/-- Parse a JSON string and `verifyReverseOsmosis` it. -/
def verifyReverseOsmosisJson (s : String) : Except String VerifiedReverseOsmosis := do
  let j ← Json.parse s
  verifyReverseOsmosisOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.FluidThermalReverseOsmosis

open Englib.Run Englib.Cert

/-- Checks `reverse-osmosis` certificates. -/
def checkReverseOsmosis : KindCheck := .json fun j => do
  let V ← verifyReverseOsmosisOfJson j
  pure ("flux-ok",
    s!"  (osmotic pressure {showShort (Osmosis.pressureQ V.i V.c Constants.molarGas V.T)} Pa; ",
    ["dilute solution (van 't Hoff); concentration at the membrane surface, so polarisation \
        included",
      "fouling lowers the permeability over time"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "reverse-osmosis", check := checkReverseOsmosis }]

end Englib.Cert.Kinds.FluidThermalReverseOsmosis
