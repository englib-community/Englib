/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.FluidThermal.Fluid.Osmosis

/-!
# Reverse osmosis flux certificates (JSON)

A `reverse-osmosis` certificate claims that a membrane gives at least a water flux at an applied
pressure, and so at any higher pressure (`Englib.FluidThermal.Fluid.Osmosis`): the osmotic pressure
is `i c R T` (van 't Hoff), and the flux `A (Δp − Δπ)`. The gas constant is an input, with its
source.

```json
{ "kind": "reverse-osmosis", "permeability": {...}, "pressure": {...}, "vantHoff": {...},
  "concentration": {...}, "gasConstant": {...}, "temperature": {...}, "minFlux": {...} }
```

Units: SI (m/(s·Pa) for the permeability, Pa, mol/m³, J/(mol·K), K, m/s).

## Main definitions

* `Cert.ReverseOsmosisLit`, `Cert.VerifiedReverseOsmosis`, `Cert.verifyReverseOsmosisJson`.

## Main statements

* `Cert.VerifiedReverseOsmosis.flux_ge`: **the flux is at least the claim**, at this pressure and
  any higher one.

## Tags

certificate, JSON, reverse osmosis, osmotic pressure, membrane flux
-/

@[expose] public section

open Lean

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
  /-- Gas constant (J/(mol·K)). -/
  gasConstant : RatLit
  /-- Temperature (K). -/
  temperature : RatLit
  /-- Smallest flux claimed (m/s). -/
  minFlux : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: a non-negative permeability and the flux at least the claim. -/
def ReverseOsmosisCheck (Aw dp i c R T J : ℚ) : Prop :=
  0 ≤ Aw ∧ J ≤ Osmosis.permeate Aw dp (Osmosis.pressure i c R T)

instance (Aw dp i c R T J : ℚ) : Decidable (ReverseOsmosisCheck Aw dp i c R T J) := by
  unfold ReverseOsmosisCheck; infer_instance

/-- A verified `reverse-osmosis` certificate. -/
structure VerifiedReverseOsmosis where
  /-- Water permeability of the membrane. -/
  Aw : ℚ
  /-- Applied pressure difference (Pa). -/
  dp : ℚ
  /-- Van 't Hoff factor. -/
  i : ℚ
  /-- Concentration difference (mol/m³). -/
  c : ℚ
  /-- Gas constant (J/(mol·K)). -/
  R : ℚ
  /-- Temperature (K). -/
  T : ℚ
  /-- Smallest flux claimed (m/s). -/
  J : ℚ
  /-- **Proof** of the check. -/
  ok : ReverseOsmosisCheck Aw dp i c R T J

/-- **The flux is at least the claim**, at this pressure and any higher one. -/
theorem VerifiedReverseOsmosis.flux_ge (V : VerifiedReverseOsmosis) {p : ℚ} (h : V.dp ≤ p) :
    V.J ≤ Osmosis.permeate V.Aw p (Osmosis.pressure V.i V.c V.R V.T) := by
  refine V.ok.2.trans ?_
  unfold Osmosis.permeate
  exact mul_le_mul_of_nonneg_left (by linarith) V.ok.1

/-- Validate a raw `reverse-osmosis` certificate. -/
def verifyReverseOsmosis (cert : ReverseOsmosisLit) : Except String VerifiedReverseOsmosis := do
  unless cert.kind = "reverse-osmosis" do
    throw s!"kind: expected \"reverse-osmosis\", got \"{cert.kind}\""
  checkVector "data" #[cert.permeability, cert.pressure, cert.vantHoff, cert.concentration,
    cert.gasConstant, cert.temperature, cert.minFlux] 7
  let Aw := cert.permeability.toRat
  let dp := cert.pressure.toRat
  let i := cert.vantHoff.toRat
  let c := cert.concentration.toRat
  let R := cert.gasConstant.toRat
  let T := cert.temperature.toRat
  let J := cert.minFlux.toRat
  if hok : ReverseOsmosisCheck Aw dp i c R T J then
    pure ⟨Aw, dp, i, c, R, T, J, hok⟩
  else
    unless decide (0 ≤ Aw) do throw "permeability: must not be negative"
    let osm := Osmosis.pressure i c R T
    let got := Osmosis.permeate Aw dp osm
    let need := if Aw ≤ 0 then "" else s!" A pressure of {showShort (osm + J / Aw)} Pa gives it"
    throw s!"flux: {showShort got} m/s against an osmotic pressure of {showShort osm} Pa, less \
      than the {showShort J} m/s claimed.{need}"

/-- Parse a JSON string and `verifyReverseOsmosis` it. -/
def verifyReverseOsmosisJson (s : String) : Except String VerifiedReverseOsmosis := do
  let j ← Json.parse s
  let cert ← fromJson? (α := ReverseOsmosisLit) j
  verifyReverseOsmosis cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.FluidThermalReverseOsmosis

open Lean Englib.Cert

/-- Checks `reverse-osmosis` certificates. -/
def checkReverseOsmosis : KindCheck := .simple fun contents => do
  let V ← verifyReverseOsmosisJson contents
  pure ("flux-ok",
    s!"  (osmotic pressure {showShort (Osmosis.pressure V.i V.c V.R V.T)} Pa; ",
    ["dilute solution (van 't Hoff); concentration at the membrane surface, so polarisation \
        included",
      "fouling lowers the permeability over time"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "reverse-osmosis", check := checkReverseOsmosis }]

end Englib.Cert.Kinds.FluidThermalReverseOsmosis
