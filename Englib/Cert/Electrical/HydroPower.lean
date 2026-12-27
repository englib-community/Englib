/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Electrical.Generation.Hydro.Defs

/-!
# Hydro power certificates (JSON)

A `hydro-power` certificate claims that a small hydro plant gives at least a given power at a flow
(`Englib.Electrical.Generation.Hydro`): the power is `η ρ g Q (H − k Q²)`, with the pipe losing `k
Q²` of the gross head. The best flow loses a third of the head and gives at least as much.

```json
{ "kind": "hydro-power", "efficiency": {...}, "density": {...}, "gravity": {...}, "flow": {...},
  "grossHead": {...}, "lossCoefficient": {...}, "minPower": {...} }
```

Units: kg/m³, m/s², m³/s, m, s²/m⁵ for `k`, W.

## Main definitions

* `Cert.HydroPowerLit`, `Cert.VerifiedHydroPower`, `Cert.verifyHydroPowerJson`.

## Main statements

* `Cert.VerifiedHydroPower.power_ge` (in `Englib.Cert.Electrical.HydroPower.Meaning`): **the plant
  gives at least the power claimed**.

## Tags

certificate, JSON, hydropower, head loss, turbine
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure HydroPowerLit where
  /-- Must be `"hydro-power"`. -/
  kind : String
  /-- Efficiency of turbine and generator. -/
  efficiency : RatLit
  /-- Density of water (kg/m³). -/
  density : RatLit
  /-- Acceleration of gravity (m/s²). -/
  gravity : RatLit
  /-- Flow (m³/s). -/
  flow : RatLit
  /-- Gross head (m). -/
  grossHead : RatLit
  /-- Pipe loss coefficient: loss = k Q². -/
  lossCoefficient : RatLit
  /-- Smallest power claimed (W). -/
  minPower : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: physical data and the power at least the claim. -/
def HydroPowerCheck (eta rho g Qf H k P : Rat) : Prop :=
  0 ≤ eta * rho * g ∧ 0 ≤ k ∧ 0 ≤ Qf ∧ P ≤ Hydro.powerQ eta rho g Qf (Hydro.netHeadQ H k Qf)

instance (eta rho g Qf H k P : Rat) : Decidable (HydroPowerCheck eta rho g Qf H k P) := by
  unfold HydroPowerCheck; infer_instance

/-- A verified `hydro-power` certificate. -/
structure VerifiedHydroPower where
  /-- Efficiency of turbine and generator. -/
  eta : Rat
  /-- Density of water (kg/m³). -/
  rho : Rat
  /-- Acceleration of gravity (m/s²). -/
  g : Rat
  /-- Flow (m³/s). -/
  Qf : Rat
  /-- Gross head (m). -/
  H : Rat
  /-- Pipe loss coefficient: loss = k Q². -/
  k : Rat
  /-- Smallest power claimed (W). -/
  P : Rat
  /-- **Proof** of the check. -/
  ok : HydroPowerCheck eta rho g Qf H k P
  /-- **Proof** that the inputs are possible: no amount is negative, every share is in `[0, 1]`. -/
  possible : Possible [("density", rho), ("gravity", g)] [("efficiency", eta)]

/-- Validate a raw `hydro-power` certificate. -/
def verifyHydroPower (cert : HydroPowerLit) : Except String VerifiedHydroPower := do
  unless cert.kind = "hydro-power" do
    throw s!"kind: expected \"hydro-power\", got \"{cert.kind}\""
  checkVector "data" #[cert.efficiency, cert.density, cert.gravity, cert.flow, cert.grossHead,
    cert.lossCoefficient, cert.minPower] 7
  let eta := cert.efficiency.toRat
  let rho := cert.density.toRat
  let g := cert.gravity.toRat
  let Qf := cert.flow.toRat
  let H := cert.grossHead.toRat
  let k := cert.lossCoefficient.toRat
  let P := cert.minPower.toRat
  let hs ← possible? [("density", rho), ("gravity", g)] [("efficiency", eta)]
  if hok : HydroPowerCheck eta rho g Qf H k P then
    pure ⟨eta, rho, g, Qf, H, k, P, hok, hs.down⟩
  else
    unless decide (0 ≤ eta * rho * g) do
      throw "efficiency, density, gravity: their product must not be negative"
    unless decide (0 ≤ k ∧ 0 ≤ Qf) do throw "lossCoefficient, flow: must not be negative"
    let got := Hydro.powerQ eta rho g Qf (Hydro.netHeadQ H k Qf)
    throw s!"power: {showShort got} W, less than the {showShort P} W claimed{beyondText got P}"

/-- `verifyHydroPower` of a certificate's JSON value. -/
def verifyHydroPowerOfJson (j : Json) : Except String VerifiedHydroPower := do
  let cert ← fromJson? (α := HydroPowerLit) j
  verifyHydroPower cert

/-- Parse a JSON string and `verifyHydroPower` it. -/
def verifyHydroPowerJson (s : String) : Except String VerifiedHydroPower := do
  let j ← Json.parse s
  verifyHydroPowerOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ElectricalHydroPower

open Englib.Run Englib.Cert

/-- Checks `hydro-power` certificates. -/
def checkHydroPower : KindCheck := .json fun j => do
  let V ← verifyHydroPowerOfJson j
  pure ("power-ok",
    s!"  ({showShort (Hydro.powerQ V.eta V.rho V.g V.Qf (Hydro.netHeadQ V.H V.k V.Qf))} W; ",
    ["one efficiency over the flows covered; real turbines lose efficiency at part flow",
      "the flow available in the river after the environmental flow"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "hydro-power", check := checkHydroPower }]

end Englib.Cert.Kinds.ElectricalHydroPower
