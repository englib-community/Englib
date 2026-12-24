/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.Elementary.Trig.Defs

/-!
# Microchannel flow certificates (JSON)

A `microchannel-flow` certificate claims that a pressure difference drives at least a flow through a
round microchannel (`Englib.FluidThermal.Fluid.Microchannel`): the resistance is `8 μ L / (π r⁴)`,
and the flow `Δp / R` is bounded here with an exact lower bound on π.

```json
{ "kind": "microchannel-flow", "pressure": {...}, "viscosity": {...}, "length": {...}, "radius":
  {...}, "minFlow": {...} }
```

Units: Pa, Pa·s, m, m³/s.

## Main definitions

* `Cert.MicrochannelFlowLit`, `Cert.VerifiedMicrochannelFlow`, `Cert.verifyMicrochannelFlowJson`.

## Main statements

* `Cert.VerifiedMicrochannelFlow.flow_ge` (in `Englib.Cert.FluidThermal.MicrochannelFlow.Meaning`):
  **the channel passes at least the flow claimed**.

## Tags

certificate, JSON, microfluidics, Hagen-Poiseuille, hydraulic resistance
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure MicrochannelFlowLit where
  /-- Must be `"microchannel-flow"`. -/
  kind : String
  /-- Pressure difference (Pa). -/
  pressure : RatLit
  /-- Viscosity (Pa·s). -/
  viscosity : RatLit
  /-- Channel length (m). -/
  length : RatLit
  /-- Channel radius (m). -/
  radius : RatLit
  /-- Smallest flow claimed (m³/s). -/
  minFlow : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: physical data and the flow (with π bounded from below) at least the claim. -/
def MicrochannelFlowCheck (dp mu L r Qmin : Rat) : Prop :=
  0 ≤ dp ∧ 0 < mu ∧ 0 < L ∧ 0 < r ∧ Qmin ≤ dp * TrigBounds.piLo * r ^ 4 / (8 * mu * L)

instance (dp mu L r Qmin : Rat) : Decidable (MicrochannelFlowCheck dp mu L r Qmin) := by
  unfold MicrochannelFlowCheck; infer_instance

/-- A verified `microchannel-flow` certificate. -/
structure VerifiedMicrochannelFlow where
  /-- Pressure difference (Pa). -/
  dp : Rat
  /-- Viscosity (Pa·s). -/
  mu : Rat
  /-- Channel length (m). -/
  L : Rat
  /-- Channel radius (m). -/
  r : Rat
  /-- Smallest flow claimed (m³/s). -/
  Qmin : Rat
  /-- **Proof** of the check. -/
  ok : MicrochannelFlowCheck dp mu L r Qmin

/-- Validate a raw `microchannel-flow` certificate. -/
def verifyMicrochannelFlow (cert : MicrochannelFlowLit) :
    Except String VerifiedMicrochannelFlow := do
  unless cert.kind = "microchannel-flow" do
    throw s!"kind: expected \"microchannel-flow\", got \"{cert.kind}\""
  checkVector "data" #[cert.pressure, cert.viscosity, cert.length, cert.radius, cert.minFlow] 5
  let dp := cert.pressure.toRat
  let mu := cert.viscosity.toRat
  let L := cert.length.toRat
  let r := cert.radius.toRat
  let Qmin := cert.minFlow.toRat
  if hok : MicrochannelFlowCheck dp mu L r Qmin then
    pure ⟨dp, mu, L, r, Qmin, hok⟩
  else
    unless decide (0 ≤ dp) do throw "pressure: must not be negative"
    unless decide (0 < mu ∧ 0 < L ∧ 0 < r) do throw "viscosity, length, radius: must be positive"
    throw s!"flow: about {showShort (dp * TrigBounds.piLo * r ^ 4 / (8 * mu * L))} m³/s, less than \
      the {showShort Qmin} claimed. Twice the radius gives sixteen times more"

/-- `verifyMicrochannelFlow` of a certificate's JSON value. -/
def verifyMicrochannelFlowOfJson (j : Json) : Except String VerifiedMicrochannelFlow := do
  let cert ← fromJson? (α := MicrochannelFlowLit) j
  verifyMicrochannelFlow cert

/-- Parse a JSON string and `verifyMicrochannelFlow` it. -/
def verifyMicrochannelFlowJson (s : String) : Except String VerifiedMicrochannelFlow := do
  let j ← Json.parse s
  verifyMicrochannelFlowOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.FluidThermalMicrochannelFlow

open Englib.Run Englib.Cert

/-- Checks `microchannel-flow` certificates. -/
def checkMicrochannelFlow : KindCheck := .json fun j => do
  let V ← verifyMicrochannelFlowOfJson j
  pure ("flow-ok",
    s!"  (flow ≥ {showShort (V.dp * TrigBounds.piLo * V.r ^ 4 / (8 * V.mu * V.L))} m³/s; ",
    ["steady laminar flow of a Newtonian liquid in a long round channel",
      "entrance losses and wall slip are not counted"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "microchannel-flow", check := checkMicrochannelFlow }]

end Englib.Cert.Kinds.FluidThermalMicrochannelFlow
