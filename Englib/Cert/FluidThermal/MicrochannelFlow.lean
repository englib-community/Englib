/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.Elementary.Trig
public import Englib.FluidThermal.Fluid.Microchannel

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

* `Cert.VerifiedMicrochannelFlow.flow_ge`: **the channel passes at least the flow claimed**.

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
def MicrochannelFlowCheck (dp mu L r Qmin : ℚ) : Prop :=
  0 ≤ dp ∧ 0 < mu ∧ 0 < L ∧ 0 < r ∧ Qmin ≤ dp * TrigBounds.piLo * r ^ 4 / (8 * mu * L)

instance (dp mu L r Qmin : ℚ) : Decidable (MicrochannelFlowCheck dp mu L r Qmin) := by
  unfold MicrochannelFlowCheck; infer_instance

/-- A verified `microchannel-flow` certificate. -/
structure VerifiedMicrochannelFlow where
  /-- Pressure difference (Pa). -/
  dp : ℚ
  /-- Viscosity (Pa·s). -/
  mu : ℚ
  /-- Channel length (m). -/
  L : ℚ
  /-- Channel radius (m). -/
  r : ℚ
  /-- Smallest flow claimed (m³/s). -/
  Qmin : ℚ
  /-- **Proof** of the check. -/
  ok : MicrochannelFlowCheck dp mu L r Qmin

/-- **The channel passes at least the flow claimed.** -/
theorem VerifiedMicrochannelFlow.flow_ge (V : VerifiedMicrochannelFlow) :
    (V.Qmin : ℝ) ≤ Microchannel.flow V.dp (Microchannel.resistance V.mu V.L V.r) := by
  obtain ⟨hp, hμ, hL, hr, hle⟩ := V.ok
  have hp' : (0 : ℝ) ≤ V.dp := by exact_mod_cast hp
  have hμ' : (0 : ℝ) < V.mu := by exact_mod_cast hμ
  have hL' : (0 : ℝ) < V.L := by exact_mod_cast hL
  have hr' : (0 : ℝ) < V.r := by exact_mod_cast hr
  have hpi := TrigBounds.piLo_lt
  have h2 : ((V.Qmin : ℚ) : ℝ) ≤
      ((V.dp * TrigBounds.piLo * V.r ^ 4 / (8 * V.mu * V.L) : ℚ) : ℝ) := by
    exact_mod_cast hle
  push_cast at h2
  have hr4 : (0 : ℝ) ≤ (V.r : ℝ) ^ 4 := by positivity
  have e : (V.dp : ℝ) * (Real.pi * V.r ^ 4) - V.dp * TrigBounds.piLo * V.r ^ 4 =
      V.dp * V.r ^ 4 * (Real.pi - TrigBounds.piLo) := by ring
  have hn : (0 : ℝ) ≤ V.dp * V.r ^ 4 * (Real.pi - TrigBounds.piLo) :=
    mul_nonneg (mul_nonneg hp' hr4) (sub_nonneg.2 hpi.le)
  have hd : (0 : ℝ) < 8 * V.mu * V.L := by positivity
  have key : (V.dp : ℝ) * TrigBounds.piLo * V.r ^ 4 / (8 * V.mu * V.L) ≤
      V.dp * (Real.pi * V.r ^ 4) / (8 * V.mu * V.L) :=
    div_le_div_of_nonneg_right (by linarith) hd.le
  have hres : Microchannel.flow V.dp (Microchannel.resistance V.mu V.L V.r) =
      V.dp * (Real.pi * V.r ^ 4) / (8 * V.mu * V.L) := by
    unfold Microchannel.flow Microchannel.resistance
    rw [div_div_eq_mul_div]
  rw [hres]
  linarith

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

/-- Parse a JSON string and `verifyMicrochannelFlow` it. -/
def verifyMicrochannelFlowJson (s : String) : Except String VerifiedMicrochannelFlow := do
  let j ← Json.parse s
  let cert ← fromJson? (α := MicrochannelFlowLit) j
  verifyMicrochannelFlow cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.FluidThermalMicrochannelFlow

open Englib.Run Englib.Cert

/-- Checks `microchannel-flow` certificates. -/
def checkMicrochannelFlow : KindCheck := .simple fun contents => do
  let V ← verifyMicrochannelFlowJson contents
  pure ("flow-ok",
    s!"  (flow ≥ {showShort (V.dp * TrigBounds.piLo * V.r ^ 4 / (8 * V.mu * V.L))} m³/s; ",
    ["steady laminar flow of a Newtonian liquid in a long round channel",
      "entrance losses and wall slip are not counted"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "microchannel-flow", check := checkMicrochannelFlow }]

end Englib.Cert.Kinds.FluidThermalMicrochannelFlow
