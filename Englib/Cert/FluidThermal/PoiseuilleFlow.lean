/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.Elementary.Trig
public import Englib.FluidThermal.Fluid.Pipe

/-!
# Laminar pipe flow certificates (JSON)

A `poiseuille-flow` certificate claims that a pressure gradient drives at least a flow through a
round pipe in laminar flow (`Englib.FluidThermal.Fluid.Pipe`): every velocity profile balancing
pressure and viscous stress, with no slip at the wall, carries `π G R⁴ / (8 μ)`.

```json
{ "kind": "poiseuille-flow", "gradient": {...}, "viscosity": {...}, "radius": {...}, "minFlow":
  {...} }
```

Units: Pa/m, Pa·s, m, m³/s.

## Main definitions

* `Cert.PoiseuilleFlowLit`, `Cert.VerifiedPoiseuilleFlow`, `Cert.verifyPoiseuilleFlowJson`.

## Main statements

* `Cert.VerifiedPoiseuilleFlow.flow_ge`: **every laminar profile with these data carries at
  least the flow claimed**.

## Tags

certificate, JSON, Hagen-Poiseuille, laminar flow, pipe
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure PoiseuilleFlowLit where
  /-- Must be `"poiseuille-flow"`. -/
  kind : String
  /-- Pressure gradient along the pipe (Pa/m). -/
  gradient : RatLit
  /-- Viscosity (Pa·s). -/
  viscosity : RatLit
  /-- Pipe radius (m). -/
  radius : RatLit
  /-- Smallest flow claimed (m³/s). -/
  minFlow : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: a gradient not negative, a positive viscosity, and the flow (with π bounded from
below) at least the claim. -/
def PoiseuilleFlowCheck (G mu R Qmin : ℚ) : Prop :=
  0 ≤ G ∧ 0 < mu ∧ Qmin ≤ TrigBounds.piLo * G * R ^ 4 / (8 * mu)

instance (G mu R Qmin : ℚ) : Decidable (PoiseuilleFlowCheck G mu R Qmin) := by
  unfold PoiseuilleFlowCheck; infer_instance

/-- A verified `poiseuille-flow` certificate. -/
structure VerifiedPoiseuilleFlow where
  /-- Pressure gradient along the pipe (Pa/m). -/
  G : ℚ
  /-- Viscosity (Pa·s). -/
  mu : ℚ
  /-- Pipe radius (m). -/
  R : ℚ
  /-- Smallest flow claimed (m³/s). -/
  Qmin : ℚ
  /-- **Proof** of the check. -/
  ok : PoiseuilleFlowCheck G mu R Qmin

/-- **Every laminar profile with these data carries at least the flow claimed.** -/
theorem VerifiedPoiseuilleFlow.flow_ge (V : VerifiedPoiseuilleFlow) {u : ℝ → ℝ}
    (h : Fluid.IsLaminar V.G V.mu V.R u) :
    (V.Qmin : ℝ) ≤ ∫ r in (0 : ℝ)..V.R, 2 * Real.pi * r * u r := by
  obtain ⟨hG, hμ, hle⟩ := V.ok
  have hG' : (0 : ℝ) ≤ V.G := by exact_mod_cast hG
  have hμ' : (0 : ℝ) < V.mu := by exact_mod_cast hμ
  have hpi := TrigBounds.piLo_lt
  have h2 : ((V.Qmin : ℚ) : ℝ) ≤ ((TrigBounds.piLo * V.G * V.R ^ 4 / (8 * V.mu) : ℚ) : ℝ) := by
    exact_mod_cast hle
  push_cast at h2
  have hR4 : (0 : ℝ) ≤ (V.R : ℝ) ^ 4 := by positivity
  have e : Real.pi * (V.G : ℝ) * V.R ^ 4 - TrigBounds.piLo * V.G * V.R ^ 4 =
      V.G * V.R ^ 4 * (Real.pi - TrigBounds.piLo) := by ring
  have hn : (0 : ℝ) ≤ V.G * V.R ^ 4 * (Real.pi - TrigBounds.piLo) :=
    mul_nonneg (mul_nonneg hG' hR4) (sub_nonneg.2 hpi.le)
  have key : (TrigBounds.piLo : ℝ) * V.G * V.R ^ 4 / (8 * V.mu) ≤
      Real.pi * V.G * V.R ^ 4 / (8 * V.mu) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  rw [h.flow]
  linarith

/-- Validate a raw `poiseuille-flow` certificate. -/
def verifyPoiseuilleFlow (cert : PoiseuilleFlowLit) : Except String VerifiedPoiseuilleFlow := do
  unless cert.kind = "poiseuille-flow" do
    throw s!"kind: expected \"poiseuille-flow\", got \"{cert.kind}\""
  checkVector "data" #[cert.gradient, cert.viscosity, cert.radius, cert.minFlow] 4
  let G := cert.gradient.toRat
  let mu := cert.viscosity.toRat
  let R := cert.radius.toRat
  let Qmin := cert.minFlow.toRat
  if hok : PoiseuilleFlowCheck G mu R Qmin then
    pure ⟨G, mu, R, Qmin, hok⟩
  else
    unless decide (0 ≤ G) do throw "gradient: must not be negative"
    unless decide (0 < mu) do throw "viscosity: must be positive"
    throw s!"flow: about {showShort (TrigBounds.piLo * G * R ^ 4 / (8 * mu))} m³/s, less than the \
      {showShort Qmin} claimed"

/-- Parse a JSON string and `verifyPoiseuilleFlow` it. -/
def verifyPoiseuilleFlowJson (s : String) : Except String VerifiedPoiseuilleFlow := do
  let j ← Json.parse s
  let cert ← fromJson? (α := PoiseuilleFlowLit) j
  verifyPoiseuilleFlow cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.FluidThermalPoiseuilleFlow

open Englib.Run Englib.Cert

/-- Checks `poiseuille-flow` certificates. -/
def checkPoiseuilleFlow : KindCheck := .simple fun contents => do
  let V ← verifyPoiseuilleFlowJson contents
  pure ("flow-ok",
    s!"  (flow ≥ {showShort (TrigBounds.piLo * V.G * V.R ^ 4 / (8 * V.mu))} m³/s; ",
    ["laminar flow: the Reynolds number must stay below the transition, another check",
      "a Newtonian fluid, fully developed flow and no slip at the wall"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "poiseuille-flow", check := checkPoiseuilleFlow }]

end Englib.Cert.Kinds.FluidThermalPoiseuilleFlow
