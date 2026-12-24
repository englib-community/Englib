/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.Elementary.Log.Defs

/-!
# Pipe insulation certificates (JSON)

A `pipe-insulation` certificate claims that an insulated pipe loses at most a given heat per
metre (`Englib.FluidThermal.Heat.Conduction.lossPerLength`): heat crosses the insulation by
conduction, then reaches the air by convection:

```json
{ "kind": "pipe-insulation", "conductivity": {...}, "outsideCoefficient": {...},
  "pipeRadius": {...}, "outerRadius": {...}, "temperatureDifference": {...},
  "maxLoss": {...} }
```

Units: W/(m·K), W/(m²·K), m, m, K (the pipe's outer wall above the air), W/m.

## Main definitions

* `Cert.InsulationLit`, `Cert.VerifiedInsulation`, `Cert.verifyInsulationJson`.

## Main statements

* `Cert.VerifiedInsulation.loss_le`: **the pipe loses at most the heat claimed**.

## Tags

certificate, JSON, insulation, heat loss, critical radius
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure InsulationLit where
  /-- Must be `"pipe-insulation"`. -/
  kind : String
  /-- Conductivity of the insulation (W/(m·K)). -/
  conductivity : RatLit
  /-- Heat transfer coefficient to the air outside (W/(m²·K)). -/
  outsideCoefficient : RatLit
  /-- Outer radius of the pipe (m). -/
  pipeRadius : RatLit
  /-- Outer radius of the insulation (m). -/
  outerRadius : RatLit
  /-- Temperature of the pipe wall above the air (K). -/
  temperatureDifference : RatLit
  /-- Largest heat loss claimed (W/m). -/
  maxLoss : RatLit
  deriving FromJson, ToJson, Repr

/-- An upper bound of `π` (Mathlib's `Real.pi_lt_d6`). -/
def insulationPiHi : Rat := 3141593 / 1000000

/-- The number of terms of the logarithm series used by the checker. -/
def insulationTerms : Nat := 60

/-- A lower bound of the resistance `ln(r/a)/k + 1/(r t)`. -/
def resistanceLo (k t a r : Rat) : Rat :=
  LogBounds.loQ (r / a) (LogBounds.chooseQ (r / a)) insulationTerms / k + 1 / (r * t)

/-- An upper bound of the heat lost per metre. -/
def lossHi (k t a r ΔT : Rat) : Rat := 2 * insulationPiHi * ΔT / resistanceLo k t a r

/-- The check: positive data, `a ≤ r`, `ΔT ≥ 0`, the logarithm bounds apply, a positive lower
bound of the resistance, and the upper bound of the loss at most the claim. -/
def InsulationCheck (k t a r ΔT q : Rat) : Prop :=
  0 < k ∧ 0 < t ∧ 0 < a ∧ a ≤ r ∧ 0 ≤ ΔT ∧ LogBounds.OkQ (r / a) (LogBounds.chooseQ (r / a)) ∧
    0 < resistanceLo k t a r ∧ lossHi k t a r ΔT ≤ q

instance (k t a r ΔT q : Rat) : Decidable (InsulationCheck k t a r ΔT q) := by
  unfold InsulationCheck LogBounds.OkQ; infer_instance

/-- A verified `pipe-insulation` certificate. -/
structure VerifiedInsulation where
  /-- Conductivity (W/(m·K)). -/
  k : Rat
  /-- Outside coefficient (W/(m²·K)). -/
  t : Rat
  /-- Pipe radius (m). -/
  a : Rat
  /-- Outer radius (m). -/
  r : Rat
  /-- Temperature difference (K). -/
  ΔT : Rat
  /-- Loss claimed (W/m). -/
  q : Rat
  /-- **Proof** of the check. -/
  ok : InsulationCheck k t a r ΔT q

/-- Validate a raw `pipe-insulation` certificate. -/
def verifyInsulation (c : InsulationLit) : Except String VerifiedInsulation := do
  unless c.kind = "pipe-insulation" do
    throw s!"kind: expected \"pipe-insulation\", got \"{c.kind}\""
  checkVector "data" #[c.conductivity, c.outsideCoefficient, c.pipeRadius, c.outerRadius,
    c.temperatureDifference, c.maxLoss] 6
  let k := c.conductivity.toRat
  let t := c.outsideCoefficient.toRat
  let a := c.pipeRadius.toRat
  let r := c.outerRadius.toRat
  let ΔT := c.temperatureDifference.toRat
  let q := c.maxLoss.toRat
  if h : InsulationCheck k t a r ΔT q then
    pure ⟨k, t, a, r, ΔT, q, h⟩
  else
    unless decide (0 < k ∧ 0 < t ∧ 0 < a) do
      throw "conductivity, outsideCoefficient, pipeRadius: must be positive"
    unless decide (a ≤ r) do
      throw s!"outerRadius: {showShort r} m is inside the pipe ({showShort a} m)"
    unless decide (0 ≤ ΔT) do
      throw "temperatureDifference: must not be negative (for a cold pipe, give the air above \
        the pipe)"
    unless decide (LogBounds.OkQ (r / a) (LogBounds.chooseQ (r / a)) ∧ 0 < resistanceLo k t a r)
      do throw "outerRadius, pipeRadius: the radius ratio is outside what the bounds handle"
    let hi := lossHi k t a r ΔT
    let crit := k / t
    let hint := if r < crit then s!" The insulation is thinner than the critical radius \
      {showShort crit} m: up to that radius, more insulation loses MORE heat; go well beyond \
      it, or use a material with a lower conductivity" else
      " Thicker insulation or a lower conductivity lowers it"
    throw s!"heat loss: the pipe may lose up to {showShort hi} W/m, more than the \
      {showShort q} W/m claimed{beyondText hi q}.{hint}"

/-- `verifyInsulation` of a certificate's JSON value. -/
def verifyInsulationOfJson (j : Json) : Except String VerifiedInsulation := do
  let c ← fromJson? (α := InsulationLit) j
  verifyInsulation c

/-- Parse a JSON string and `verifyInsulation` it. -/
def verifyInsulationJson (s : String) : Except String VerifiedInsulation := do
  let j ← Json.parse s
  verifyInsulationOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.FluidThermalHeatInsulation

open Englib.Run Englib.Cert

/-- Checks `pipe-insulation` certificates. -/
def checkInsulation : KindCheck := .json fun j => do
  let V ← verifyInsulationOfJson j
  pure ("loss-ok",
    s!"  (at most {showShort (lossHi V.k V.t V.a V.r V.ΔT)} W/m, " ++
      s!"{showShort V.q} W/m claimed; ",
    ["steady state, constant conductivity, the same coefficient all around",
      "radiation from the surface counted in the outside coefficient",
      "the pipe wall and the fluid inside not counted (with the fluid temperature as the \
        wall temperature, the loss is overestimated)"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "pipe-insulation", check := checkInsulation }]

end Englib.Cert.Kinds.FluidThermalHeatInsulation
