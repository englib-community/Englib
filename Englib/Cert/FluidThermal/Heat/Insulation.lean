/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.FluidThermal.Heat.Conduction
public import Englib.Core.Elementary.Log
public import Mathlib.Analysis.Real.Pi.Bounds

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
def insulationPiHi : ℚ := 3141593 / 1000000

/-- The number of terms of the logarithm series used by the checker. -/
def insulationTerms : ℕ := 60

/-- A lower bound of the resistance `ln(r/a)/k + 1/(r t)`. -/
def resistanceLo (k t a r : ℚ) : ℚ :=
  LogBounds.lo (r / a) (LogBounds.choose (r / a)) insulationTerms / k + 1 / (r * t)

/-- An upper bound of the heat lost per metre. -/
def lossHi (k t a r ΔT : ℚ) : ℚ := 2 * insulationPiHi * ΔT / resistanceLo k t a r

/-- The check: positive data, `a ≤ r`, `ΔT ≥ 0`, the logarithm bounds apply, a positive lower
bound of the resistance, and the upper bound of the loss at most the claim. -/
def InsulationCheck (k t a r ΔT q : ℚ) : Prop :=
  0 < k ∧ 0 < t ∧ 0 < a ∧ a ≤ r ∧ 0 ≤ ΔT ∧ LogBounds.Ok (r / a) (LogBounds.choose (r / a)) ∧
    0 < resistanceLo k t a r ∧ lossHi k t a r ΔT ≤ q

instance (k t a r ΔT q : ℚ) : Decidable (InsulationCheck k t a r ΔT q) := by
  unfold InsulationCheck LogBounds.Ok; infer_instance

/-- A verified `pipe-insulation` certificate. -/
structure VerifiedInsulation where
  /-- Conductivity (W/(m·K)). -/
  k : ℚ
  /-- Outside coefficient (W/(m²·K)). -/
  t : ℚ
  /-- Pipe radius (m). -/
  a : ℚ
  /-- Outer radius (m). -/
  r : ℚ
  /-- Temperature difference (K). -/
  ΔT : ℚ
  /-- Loss claimed (W/m). -/
  q : ℚ
  /-- **Proof** of the check. -/
  ok : InsulationCheck k t a r ΔT q

/-- **The pipe loses at most the heat claimed**, per metre. -/
theorem VerifiedInsulation.loss_le (V : VerifiedInsulation) :
    Conduction.lossPerLength V.k V.t V.a V.r V.ΔT ≤ V.q := by
  obtain ⟨hk, ht, ha, har, hT, hok, hR, hq⟩ := V.ok
  have hl := (LogBounds.mem hok insulationTerms).1
  have hr : (0 : ℚ) < V.r := ha.trans_le har
  -- the resistance is at least its lower bound
  have hres : ((resistanceLo V.k V.t V.a V.r : ℚ) : ℝ) ≤ Conduction.insulation V.k V.t V.a V.r := by
    simp only [resistanceLo, Conduction.insulation]
    push_cast
    have hk' : (0 : ℝ) < V.k := by exact_mod_cast hk
    have := div_le_div_of_nonneg_right hl hk'.le
    push_cast at this
    linarith
  have hR' : (0 : ℝ) < (resistanceLo V.k V.t V.a V.r : ℚ) := by exact_mod_cast hR
  have hT' : (0 : ℝ) ≤ V.ΔT := by exact_mod_cast hT
  have hpi : Real.pi ≤ (insulationPiHi : ℝ) := by
    have := Real.pi_lt_d6
    simp only [insulationPiHi]
    push_cast
    linarith
  have hq' : ((lossHi V.k V.t V.a V.r V.ΔT : ℚ) : ℝ) ≤ V.q := by exact_mod_cast hq
  simp only [lossHi] at hq'
  push_cast at hq'
  unfold Conduction.lossPerLength
  refine le_trans ?_ hq'
  have hnum : 2 * Real.pi * V.ΔT ≤ 2 * (insulationPiHi : ℝ) * V.ΔT := by nlinarith
  calc 2 * Real.pi * V.ΔT / Conduction.insulation V.k V.t V.a V.r
      ≤ 2 * Real.pi * V.ΔT / ((resistanceLo V.k V.t V.a V.r : ℚ) : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hR' hres
    _ ≤ 2 * (insulationPiHi : ℝ) * V.ΔT / ((resistanceLo V.k V.t V.a V.r : ℚ) : ℝ) :=
        div_le_div_of_nonneg_right hnum hR'.le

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
    unless decide (LogBounds.Ok (r / a) (LogBounds.choose (r / a)) ∧ 0 < resistanceLo k t a r)
      do throw "outerRadius, pipeRadius: the radius ratio is outside what the bounds handle"
    let hi := lossHi k t a r ΔT
    let crit := k / t
    let hint := if r < crit then s!" The insulation is thinner than the critical radius \
      {showShort crit} m: up to that radius, more insulation loses MORE heat; go well beyond \
      it, or use a material with a lower conductivity" else
      " Thicker insulation or a lower conductivity lowers it"
    throw s!"heat loss: the pipe may lose up to {showShort hi} W/m, more than the \
      {showShort q} W/m claimed{beyondText hi q}.{hint}"

/-- Parse a JSON string and `verifyInsulation` it. -/
def verifyInsulationJson (s : String) : Except String VerifiedInsulation := do
  let j ← Json.parse s
  let c ← fromJson? (α := InsulationLit) j
  verifyInsulation c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.FluidThermalHeatInsulation

open Englib.Run Englib.Cert

/-- Checks `pipe-insulation` certificates. -/
def checkInsulation : KindCheck := .simple fun contents => do
  let V ← verifyInsulationJson contents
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
