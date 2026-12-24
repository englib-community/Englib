/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.Elementary.Sqrt.Defs

/-!
# Flowmeter certificates (JSON)

A `venturi-flow` certificate claims that a venturi or an orifice plate, at a given pressure
difference, passes a flow between two values (`Englib.FluidThermal.Fluid.Venturi.flow`):
`Q = Cd A₂ √(2 Δp / (ρ (1 − β⁴)))`. With the full-scale pressure difference of the transmitter,
it shows that the meter covers the largest flow of the plant:

```json
{ "kind": "venturi-flow", "dischargeCoefficient": {...}, "throatArea": {...},
  "beta": {...}, "density": {...}, "pressureDifference": {...},
  "minFlow": {...}, "maxFlow": {...} }
```

Units: no unit, m², no unit (throat over pipe diameter), kg/m³, Pa, m³/s.

## Main definitions

* `Cert.VenturiLit`, `Cert.VerifiedVenturi`, `Cert.verifyVenturiJson`.

## Main statements

* `Cert.VerifiedVenturi.flow_mem` (in `Englib.Cert.FluidThermal.Fluid.Venturi.Meaning`): **the flow
  lies between `minFlow` and `maxFlow`**.

## Tags

certificate, JSON, venturi, orifice plate, flow measurement
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure VenturiLit where
  /-- Must be `"venturi-flow"`. -/
  kind : String
  /-- Discharge coefficient `Cd`. -/
  dischargeCoefficient : RatLit
  /-- Throat area `A₂` (m²). -/
  throatArea : RatLit
  /-- Diameter ratio `β` (throat over pipe). -/
  beta : RatLit
  /-- Density of the fluid (kg/m³). -/
  density : RatLit
  /-- Pressure difference (Pa). -/
  pressureDifference : RatLit
  /-- Smallest flow claimed (m³/s). -/
  minFlow : RatLit
  /-- Largest flow claimed (m³/s). -/
  maxFlow : RatLit
  deriving FromJson, ToJson, Repr

/-- The number under the square root, `2 Δp / (ρ (1 − β⁴))`. -/
def venturiSq (β ρ Δp : Rat) : Rat := 2 * Δp / (ρ * (1 - β ^ 4))

/-- The check: `Cd A₂ ≥ 0`, `ρ (1 − β⁴) > 0`, `Δp ≥ 0`, the square root bounds, and the flow
bounds within the claims. -/
def VenturiCheck (Cd A β ρ Δp lo hi : Rat) : Prop :=
  0 ≤ Cd * A ∧ 0 < ρ * (1 - β ^ 4) ∧ 0 ≤ Δp ∧
    SqrtBounds.Box (venturiSq β ρ Δp) (SqrtBounds.lo (venturiSq β ρ Δp))
      (SqrtBounds.hi (venturiSq β ρ Δp)) ∧
    lo ≤ Cd * A * SqrtBounds.lo (venturiSq β ρ Δp) ∧
    Cd * A * SqrtBounds.hi (venturiSq β ρ Δp) ≤ hi

instance (Cd A β ρ Δp lo hi : Rat) : Decidable (VenturiCheck Cd A β ρ Δp lo hi) := by
  unfold VenturiCheck; infer_instance

/-- A verified `venturi-flow` certificate. -/
structure VerifiedVenturi where
  /-- Discharge coefficient. -/
  Cd : Rat
  /-- Throat area (m²). -/
  A : Rat
  /-- Diameter ratio. -/
  β : Rat
  /-- Density (kg/m³). -/
  ρ : Rat
  /-- Pressure difference (Pa). -/
  Δp : Rat
  /-- Smallest flow claimed (m³/s). -/
  lo : Rat
  /-- Largest flow claimed (m³/s). -/
  hi : Rat
  /-- **Proof** of the check. -/
  ok : VenturiCheck Cd A β ρ Δp lo hi

/-- Validate a raw `venturi-flow` certificate. -/
def verifyVenturi (c : VenturiLit) : Except String VerifiedVenturi := do
  unless c.kind = "venturi-flow" do
    throw s!"kind: expected \"venturi-flow\", got \"{c.kind}\""
  checkVector "data" #[c.dischargeCoefficient, c.throatArea, c.beta, c.density,
    c.pressureDifference, c.minFlow, c.maxFlow] 7
  let Cd := c.dischargeCoefficient.toRat
  let A := c.throatArea.toRat
  let β := c.beta.toRat
  let ρ := c.density.toRat
  let Δp := c.pressureDifference.toRat
  let lo := c.minFlow.toRat
  let hi := c.maxFlow.toRat
  if h : VenturiCheck Cd A β ρ Δp lo hi then
    pure ⟨Cd, A, β, ρ, Δp, lo, hi, h⟩
  else
    unless decide (0 ≤ Cd ∧ 0 ≤ A ∧ 0 ≤ Δp) do
      throw "dischargeCoefficient, throatArea, pressureDifference: must not be negative"
    unless decide (0 < ρ ∧ 0 ≤ β ∧ β < 1) do
      throw "density: must be positive; beta: from 0 to below 1"
    let x := venturiSq β ρ Δp
    let qlo := Cd * A * SqrtBounds.lo x
    let qhi := Cd * A * SqrtBounds.hi x
    if decide (qhi ≤ hi) then
      throw s!"flow: about {showShort qlo} m³/s at {showShort Δp} Pa, below the \
        {showShort lo} m³/s claimed{beyondText qlo lo}. A smaller throat (more pressure \
        difference for the same flow) or a transmitter with a higher range covers it"
    else
      throw s!"flow: about {showShort qhi} m³/s at {showShort Δp} Pa, above the \
        {showShort hi} m³/s claimed{beyondText qhi hi}"

/-- `verifyVenturi` of a certificate's JSON value. -/
def verifyVenturiOfJson (j : Json) : Except String VerifiedVenturi := do
  let c ← fromJson? (α := VenturiLit) j
  verifyVenturi c

/-- Parse a JSON string and `verifyVenturi` it. -/
def verifyVenturiJson (s : String) : Except String VerifiedVenturi := do
  let j ← Json.parse s
  verifyVenturiOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.FluidThermalFluidVenturi

open Englib.Run Englib.Cert

/-- Checks `venturi-flow` certificates. -/
def checkVenturi : KindCheck := .json fun j => do
  let V ← verifyVenturiOfJson j
  pure ("flow-in-range",
    s!"  (flow between {showShort V.lo} and {showShort V.hi} m³/s at " ++
      s!"{showShort V.Δp} Pa; ",
    ["the discharge coefficient from calibration or the standard of the device",
      "incompressible flow (for a gas, a small pressure difference or an expansion factor)"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "venturi-flow", check := checkVenturi }]

end Englib.Cert.Kinds.FluidThermalFluidVenturi
