/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.FluidThermal.Fluid.Drag

/-!
# Drag power certificates (JSON)

A `drag-power` certificate claims that pushing a body through air or water at a speed takes at most
a given power against drag, and so at any lower speed (`Englib.FluidThermal.Fluid.Drag`): the force
is `ρ C_d A v² / 2` and the power `ρ C_d A v³ / 2`.

```json
{ "kind": "drag-power", "density": {...}, "dragCoefficient": {...}, "area": {...}, "speed": {...},
  "maxPower": {...} }
```

Units: kg/m³, m², m/s, W.

## Main definitions

* `Cert.DragPowerLit`, `Cert.VerifiedDragPower`, `Cert.verifyDragPowerJson`.

## Main statements

* `Cert.VerifiedDragPower.power_le`: **the drag takes at most the power claimed**, at this speed
  and any lower one.

## Tags

certificate, JSON, aerodynamic drag, power
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure DragPowerLit where
  /-- Must be `"drag-power"`. -/
  kind : String
  /-- Density of the fluid (kg/m³). -/
  density : RatLit
  /-- Drag coefficient. -/
  dragCoefficient : RatLit
  /-- Frontal area (m²). -/
  area : RatLit
  /-- Speed (m/s). -/
  speed : RatLit
  /-- Largest power claimed (W). -/
  maxPower : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: physical data and the power at most the claim. -/
def DragPowerCheck (rho Cd A v Pmax : ℚ) : Prop :=
  0 ≤ rho ∧ 0 ≤ Cd ∧ 0 ≤ A ∧ 0 ≤ v ∧ Drag.power rho Cd A v ≤ Pmax

instance (rho Cd A v Pmax : ℚ) : Decidable (DragPowerCheck rho Cd A v Pmax) := by
  unfold DragPowerCheck; infer_instance

/-- A verified `drag-power` certificate. -/
structure VerifiedDragPower where
  /-- Density of the fluid (kg/m³). -/
  rho : ℚ
  /-- Drag coefficient. -/
  Cd : ℚ
  /-- Frontal area (m²). -/
  A : ℚ
  /-- Speed (m/s). -/
  v : ℚ
  /-- Largest power claimed (W). -/
  Pmax : ℚ
  /-- **Proof** of the check. -/
  ok : DragPowerCheck rho Cd A v Pmax

/-- **The drag takes at most the power claimed**, at this speed and any lower one. -/
theorem VerifiedDragPower.power_le (V : VerifiedDragPower) {w : ℚ} (h0 : 0 ≤ w) (h : w ≤ V.v) :
    Drag.power V.rho V.Cd V.A w ≤ V.Pmax := by
  obtain ⟨hr, hc, hA, -, hp⟩ := V.ok
  refine le_trans ?_ hp
  unfold Drag.power Drag.force
  have hk : 0 ≤ V.rho * V.Cd * V.A := mul_nonneg (mul_nonneg hr hc) hA
  have h3 : w ^ 2 * w ≤ V.v ^ 2 * V.v :=
    mul_le_mul (pow_le_pow_left₀ h0 h 2) h h0 (sq_nonneg _)
  have := mul_le_mul_of_nonneg_left h3 hk
  nlinarith

/-- Validate a raw `drag-power` certificate. -/
def verifyDragPower (cert : DragPowerLit) : Except String VerifiedDragPower := do
  unless cert.kind = "drag-power" do
    throw s!"kind: expected \"drag-power\", got \"{cert.kind}\""
  checkVector "data" #[cert.density, cert.dragCoefficient, cert.area, cert.speed, cert.maxPower] 5
  let rho := cert.density.toRat
  let Cd := cert.dragCoefficient.toRat
  let A := cert.area.toRat
  let v := cert.speed.toRat
  let Pmax := cert.maxPower.toRat
  if hok : DragPowerCheck rho Cd A v Pmax then
    pure ⟨rho, Cd, A, v, Pmax, hok⟩
  else
    unless decide (0 ≤ rho ∧ 0 ≤ Cd ∧ 0 ≤ A ∧ 0 ≤ v) do
      throw "density, dragCoefficient, area, speed: must not be negative"
    let got := Drag.power rho Cd A v
    throw s!"power: {showShort got} W, above the {showShort Pmax} W claimed{beyondText got Pmax}. \
      Twice the speed takes eight times the power"

/-- Parse a JSON string and `verifyDragPower` it. -/
def verifyDragPowerJson (s : String) : Except String VerifiedDragPower := do
  let j ← Json.parse s
  let cert ← fromJson? (α := DragPowerLit) j
  verifyDragPower cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.FluidThermalDragPower

open Englib.Run Englib.Cert

/-- Checks `drag-power` certificates. -/
def checkDragPower : KindCheck := .simple fun contents => do
  let V ← verifyDragPowerJson contents
  pure ("power-ok",
    s!"  ({showShort (Drag.power V.rho V.Cd V.A V.v)} W; ",
    ["a drag coefficient constant over the speeds covered",
      "still fluid: a headwind or current adds to the speed"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "drag-power", check := checkDragPower }]

end Englib.Cert.Kinds.FluidThermalDragPower
