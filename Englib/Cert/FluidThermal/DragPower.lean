/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.FluidThermal.Fluid.Drag.Defs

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

* `Cert.VerifiedDragPower.power_le` (in `Englib.Cert.FluidThermal.DragPower.Meaning`): **the drag
  takes at most the power claimed**, at this speed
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
def DragPowerCheck (rho Cd A v Pmax : Rat) : Prop :=
  0 ≤ rho ∧ 0 ≤ Cd ∧ 0 ≤ A ∧ 0 ≤ v ∧ Drag.powerQ rho Cd A v ≤ Pmax

instance (rho Cd A v Pmax : Rat) : Decidable (DragPowerCheck rho Cd A v Pmax) := by
  unfold DragPowerCheck; infer_instance

/-- A verified `drag-power` certificate. -/
structure VerifiedDragPower where
  /-- Density of the fluid (kg/m³). -/
  rho : Rat
  /-- Drag coefficient. -/
  Cd : Rat
  /-- Frontal area (m²). -/
  A : Rat
  /-- Speed (m/s). -/
  v : Rat
  /-- Largest power claimed (W). -/
  Pmax : Rat
  /-- **Proof** of the check. -/
  ok : DragPowerCheck rho Cd A v Pmax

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
    let got := Drag.powerQ rho Cd A v
    throw s!"power: {showShort got} W, above the {showShort Pmax} W claimed{beyondText got Pmax}. \
      Twice the speed takes eight times the power"

/-- `verifyDragPower` of a certificate's JSON value. -/
def verifyDragPowerOfJson (j : Json) : Except String VerifiedDragPower := do
  let cert ← fromJson? (α := DragPowerLit) j
  verifyDragPower cert

/-- Parse a JSON string and `verifyDragPower` it. -/
def verifyDragPowerJson (s : String) : Except String VerifiedDragPower := do
  let j ← Json.parse s
  verifyDragPowerOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.FluidThermalDragPower

open Englib.Run Englib.Cert

/-- Checks `drag-power` certificates. -/
def checkDragPower : KindCheck := .json fun j => do
  let V ← verifyDragPowerOfJson j
  pure ("power-ok",
    s!"  ({showShort (Drag.powerQ V.rho V.Cd V.A V.v)} W; ",
    ["a drag coefficient constant over the speeds covered",
      "still fluid: a headwind or current adds to the speed"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "drag-power", check := checkDragPower }]

end Englib.Cert.Kinds.FluidThermalDragPower
