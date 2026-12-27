/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Aerospace.StallSpeed.Defs

/-!
# Stall certificates (JSON)

A `stall` certificate claims that at a given speed the wing makes at least the lift needed to carry
the weight: the speed is above the stall speed.

```json
{ "kind": "stall", "weight": {}, "density": {}, "area": {}, "liftCoefficient": {}, "speed": {} }
```

Units: N, kg/m³, m², no unit (lift coefficient), m/s. Use the largest lift coefficient of the
configuration (flaps, slats) from tests.

## Main definitions

* `Cert.StallLit`, `Cert.VerifiedStall`, `Cert.verifyStallJson`.

## Main statements

* `Cert.VerifiedStall.above_stall` (in `Englib.Cert.Aerospace.StallSpeed.Meaning`): **`V² ≥ 2 W / (ρ
  S C_L)`**.

## Tags

certificate, JSON, lift, stall speed
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure StallLit where
  /-- Must be `"stall"`. -/
  kind : String
  /-- Weight (N). -/
  weight : RatLit
  /-- Air density (kg/m³). -/
  density : RatLit
  /-- Wing area (m²). -/
  area : RatLit
  /-- Lift coefficient. -/
  liftCoefficient : RatLit
  /-- Speed (m/s). -/
  speed : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified `stall` certificate. -/
structure VerifiedStall where
  /-- Weight (N). -/
  W : Rat
  /-- Air density (kg/m³). -/
  ρ : Rat
  /-- Wing area (m²). -/
  S : Rat
  /-- Lift coefficient. -/
  CL : Rat
  /-- Speed (m/s). -/
  v : Rat
  /-- **Proof** of the check. -/
  ok : 0 < ρ ∧ 0 < S ∧ 0 < CL ∧ W ≤ StallSpeed.liftQ ρ v S CL
  /-- **Proof** that the inputs are possible: no amount is negative, every share is in `[0, 1]`. -/
  possible : Possible [("weight", W), ("speed", v)]

/-- The lift as a function of speed, wing area, lift coefficient and air density, and those
inputs by name, for advice (`adviseOk`, `adviseFail`). -/
def stallModel (ρ v S CL : Rat) : (Array Rat → Rat) × Array (String × Rat) :=
  (fun xs => StallSpeed.liftQ (xs.getD 3 0) (xs.getD 0 0) (xs.getD 1 0) (xs.getD 2 0),
    #[("speed", v), ("wing area", S), ("lift coefficient", CL), ("air density", ρ)])

/-- Validate a raw `stall` certificate. -/
def verifyStall (c : StallLit) : Except String VerifiedStall := do
  unless c.kind = "stall" do throw s!"kind: expected \"stall\", got \"{c.kind}\""
  checkVector "data" #[c.weight, c.density, c.area, c.liftCoefficient, c.speed] 5
  let W := c.weight.toRat
  let ρ := c.density.toRat
  let S := c.area.toRat
  let CL := c.liftCoefficient.toRat
  let v := c.speed.toRat
  let hs ← possible? [("weight", W), ("speed", v)]
  if h : 0 < ρ ∧ 0 < S ∧ 0 < CL ∧ W ≤ StallSpeed.liftQ ρ v S CL then
    pure ⟨W, ρ, S, CL, v, h, hs.down⟩
  else
    unless decide (0 < ρ ∧ 0 < S ∧ 0 < CL) do
      throw "density, area, liftCoefficient: must be positive"
    let (f, xs) := stallModel ρ v S CL
    throw s!"the lift is {showDec (StallSpeed.liftQ ρ v S CL) 0} N, less than the weight \
      {showDec W 0} N{beyondText (StallSpeed.liftQ ρ v S CL) W}.{adviseFail f xs W false}"

/-- `verifyStall` of a certificate's JSON value. -/
def verifyStallOfJson (j : Json) : Except String VerifiedStall := do
  let c ← fromJson? (α := StallLit) j
  verifyStall c

/-- Parse a JSON string and `verifyStall` it. -/
def verifyStallJson (s : String) : Except String VerifiedStall := do
  let j ← Json.parse s
  verifyStallOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.AerospaceStallSpeed

open Englib.Run Englib.Cert

/-- Checks `stall` certificates. -/
def checkStall : KindCheck := .json fun j => do
  let V ← verifyStallOfJson j
  pure ("above-stall",
    s!"  ({showShort V.v} m/s; \
      {(fun (f, xs) => adviseOk f xs V.W false "lift") (stallModel V.ρ V.v V.S V.CL)}; ",
    ["largest lift coefficient from tests", "weight from the weighing report"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "stall", check := checkStall }]

end Englib.Cert.Kinds.AerospaceStallSpeed
