/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Automotive.RoadLoad.Defs

/-!
# Road power certificates (JSON)

A `road-power` certificate claims that a vehicle holds a speed on a level road with the power
available at its wheels (`Englib.Automotive.RoadLoad`): the rolling resistance `f m g` and the air
drag `q v²` times the speed stay at most that power:

```json
{ "kind": "road-power", "rolling": {...}, "mass": {...}, "gravity": {...}, "drag": {...},
  "speed": {...}, "power": {...} }
```

Units: no unit (rolling coefficient), kg, m/s², kg/m (`q = ½ ρ C_d A`), m/s, W.

## Main definitions

* `Cert.RoadPowerLit`, `Cert.VerifiedRoadPower`, `Cert.verifyRoadPowerJson`.

## Main statements

* `Cert.VerifiedRoadPower.power_le` (in `Englib.Cert.Automotive.RoadLoad.Meaning`): **the power
  needed is at most the power available**, at the
  speed given and every lower one.

## Tags

certificate, JSON, road load, top speed, power at the wheels
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure RoadPowerLit where
  /-- Must be `"road-power"`. -/
  kind : String
  /-- Rolling resistance coefficient. -/
  rolling : RatLit
  /-- Mass (kg). -/
  mass : RatLit
  /-- Acceleration of gravity (m/s²). -/
  gravity : RatLit
  /-- Drag `q = ½ ρ C_d A` (kg/m). -/
  drag : RatLit
  /-- Speed (m/s). -/
  speed : RatLit
  /-- Power available at the wheels (W). -/
  power : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: physical data and the power at the speed at most the power available. -/
def RoadPowerCheck (f m g q v P : Rat) : Prop :=
  0 ≤ f * m * g ∧ 0 ≤ q ∧ 0 ≤ v ∧ RoadLoad.powerQ f m g q v ≤ P

instance (f m g q v P : Rat) : Decidable (RoadPowerCheck f m g q v P) := by
  unfold RoadPowerCheck; infer_instance

/-- A verified `road-power` certificate. -/
structure VerifiedRoadPower where
  /-- Rolling coefficient. -/
  f : Rat
  /-- Mass (kg). -/
  m : Rat
  /-- Gravity (m/s²). -/
  g : Rat
  /-- Drag (kg/m). -/
  q : Rat
  /-- Speed (m/s). -/
  v : Rat
  /-- Power available (W). -/
  P : Rat
  /-- **Proof** of the check. -/
  ok : RoadPowerCheck f m g q v P
  /-- **Proof** that the inputs are possible: no amount is negative, every share is in `[0, 1]`. -/
  possible : Possible [("rolling", f), ("mass", m), ("gravity", g)]

/-- Validate a raw `road-power` certificate. -/
def verifyRoadPower (c : RoadPowerLit) : Except String VerifiedRoadPower := do
  unless c.kind = "road-power" do throw s!"kind: expected \"road-power\", got \"{c.kind}\""
  checkVector "data" #[c.rolling, c.mass, c.gravity, c.drag, c.speed, c.power] 6
  let f := c.rolling.toRat
  let m := c.mass.toRat
  let g := c.gravity.toRat
  let q := c.drag.toRat
  let v := c.speed.toRat
  let P := c.power.toRat
  let hs ← possible? [("rolling", f), ("mass", m), ("gravity", g)]
  if h : RoadPowerCheck f m g q v P then
    pure ⟨f, m, g, q, v, P, h, hs.down⟩
  else
    unless decide (0 ≤ f * m * g ∧ 0 ≤ q ∧ 0 ≤ v) do
      throw "rolling, mass, gravity, drag, speed: must not be negative"
    let need := RoadLoad.powerQ f m g q v
    throw s!"power: holding {showShort (v * 36 / 10)} km/h takes {showShort (need / 1000)} kW \
      at the wheels, more than the {showShort (P / 1000)} kW available{beyondText need P}"

/-- `verifyRoadPower` of a certificate's JSON value. -/
def verifyRoadPowerOfJson (j : Json) : Except String VerifiedRoadPower := do
  let c ← fromJson? (α := RoadPowerLit) j
  verifyRoadPower c

/-- Parse a JSON string and `verifyRoadPower` it. -/
def verifyRoadPowerJson (s : String) : Except String VerifiedRoadPower := do
  let j ← Json.parse s
  verifyRoadPowerOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.AutomotiveRoadLoad

open Englib.Run Englib.Cert

/-- Checks `road-power` certificates. -/
def checkRoadPower : KindCheck := .json fun j => do
  let V ← verifyRoadPowerOfJson j
  pure ("power-ok",
    s!"  ({showShort (RoadLoad.powerQ V.f V.m V.g V.q V.v / 1000)} kW needed at " ++
      s!"{showShort (V.v * 36 / 10)} km/h, {showShort (V.P / 1000)} kW available; ",
    ["level road, no wind, constant speed", "rolling and drag coefficients from coast-down tests"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "road-power", check := checkRoadPower }]

end Englib.Cert.Kinds.AutomotiveRoadLoad
