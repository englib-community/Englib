/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.OtherEngineering.Tractive.Defs

/-!
# Drawbar power certificates (JSON)

A `drawbar-power` certificate claims that a tractor engine of a power can sustain a drawbar pull at
a speed (`Englib.OtherEngineering.Tractive`): the engine needs `F v / η`, never less than the
drawbar power `F v`.

```json
{ "kind": "drawbar-power", "force": {...}, "speed": {...}, "efficiency": {...}, "power": {...} }
```

Units: N, m/s, W.

## Main definitions

* `Cert.DrawbarPowerLit`, `Cert.VerifiedDrawbarPower`, `Cert.verifyDrawbarPowerJson`.

## Main statements

* `Cert.VerifiedDrawbarPower.enough` (in `Englib.Cert.OtherEngineering.DrawbarPower.Meaning`): **the
  engine is enough**.

## Tags

certificate, JSON, tractor, drawbar power, agricultural engineering
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure DrawbarPowerLit where
  /-- Must be `"drawbar-power"`. -/
  kind : String
  /-- Drawbar force (N). -/
  force : RatLit
  /-- Speed (m/s). -/
  speed : RatLit
  /-- Tractive efficiency. -/
  efficiency : RatLit
  /-- Engine power available (W). -/
  power : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: drawbar power not negative, `0 < η ≤ 1` and the engine power needed at most `P`. -/
def DrawbarPowerCheck (F v eta P : Rat) : Prop :=
  0 ≤ Tractive.drawbarQ F v ∧ 0 < eta ∧ eta ≤ 1 ∧ Tractive.engineQ F v eta ≤ P

instance (F v eta P : Rat) : Decidable (DrawbarPowerCheck F v eta P) := by
  unfold DrawbarPowerCheck; infer_instance

/-- A verified `drawbar-power` certificate. -/
structure VerifiedDrawbarPower where
  /-- Drawbar force (N). -/
  F : Rat
  /-- Speed (m/s). -/
  v : Rat
  /-- Tractive efficiency. -/
  eta : Rat
  /-- Engine power available (W). -/
  P : Rat
  /-- **Proof** of the check. -/
  ok : DrawbarPowerCheck F v eta P

/-- Validate a raw `drawbar-power` certificate. -/
def verifyDrawbarPower (cert : DrawbarPowerLit) : Except String VerifiedDrawbarPower := do
  unless cert.kind = "drawbar-power" do
    throw s!"kind: expected \"drawbar-power\", got \"{cert.kind}\""
  checkVector "data" #[cert.force, cert.speed, cert.efficiency, cert.power] 4
  let F := cert.force.toRat
  let v := cert.speed.toRat
  let eta := cert.efficiency.toRat
  let P := cert.power.toRat
  if hok : DrawbarPowerCheck F v eta P then
    pure ⟨F, v, eta, P, hok⟩
  else
    unless decide (0 ≤ Tractive.drawbarQ F v) do throw "force, speed: power must not be negative"
    unless decide (0 < eta ∧ eta ≤ 1) do throw "efficiency: between 0 and 1"
    throw s!"power: {showShort (Tractive.engineQ F v eta)} W needed, more than the {showShort P} W \
      available"

/-- `verifyDrawbarPower` of a certificate's JSON value. -/
def verifyDrawbarPowerOfJson (j : Json) : Except String VerifiedDrawbarPower := do
  let cert ← fromJson? (α := DrawbarPowerLit) j
  verifyDrawbarPower cert

/-- Parse a JSON string and `verifyDrawbarPower` it. -/
def verifyDrawbarPowerJson (s : String) : Except String VerifiedDrawbarPower := do
  let j ← Json.parse s
  verifyDrawbarPowerOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.OtherEngineeringDrawbarPower

open Englib.Run Englib.Cert

/-- Checks `drawbar-power` certificates. -/
def checkDrawbarPower : KindCheck := .json fun j => do
  let V ← verifyDrawbarPowerOfJson j
  pure ("enough",
    s!"  ({showShort (Tractive.engineQ V.F V.v V.eta)} W needed; ",
    ["steady pull on level ground",
      "the tractive efficiency depends on soil and tyres"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "drawbar-power", check := checkDrawbarPower }]

end Englib.Cert.Kinds.OtherEngineeringDrawbarPower
