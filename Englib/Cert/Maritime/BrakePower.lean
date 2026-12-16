/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Maritime.Propulsion

/-!
# Ship brake power certificates (JSON)

A `brake-power` certificate claims that the installed engine power covers the power needed to push a
ship at a speed: the effective power `R v`, divided by the hull, open-water, relative rotative and
shaft efficiencies (`Englib.Maritime.Propulsion`).

```json
{ "kind": "brake-power", "resistance": {...}, "speed": {...}, "hull": {...}, "openWater": {...},
  "rotative": {...}, "shaft": {...}, "installed": {...} }
```

Units: kN, m/s, kW; the efficiencies are fractions.

## Main definitions

* `Cert.BrakePowerLit`, `Cert.VerifiedBrakePower`, `Cert.verifyBrakePowerJson`.

## Main statements

* `Cert.VerifiedBrakePower.covers`: **the installed power covers the brake power**.

## Tags

certificate, JSON, ship propulsion, brake power, efficiency
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure BrakePowerLit where
  /-- Must be `"brake-power"`. -/
  kind : String
  /-- Total resistance at the speed (kN). -/
  resistance : RatLit
  /-- Speed (m/s). -/
  speed : RatLit
  /-- Hull efficiency. -/
  hull : RatLit
  /-- Open-water propeller efficiency. -/
  openWater : RatLit
  /-- Relative rotative efficiency. -/
  rotative : RatLit
  /-- Shaft efficiency. -/
  shaft : RatLit
  /-- Installed brake power (kW). -/
  installed : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: the efficiencies with a positive product at most 1, `R v ≥ 0` and the brake
power at most the installed power. -/
def BrakePowerCheck (R v eH eO eR eS P : ℚ) : Prop :=
  0 < eH * eO * eR * eS ∧ eH * eO * eR * eS ≤ 1 ∧ 0 ≤ R * v ∧
    Propulsion.brake R v eH eO eR eS ≤ P

instance (R v eH eO eR eS P : ℚ) : Decidable (BrakePowerCheck R v eH eO eR eS P) := by
  unfold BrakePowerCheck; infer_instance

/-- A verified `brake-power` certificate. -/
structure VerifiedBrakePower where
  /-- Total resistance at the speed (kN). -/
  R : ℚ
  /-- Speed (m/s). -/
  v : ℚ
  /-- Hull efficiency. -/
  eH : ℚ
  /-- Open-water propeller efficiency. -/
  eO : ℚ
  /-- Relative rotative efficiency. -/
  eR : ℚ
  /-- Shaft efficiency. -/
  eS : ℚ
  /-- Installed brake power (kW). -/
  P : ℚ
  /-- **Proof** of the check. -/
  ok : BrakePowerCheck R v eH eO eR eS P

/-- **The installed power covers the brake power**, which is at least the effective power. -/
theorem VerifiedBrakePower.covers (V : VerifiedBrakePower) :
    Propulsion.effective V.R V.v ≤ Propulsion.brake V.R V.v V.eH V.eO V.eR V.eS ∧
      Propulsion.brake V.R V.v V.eH V.eO V.eR V.eS ≤ V.P :=
  ⟨Propulsion.effective_le_brake V.ok.2.2.1 V.ok.1 V.ok.2.1, V.ok.2.2.2⟩

/-- Validate a raw `brake-power` certificate. -/
def verifyBrakePower (cert : BrakePowerLit) : Except String VerifiedBrakePower := do
  unless cert.kind = "brake-power" do
    throw s!"kind: expected \"brake-power\", got \"{cert.kind}\""
  checkVector "data" #[cert.resistance, cert.speed, cert.hull, cert.openWater, cert.rotative,
    cert.shaft, cert.installed] 7
  let R := cert.resistance.toRat
  let v := cert.speed.toRat
  let eH := cert.hull.toRat
  let eO := cert.openWater.toRat
  let eR := cert.rotative.toRat
  let eS := cert.shaft.toRat
  let P := cert.installed.toRat
  if hok : BrakePowerCheck R v eH eO eR eS P then
    pure ⟨R, v, eH, eO, eR, eS, P, hok⟩
  else
    unless decide (0 < eH * eO * eR * eS ∧ eH * eO * eR * eS ≤ 1) do
      throw "efficiencies: their product must be positive and at most 1"
    unless decide (0 ≤ R * v) do throw "resistance, speed: R v must not be negative"
    let got := Propulsion.brake R v eH eO eR eS
    throw s!"power: {showShort got} kW needed, more than the {showShort P} kW installed\
      {beyondText got P}"

/-- Parse a JSON string and `verifyBrakePower` it. -/
def verifyBrakePowerJson (s : String) : Except String VerifiedBrakePower := do
  let j ← Json.parse s
  let cert ← fromJson? (α := BrakePowerLit) j
  verifyBrakePower cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.MaritimeBrakePower

open Englib.Run Englib.Cert

/-- Checks `brake-power` certificates. -/
def checkBrakePower : KindCheck := .simple fun contents => do
  let V ← verifyBrakePowerJson contents
  pure ("power-ok",
    s!"  ({showShort (Propulsion.brake V.R V.v V.eH V.eO V.eR V.eS)} kW; ",
    ["calm water resistance: a sea margin for waves, wind and fouling comes on top",
      "efficiencies from model tests or a cited method"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "brake-power", check := checkBrakePower }]

end Englib.Cert.Kinds.MaritimeBrakePower
