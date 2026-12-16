/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Aerospace.RocketThrust

/-!
# Rocket thrust certificates (JSON)

A `rocket-thrust` certificate claims that a rocket engine gives at least a thrust at an ambient
pressure, and so at every lower one, up to vacuum (`Englib.Aerospace.RocketThrust`): the thrust is
`ṁ vₑ + (pₑ − pₐ) Aₑ`.

```json
{ "kind": "rocket-thrust", "massFlow": {...}, "exhaustSpeed": {...}, "exitPressure": {...},
  "ambientPressure": {...}, "exitArea": {...}, "minThrust": {...} }
```

Units: kg/s, m/s, Pa, m², N.

## Main definitions

* `Cert.RocketThrustLit`, `Cert.VerifiedRocketThrust`, `Cert.verifyRocketThrustJson`.

## Main statements

* `Cert.VerifiedRocketThrust.thrust_ge`: **the engine gives at least the thrust claimed**.

## Tags

certificate, JSON, rocket, thrust, nozzle
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure RocketThrustLit where
  /-- Must be `"rocket-thrust"`. -/
  kind : String
  /-- Mass flow (kg/s). -/
  massFlow : RatLit
  /-- Exhaust speed at the exit (m/s). -/
  exhaustSpeed : RatLit
  /-- Exit pressure (Pa). -/
  exitPressure : RatLit
  /-- Highest ambient pressure (Pa). -/
  ambientPressure : RatLit
  /-- Exit area (m²). -/
  exitArea : RatLit
  /-- Smallest thrust claimed (N). -/
  minThrust : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: an exit area not negative and the thrust at least the claim. -/
def RocketThrustCheck (m ve pe pa Ae F : ℚ) : Prop :=
  0 ≤ Ae ∧ F ≤ RocketThrust.thrust m ve pe pa Ae

instance (m ve pe pa Ae F : ℚ) : Decidable (RocketThrustCheck m ve pe pa Ae F) := by
  unfold RocketThrustCheck; infer_instance

/-- A verified `rocket-thrust` certificate. -/
structure VerifiedRocketThrust where
  /-- Mass flow (kg/s). -/
  m : ℚ
  /-- Exhaust speed at the exit (m/s). -/
  ve : ℚ
  /-- Exit pressure (Pa). -/
  pe : ℚ
  /-- Highest ambient pressure (Pa). -/
  pa : ℚ
  /-- Exit area (m²). -/
  Ae : ℚ
  /-- Smallest thrust claimed (N). -/
  F : ℚ
  /-- **Proof** of the check. -/
  ok : RocketThrustCheck m ve pe pa Ae F

/-- **The engine gives at least the thrust claimed** at this ambient pressure and every lower
one. -/
theorem VerifiedRocketThrust.thrust_ge (V : VerifiedRocketThrust) {p : ℚ} (h : p ≤ V.pa) :
    V.F ≤ RocketThrust.thrust V.m V.ve V.pe p V.Ae :=
  V.ok.2.trans (RocketThrust.thrust_anti V.ok.1 h)

/-- Validate a raw `rocket-thrust` certificate. -/
def verifyRocketThrust (cert : RocketThrustLit) : Except String VerifiedRocketThrust := do
  unless cert.kind = "rocket-thrust" do
    throw s!"kind: expected \"rocket-thrust\", got \"{cert.kind}\""
  checkVector "data" #[cert.massFlow, cert.exhaustSpeed, cert.exitPressure, cert.ambientPressure,
    cert.exitArea, cert.minThrust] 6
  let m := cert.massFlow.toRat
  let ve := cert.exhaustSpeed.toRat
  let pe := cert.exitPressure.toRat
  let pa := cert.ambientPressure.toRat
  let Ae := cert.exitArea.toRat
  let F := cert.minThrust.toRat
  if hok : RocketThrustCheck m ve pe pa Ae F then
    pure ⟨m, ve, pe, pa, Ae, F, hok⟩
  else
    unless decide (0 ≤ Ae) do throw "exitArea: must not be negative"
    let got := RocketThrust.thrust m ve pe pa Ae
    throw s!"thrust: {showShort got} N at {showShort pa} Pa, less than the {showShort F} N \
      claimed{beyondText got F}"

/-- Parse a JSON string and `verifyRocketThrust` it. -/
def verifyRocketThrustJson (s : String) : Except String VerifiedRocketThrust := do
  let j ← Json.parse s
  let cert ← fromJson? (α := RocketThrustLit) j
  verifyRocketThrust cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.AerospaceRocketThrust

open Englib.Run Englib.Cert

/-- Checks `rocket-thrust` certificates. -/
def checkRocketThrust : KindCheck := .simple fun contents => do
  let V ← verifyRocketThrustJson contents
  pure ("thrust-ok",
    s!"  ({showShort (RocketThrust.thrust V.m V.ve V.pe V.pa V.Ae)} N; ",
    ["one-dimensional exhaust at the exit plane, without flow separation",
      "the exhaust speed and exit pressure from the engine's tests or nozzle design"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "rocket-thrust", check := checkRocketThrust }]

end Englib.Cert.Kinds.AerospaceRocketThrust
