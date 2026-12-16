/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Electrical.Machines.DCMotor

/-!
# DC motor speed certificates (JSON)

A `dc-motor-speed` certificate claims that a direct current motor turns at least at a speed under a
load torque (`Englib.Electrical.Machines.DCMotor`): from `V = R I + k ω` and `T = k I`, the speed is
`V / k − R T / k²`, and the mechanical power is at most `V² / (4 R)`.

```json
{ "kind": "dc-motor-speed", "voltage": {...}, "resistance": {...}, "constant": {...}, "torque":
  {...}, "minSpeed": {...} }
```

Units: V, ohm, V·s/rad (= N·m/A), N·m, rad/s.

## Main definitions

* `Cert.DcMotorSpeedLit`, `Cert.VerifiedDcMotorSpeed`, `Cert.verifyDcMotorSpeedJson`.

## Main statements

* `Cert.VerifiedDcMotorSpeed.speed_ge`: **every steady state turns at least at the speed
  claimed**.

## Tags

certificate, JSON, DC motor, speed, torque
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure DcMotorSpeedLit where
  /-- Must be `"dc-motor-speed"`. -/
  kind : String
  /-- Supply voltage (V). -/
  voltage : RatLit
  /-- Armature resistance (ohm). -/
  resistance : RatLit
  /-- Motor constant (V·s/rad). -/
  constant : RatLit
  /-- Load torque (N·m). -/
  torque : RatLit
  /-- Smallest speed claimed (rad/s). -/
  minSpeed : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: positive constant and resistance, and the speed at least the claim. -/
def DcMotorSpeedCheck (Vs R k T w : ℚ) : Prop :=
  0 < k ∧ 0 < R ∧ w ≤ Vs / k - R * T / k ^ 2

instance (Vs R k T w : ℚ) : Decidable (DcMotorSpeedCheck Vs R k T w) := by
  unfold DcMotorSpeedCheck; infer_instance

/-- A verified `dc-motor-speed` certificate. -/
structure VerifiedDcMotorSpeed where
  /-- Supply voltage (V). -/
  Vs : ℚ
  /-- Armature resistance (ohm). -/
  R : ℚ
  /-- Motor constant (V·s/rad). -/
  k : ℚ
  /-- Load torque (N·m). -/
  T : ℚ
  /-- Smallest speed claimed (rad/s). -/
  w : ℚ
  /-- **Proof** of the check. -/
  ok : DcMotorSpeedCheck Vs R k T w

/-- **Every steady state under this torque turns at least at the speed claimed**, and its mechanical
power is at most `V² / (4 R)`. -/
theorem VerifiedDcMotorSpeed.speed_ge (V : VerifiedDcMotorSpeed) {I ω : ℚ}
    (h : DCMotor.IsSteady V.Vs V.R V.k I ω V.T) :
    V.w ≤ ω ∧ V.T * ω ≤ V.Vs ^ 2 / (4 * V.R) := by
  obtain ⟨hk, hR, hw⟩ := V.ok
  exact ⟨h.speed_eq hk.ne' ▸ hw, h.power_le hR⟩

/-- Validate a raw `dc-motor-speed` certificate. -/
def verifyDcMotorSpeed (cert : DcMotorSpeedLit) : Except String VerifiedDcMotorSpeed := do
  unless cert.kind = "dc-motor-speed" do
    throw s!"kind: expected \"dc-motor-speed\", got \"{cert.kind}\""
  checkVector "data" #[cert.voltage, cert.resistance, cert.constant, cert.torque, cert.minSpeed] 5
  let Vs := cert.voltage.toRat
  let R := cert.resistance.toRat
  let k := cert.constant.toRat
  let T := cert.torque.toRat
  let w := cert.minSpeed.toRat
  if hok : DcMotorSpeedCheck Vs R k T w then
    pure ⟨Vs, R, k, T, w, hok⟩
  else
    unless decide (0 < k ∧ 0 < R) do throw "constant, resistance: must be positive"
    throw s!"speed: {showShort (Vs / k - R * T / k ^ 2)} rad/s under {showShort T} N·m, less \
      than the {showShort w} rad/s claimed"

/-- Parse a JSON string and `verifyDcMotorSpeed` it. -/
def verifyDcMotorSpeedJson (s : String) : Except String VerifiedDcMotorSpeed := do
  let j ← Json.parse s
  let cert ← fromJson? (α := DcMotorSpeedLit) j
  verifyDcMotorSpeed cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ElectricalDcMotorSpeed

open Englib.Run Englib.Cert

/-- Checks `dc-motor-speed` certificates. -/
def checkDcMotorSpeed : KindCheck := .simple fun contents => do
  let V ← verifyDcMotorSpeedJson contents
  pure ("speed-ok",
    s!"  ({showShort (V.Vs / V.k - V.R * V.T / V.k ^ 2)} rad/s; ",
    ["a steady state; brush drop, friction and armature reaction are not counted",
      "the resistance at the working temperature"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "dc-motor-speed", check := checkDcMotorSpeed }]

end Englib.Cert.Kinds.ElectricalDcMotorSpeed
