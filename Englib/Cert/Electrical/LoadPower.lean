/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Electrical.Circuits.MaxPower

/-!
# Load power certificates (JSON)

A `load-power` certificate claims that a source with an internal resistance gives a load at least a
power (`Englib.Electrical.Circuits.MaxPower`): `V² R / (r + R)²`, never more than `V² / (4 r)`.

```json
{ "kind": "load-power", "voltage": {...}, "source": {...}, "load": {...}, "minPower": {...} }
```

Units: V, ohm, W.

## Main definitions

* `Cert.LoadPowerLit`, `Cert.VerifiedLoadPower`, `Cert.verifyLoadPowerJson`.

## Main statements

* `Cert.VerifiedLoadPower.power_ge`: **the load gets at least the power claimed**.

## Tags

certificate, JSON, maximum power transfer, internal resistance, load
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure LoadPowerLit where
  /-- Must be `"load-power"`. -/
  kind : String
  /-- Open-circuit voltage (V). -/
  voltage : RatLit
  /-- Internal resistance (ohm). -/
  source : RatLit
  /-- Load resistance (ohm). -/
  load : RatLit
  /-- Smallest power claimed (W). -/
  minPower : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: positive source resistance, a load not negative and the power at least the claim. -/
def LoadPowerCheck (Vs r R P : ℚ) : Prop :=
  0 < r ∧ 0 ≤ R ∧ P ≤ MaxPower.power Vs r R

instance (Vs r R P : ℚ) : Decidable (LoadPowerCheck Vs r R P) := by
  unfold LoadPowerCheck; infer_instance

/-- A verified `load-power` certificate. -/
structure VerifiedLoadPower where
  /-- Open-circuit voltage (V). -/
  Vs : ℚ
  /-- Internal resistance (ohm). -/
  r : ℚ
  /-- Load resistance (ohm). -/
  R : ℚ
  /-- Smallest power claimed (W). -/
  P : ℚ
  /-- **Proof** of the check. -/
  ok : LoadPowerCheck Vs r R P

/-- **The load gets at least the power claimed**, and the claim is at most `V² / (4 r)`. -/
theorem VerifiedLoadPower.power_ge (V : VerifiedLoadPower) :
    V.P ≤ MaxPower.power V.Vs V.r V.R ∧ V.P ≤ V.Vs ^ 2 / (4 * V.r) := by
  obtain ⟨hr, hR, hP⟩ := V.ok
  exact ⟨hP, hP.trans (MaxPower.power_le hr hR)⟩

/-- Validate a raw `load-power` certificate. -/
def verifyLoadPower (cert : LoadPowerLit) : Except String VerifiedLoadPower := do
  unless cert.kind = "load-power" do
    throw s!"kind: expected \"load-power\", got \"{cert.kind}\""
  checkVector "data" #[cert.voltage, cert.source, cert.load, cert.minPower] 4
  let Vs := cert.voltage.toRat
  let r := cert.source.toRat
  let R := cert.load.toRat
  let P := cert.minPower.toRat
  if hok : LoadPowerCheck Vs r R P then
    pure ⟨Vs, r, R, P, hok⟩
  else
    unless decide (0 < r) do throw "source: must be positive"
    unless decide (0 ≤ R) do throw "load: must not be negative"
    throw s!"power: {showShort (MaxPower.power Vs r R)} W, less than the {showShort P} W \
      claimed. No load gets more than {showShort (Vs ^ 2 / (4 * r))} W"

/-- Parse a JSON string and `verifyLoadPower` it. -/
def verifyLoadPowerJson (s : String) : Except String VerifiedLoadPower := do
  let j ← Json.parse s
  let cert ← fromJson? (α := LoadPowerLit) j
  verifyLoadPower cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ElectricalLoadPower

open Englib.Run Englib.Cert

/-- Checks `load-power` certificates. -/
def checkLoadPower : KindCheck := .simple fun contents => do
  let V ← verifyLoadPowerJson contents
  pure ("power-ok",
    s!"  ({showShort (MaxPower.power V.Vs V.r V.R)} W; ",
    ["a linear source with a constant internal resistance (Thévenin)",
      "DC or resistive AC; reactive loads need the complex impedances"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "load-power", check := checkLoadPower }]

end Englib.Cert.Kinds.ElectricalLoadPower
