/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Electrical.Circuits.MaxPower.Defs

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

* `Cert.VerifiedLoadPower.power_ge` (in `Englib.Cert.Electrical.LoadPower.Meaning`): **the load gets
  at least the power claimed**.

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
def LoadPowerCheck (Vs r R P : Rat) : Prop :=
  0 < r ∧ 0 ≤ R ∧ P ≤ MaxPower.powerQ Vs r R

instance (Vs r R P : Rat) : Decidable (LoadPowerCheck Vs r R P) := by
  unfold LoadPowerCheck; infer_instance

/-- A verified `load-power` certificate. -/
structure VerifiedLoadPower where
  /-- Open-circuit voltage (V). -/
  Vs : Rat
  /-- Internal resistance (ohm). -/
  r : Rat
  /-- Load resistance (ohm). -/
  R : Rat
  /-- Smallest power claimed (W). -/
  P : Rat
  /-- **Proof** of the check. -/
  ok : LoadPowerCheck Vs r R P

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
    throw s!"power: {showShort (MaxPower.powerQ Vs r R)} W, less than the {showShort P} W \
      claimed. No load gets more than {showShort (Vs ^ 2 / (4 * r))} W"

/-- `verifyLoadPower` of a certificate's JSON value. -/
def verifyLoadPowerOfJson (j : Json) : Except String VerifiedLoadPower := do
  let cert ← fromJson? (α := LoadPowerLit) j
  verifyLoadPower cert

/-- Parse a JSON string and `verifyLoadPower` it. -/
def verifyLoadPowerJson (s : String) : Except String VerifiedLoadPower := do
  let j ← Json.parse s
  verifyLoadPowerOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ElectricalLoadPower

open Englib.Run Englib.Cert

/-- Checks `load-power` certificates. -/
def checkLoadPower : KindCheck := .json fun j => do
  let V ← verifyLoadPowerOfJson j
  pure ("power-ok",
    s!"  ({showShort (MaxPower.powerQ V.Vs V.r V.R)} W; ",
    ["a linear source with a constant internal resistance (Thévenin)",
      "DC or resistive AC; reactive loads need the complex impedances"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "load-power", check := checkLoadPower }]

end Englib.Cert.Kinds.ElectricalLoadPower
