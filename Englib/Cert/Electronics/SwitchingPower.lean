/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Electronics.Switching.Defs

/-!
# Switching power certificates (JSON)

A `switching-power` certificate claims that a digital chip uses at most a dynamic power
(`Englib.Electronics.Switching`): `a C V² f`, for the activity `a`, the switched capacitance `C`,
the supply `V` and the clock `f`.

```json
{ "kind": "switching-power", "activity": {...}, "capacitance": {...}, "voltage": {...},
  "frequency": {...}, "maxPower": {...} }
```

Units: F, V, Hz, W.

## Main definitions

* `Cert.SwitchingPowerLit`, `Cert.VerifiedSwitchingPower`, `Cert.verifySwitchingPowerJson`.

## Main statements

* `Cert.VerifiedSwitchingPower.power_le` (in `Englib.Cert.Electronics.SwitchingPower.Meaning`):
  **the chip uses at most the power claimed**.

## Tags

certificate, JSON, CMOS, dynamic power, clock
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure SwitchingPowerLit where
  /-- Must be `"switching-power"`. -/
  kind : String
  /-- Activity factor. -/
  activity : RatLit
  /-- Switched capacitance (F). -/
  capacitance : RatLit
  /-- Supply voltage (V). -/
  voltage : RatLit
  /-- Clock frequency (Hz). -/
  frequency : RatLit
  /-- Largest power claimed (W). -/
  maxPower : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: the power at most the claim. -/
def SwitchingPowerCheck (a C Vdd f P : Rat) : Prop :=
  Switching.powerQ a C Vdd f ≤ P

instance (a C Vdd f P : Rat) : Decidable (SwitchingPowerCheck a C Vdd f P) := by
  unfold SwitchingPowerCheck; infer_instance

/-- A verified `switching-power` certificate. -/
structure VerifiedSwitchingPower where
  /-- Activity factor. -/
  a : Rat
  /-- Switched capacitance (F). -/
  C : Rat
  /-- Supply voltage (V). -/
  Vdd : Rat
  /-- Clock frequency (Hz). -/
  f : Rat
  /-- Largest power claimed (W). -/
  P : Rat
  /-- **Proof** of the check. -/
  ok : SwitchingPowerCheck a C Vdd f P
  /-- **Proof** that the inputs are possible: no amount is negative, every share is in `[0, 1]`. -/
  possible : Possible [("activity", a), ("capacitance", C), ("frequency", f)]

/-- Validate a raw `switching-power` certificate. -/
def verifySwitchingPower (cert : SwitchingPowerLit) : Except String VerifiedSwitchingPower := do
  unless cert.kind = "switching-power" do
    throw s!"kind: expected \"switching-power\", got \"{cert.kind}\""
  checkVector "data" #[cert.activity, cert.capacitance, cert.voltage, cert.frequency, cert.maxPower]
    5
  let a := cert.activity.toRat
  let C := cert.capacitance.toRat
  let Vdd := cert.voltage.toRat
  let f := cert.frequency.toRat
  let P := cert.maxPower.toRat
  let hs ← possible? [("activity", a), ("capacitance", C), ("frequency", f)]
  if hok : SwitchingPowerCheck a C Vdd f P then
    pure ⟨a, C, Vdd, f, P, hok, hs.down⟩
  else
    let got := Switching.powerQ a C Vdd f
    throw s!"power: {showShort got} W, more than the {showShort P} W claimed{beyondText got P}. \
      Half the voltage takes a quarter"

/-- `verifySwitchingPower` of a certificate's JSON value. -/
def verifySwitchingPowerOfJson (j : Json) : Except String VerifiedSwitchingPower := do
  let cert ← fromJson? (α := SwitchingPowerLit) j
  verifySwitchingPower cert

/-- Parse a JSON string and `verifySwitchingPower` it. -/
def verifySwitchingPowerJson (s : String) : Except String VerifiedSwitchingPower := do
  let j ← Json.parse s
  verifySwitchingPowerOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ElectronicsSwitchingPower

open Englib.Run Englib.Cert

/-- Checks `switching-power` certificates. -/
def checkSwitchingPower : KindCheck := .json fun j => do
  let V ← verifySwitchingPowerOfJson j
  pure ("power-ok",
    s!"  ({showShort (Switching.powerQ V.a V.C V.Vdd V.f)} W; ",
    ["dynamic power only: leakage and short-circuit currents add to it",
      "the activity factor from simulation of the workload"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "switching-power", check := checkSwitchingPower }]

end Englib.Cert.Kinds.ElectronicsSwitchingPower
