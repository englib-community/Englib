/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Aerospace.EclipseBattery.Defs

/-!
# Eclipse battery certificates (JSON)

An `eclipse-battery` certificate claims that a spacecraft battery carries its load through an
eclipse within its depth of discharge (`Englib.Aerospace.EclipseBattery`): `P t ≤ d η C`.

```json
{ "kind": "eclipse-battery", "power": {...}, "eclipse": {...}, "depth": {...}, "efficiency":
  {...}, "capacity": {...} }
```

Units: W, h, Wh; depth and efficiency are fractions.

## Main definitions

* `Cert.EclipseBatteryLit`, `Cert.VerifiedEclipseBattery`, `Cert.verifyEclipseBatteryJson`.

## Main statements

* `Cert.VerifiedEclipseBattery.covers` (in `Englib.Cert.Aerospace.EclipseBattery.Meaning`): **the
  battery holds the energy needed**.

## Tags

certificate, JSON, spacecraft, battery, eclipse
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure EclipseBatteryLit where
  /-- Must be `"eclipse-battery"`. -/
  kind : String
  /-- Load in eclipse (W). -/
  power : RatLit
  /-- Eclipse duration (h). -/
  eclipse : RatLit
  /-- Largest depth of discharge allowed. -/
  depth : RatLit
  /-- Discharge efficiency. -/
  efficiency : RatLit
  /-- Battery energy (Wh). -/
  capacity : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: positive depth and efficiency and `P t ≤ d η C`. -/
def EclipseBatteryCheck (P t d eta C : Rat) : Prop :=
  0 < d ∧ 0 < eta ∧ P * t ≤ d * eta * C

instance (P t d eta C : Rat) : Decidable (EclipseBatteryCheck P t d eta C) := by
  unfold EclipseBatteryCheck; infer_instance

/-- A verified `eclipse-battery` certificate. -/
structure VerifiedEclipseBattery where
  /-- Load in eclipse (W). -/
  P : Rat
  /-- Eclipse duration (h). -/
  t : Rat
  /-- Largest depth of discharge allowed. -/
  d : Rat
  /-- Discharge efficiency. -/
  eta : Rat
  /-- Battery energy (Wh). -/
  C : Rat
  /-- **Proof** of the check. -/
  ok : EclipseBatteryCheck P t d eta C
  /-- **Proof** that the inputs are possible: no amount is negative, every share is in `[0, 1]`. -/
  possible :
    Possible [("power", P), ("eclipse", t), ("capacity", C)]
      [("depth", d), ("efficiency", eta)]

/-- Validate a raw `eclipse-battery` certificate. -/
def verifyEclipseBattery (cert : EclipseBatteryLit) : Except String VerifiedEclipseBattery := do
  unless cert.kind = "eclipse-battery" do
    throw s!"kind: expected \"eclipse-battery\", got \"{cert.kind}\""
  checkVector "data" #[cert.power, cert.eclipse, cert.depth, cert.efficiency, cert.capacity] 5
  let P := cert.power.toRat
  let t := cert.eclipse.toRat
  let d := cert.depth.toRat
  let eta := cert.efficiency.toRat
  let C := cert.capacity.toRat
  let hs ← possible? [("power", P), ("eclipse", t), ("capacity", C)]
    [("depth", d), ("efficiency", eta)]
  if hok : EclipseBatteryCheck P t d eta C then
    pure ⟨P, t, d, eta, C, hok, hs.down⟩
  else
    unless decide (0 < d ∧ 0 < eta) do throw "depth, efficiency: must be positive"
    throw s!"battery: {showShort (EclipseBattery.neededQ P t d eta)} Wh needed, more than the \
      {showShort C} Wh it holds"

/-- `verifyEclipseBattery` of a certificate's JSON value. -/
def verifyEclipseBatteryOfJson (j : Json) : Except String VerifiedEclipseBattery := do
  let cert ← fromJson? (α := EclipseBatteryLit) j
  verifyEclipseBattery cert

/-- Parse a JSON string and `verifyEclipseBattery` it. -/
def verifyEclipseBatteryJson (s : String) : Except String VerifiedEclipseBattery := do
  let j ← Json.parse s
  verifyEclipseBatteryOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.AerospaceEclipseBattery

open Englib.Run Englib.Cert

/-- Checks `eclipse-battery` certificates. -/
def checkEclipseBattery : KindCheck := .json fun j => do
  let V ← verifyEclipseBatteryOfJson j
  pure ("covers",
    s!"  ({showShort (EclipseBattery.neededQ V.P V.t V.d V.eta)} Wh needed; ",
    ["one eclipse at a constant load; ageing reduces the capacity over the mission",
      "the depth allowed comes from the battery's cycle-life data"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "eclipse-battery", check := checkEclipseBattery }]

end Englib.Cert.Kinds.AerospaceEclipseBattery
