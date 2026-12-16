/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Aerospace.EclipseBattery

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

* `Cert.VerifiedEclipseBattery.covers`: **the battery holds the energy needed**.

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
def EclipseBatteryCheck (P t d eta C : ℚ) : Prop :=
  0 < d ∧ 0 < eta ∧ P * t ≤ d * eta * C

instance (P t d eta C : ℚ) : Decidable (EclipseBatteryCheck P t d eta C) := by
  unfold EclipseBatteryCheck; infer_instance

/-- A verified `eclipse-battery` certificate. -/
structure VerifiedEclipseBattery where
  /-- Load in eclipse (W). -/
  P : ℚ
  /-- Eclipse duration (h). -/
  t : ℚ
  /-- Largest depth of discharge allowed. -/
  d : ℚ
  /-- Discharge efficiency. -/
  eta : ℚ
  /-- Battery energy (Wh). -/
  C : ℚ
  /-- **Proof** of the check. -/
  ok : EclipseBatteryCheck P t d eta C

/-- **The battery holds the energy needed.** -/
theorem VerifiedEclipseBattery.covers (V : VerifiedEclipseBattery) :
    EclipseBattery.needed V.P V.t V.d V.eta ≤ V.C :=
  (EclipseBattery.covers_iff V.ok.1 V.ok.2.1).2 V.ok.2.2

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
  if hok : EclipseBatteryCheck P t d eta C then
    pure ⟨P, t, d, eta, C, hok⟩
  else
    unless decide (0 < d ∧ 0 < eta) do throw "depth, efficiency: must be positive"
    throw s!"battery: {showShort (EclipseBattery.needed P t d eta)} Wh needed, more than the \
      {showShort C} Wh it holds"

/-- Parse a JSON string and `verifyEclipseBattery` it. -/
def verifyEclipseBatteryJson (s : String) : Except String VerifiedEclipseBattery := do
  let j ← Json.parse s
  let cert ← fromJson? (α := EclipseBatteryLit) j
  verifyEclipseBattery cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.AerospaceEclipseBattery

open Englib.Run Englib.Cert

/-- Checks `eclipse-battery` certificates. -/
def checkEclipseBattery : KindCheck := .simple fun contents => do
  let V ← verifyEclipseBatteryJson contents
  pure ("covers",
    s!"  ({showShort (EclipseBattery.needed V.P V.t V.d V.eta)} Wh needed; ",
    ["one eclipse at a constant load; ageing reduces the capacity over the mission",
      "the depth allowed comes from the battery's cycle-life data"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "eclipse-battery", check := checkEclipseBattery }]

end Englib.Cert.Kinds.AerospaceEclipseBattery
