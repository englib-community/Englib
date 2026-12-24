/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Materials.SpaceCharge.Defs

/-!
# Space-charge-limited current certificates (JSON)

A `space-charge` certificate claims that a film carries at least a current density when the current
is limited by its own space charge (`Englib.Materials.SpaceCharge`, Mott–Gurney): the current is
`9/8 ε μ V² / L³`, and twice as thick a film carries eight times less.

```json
{ "kind": "space-charge", "permittivity": {...}, "mobility": {...}, "voltage": {...}, "thickness":
  {...}, "minCurrent": {...} }
```

Units: F/m, m²/(V·s), V, m, A/m².

## Main definitions

* `Cert.SpaceChargeLit`, `Cert.VerifiedSpaceCharge`, `Cert.verifySpaceChargeJson`.

## Main statements

* `Cert.VerifiedSpaceCharge.carries` (in `Englib.Cert.Materials.SpaceCharge.Meaning`): **the film
  carries at least the current claimed**.

## Tags

certificate, JSON, space-charge-limited current, mobility, thin film
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure SpaceChargeLit where
  /-- Must be `"space-charge"`. -/
  kind : String
  /-- Permittivity of the film (F/m). -/
  permittivity : RatLit
  /-- Carrier mobility (m²/(V·s)). -/
  mobility : RatLit
  /-- Voltage (V). -/
  voltage : RatLit
  /-- Film thickness (m). -/
  thickness : RatLit
  /-- Smallest current density claimed (A/m²). -/
  minCurrent : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: a positive thickness and the current at least the claim. -/
def SpaceChargeCheck (eps mu Vv L J : Rat) : Prop :=
  0 < L ∧ J ≤ SpaceCharge.currentQ eps mu Vv L

instance (eps mu Vv L J : Rat) : Decidable (SpaceChargeCheck eps mu Vv L J) := by
  unfold SpaceChargeCheck; infer_instance

/-- A verified `space-charge` certificate. -/
structure VerifiedSpaceCharge where
  /-- Permittivity of the film (F/m). -/
  eps : Rat
  /-- Carrier mobility (m²/(V·s)). -/
  mu : Rat
  /-- Voltage (V). -/
  Vv : Rat
  /-- Film thickness (m). -/
  L : Rat
  /-- Smallest current density claimed (A/m²). -/
  J : Rat
  /-- **Proof** of the check. -/
  ok : SpaceChargeCheck eps mu Vv L J

/-- Validate a raw `space-charge` certificate. -/
def verifySpaceCharge (cert : SpaceChargeLit) : Except String VerifiedSpaceCharge := do
  unless cert.kind = "space-charge" do
    throw s!"kind: expected \"space-charge\", got \"{cert.kind}\""
  checkVector "data" #[cert.permittivity, cert.mobility, cert.voltage, cert.thickness,
    cert.minCurrent] 5
  let eps := cert.permittivity.toRat
  let mu := cert.mobility.toRat
  let Vv := cert.voltage.toRat
  let L := cert.thickness.toRat
  let J := cert.minCurrent.toRat
  if hok : SpaceChargeCheck eps mu Vv L J then
    pure ⟨eps, mu, Vv, L, J, hok⟩
  else
    unless decide (0 < L) do throw "thickness: must be positive"
    let got := SpaceCharge.currentQ eps mu Vv L
    throw s!"current: {showShort got} A/m², less than the {showShort J} claimed{beyondText got J}"

/-- `verifySpaceCharge` of a certificate's JSON value. -/
def verifySpaceChargeOfJson (j : Json) : Except String VerifiedSpaceCharge := do
  let cert ← fromJson? (α := SpaceChargeLit) j
  verifySpaceCharge cert

/-- Parse a JSON string and `verifySpaceCharge` it. -/
def verifySpaceChargeJson (s : String) : Except String VerifiedSpaceCharge := do
  let j ← Json.parse s
  verifySpaceChargeOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.MaterialsSpaceCharge

open Englib.Run Englib.Cert

/-- Checks `space-charge` certificates. -/
def checkSpaceCharge : KindCheck := .json fun j => do
  let V ← verifySpaceChargeOfJson j
  pure ("current-ok",
    s!"  ({showShort (SpaceCharge.currentQ V.eps V.mu V.Vv V.L)} A/m²; ",
    ["one carrier type, no traps, ohmic injection: traps lower the current",
      "the voltage after the built-in voltage is subtracted"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "space-charge", check := checkSpaceCharge }]

end Englib.Cert.Kinds.MaterialsSpaceCharge
