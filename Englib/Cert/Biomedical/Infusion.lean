/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Biomedical.Infusion.Defs

/-!
# Infusion pump certificates (JSON)

An `infusion-dose` certificate claims that an infusion pump set to a rate gives, over a time,
a dose between two values (`Englib.Biomedical.Infusion`): `rate × concentration × time / weight`.

```json
{ "kind": "infusion-dose", "rate": {...}, "concentration": {...}, "weight": {...}, "hours": {...},
  "minDose": {...}, "maxDose": {...} }
```

Units: mL/h, mg/mL, kg, h, mg/kg, mg/kg. A model only, **not medical advice**: the dose
range comes from the prescription, which the certificate carries.

## Main definitions

* `Cert.InfusionLit`, `Cert.VerifiedInfusion`, `Cert.verifyInfusionJson`.

## Main statements

* `Cert.VerifiedInfusion.dose_mem`: **the dose is between the two values**.

## Tags

certificate, JSON, infusion, dose
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure InfusionLit where
  /-- Must be `"infusion-dose"`. -/
  kind : String
  /-- Pump rate (mL/h). -/
  rate : RatLit
  /-- Concentration (mg/mL). -/
  concentration : RatLit
  /-- Body weight (kg). -/
  weight : RatLit
  /-- Time (h). -/
  hours : RatLit
  /-- Smallest dose claimed (mg/kg). -/
  minDose : RatLit
  /-- Largest dose claimed (mg/kg). -/
  maxDose : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: positive weight and the dose between the two values. -/
def InfusionCheck (r C W t lo hi : Rat) : Prop :=
  0 < W ∧ lo ≤ Infusion.doseQ r C W t ∧ Infusion.doseQ r C W t ≤ hi

instance (r C W t lo hi : Rat) : Decidable (InfusionCheck r C W t lo hi) := by
  unfold InfusionCheck; infer_instance

/-- A verified `infusion-dose` certificate. -/
structure VerifiedInfusion where
  /-- Pump rate (mL/h). -/
  r : Rat
  /-- Concentration (mg/mL). -/
  C : Rat
  /-- Body weight (kg). -/
  W : Rat
  /-- Time (h). -/
  t : Rat
  /-- Smallest dose claimed (mg/kg). -/
  lo : Rat
  /-- Largest dose claimed (mg/kg). -/
  hi : Rat
  /-- **Proof** of the check. -/
  ok : InfusionCheck r C W t lo hi

/-- **The dose is between the two values.** -/
theorem VerifiedInfusion.dose_mem (V : VerifiedInfusion) :
    V.lo ≤ Infusion.doseQ V.r V.C V.W V.t ∧ Infusion.doseQ V.r V.C V.W V.t ≤ V.hi := V.ok.2

/-- Validate a raw `infusion-dose` certificate. -/
def verifyInfusion (c : InfusionLit) : Except String VerifiedInfusion := do
  unless c.kind = "infusion-dose" do
    throw s!"kind: expected \"infusion-dose\", got \"{c.kind}\""
  checkVector "data" #[c.rate, c.concentration, c.weight, c.hours, c.minDose, c.maxDose] 6
  let r := c.rate.toRat
  let C := c.concentration.toRat
  let W := c.weight.toRat
  let t := c.hours.toRat
  let lo := c.minDose.toRat
  let hi := c.maxDose.toRat
  if h : InfusionCheck r C W t lo hi then
    pure ⟨r, C, W, t, lo, hi, h⟩
  else
    unless decide (0 < W) do throw "weight: must be positive"
    let d := Infusion.doseQ r C W t
    let need := if t = 0 ∨ C = 0 then "" else
      s!" A rate of about {showShort (Infusion.rateQ ((lo + hi) / 2 / t) W C)} mL/h gives the \
      middle of the range"
    throw s!"dose: {showShort d} mg/kg in {showShort t} h, outside {showShort lo} to \
      {showShort hi} mg/kg.{need}"

/-- `verifyInfusion` of a certificate's JSON value. -/
def verifyInfusionOfJson (j : Json) : Except String VerifiedInfusion := do
  let c ← fromJson? (α := InfusionLit) j
  verifyInfusion c

/-- Parse a JSON string and `verifyInfusion` it. -/
def verifyInfusionJson (s : String) : Except String VerifiedInfusion := do
  let j ← Json.parse s
  verifyInfusionOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.BiomedicalInfusion

open Englib.Run Englib.Cert

/-- Checks `infusion-dose` certificates. -/
def checkInfusion : KindCheck := .json fun j => do
  let V ← verifyInfusionOfJson j
  pure ("dose-in-range",
    s!"  ({showShort (Infusion.doseQ V.r V.C V.W V.t)} mg/kg; ",
    ["a model only, not medical advice",
      "a constant rate and concentration"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "infusion-dose", check := checkInfusion }]

end Englib.Cert.Kinds.BiomedicalInfusion
