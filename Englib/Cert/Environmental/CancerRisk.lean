/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Environmental.CancerRisk

/-!
# Excess cancer risk certificates (JSON)

A `cancer-risk` certificate claims that a chronic exposure gives at most an excess lifetime cancer
risk, and so at any lower concentration (`Englib.Environmental.CancerRisk`): the slope factor times
the chronic daily intake `C IR EF ED / (BW AT)`.

```json
{ "kind": "cancer-risk", "slopeFactor": {...}, "concentration": {...}, "intakeRate": {...},
  "frequency": {...}, "duration": {...}, "bodyWeight": {...}, "averaging": {...}, "maxRisk": {...}
  }
```

Units: mg/L or mg/m³, L/day or m³/day, days/year, years, kg, days, (mg/(kg·day))⁻¹.

## Main definitions

* `Cert.CancerRiskLit`, `Cert.VerifiedCancerRisk`, `Cert.verifyCancerRiskJson`.

## Main statements

* `Cert.VerifiedCancerRisk.within`: **the risk is at most the claim**.

## Tags

certificate, JSON, risk assessment, cancer slope factor, exposure
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure CancerRiskLit where
  /-- Must be `"cancer-risk"`. -/
  kind : String
  /-- Slope factor. -/
  slopeFactor : RatLit
  /-- Concentration. -/
  concentration : RatLit
  /-- Intake rate. -/
  intakeRate : RatLit
  /-- Exposure frequency. -/
  frequency : RatLit
  /-- Exposure duration. -/
  duration : RatLit
  /-- Body weight (kg). -/
  bodyWeight : RatLit
  /-- Averaging time (days). -/
  averaging : RatLit
  /-- Largest risk claimed. -/
  maxRisk : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: physical data and the risk at most the claim. -/
def CancerRiskCheck (SF C IR EF ED BW AT R : ℚ) : Prop :=
  0 ≤ SF ∧ 0 ≤ IR * EF * ED ∧ 0 < BW * AT ∧ CancerRisk.risk SF C IR EF ED BW AT ≤ R

instance (SF C IR EF ED BW AT R : ℚ) : Decidable (CancerRiskCheck SF C IR EF ED BW AT R) := by
  unfold CancerRiskCheck; infer_instance

/-- A verified `cancer-risk` certificate. -/
structure VerifiedCancerRisk where
  /-- Slope factor. -/
  SF : ℚ
  /-- Concentration. -/
  C : ℚ
  /-- Intake rate. -/
  IR : ℚ
  /-- Exposure frequency. -/
  EF : ℚ
  /-- Exposure duration. -/
  ED : ℚ
  /-- Body weight (kg). -/
  BW : ℚ
  /-- Averaging time (days). -/
  AT : ℚ
  /-- Largest risk claimed. -/
  R : ℚ
  /-- **Proof** of the check. -/
  ok : CancerRiskCheck SF C IR EF ED BW AT R

/-- **The risk is at most the claim**, and so at any lower concentration. -/
theorem VerifiedCancerRisk.within (V : VerifiedCancerRisk) {c : ℚ} (h : c ≤ V.C) :
    CancerRisk.risk V.SF c V.IR V.EF V.ED V.BW V.AT ≤ V.R := by
  obtain ⟨hSF, hx, hd, hR⟩ := V.ok
  exact (CancerRisk.risk_mono hSF hx hd h).trans hR

/-- Validate a raw `cancer-risk` certificate. -/
def verifyCancerRisk (cert : CancerRiskLit) : Except String VerifiedCancerRisk := do
  unless cert.kind = "cancer-risk" do
    throw s!"kind: expected \"cancer-risk\", got \"{cert.kind}\""
  checkVector "data" #[cert.slopeFactor, cert.concentration, cert.intakeRate, cert.frequency,
    cert.duration, cert.bodyWeight, cert.averaging, cert.maxRisk] 8
  let SF := cert.slopeFactor.toRat
  let C := cert.concentration.toRat
  let IR := cert.intakeRate.toRat
  let EF := cert.frequency.toRat
  let ED := cert.duration.toRat
  let BW := cert.bodyWeight.toRat
  let AT := cert.averaging.toRat
  let R := cert.maxRisk.toRat
  if hok : CancerRiskCheck SF C IR EF ED BW AT R then
    pure ⟨SF, C, IR, EF, ED, BW, AT, R, hok⟩
  else
    unless decide (0 ≤ SF ∧ 0 ≤ IR * EF * ED) do
      throw "slopeFactor, intakeRate, frequency, duration: must not be negative"
    unless decide (0 < BW * AT) do throw "bodyWeight, averaging: must be positive"
    throw s!"risk: {showShort (CancerRisk.risk SF C IR EF ED BW AT)}, above the {showShort R} \
      claimed"

/-- Parse a JSON string and `verifyCancerRisk` it. -/
def verifyCancerRiskJson (s : String) : Except String VerifiedCancerRisk := do
  let j ← Json.parse s
  let cert ← fromJson? (α := CancerRiskLit) j
  verifyCancerRisk cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.EnvironmentalCancerRisk

open Englib.Run Englib.Cert

/-- Checks `cancer-risk` certificates. -/
def checkCancerRisk : KindCheck := .simple fun contents => do
  let V ← verifyCancerRiskJson contents
  pure ("within",
    s!"  (risk {showShort (CancerRisk.risk V.SF V.C V.IR V.EF V.ED V.BW V.AT)}; ",
    ["the linear low-dose model with the authority's slope factor and exposure values",
      "the acceptable risk is set by that authority, not by this check"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "cancer-risk", check := checkCancerRisk }]

end Englib.Cert.Kinds.EnvironmentalCancerRisk
