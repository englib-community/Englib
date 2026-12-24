/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.OtherEngineering.StrainGauge.Defs

/-!
# Strain gauge certificates (JSON)

A `strain-gauge` certificate claims that a gauge's resistance change gives a strain
(`Englib.OtherEngineering.StrainGauge`): `ε = ΔR / (F R)`, and the gauge would change by exactly
`ΔR` under it.

```json
{ "kind": "strain-gauge", "gaugeFactor": {...}, "resistance": {...}, "change": {...}, "strain":
  {...} }
```

Units: Ω; strain and gauge factor have none.

## Main definitions

* `Cert.StrainGaugeLit`, `Cert.VerifiedStrainGauge`, `Cert.verifyStrainGaugeJson`.

## Main statements

* `Cert.VerifiedStrainGauge.consistent` (in `Englib.Cert.OtherEngineering.StrainGauge.Meaning`):
  **the strain claimed gives exactly the change measured**.

## Tags

certificate, JSON, strain gauge, gauge factor, instrumentation
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure StrainGaugeLit where
  /-- Must be `"strain-gauge"`. -/
  kind : String
  /-- Gauge factor. -/
  gaugeFactor : RatLit
  /-- Gauge resistance (Ω). -/
  resistance : RatLit
  /-- Resistance change (Ω). -/
  change : RatLit
  /-- Strain claimed. -/
  strain : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: nonzero factor and resistance, and the strain read equals the claim. -/
def StrainGaugeCheck (F R dR eps : Rat) : Prop :=
  F ≠ 0 ∧ R ≠ 0 ∧ StrainGauge.strainQ F dR R = eps

instance (F R dR eps : Rat) : Decidable (StrainGaugeCheck F R dR eps) := by
  unfold StrainGaugeCheck; infer_instance

/-- A verified `strain-gauge` certificate. -/
structure VerifiedStrainGauge where
  /-- Gauge factor. -/
  F : Rat
  /-- Gauge resistance (Ω). -/
  R : Rat
  /-- Resistance change (Ω). -/
  dR : Rat
  /-- Strain claimed. -/
  eps : Rat
  /-- **Proof** of the check. -/
  ok : StrainGaugeCheck F R dR eps

/-- Validate a raw `strain-gauge` certificate. -/
def verifyStrainGauge (cert : StrainGaugeLit) : Except String VerifiedStrainGauge := do
  unless cert.kind = "strain-gauge" do
    throw s!"kind: expected \"strain-gauge\", got \"{cert.kind}\""
  checkVector "data" #[cert.gaugeFactor, cert.resistance, cert.change, cert.strain] 4
  let F := cert.gaugeFactor.toRat
  let R := cert.resistance.toRat
  let dR := cert.change.toRat
  let eps := cert.strain.toRat
  if hok : StrainGaugeCheck F R dR eps then
    pure ⟨F, R, dR, eps, hok⟩
  else
    unless decide (F ≠ 0 ∧ R ≠ 0) do throw "gaugeFactor, resistance: must not be zero"
    throw s!"strain: {showShort (StrainGauge.strainQ F dR R)}, not the {showShort eps} claimed"

/-- `verifyStrainGauge` of a certificate's JSON value. -/
def verifyStrainGaugeOfJson (j : Json) : Except String VerifiedStrainGauge := do
  let cert ← fromJson? (α := StrainGaugeLit) j
  verifyStrainGauge cert

/-- Parse a JSON string and `verifyStrainGauge` it. -/
def verifyStrainGaugeJson (s : String) : Except String VerifiedStrainGauge := do
  let j ← Json.parse s
  verifyStrainGaugeOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.OtherEngineeringStrainGauge

open Englib.Run Englib.Cert

/-- Checks `strain-gauge` certificates. -/
def checkStrainGauge : KindCheck := .json fun j => do
  let V ← verifyStrainGaugeOfJson j
  pure ("consistent",
    s!"  (strain {showShort (StrainGauge.strainQ V.F V.dR V.R)}; ",
    ["a linear gauge and small strains",
      "temperature and transverse sensitivity are corrected separately"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "strain-gauge", check := checkStrainGauge }]

end Englib.Cert.Kinds.OtherEngineeringStrainGauge
