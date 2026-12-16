/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.OtherEngineering.StrainGauge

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

* `Cert.VerifiedStrainGauge.consistent`: **the strain claimed gives exactly the change measured**.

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
def StrainGaugeCheck (F R dR eps : ℚ) : Prop :=
  F ≠ 0 ∧ R ≠ 0 ∧ StrainGauge.strain F dR R = eps

instance (F R dR eps : ℚ) : Decidable (StrainGaugeCheck F R dR eps) := by
  unfold StrainGaugeCheck; infer_instance

/-- A verified `strain-gauge` certificate. -/
structure VerifiedStrainGauge where
  /-- Gauge factor. -/
  F : ℚ
  /-- Gauge resistance (Ω). -/
  R : ℚ
  /-- Resistance change (Ω). -/
  dR : ℚ
  /-- Strain claimed. -/
  eps : ℚ
  /-- **Proof** of the check. -/
  ok : StrainGaugeCheck F R dR eps

/-- **The strain claimed gives exactly the change measured.** -/
theorem VerifiedStrainGauge.consistent (V : VerifiedStrainGauge) :
    StrainGauge.change V.F V.eps V.R = V.dR := by
  obtain ⟨hF, hR, he⟩ := V.ok
  rw [← he]
  unfold StrainGauge.change StrainGauge.strain
  field_simp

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
    throw s!"strain: {showShort (StrainGauge.strain F dR R)}, not the {showShort eps} claimed"

/-- Parse a JSON string and `verifyStrainGauge` it. -/
def verifyStrainGaugeJson (s : String) : Except String VerifiedStrainGauge := do
  let j ← Json.parse s
  let cert ← fromJson? (α := StrainGaugeLit) j
  verifyStrainGauge cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.OtherEngineeringStrainGauge

open Englib.Run Englib.Cert

/-- Checks `strain-gauge` certificates. -/
def checkStrainGauge : KindCheck := .simple fun contents => do
  let V ← verifyStrainGaugeJson contents
  pure ("consistent",
    s!"  (strain {showShort (StrainGauge.strain V.F V.dR V.R)}; ",
    ["a linear gauge and small strains",
      "temperature and transverse sensitivity are corrected separately"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "strain-gauge", check := checkStrainGauge }]

end Englib.Cert.Kinds.OtherEngineeringStrainGauge
