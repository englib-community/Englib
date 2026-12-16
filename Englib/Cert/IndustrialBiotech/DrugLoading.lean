/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.IndustrialBiotech.Nanocarrier

/-!
# Drug loading certificates (JSON)

A `drug-loading` certificate claims that nanocarriers hold at least a given share of drug by mass,
and so with any more drug loaded (`Englib.IndustrialBiotech.Nanocarrier`): the drug content is `d /
(d + c)` for the drug `d` and the carrier `c`, always below 1.

```json
{ "kind": "drug-loading", "drug": {...}, "carrier": {...}, "minContent": {...} }
```

Units: one mass unit; the share is a fraction.

## Main definitions

* `Cert.DrugLoadingLit`, `Cert.VerifiedDrugLoading`, `Cert.verifyDrugLoadingJson`.

## Main statements

* `Cert.VerifiedDrugLoading.content_ge`: **the drug content is at least the claim**.

## Tags

certificate, JSON, drug loading, nanocarrier
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure DrugLoadingLit where
  /-- Must be `"drug-loading"`. -/
  kind : String
  /-- Mass of drug loaded. -/
  drug : RatLit
  /-- Mass of carrier material. -/
  carrier : RatLit
  /-- Smallest drug content claimed. -/
  minContent : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: physical data and the content at least the claim. -/
def DrugLoadingCheck (d cm f : ℚ) : Prop :=
  0 ≤ d ∧ 0 < cm ∧ f ≤ Nanocarrier.content d cm

instance (d cm f : ℚ) : Decidable (DrugLoadingCheck d cm f) := by
  unfold DrugLoadingCheck; infer_instance

/-- A verified `drug-loading` certificate. -/
structure VerifiedDrugLoading where
  /-- Mass of drug loaded. -/
  d : ℚ
  /-- Mass of carrier material. -/
  cm : ℚ
  /-- Smallest drug content claimed. -/
  f : ℚ
  /-- **Proof** of the check. -/
  ok : DrugLoadingCheck d cm f

/-- **The drug content is at least the claim**, with this load and any larger one; the claim is
below 1. -/
theorem VerifiedDrugLoading.content_ge (V : VerifiedDrugLoading) {d' : ℚ} (h : V.d ≤ d') :
    V.f ≤ Nanocarrier.content d' V.cm ∧ V.f < 1 :=
  ⟨V.ok.2.2.trans (Nanocarrier.content_mono V.ok.1 V.ok.2.1 h),
    V.ok.2.2.trans_lt (Nanocarrier.content_lt_one V.ok.1 V.ok.2.1)⟩

/-- Validate a raw `drug-loading` certificate. -/
def verifyDrugLoading (cert : DrugLoadingLit) : Except String VerifiedDrugLoading := do
  unless cert.kind = "drug-loading" do
    throw s!"kind: expected \"drug-loading\", got \"{cert.kind}\""
  checkVector "data" #[cert.drug, cert.carrier, cert.minContent] 3
  let d := cert.drug.toRat
  let cm := cert.carrier.toRat
  let f := cert.minContent.toRat
  if hok : DrugLoadingCheck d cm f then
    pure ⟨d, cm, f, hok⟩
  else
    unless decide (0 ≤ d) do throw "drug: must not be negative"
    unless decide (0 < cm) do throw "carrier: must be positive"
    throw s!"content: {showShort (Nanocarrier.content d cm * 100)}% drug, less than the \
      {showShort (f * 100)}% claimed"

/-- Parse a JSON string and `verifyDrugLoading` it. -/
def verifyDrugLoadingJson (s : String) : Except String VerifiedDrugLoading := do
  let j ← Json.parse s
  let cert ← fromJson? (α := DrugLoadingLit) j
  verifyDrugLoading cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.IndustrialBiotechDrugLoading

open Englib.Run Englib.Cert

/-- Checks `drug-loading` certificates. -/
def checkDrugLoading : KindCheck := .simple fun contents => do
  let V ← verifyDrugLoadingJson contents
  pure ("content-ok",
    s!"  ({showShort (Nanocarrier.content V.d V.cm * 100)}% drug; ",
    ["masses measured after washing off the free drug",
      "release, stability and dose are other checks; not medical advice"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "drug-loading", check := checkDrugLoading }]

end Englib.Cert.Kinds.IndustrialBiotechDrugLoading
