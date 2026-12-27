/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.EnvironmentalBiotech.Biofilter.Defs

/-!
# Biofilter loading certificates (JSON)

A `biofilter-load` certificate claims that a biofilter gives at least a residence time and receives
at most a mass loading (`Englib.EnvironmentalBiotech.Biofilter`): `V / Q` and `Q C₀ / V`, the
loading being the concentration over the residence time.

```json
{ "kind": "biofilter-load", "bed": {...}, "flow": {...}, "inlet": {...}, "minResidence": {...},
  "maxLoading": {...} }
```

Units: m³, m³/s, g/m³, s, g/(m³·s).

## Main definitions

* `Cert.BiofilterLoadLit`, `Cert.VerifiedBiofilterLoad`, `Cert.verifyBiofilterLoadJson`.

## Main statements

* `Cert.VerifiedBiofilterLoad.within` (in `Englib.Cert.EnvironmentalBiotech.Biofilter.Meaning`):
  **the residence time and the loading are within the
  claims**.

## Tags

certificate, JSON, biofilter, residence time, odour control
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure BiofilterLoadLit where
  /-- Must be `"biofilter-load"`. -/
  kind : String
  /-- Bed volume (m³). -/
  bed : RatLit
  /-- Gas flow (m³/s). -/
  flow : RatLit
  /-- Inlet concentration (g/m³). -/
  inlet : RatLit
  /-- Shortest residence time claimed (s). -/
  minResidence : RatLit
  /-- Largest loading claimed (g/(m³·s)). -/
  maxLoading : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: positive bed and flow, the residence time at least and the loading at most the
claims. -/
def BiofilterLoadCheck (Vb Q C0 tmin Lmax : Rat) : Prop :=
  0 < Vb ∧ 0 < Q ∧ tmin ≤ Biofilter.residenceQ Vb Q ∧ Biofilter.loadingQ Q C0 Vb ≤ Lmax

instance (Vb Q C0 tmin Lmax : Rat) : Decidable (BiofilterLoadCheck Vb Q C0 tmin Lmax) := by
  unfold BiofilterLoadCheck; infer_instance

/-- A verified `biofilter-load` certificate. -/
structure VerifiedBiofilterLoad where
  /-- Bed volume (m³). -/
  Vb : Rat
  /-- Gas flow (m³/s). -/
  Q : Rat
  /-- Inlet concentration (g/m³). -/
  C0 : Rat
  /-- Shortest residence time claimed (s). -/
  tmin : Rat
  /-- Largest loading claimed (g/(m³·s)). -/
  Lmax : Rat
  /-- **Proof** of the check. -/
  ok : BiofilterLoadCheck Vb Q C0 tmin Lmax
  /-- **Proof** that the inputs are possible: no amount is negative, every share is in `[0, 1]`. -/
  possible : Possible [("inlet", C0)]

/-- Validate a raw `biofilter-load` certificate. -/
def verifyBiofilterLoad (cert : BiofilterLoadLit) : Except String VerifiedBiofilterLoad := do
  unless cert.kind = "biofilter-load" do
    throw s!"kind: expected \"biofilter-load\", got \"{cert.kind}\""
  checkVector "data" #[cert.bed, cert.flow, cert.inlet, cert.minResidence, cert.maxLoading] 5
  let Vb := cert.bed.toRat
  let Q := cert.flow.toRat
  let C0 := cert.inlet.toRat
  let tmin := cert.minResidence.toRat
  let Lmax := cert.maxLoading.toRat
  let hs ← possible? [("inlet", C0)]
  if hok : BiofilterLoadCheck Vb Q C0 tmin Lmax then
    pure ⟨Vb, Q, C0, tmin, Lmax, hok, hs.down⟩
  else
    unless decide (0 < Vb ∧ 0 < Q) do throw "bed, flow: must be positive"
    unless decide (tmin ≤ Biofilter.residenceQ Vb Q) do
      throw s!"residence: {showShort (Biofilter.residenceQ Vb Q)} s, less than the \
        {showShort tmin} \
        s \
        claimed"
    throw s!"loading: {showShort (Biofilter.loadingQ Q C0 Vb)}, above the {showShort Lmax} claimed"

/-- `verifyBiofilterLoad` of a certificate's JSON value. -/
def verifyBiofilterLoadOfJson (j : Json) : Except String VerifiedBiofilterLoad := do
  let cert ← fromJson? (α := BiofilterLoadLit) j
  verifyBiofilterLoad cert

/-- Parse a JSON string and `verifyBiofilterLoad` it. -/
def verifyBiofilterLoadJson (s : String) : Except String VerifiedBiofilterLoad := do
  let j ← Json.parse s
  verifyBiofilterLoadOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.EnvironmentalBiotechBiofilter

open Englib.Run Englib.Cert

/-- Checks `biofilter-load` certificates. -/
def checkBiofilterLoad : KindCheck := .json fun j => do
  let V ← verifyBiofilterLoadOfJson j
  pure ("within",
    s!"  (residence {showShort (Biofilter.residenceQ V.Vb V.Q)} s; ",
    ["design residence time and elimination capacity from the method used and tests on the \
        compound",
      "moisture, temperature and bed age change the capacity"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "biofilter-load", check := checkBiofilterLoad }]

end Englib.Cert.Kinds.EnvironmentalBiotechBiofilter
