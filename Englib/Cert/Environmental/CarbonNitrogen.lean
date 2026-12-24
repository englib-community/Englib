/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Environmental.CarbonNitrogen.Defs

/-!
# Compost blend ratio certificates (JSON)

A `carbon-nitrogen` certificate claims that a blend of two compost materials has a carbon to
nitrogen ratio within a range (`Englib.Environmental.CarbonNitrogen`): the ratio of the blend's
totals, never above the higher of the two materials' ratios.

```json
{ "kind": "carbon-nitrogen", "mass1": {...}, "carbon1": {...}, "nitrogen1": {...}, "mass2": {...},
  "carbon2": {...}, "nitrogen2": {...}, "low": {...}, "high": {...} }
```

Units: one mass unit; contents as fractions of dry mass.

## Main definitions

* `Cert.CarbonNitrogenLit`, `Cert.VerifiedCarbonNitrogen`, `Cert.verifyCarbonNitrogenJson`.

## Main statements

* `Cert.VerifiedCarbonNitrogen.in_range`: **the blend's ratio is in the range claimed**.

## Tags

certificate, JSON, compost, carbon to nitrogen ratio, blending
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure CarbonNitrogenLit where
  /-- Must be `"carbon-nitrogen"`. -/
  kind : String
  /-- Mass of the first material. -/
  mass1 : RatLit
  /-- Its carbon content. -/
  carbon1 : RatLit
  /-- Its nitrogen content. -/
  nitrogen1 : RatLit
  /-- Mass of the second material. -/
  mass2 : RatLit
  /-- Its carbon content. -/
  carbon2 : RatLit
  /-- Its nitrogen content. -/
  nitrogen2 : RatLit
  /-- Lowest ratio claimed. -/
  low : RatLit
  /-- Highest ratio claimed. -/
  high : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: masses not negative, positive nitrogen in total, and the ratio in the range. -/
def CarbonNitrogenCheck (m1 c1 n1 m2 c2 n2 lo hi : Rat) : Prop :=
  0 ≤ m1 ∧ 0 ≤ m2 ∧ 0 < m1 * n1 + m2 * n2 ∧ lo ≤ CarbonNitrogen.ratioQ m1 c1 n1 m2 c2 n2 ∧
    CarbonNitrogen.ratioQ m1 c1 n1 m2 c2 n2 ≤ hi

instance (m1 c1 n1 m2 c2 n2 lo hi : Rat) :
    Decidable (CarbonNitrogenCheck m1 c1 n1 m2 c2 n2 lo hi) := by
  unfold CarbonNitrogenCheck; infer_instance

/-- A verified `carbon-nitrogen` certificate. -/
structure VerifiedCarbonNitrogen where
  /-- Mass of the first material. -/
  m1 : Rat
  /-- Its carbon content. -/
  c1 : Rat
  /-- Its nitrogen content. -/
  n1 : Rat
  /-- Mass of the second material. -/
  m2 : Rat
  /-- Its carbon content. -/
  c2 : Rat
  /-- Its nitrogen content. -/
  n2 : Rat
  /-- Lowest ratio claimed. -/
  lo : Rat
  /-- Highest ratio claimed. -/
  hi : Rat
  /-- **Proof** of the check. -/
  ok : CarbonNitrogenCheck m1 c1 n1 m2 c2 n2 lo hi

/-- **The blend's ratio is in the range claimed.** -/
theorem VerifiedCarbonNitrogen.in_range (V : VerifiedCarbonNitrogen) :
    V.lo ≤ CarbonNitrogen.ratioQ V.m1 V.c1 V.n1 V.m2 V.c2 V.n2 ∧
      CarbonNitrogen.ratioQ V.m1 V.c1 V.n1 V.m2 V.c2 V.n2 ≤ V.hi :=
  ⟨V.ok.2.2.2.1, V.ok.2.2.2.2⟩

/-- Validate a raw `carbon-nitrogen` certificate. -/
def verifyCarbonNitrogen (cert : CarbonNitrogenLit) : Except String VerifiedCarbonNitrogen := do
  unless cert.kind = "carbon-nitrogen" do
    throw s!"kind: expected \"carbon-nitrogen\", got \"{cert.kind}\""
  checkVector "data" #[cert.mass1, cert.carbon1, cert.nitrogen1, cert.mass2, cert.carbon2,
    cert.nitrogen2, cert.low, cert.high] 8
  let m1 := cert.mass1.toRat
  let c1 := cert.carbon1.toRat
  let n1 := cert.nitrogen1.toRat
  let m2 := cert.mass2.toRat
  let c2 := cert.carbon2.toRat
  let n2 := cert.nitrogen2.toRat
  let lo := cert.low.toRat
  let hi := cert.high.toRat
  if hok : CarbonNitrogenCheck m1 c1 n1 m2 c2 n2 lo hi then
    pure ⟨m1, c1, n1, m2, c2, n2, lo, hi, hok⟩
  else
    unless decide (0 ≤ m1 ∧ 0 ≤ m2) do throw "mass1, mass2: must not be negative"
    unless decide (0 < m1 * n1 + m2 * n2) do throw "nitrogen: the blend must contain some"
    throw s!"ratio: {showShort (CarbonNitrogen.ratioQ m1 c1 n1 m2 c2 n2)}, outside {showShort lo} \
      to \
      {showShort hi}"

/-- `verifyCarbonNitrogen` of a certificate's JSON value. -/
def verifyCarbonNitrogenOfJson (j : Json) : Except String VerifiedCarbonNitrogen := do
  let cert ← fromJson? (α := CarbonNitrogenLit) j
  verifyCarbonNitrogen cert

/-- Parse a JSON string and `verifyCarbonNitrogen` it. -/
def verifyCarbonNitrogenJson (s : String) : Except String VerifiedCarbonNitrogen := do
  let j ← Json.parse s
  verifyCarbonNitrogenOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.EnvironmentalCarbonNitrogen

open Englib.Run Englib.Cert

/-- Checks `carbon-nitrogen` certificates. -/
def checkCarbonNitrogen : KindCheck := .json fun j => do
  let V ← verifyCarbonNitrogenOfJson j
  pure ("in-range",
    s!"  (C:N {showShort (CarbonNitrogen.ratioQ V.m1 V.c1 V.n1 V.m2 V.c2 V.n2)}; ",
    ["totals on a dry basis: the carbon microbes can use is less in woody material",
      "the range aimed at comes from the composting method used"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "carbon-nitrogen", check := checkCarbonNitrogen }]

end Englib.Cert.Kinds.EnvironmentalCarbonNitrogen
