/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Resources.Mining.Cutoff.Defs

/-!
# Cut-off grade certificates (JSON)

A `cutoff-grade` certificate claims that rock of a given grade pays for its processing, and so at
any higher metal price (`Englib.Resources.Mining.Cutoff`): it pays exactly from the cut-off grade `C
/ (P r)`, for the cost `C` per tonne, the price `P` per unit of metal and the recovery `r`.

```json
{ "kind": "cutoff-grade", "cost": {...}, "price": {...}, "recovery": {...}, "grade": {...} }
```

Units: currency per tonne, currency per unit of metal, a fraction, units of metal per tonne.

## Main definitions

* `Cert.CutoffGradeLit`, `Cert.VerifiedCutoffGrade`, `Cert.verifyCutoffGradeJson`.

## Main statements

* `Cert.VerifiedCutoffGrade.pays` (in `Englib.Cert.Resources.CutoffGrade.Meaning`): **the rock
  pays**, at this price and any higher one.

## Tags

certificate, JSON, cut-off grade, mining, ore
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure CutoffGradeLit where
  /-- Must be `"cutoff-grade"`. -/
  kind : String
  /-- Processing cost per tonne. -/
  cost : RatLit
  /-- Metal price per unit. -/
  price : RatLit
  /-- Recovery. -/
  recovery : RatLit
  /-- Grade of the rock. -/
  grade : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: positive price and recovery, and the cut-off at most the grade. -/
def CutoffGradeCheck (C P r g : Rat) : Prop :=
  0 ≤ C ∧ 0 < P ∧ 0 < r ∧ Cutoff.cutoffQ C P r ≤ g

instance (C P r g : Rat) : Decidable (CutoffGradeCheck C P r g) := by
  unfold CutoffGradeCheck; infer_instance

/-- A verified `cutoff-grade` certificate. -/
structure VerifiedCutoffGrade where
  /-- Processing cost per tonne. -/
  C : Rat
  /-- Metal price per unit. -/
  P : Rat
  /-- Recovery. -/
  r : Rat
  /-- Grade of the rock. -/
  g : Rat
  /-- **Proof** of the check. -/
  ok : CutoffGradeCheck C P r g
  /-- **Proof** that the inputs are possible: no amount is negative, every share is in `[0, 1]`. -/
  possible : Possible [] [("recovery", r)]

/-- Validate a raw `cutoff-grade` certificate. -/
def verifyCutoffGrade (cert : CutoffGradeLit) : Except String VerifiedCutoffGrade := do
  unless cert.kind = "cutoff-grade" do
    throw s!"kind: expected \"cutoff-grade\", got \"{cert.kind}\""
  checkVector "data" #[cert.cost, cert.price, cert.recovery, cert.grade] 4
  let C := cert.cost.toRat
  let P := cert.price.toRat
  let r := cert.recovery.toRat
  let g := cert.grade.toRat
  let hs ← possible? [] [("recovery", r)]
  if hok : CutoffGradeCheck C P r g then
    pure ⟨C, P, r, g, hok, hs.down⟩
  else
    unless decide (0 ≤ C) do throw "cost: must not be negative"
    unless decide (0 < P ∧ 0 < r) do throw "price, recovery: must be positive"
    throw s!"grade: {showShort g}, below the cut-off of {showShort (Cutoff.cutoffQ C P r)}. A \
      price \
      of {showShort (C / (r * g))} makes it pay"

/-- `verifyCutoffGrade` of a certificate's JSON value. -/
def verifyCutoffGradeOfJson (j : Json) : Except String VerifiedCutoffGrade := do
  let cert ← fromJson? (α := CutoffGradeLit) j
  verifyCutoffGrade cert

/-- Parse a JSON string and `verifyCutoffGrade` it. -/
def verifyCutoffGradeJson (s : String) : Except String VerifiedCutoffGrade := do
  let j ← Json.parse s
  verifyCutoffGradeOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ResourcesCutoffGrade

open Englib.Run Englib.Cert

/-- Checks `cutoff-grade` certificates. -/
def checkCutoffGrade : KindCheck := .json fun j => do
  let V ← verifyCutoffGradeOfJson j
  pure ("pays",
    s!"  (cut-off {showShort (Cutoff.cutoffQ V.C V.P V.r)}; ",
    ["processing cost only: mining, royalties and capital are not counted",
      "the grade and recovery of the material as delivered to the plant"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "cutoff-grade", check := checkCutoffGrade }]

end Englib.Cert.Kinds.ResourcesCutoffGrade
