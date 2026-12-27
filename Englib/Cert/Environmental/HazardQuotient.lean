/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Environmental.HazardQuotient.Defs

/-!
# Hazard index certificates (JSON)

A `hazard` certificate claims that the hazard index of a site, the sum of the hazard quotients of
several chemicals for one way of exposure, is at most 1.

```json
{ "kind": "hazard", "conc": [], "rfd": [], "intake": {}, "frequency": {}, "duration": {},
  "bodyWeight": {}, "averaging": {} }
```

Units, for soil eaten by a child for example: mg/kg, mg/(kg day), kg/day, days/year, years, kg,
days. The reference doses and the exposure values come from the method of the agency the user
follows. Adding the quotients assumes the chemicals act on the same organ; this screens, it does not
prove that a site is safe.

## Main definitions

* `Cert.HazardLit`, `Cert.VerifiedHazard`, `Cert.verifyHazardJson`.

## Main statements

* `Cert.VerifiedHazard.index_le`: **the hazard index is at most 1**, also for any lower
  concentrations.

## Tags

certificate, JSON, risk assessment, hazard index, contaminated land
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure HazardLit where
  /-- Must be `"hazard"`. -/
  kind : String
  /-- Concentration of each chemical. -/
  conc : Array RatLit
  /-- Reference dose of each chemical. -/
  rfd : Array RatLit
  /-- Intake rate. -/
  intake : RatLit
  /-- Exposure frequency. -/
  frequency : RatLit
  /-- Exposure duration. -/
  duration : RatLit
  /-- Body weight. -/
  bodyWeight : RatLit
  /-- Averaging time. -/
  averaging : RatLit
  deriving FromJson, ToJson, Repr

/-- Hazard index of the concentrations `C` with the reference doses `R` (`hazardIndex_eq`: the
sum of the model's hazard quotients). -/
def hazardIndex {n : Nat} (C R : Fin n → Rat) (IR EF ED BW AT : Rat) : Rat :=
  (List.ofFn fun i => HazardQuotient.hazardQ (HazardQuotient.doseQ (C i) IR EF ED BW AT) (R i)).sum

/-- A verified hazard certificate. -/
structure VerifiedHazard where
  /-- Number of chemicals. -/
  n : Nat
  /-- Concentrations. -/
  C : Fin n → Rat
  /-- Reference doses. -/
  R : Fin n → Rat
  /-- Intake rate. -/
  IR : Rat
  /-- Frequency. -/
  EF : Rat
  /-- Duration. -/
  ED : Rat
  /-- Body weight. -/
  BW : Rat
  /-- Averaging time. -/
  AT : Rat
  /-- **Proof** of the check. -/
  ok : 0 < BW * AT ∧ 0 ≤ IR * EF * ED ∧ (∀ i, 0 < R i) ∧ hazardIndex C R IR EF ED BW AT ≤ 1
  /-- **Proof** that the inputs are possible: no amount is negative, every share is in `[0, 1]`. -/
  possible : Possible (amountsOf "conc" C)

/-- Validate a raw `hazard` certificate. -/
def verifyHazard (c : HazardLit) : Except String VerifiedHazard := do
  unless c.kind = "hazard" do throw s!"kind: expected \"hazard\", got \"{c.kind}\""
  let n := c.conc.size
  if n = 0 then throw "conc: no chemical given"
  checkVector "conc" c.conc n
  checkVector "rfd" c.rfd n
  checkVector "exposure" #[c.intake, c.frequency, c.duration, c.bodyWeight, c.averaging] 5
  let C : Fin n → Rat := fun i => vecEntry c.conc i
  let R : Fin n → Rat := fun i => vecEntry c.rfd i
  let IR := c.intake.toRat
  let EF := c.frequency.toRat
  let ED := c.duration.toRat
  let BW := c.bodyWeight.toRat
  let AT := c.averaging.toRat
  let hs ← possible? (amountsOf "conc" C)
  if h : 0 < BW * AT ∧ 0 ≤ IR * EF * ED ∧ (∀ i, 0 < R i) ∧ hazardIndex C R IR EF ED BW AT ≤ 1 then
    pure ⟨n, C, R, IR, EF, ED, BW, AT, h, hs.down⟩
  else
    unless decide (0 < BW * AT ∧ 0 ≤ IR * EF * ED) do
      throw "exposure: body weight and averaging time must be positive, the others not negative"
    unless decide (∀ i, 0 < R i) do throw "rfd: every reference dose must be positive"
    let f (xs : Array Rat) := hazardIndex C R (xs.getD 0 0) (xs.getD 1 0) (xs.getD 2 0) BW AT
    throw s!"the hazard index is {showDec (hazardIndex C R IR EF ED BW AT) 3}, above 1.\
      {adviseFail f #[("intake", IR), ("days per year", EF), ("years", ED)] 1 true}"

/-- `verifyHazard` of a certificate's JSON value. -/
def verifyHazardOfJson (j : Json) : Except String VerifiedHazard := do
  let c ← fromJson? (α := HazardLit) j
  verifyHazard c

/-- Parse a JSON string and `verifyHazard` it. -/
def verifyHazardJson (s : String) : Except String VerifiedHazard := do
  let j ← Json.parse s
  verifyHazardOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.EnvironmentalHazardQuotient

open Englib.Run Englib.Cert

/-- Checks `hazard` certificates. -/
def checkHazard : KindCheck := .json fun j => do
  let V ← verifyHazardOfJson j
  pure ("index-below-one",
    s!"  ({V.n} chemicals; ",
    ["measured concentrations", "reference doses and exposure values from the method followed"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "hazard", check := checkHazard }]

end Englib.Cert.Kinds.EnvironmentalHazardQuotient
