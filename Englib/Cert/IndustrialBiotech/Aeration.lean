/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.IndustrialBiotech.Aeration.Defs

/-!
# Aeration certificates (JSON)

An `aeration` certificate claims that a stirred tank (a fermenter or an aeration basin) supplies
enough oxygen: the steady dissolved oxygen level stays at least at a minimum.

```json
{ "kind": "aeration", "kla": {}, "saturation": {}, "uptake": {}, "minimum": {} }
```

Units: 1/h, mg/L, mg/(L h), mg/L. `kla` is the transfer coefficient of the tank, `saturation` the
oxygen level of water in balance with the gas, `uptake` the largest demand of the microbes.

## Main definitions

* `Cert.AerationLit`, `Cert.VerifiedAeration`, `Cert.verifyAerationJson`.

## Main statements

* `Cert.VerifiedAeration.enough` (in `Englib.Cert.IndustrialBiotech.Aeration.Meaning`): **the steady
  oxygen level is at least the minimum**, also for any
  lower demand.

## Tags

certificate, JSON, aeration, oxygen transfer, kLa, fermenter
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure AerationLit where
  /-- Must be `"aeration"`. -/
  kind : String
  /-- Transfer coefficient (1/h). -/
  kla : RatLit
  /-- Saturation level (mg/L). -/
  saturation : RatLit
  /-- Largest oxygen uptake (mg/(L h)). -/
  uptake : RatLit
  /-- Lowest level allowed (mg/L). -/
  minimum : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified aeration certificate. -/
structure VerifiedAeration where
  /-- Transfer coefficient. -/
  kLa : Rat
  /-- Saturation. -/
  Cs : Rat
  /-- Uptake. -/
  our : Rat
  /-- Minimum. -/
  cmin : Rat
  /-- **Proof** of the check. -/
  ok : 0 < kLa ∧ cmin ≤ Aeration.steadyQ kLa Cs our
  /-- **Proof** that the inputs are possible: no amount is negative, every share is in `[0, 1]`. -/
  possible : Possible [("uptake", our)]

/-- Validate a raw `aeration` certificate. -/
def verifyAeration (c : AerationLit) : Except String VerifiedAeration := do
  unless c.kind = "aeration" do throw s!"kind: expected \"aeration\", got \"{c.kind}\""
  checkVector "data" #[c.kla, c.saturation, c.uptake, c.minimum] 4
  let kLa := c.kla.toRat
  let Cs := c.saturation.toRat
  let our := c.uptake.toRat
  let cmin := c.minimum.toRat
  let hs ← possible? [("uptake", our)]
  if h : 0 < kLa ∧ cmin ≤ Aeration.steadyQ kLa Cs our then pure ⟨kLa, Cs, our, cmin, h, hs.down⟩
  else
    unless decide (0 < kLa) do throw "kla: must be positive"
    throw s!"the oxygen settles at {showDec (Aeration.steadyQ kLa Cs our) 2} mg/L, below \
      {showDec cmin 2} mg/L; kLa must be at least {showDecUp (our / (Cs - cmin)) 1} per hour"

/-- `verifyAeration` of a certificate's JSON value. -/
def verifyAerationOfJson (j : Json) : Except String VerifiedAeration := do
  let c ← fromJson? (α := AerationLit) j
  verifyAeration c

/-- Parse a JSON string and `verifyAeration` it. -/
def verifyAerationJson (s : String) : Except String VerifiedAeration := do
  let j ← Json.parse s
  verifyAerationOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.IndustrialBiotechAeration

open Englib.Run Englib.Cert

/-- Checks `aeration` certificates. -/
def checkAeration : KindCheck := .json fun j => do
  let V ← verifyAerationOfJson j
  pure ("enough-oxygen",
    s!"  (kLa {V.kLa} per hour; ",
    ["kLa measured in the tank", "largest uptake of the culture"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "aeration", check := checkAeration }]

end Englib.Cert.Kinds.IndustrialBiotechAeration
