/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.Elementary.Log.Defs

/-!
# Remediation certificates (JSON)

A `remediation` certificate claims that a pollutant that decays at the first-order rate `k` (by
microbes, for example) falls below a target by the time `t`: `C₀ e^(-k t) ≤ Ct`.

```json
{ "kind": "remediation", "start": {}, "target": {}, "rate": {}, "time": {} }
```

Units: mg/kg (or mg/L), the same, 1/day, days. The rate comes from tests on the site. The check
uses exact bounds of the logarithm (`LogBounds`), so it needs no floating point.

## Main definitions

* `Cert.RemediationLit`, `Cert.VerifiedRemediation`, `Cert.verifyRemediationJson`.

## Main statements

* `Cert.VerifiedRemediation.reached` (in `Englib.Cert.EnvironmentalBiotech.Bioremediation.Meaning`):
  **at the time `t`, and at any later time, the level is at
  most the target**.

## Tags

certificate, JSON, bioremediation, first-order decay, logarithm
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure RemediationLit where
  /-- Must be `"remediation"`. -/
  kind : String
  /-- Level at the start. -/
  start : RatLit
  /-- Target level. -/
  target : RatLit
  /-- Decay rate (1/day). -/
  rate : RatLit
  /-- Time (days). -/
  time : RatLit
  deriving FromJson, ToJson, Repr

/-- Number of terms of the logarithm series used by the check. -/
def remediationTerms : Nat := 30

/-- The check: an upper bound of `log (C₀ / Ct)` is at most `k t`. -/
def RemediationOk (C₀ Ct k t : Rat) : Prop :=
  0 < C₀ ∧ 0 < Ct ∧ 0 ≤ k ∧ LogBounds.OkQ (C₀ / Ct) (LogBounds.chooseQ (C₀ / Ct)) ∧
    LogBounds.hiQ (C₀ / Ct) (LogBounds.chooseQ (C₀ / Ct)) remediationTerms ≤ k * t

instance (C₀ Ct k t : Rat) : Decidable (RemediationOk C₀ Ct k t) := by
  unfold RemediationOk
  infer_instance

/-- A verified remediation certificate. -/
structure VerifiedRemediation where
  /-- Start level. -/
  C₀ : Rat
  /-- Target. -/
  Ct : Rat
  /-- Rate. -/
  k : Rat
  /-- Time. -/
  t : Rat
  /-- **Proof** of the check. -/
  ok : RemediationOk C₀ Ct k t

/-- Validate a raw `remediation` certificate. -/
def verifyRemediation (c : RemediationLit) : Except String VerifiedRemediation := do
  unless c.kind = "remediation" do throw s!"kind: expected \"remediation\", got \"{c.kind}\""
  checkVector "data" #[c.start, c.target, c.rate, c.time] 4
  let C₀ := c.start.toRat
  let Ct := c.target.toRat
  let k := c.rate.toRat
  let t := c.time.toRat
  if h : RemediationOk C₀ Ct k t then pure ⟨C₀, Ct, k, t, h⟩
  else
    unless decide (0 < C₀ ∧ 0 < Ct) do throw "start, target: must be positive"
    unless decide (0 < k) do throw "rate: must be positive, or the level never falls"
    let q := C₀ / Ct
    unless decide (LogBounds.OkQ q (LogBounds.chooseQ q)) do
      throw "start, target: the ratio is out of range of the logarithm bounds"
    let hi := LogBounds.hiQ q (LogBounds.chooseQ q) remediationTerms
    throw s!"the target may not be reached at {showDec t 1} days; it is surely reached by \
      {showDecUp (hi / k) 1} days"

/-- `verifyRemediation` of a certificate's JSON value. -/
def verifyRemediationOfJson (j : Json) : Except String VerifiedRemediation := do
  let c ← fromJson? (α := RemediationLit) j
  verifyRemediation c

/-- Parse a JSON string and `verifyRemediation` it. -/
def verifyRemediationJson (s : String) : Except String VerifiedRemediation := do
  let j ← Json.parse s
  verifyRemediationOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.EnvironmentalBiotechBioremediation

open Englib.Run Englib.Cert

/-- Checks `remediation` certificates. -/
def checkRemediation : KindCheck := .json fun j => do
  let V ← verifyRemediationOfJson j
  pure ("target-reached",
    s!"  (at {V.t} days; ",
    ["decay rate measured on the site", "start level"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "remediation", check := checkRemediation }]

end Englib.Cert.Kinds.EnvironmentalBiotechBioremediation
