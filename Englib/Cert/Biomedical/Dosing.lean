/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Biomedical.Dosing.Defs

/-!
# Dosing certificates (JSON)

A `dosing` certificate claims that repeated doses stay between two concentrations.

```json
{ "kind": "dosing", "dose": {}, "keepLow": {}, "keepHigh": {}, "after": {}, "low": {},
  "high": {} }
```

## Main definitions

* `Cert.DosingLit`, `Cert.VerifiedDosing`, `Cert.verifyDosingJson`.

## Main statements

* `Cert.VerifiedDosing.peak_le` (in `Englib.Cert.Biomedical.Dosing.Meaning`), `trough_ge`: what is
  proved.

## Implementation notes

Model only, **not medical advice**: the share kept must come from measurements.

## Tags

certificate, JSON, dose
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure DosingLit where
  /-- Must be `"dosing"`. -/
  kind : String
  /-- Rise of the concentration after one dose. -/
  dose : RatLit
  /-- Smallest share kept until the next dose. -/
  keepLow : RatLit
  /-- Largest share kept. -/
  keepHigh : RatLit
  /-- Doses after which the drug must work. -/
  after : Nat
  /-- Lowest concentration that works. -/
  low : RatLit
  /-- Highest allowed concentration. -/
  high : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified dosing certificate. -/
structure VerifiedDosing where
  /-- The data. -/
  data : Dosing.Plan
  /-- **Proof** of the check. -/
  ok : data.CheckQ

/-- Validate a raw `dosing` certificate. -/
def verifyDosing (c : DosingLit) : Except String VerifiedDosing := do
  unless c.kind = "dosing" do throw s!"kind: expected \"dosing\", got \"{c.kind}\""
  checkVector "data" #[c.dose, c.keepLow, c.keepHigh, c.low, c.high] 5
  let p : Dosing.Plan := ⟨c.dose.toRat, c.keepLow.toRat, c.keepHigh.toRat, c.after, c.low.toRat,
    c.high.toRat⟩
  if h : p.CheckQ then pure ⟨p, h⟩
  else
    unless decide p.Sound do throw "data: a value is out of its meaning"
    if p.high < p.dose / (1 - p.keepHigh) then
      let peak := p.dose / (1 - p.keepHigh)
      throw s!"peaks can reach {showShort peak}, more than {showShort p.high}\
        {beyondText peak p.high}. Fix: a dose of at most \
        {showShort (p.high * (1 - p.keepHigh))} (now {showShort p.dose})"
    let left := p.keepLow * Dosing.peakQ p.dose p.keepLow p.after
    -- what is left grows in proportion to the dose
    let fix := if left = 0 then "" else
      s!". Fix: a dose of at least {showShort (roundSig (p.dose * p.low / left) true)} (now \
        {showShort p.dose}), if the peaks stay below {showShort p.high}"
    throw s!"only {showShort left} may be left, less than {showShort p.low}\
      {beyondText left p.low}{fix}"

/-- `verifyDosing` of a certificate's JSON value. -/
def verifyDosingOfJson (j : Json) : Except String VerifiedDosing := do
  let c ← fromJson? (α := DosingLit) j
  verifyDosing c

/-- Parse a JSON string and `verifyDosing` it. -/
def verifyDosingJson (s : String) : Except String VerifiedDosing := do
  let j ← Json.parse s
  verifyDosingOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.BiomedicalDosing

open Englib.Run Englib.Cert

/-- Checks `dosing` certificates. -/
def checkDosing : KindCheck := .custom fun kind contents report => do
  match verifyDosingJson contents with
  | .ok V =>
    let evidence := ["share kept, measured on people", "medical judgement"]
    report true [("kind", kind), ("verdict", "dosing-ok"), ("evidenceNeeded", toJson evidence)]
      (s!"  (between {V.data.low} and {V.data.high}; " ++
        s!"evidence still needed: {evidence})")
  | .error e =>
    report false [("kind", kind), ("error", e)] s!": {e}"

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "dosing", check := checkDosing }]

end Englib.Cert.Kinds.BiomedicalDosing
