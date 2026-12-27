/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Biomedical.Ramp.Defs

/-!
# Ramp certificates (JSON)

A `ramp` certificate claims that a ramp is no steeper than the largest slope allowed.

```json
{ "kind": "ramp", "rise": {}, "run": {}, "maxSlope": {} }
```

Units: m, m, and the slope as rise over run. The largest slope comes from the accessibility rule
that applies (it depends on the country and on the length of the ramp).

## Main definitions

* `Cert.RampLit`, `Cert.VerifiedRamp`, `Cert.verifyRampJson`.

## Main statements

* `Cert.VerifiedRamp.long_enough` (in `Englib.Cert.Biomedical.Ramp.Meaning`): **the ramp is at least
  as long as the shortest one allowed**.

## Tags

certificate, JSON, accessibility, ramp, wheelchair
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure RampLit where
  /-- Must be `"ramp"`. -/
  kind : String
  /-- Height climbed (m). -/
  rise : RatLit
  /-- Horizontal length (m). -/
  run : RatLit
  /-- Largest slope allowed. -/
  maxSlope : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified ramp certificate. -/
structure VerifiedRamp where
  /-- Rise. -/
  h : Rat
  /-- Run. -/
  L : Rat
  /-- Largest slope. -/
  s : Rat
  /-- **Proof** of the check. -/
  ok : 0 < s ∧ 0 < L ∧ h / L ≤ s
  /-- **Proof** for a ramp that goes down (a negative rise): it is no steeper either. -/
  down : -h / L ≤ s

/-- Validate a raw `ramp` certificate. -/
def verifyRamp (c : RampLit) : Except String VerifiedRamp := do
  unless c.kind = "ramp" do throw s!"kind: expected \"ramp\", got \"{c.kind}\""
  checkVector "data" #[c.rise, c.run, c.maxSlope] 3
  let h := c.rise.toRat
  let L := c.run.toRat
  let s := c.maxSlope.toRat
  if hok : (0 < s ∧ 0 < L ∧ h / L ≤ s) ∧ -h / L ≤ s then pure ⟨h, L, s, hok.1, hok.2⟩
  else
    unless decide (0 < s ∧ 0 < L) do throw "run, maxSlope: must be positive"
    throw s!"the ramp is too steep; it must be at least {showDecUp (Ramp.minRunQ h.abs s) 2} m long"

/-- `verifyRamp` of a certificate's JSON value. -/
def verifyRampOfJson (j : Json) : Except String VerifiedRamp := do
  let c ← fromJson? (α := RampLit) j
  verifyRamp c

/-- Parse a JSON string and `verifyRamp` it. -/
def verifyRampJson (s : String) : Except String VerifiedRamp := do
  let j ← Json.parse s
  verifyRampOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.BiomedicalRamp

open Englib.Run Englib.Cert

/-- Checks `ramp` certificates. -/
def checkRamp : KindCheck := .json fun j => do
  let V ← verifyRampOfJson j
  pure ("within-slope",
    s!"  ({V.L} m long; ",
    ["largest slope from the accessibility rule that applies"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "ramp", check := checkRamp }]

end Englib.Cert.Kinds.BiomedicalRamp
