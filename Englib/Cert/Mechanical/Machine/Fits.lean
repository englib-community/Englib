/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Mechanical.Machine.Fits.Defs

/-!
# Fit certificates (JSON)

A `fit` certificate names a hole-and-shaft fit and the clearance the design needs.

```json
{ "kind": "fit", "diameter": {}, "fit": "H7/g6", "minClearance": {}, "maxClearance": {} }
```

`diameter` is the nominal size in mm (above 0, up to 120). `minClearance` and `maxClearance`
(optional, µm) are what the design needs; a negative value is an interference (a press fit).
Englib reads the limits from its catalog `Fits.tolerances`.

## Main definitions

* `Cert.FitLit`, `Cert.VerifiedFit`, `Cert.verifyFitJson`.

## Main statements

* `Cert.VerifiedFit.within` (in `Englib.Cert.Mechanical.Machine.Fits.Meaning`): any hole and shaft
  made within their limits have a clearance between the two values asked for.

## Tags

certificate, JSON, fit, tolerance, ISO 286, clearance
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure FitLit where
  /-- Must be `"fit"`. -/
  kind : String
  /-- The nominal size (mm). -/
  diameter : RatLit
  /-- The fit, such as `H7/g6`. -/
  fit : String
  /-- The smallest clearance the design needs (µm; negative: interference). -/
  minClearance : Option RatLit := none
  /-- The largest clearance the design allows (µm). -/
  maxClearance : Option RatLit := none
  deriving FromJson, ToJson, Repr

/-- A verified fit. -/
structure VerifiedFit where
  /-- The nominal size (mm). -/
  d : Rat
  /-- The fit's name. -/
  name : String
  /-- The limits at that size. -/
  fit : Fits.Fit
  /-- The smallest clearance needed (µm). -/
  lo : Rat
  /-- The largest clearance allowed (µm). -/
  hi : Rat
  /-- **Proof**: the smallest clearance is enough. -/
  loOk : lo ≤ fit.minClear
  /-- **Proof**: the largest clearance is not too much. -/
  hiOk : fit.maxClear ≤ hi

/-- What the fit means in practice. -/
def fitKind (f : Fits.Fit) : String :=
  if 0 ≤ f.minClear then "the parts always slide"
  else if f.maxClear ≤ 0 then "the shaft must always be pressed in"
  else "some pairs slide, some must be pressed in"

/-- A range of clearances in words: `gap 9 to 50 µm`, `overlap 2 to 30 µm`, or
`from 18 µm overlap to 23 µm gap`. -/
def rangeText (lo hi : Rat) : String :=
  if 0 ≤ lo then s!"gap {showShort lo} to {showShort hi} µm"
  else if hi ≤ 0 then s!"overlap {showShort (-hi)} to {showShort (-lo)} µm"
  else s!"from {showShort (-lo)} µm overlap to {showShort hi} µm gap"

/-- The clearances of a fit in words, with what they mean. -/
def clearText (f : Fits.Fit) : String := s!"{rangeText f.minClear f.maxClear}, so {fitKind f}"

/-- The tightest pair, in words: `the parts can overlap by 18 µm` or `the gap can be as small
as 9 µm`. -/
def tightText (q : Rat) : String :=
  if q < 0 then s!"the parts can overlap by {showShort (-q)} µm"
  else s!"the gap can be as small as {showShort q} µm"

/-- The loosest pair, in words. -/
def looseText (q : Rat) : String :=
  if q < 0 then s!"the overlap can be as small as {showShort (-q)} µm"
  else s!"the gap can reach {showShort q} µm"

/-- The smallest clearance needed, in words. -/
def needText (q : Rat) : String :=
  if q < 0 then s!"allows an overlap of at most {showShort (-q)} µm"
  else s!"needs a gap of at least {showShort q} µm"

/-- The largest clearance allowed, in words. -/
def allowText (q : Rat) : String :=
  if q < 0 then s!"needs an overlap of at least {showShort (-q)} µm"
  else s!"allows a gap of at most {showShort q} µm"

/-- The common fits that meet `[lo, hi]` at size `d`, the cheapest (widest spread) first. -/
def fitsThatPass (d lo hi : Rat) : List (String × Fits.Fit) :=
  let ok := Fits.preferred.filterMap fun n => match Fits.fitAt n d with
    | .ok f => if lo ≤ f.minClear ∧ f.maxClear ≤ hi then some (n, f) else none
    | .error _ => none
  (ok.toArray.qsort fun a b => b.2.spread < a.2.spread).toList

/-- Validate a raw `fit` certificate. -/
def verifyFit (c : FitLit) : Except String VerifiedFit := do
  unless c.kind = "fit" do throw s!"kind: expected \"fit\", got \"{c.kind}\""
  checkVector "data" #[c.diameter] 1
  for b in [c.minClearance, c.maxClearance] do
    if (b.map (·.den == 0)).getD false then throw "clearance: zero denominator"
  let d := c.diameter.toRat
  let f ← Fits.fitAt c.fit d
  let lo := (c.minClearance.map (·.toRat)).getD f.minClear
  let hi := (c.maxClearance.map (·.toRat)).getD f.maxClear
  if lo > hi then throw s!"minClearance {showShort lo} is above maxClearance {showShort hi}"
  if h1 : lo ≤ f.minClear then
    if h2 : f.maxClear ≤ hi then
      pure ⟨d, c.fit, f, lo, hi, h1, h2⟩
    else fail lo hi d s!"too loose: {looseText f.maxClear}, but the design {allowText hi}"
  else fail lo hi d s!"too tight: {tightText f.minClear}, but the design {needText lo}"
where
  /-- The refusal, with a common fit that passes. -/
  fail (lo hi d : Rat) (why : String) : Except String VerifiedFit :=
    let fix := match fitsThatPass d lo hi with
      | (n, g) :: _ => s!". Fix: use {n} ({clearText g})"
      | [] => ". No common fit meets this: use tighter tolerances, or sort the parts and pair \
          them (selective assembly)"
    throw s!"{c.fit} at {showShort d} mm is {why}{fix}"

/-- The report: the clearances, what they mean, and a common fit that also passes and is easier
to make. -/
def fitAdvice (V : VerifiedFit) : String :=
  let cheaper := match fitsThatPass V.d V.lo V.hi with
    | (n, g) :: _ =>
      if n != V.name && V.fit.spread < g.spread then
        s!"; {n} also passes and is easier to make (parts may vary by {showShort g.spread} µm \
          in all, instead of {showShort V.fit.spread})"
      else ""
    | [] => ""
  s!"{V.name} at {showShort V.d} mm: {clearText V.fit}; the design asks for \
    {rangeText V.lo V.hi}{cheaper}"

/-- `verifyFit` of a certificate's JSON value. -/
def verifyFitOfJson (j : Json) : Except String VerifiedFit := do
  let c ← fromJson? (α := FitLit) j
  verifyFit c

/-- Parse a JSON string and `verifyFit` it. -/
def verifyFitJson (s : String) : Except String VerifiedFit := do
  let j ← Json.parse s
  verifyFitOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.MechanicalMachineFits

open Englib.Run Englib.Cert

/-- Checks `fit` certificates. -/
def checkFit : KindCheck := .json fun j => do
  let V ← verifyFitOfJson j
  pure ("fit-within-limits", s!"  ({fitAdvice V}; ",
    ["the clearance the design needs", "the parts are made within their tolerances",
      "temperature and wear are allowed for in the clearance needed"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "fit", check := checkFit }]

end Englib.Cert.Kinds.MechanicalMachineFits
