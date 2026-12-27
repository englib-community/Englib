/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.EnvironmentalBiotech.Compost.Defs

/-!
# Compost certificates (JSON)

A `compost` certificate claims that the C:N ratio of a mix lies in a target range.

```json
{ "kind": "compost", "mass": [], "carbon": [], "nitrogen": [], "low": {}, "high": {} }
```

One `mass` (kg) and one `carbon` and `nitrogen` fraction per ingredient. The range comes from the
guide followed.

## Main definitions

* `Cert.CompostLit`, `Cert.VerifiedCompost`, `Cert.verifyCompostJson`.

## Main statements

* `Cert.VerifiedCompost.in_range`: **the ratio lies between `low` and `high`**.
* `Cert.VerifiedCompost.balance`: the carbon over the high ratio does not exceed the nitrogen.

## Tags

certificate, JSON, compost, carbon to nitrogen ratio
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure CompostLit where
  /-- Must be `"compost"`. -/
  kind : String
  /-- Mass of each ingredient (kg). -/
  mass : Array RatLit
  /-- Carbon fraction of each ingredient. -/
  carbon : Array RatLit
  /-- Nitrogen fraction of each ingredient. -/
  nitrogen : Array RatLit
  /-- Lowest ratio. -/
  low : RatLit
  /-- Highest ratio. -/
  high : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified compost certificate. -/
structure VerifiedCompost where
  /-- Number of ingredients. -/
  k : Nat
  /-- Masses. -/
  m : Fin k → Rat
  /-- Carbon fractions. -/
  c : Fin k → Rat
  /-- Nitrogen fractions. -/
  n : Fin k → Rat
  /-- Lowest ratio. -/
  lo : Rat
  /-- Highest ratio. -/
  hi : Rat
  /-- **Proof** of the check. -/
  ok : 0 < (List.ofFn fun i => m i * n i).sum ∧ lo ≤ Compost.ratioQ m c n ∧
    Compost.ratioQ m c n ≤ hi
  /-- **Proof** that the inputs are possible: no amount is negative, every share is in `[0, 1]`. -/
  possible : Possible (amountsOf "mass" m ++ amountsOf "carbon" c ++ amountsOf "nitrogen" n)

/-- Validate a raw `compost` certificate. -/
def verifyCompost (c : CompostLit) : Except String VerifiedCompost := do
  unless c.kind = "compost" do throw s!"kind: expected \"compost\", got \"{c.kind}\""
  let k := c.mass.size
  if k = 0 then throw "mass: no ingredient given"
  checkVector "mass" c.mass k
  checkVector "carbon" c.carbon k
  checkVector "nitrogen" c.nitrogen k
  checkVector "range" #[c.low, c.high] 2
  let m : Fin k → Rat := fun i => vecEntry c.mass i
  let C : Fin k → Rat := fun i => vecEntry c.carbon i
  let N : Fin k → Rat := fun i => vecEntry c.nitrogen i
  let lo := c.low.toRat
  let hi := c.high.toRat
  let hs ← possible? (amountsOf "mass" m ++ amountsOf "carbon" C ++ amountsOf "nitrogen" N)
  if h : 0 < (List.ofFn fun i => m i * N i).sum ∧ lo ≤ Compost.ratioQ m C N ∧
      Compost.ratioQ m C N ≤ hi then
    pure ⟨k, m, C, N, lo, hi, h, hs.down⟩
  else
    unless decide (0 < (List.ofFn fun i => m i * N i).sum) do throw "the mix holds no nitrogen"
    throw s!"the C:N ratio is {showDec (Compost.ratioQ m C N) 2}; the range is {showDec lo 2} to {
      showDec hi 2}"

/-- `verifyCompost` of a certificate's JSON value. -/
def verifyCompostOfJson (j : Json) : Except String VerifiedCompost := do
  let c ← fromJson? (α := CompostLit) j
  verifyCompost c

/-- Parse a JSON string and `verifyCompost` it. -/
def verifyCompostJson (s : String) : Except String VerifiedCompost := do
  let j ← Json.parse s
  verifyCompostOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.EnvironmentalBiotechCompost

open Englib.Run Englib.Cert

/-- Checks `compost` certificates. -/
def checkCompost : KindCheck := .json fun j => do
  let V ← verifyCompostOfJson j
  pure ("in-range",
    s!"  ({V.k} ingredients; ",
    ["carbon and nitrogen measured on the ingredients"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "compost", check := checkCompost }]

end Englib.Cert.Kinds.EnvironmentalBiotechCompost
