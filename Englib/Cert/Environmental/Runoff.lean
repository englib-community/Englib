/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Environmental.Runoff.Defs

/-!
# Runoff certificates (JSON)

A `runoff` certificate claims that the area-weighted runoff coefficient of a site is at most a
limit (for example the one a drainage rule sets for new building).

```json
{ "kind": "runoff", "coefficient": [], "area": [], "limit": {} }
```

One `coefficient` and one `area` (m², or any unit) per surface. The coefficients and the limit
come from the method or the rule followed.

## Main definitions

* `Cert.RunoffLit`, `Cert.VerifiedRunoff`, `Cert.verifyRunoffJson`.

## Main statements

* `Cert.VerifiedRunoff.within`: **the composite coefficient is at most the limit**.

## Tags

certificate, JSON, stormwater, runoff coefficient
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure RunoffLit where
  /-- Must be `"runoff"`. -/
  kind : String
  /-- Runoff coefficient of each surface. -/
  coefficient : Array RatLit
  /-- Area of each surface. -/
  area : Array RatLit
  /-- Largest composite coefficient allowed. -/
  limit : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified runoff certificate. -/
structure VerifiedRunoff where
  /-- Number of surfaces. -/
  n : Nat
  /-- Coefficients. -/
  C : Fin n → Rat
  /-- Areas. -/
  A : Fin n → Rat
  /-- Limit. -/
  limit : Rat
  /-- **Proof** of the check. -/
  ok : (∀ j, 0 ≤ A j) ∧ 0 < (List.ofFn fun j => A j).sum ∧ Runoff.compositeQ C A ≤ limit
  /-- **Proof** that the inputs are possible: no amount is negative, every share is in `[0, 1]`. -/
  possible : Possible (amountsOf "coefficient" C)

/-- **The composite coefficient is at most the limit.** -/
theorem VerifiedRunoff.within (V : VerifiedRunoff) : Runoff.compositeQ V.C V.A ≤ V.limit :=
  V.ok.2.2

/-- Validate a raw `runoff` certificate. -/
def verifyRunoff (c : RunoffLit) : Except String VerifiedRunoff := do
  unless c.kind = "runoff" do throw s!"kind: expected \"runoff\", got \"{c.kind}\""
  let n := c.area.size
  if n = 0 then throw "area: no surface given"
  checkVector "coefficient" c.coefficient n
  checkVector "area" c.area n
  checkVector "limit" #[c.limit] 1
  let C : Fin n → Rat := fun i => vecEntry c.coefficient i
  let A : Fin n → Rat := fun i => vecEntry c.area i
  let L := c.limit.toRat
  let hs ← possible? (amountsOf "coefficient" C)
  if h : (∀ j, 0 ≤ A j) ∧ 0 < (List.ofFn fun j => A j).sum ∧
    Runoff.compositeQ C A ≤ L then pure ⟨n, C, A, L, h, hs.down⟩
  else
    unless decide ((∀ j, 0 ≤ A j) ∧ 0 < (List.ofFn fun j => A j).sum) do
      throw "area: must not be negative, and the total must be positive"
    -- advice on the area of each surface (the coefficients are set by the kind of surface)
    let xs := (List.finRange n).toArray.map fun i => (s!"area of surface {i.val}", A i)
    let f (ys : Array Rat) := Runoff.compositeQ C (fun i => ys.getD i.val 0)
    throw s!"the composite coefficient is {showDecUp (Runoff.compositeQ C A) 3}, above the \
      limit {showDec L 3}.{adviseFail f xs L true}"

/-- `verifyRunoff` of a certificate's JSON value. -/
def verifyRunoffOfJson (j : Json) : Except String VerifiedRunoff := do
  let c ← fromJson? (α := RunoffLit) j
  verifyRunoff c

/-- Parse a JSON string and `verifyRunoff` it. -/
def verifyRunoffJson (s : String) : Except String VerifiedRunoff := do
  let j ← Json.parse s
  verifyRunoffOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.EnvironmentalRunoff

open Englib.Run Englib.Cert

/-- Checks `runoff` certificates. -/
def checkRunoff : KindCheck := .json fun j => do
  let V ← verifyRunoffOfJson j
  pure ("within-limit",
    s!"  ({V.n} surfaces; ",
    ["runoff coefficients from the method followed", "limit from the drainage rule"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "runoff", check := checkRunoff }]

end Englib.Cert.Kinds.EnvironmentalRunoff
