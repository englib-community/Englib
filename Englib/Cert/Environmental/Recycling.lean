/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Environmental.Recycling.Defs

/-!
# Recycling certificates (JSON)

A `recycling` certificate claims that several waste streams together reach a recycling target.

```json
{ "kind": "recycling", "recycled": [], "generated": [], "target": {} }
```

One `recycled` and one `generated` mass per stream (t, or any unit); `target` as a fraction.

## Main definitions

* `Cert.RecyclingLit`, `Cert.VerifiedRecycling`, `Cert.verifyRecyclingJson`.

## Main statements

* `Cert.VerifiedRecycling.reaches`: **the total recycled is at least `target × total generated`**.

## Tags

certificate, JSON, recycling, waste
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure RecyclingLit where
  /-- Must be `"recycling"`. -/
  kind : String
  /-- Recycled mass of each stream. -/
  recycled : Array RatLit
  /-- Generated mass of each stream. -/
  generated : Array RatLit
  /-- Target rate (fraction). -/
  target : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified `recycling` certificate. -/
structure VerifiedRecycling where
  /-- Number of streams. -/
  n : Nat
  /-- Recycled masses. -/
  r : Fin n → Rat
  /-- Generated masses. -/
  g : Fin n → Rat
  /-- Target. -/
  t : Rat
  /-- **Proof** of the check. -/
  ok : 0 < (List.ofFn g).sum ∧ t ≤ Recycling.rateQ ((List.ofFn r).sum) ((List.ofFn g).sum)
  /-- **Proof** that the inputs are possible: no amount is negative, every share is in `[0, 1]`. -/
  possible :
    Possible (amountsOf "recycled" r ++ amountsOf "generated" g)
      [("share recycled", Recycling.rateQ (List.ofFn r).sum (List.ofFn g).sum)]

/-- Validate a raw `recycling` certificate. -/
def verifyRecycling (c : RecyclingLit) : Except String VerifiedRecycling := do
  unless c.kind = "recycling" do throw s!"kind: expected \"recycling\", got \"{c.kind}\""
  let n := c.generated.size
  if n = 0 then throw "generated: no stream given"
  checkVector "recycled" c.recycled n
  checkVector "generated" c.generated n
  checkVector "target" #[c.target] 1
  let r : Fin n → Rat := fun i => vecEntry c.recycled i
  let g : Fin n → Rat := fun i => vecEntry c.generated i
  let t := c.target.toRat
  let hs ← possible? (amountsOf "recycled" r ++ amountsOf "generated" g)
    [("share recycled", Recycling.rateQ (List.ofFn r).sum (List.ofFn g).sum)]
  if h : 0 < (List.ofFn g).sum ∧
    t ≤ Recycling.rateQ ((List.ofFn r).sum) ((List.ofFn g).sum) then pure ⟨n, r, g, t, h, hs.down⟩
  else
    unless decide (0 < (List.ofFn g).sum) do throw "generated: the total must be positive"
    let rate := Recycling.rateQ ((List.ofFn r).sum) ((List.ofFn g).sum)
    throw s!"the recycling rate is {showDec rate 3}, below the target {showDec t 3}. Fix: \
      recycle at least {showShort (roundSig (t * (List.ofFn g).sum - (List.ofFn r).sum) true)} \
      more (now \
      {showShort ((List.ofFn r).sum)} of {showShort ((List.ofFn g).sum)})"

/-- `verifyRecycling` of a certificate's JSON value. -/
def verifyRecyclingOfJson (j : Json) : Except String VerifiedRecycling := do
  let c ← fromJson? (α := RecyclingLit) j
  verifyRecycling c

/-- Parse a JSON string and `verifyRecycling` it. -/
def verifyRecyclingJson (s : String) : Except String VerifiedRecycling := do
  let j ← Json.parse s
  verifyRecyclingOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.EnvironmentalRecycling

open Englib.Run Englib.Cert

/-- Checks `recycling` certificates. -/
def checkRecycling : KindCheck := .json fun j => do
  let V ← verifyRecyclingOfJson j
  pure ("target-reached",
    s!"  ({V.n} streams; ",
    ["weighbridge records of the streams"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "recycling", check := checkRecycling }]

end Englib.Cert.Kinds.EnvironmentalRecycling
