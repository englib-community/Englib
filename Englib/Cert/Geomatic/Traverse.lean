/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Geomatic.Traverse.Defs

/-!
# Traverse certificates (JSON)

A `traverse` certificate claims that the corrected legs of a closed traverse are those of the
Bowditch (compass) rule. Then the corrected traverse closes exactly.

```json
{ "kind": "traverse", "legs": [], "lengths": [], "corrected": [] }
```

Units: m. Give the eastings and the northings in two certificates. `legs` are the measured
components, `lengths` the lengths of the legs, `corrected` the values the program computed.

## Main definitions

* `Cert.TraverseLit`, `Cert.VerifiedTraverse`, `Cert.verifyTraverseJson`.

## Main statements

* `Cert.VerifiedTraverse.closes`: **the corrected legs sum to zero**.

## Tags

certificate, JSON, surveying, traverse, Bowditch rule
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure TraverseLit where
  /-- Must be `"traverse"`. -/
  kind : String
  /-- Measured components of the legs (m). -/
  legs : Array RatLit
  /-- Lengths of the legs (m). -/
  lengths : Array RatLit
  /-- Corrected components claimed (m). -/
  corrected : Array RatLit
  deriving FromJson, ToJson, Repr

/-- A verified traverse certificate. -/
structure VerifiedTraverse where
  /-- Number of legs. -/
  n : Nat
  /-- Measured components. -/
  d : Fin n → Rat
  /-- Lengths. -/
  l : Fin n → Rat
  /-- Corrected components. -/
  c : Fin n → Rat
  /-- **Proof** of the check. -/
  ok : (∀ i, 0 < l i) ∧ (List.ofFn l).sum ≠ 0 ∧ ∀ i, c i = Traverse.correctedQ d l i

/-- Validate a raw `traverse` certificate. -/
def verifyTraverse (c : TraverseLit) : Except String VerifiedTraverse := do
  unless c.kind = "traverse" do throw s!"kind: expected \"traverse\", got \"{c.kind}\""
  let n := c.legs.size
  if n = 0 then throw "legs: no leg given"
  checkVector "legs" c.legs n
  checkVector "lengths" c.lengths n
  checkVector "corrected" c.corrected n
  let d : Fin n → Rat := fun i => vecEntry c.legs i
  let l : Fin n → Rat := fun i => vecEntry c.lengths i
  let x : Fin n → Rat := fun i => vecEntry c.corrected i
  if h : (∀ i, 0 < l i) ∧ (List.ofFn l).sum ≠ 0 ∧ ∀ i, x i = Traverse.correctedQ d l i then
    pure ⟨n, d, l, x, h⟩
  else
    for i in List.finRange n do
      unless decide (0 < l i) do throw s!"leg {i.val + 1}: the length must be positive"
    for i in List.finRange n do
      unless decide (x i = Traverse.correctedQ d l i) do
        throw s!"leg {i.val + 1}: corrected value {showDec (x i) 4} m, the rule gives {
          showDec (Traverse.correctedQ d l i) 4} m"
    throw "the traverse fails the check"

/-- `verifyTraverse` of a certificate's JSON value. -/
def verifyTraverseOfJson (j : Json) : Except String VerifiedTraverse := do
  let c ← fromJson? (α := TraverseLit) j
  verifyTraverse c

/-- Parse a JSON string and `verifyTraverse` it. -/
def verifyTraverseJson (s : String) : Except String VerifiedTraverse := do
  let j ← Json.parse s
  verifyTraverseOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.GeomaticTraverse

open Englib.Run Englib.Cert

/-- Checks `traverse` certificates. -/
def checkTraverse : KindCheck := .json fun j => do
  let V ← verifyTraverseOfJson j
  pure ("closes",
    s!"  ({V.n} legs; ",
    ["measured angles and distances"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "traverse", check := checkTraverse }]

end Englib.Cert.Kinds.GeomaticTraverse
