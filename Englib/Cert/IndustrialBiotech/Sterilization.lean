/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.IndustrialBiotech.Sterilization.Defs

/-!
# Sterilization certificates (JSON)

A `sterilization` certificate claims that a number of decimal reductions leaves at most a target
number of survivors (for example a sterility assurance level).

```json
{ "kind": "sterilization", "initial": {}, "reductions": 0, "target": {} }
```

`reductions` is the number of D-values the process gives; the D-value is measured for the
organism and the conditions.

## Main definitions

* `Cert.SterilizationLit`, `Cert.VerifiedSterilization`, `Cert.verifySterilizationJson`.

## Main statements

* `Cert.VerifiedSterilization.more` (in `Englib.Cert.IndustrialBiotech.Sterilization.Meaning`):
  **the target holds, also with more reductions**.

## Tags

certificate, JSON, sterilization, D-value
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure SterilizationLit where
  /-- Must be `"sterilization"`. -/
  kind : String
  /-- Number alive at the start. -/
  initial : RatLit
  /-- Decimal reductions. -/
  reductions : Nat
  /-- Largest number of survivors allowed. -/
  target : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified `sterilization` certificate. -/
structure VerifiedSterilization where
  /-- Number alive at the start. -/
  N₀ : Rat
  /-- Decimal reductions. -/
  n : Nat
  /-- Largest number of survivors allowed. -/
  T : Rat
  /-- **Proof** of the check. -/
  ok : 0 ≤ N₀ ∧ Sterilization.survivorsQ N₀ n ≤ T

/-- Validate a raw `sterilization` certificate. -/
def verifySterilization (c : SterilizationLit) : Except String VerifiedSterilization := do
  unless c.kind = "sterilization" do throw s!"kind: expected \"sterilization\", got \"{c.kind}\""
  checkVector "data" #[c.initial, c.target] 2
  let N₀ := c.initial.toRat
  let n := c.reductions
  let T := c.target.toRat
  if h : 0 ≤ N₀ ∧ Sterilization.survivorsQ N₀ n ≤ T then
    pure ⟨N₀, n, T, h⟩
  else
    unless decide (0 ≤ N₀) do throw "initial: must not be negative"
    throw s!"after {n} reductions {showDecUp (Sterilization.survivorsQ N₀ n) 8} survive; at most {
      showDec T 8} are allowed"

/-- `verifySterilization` of a certificate's JSON value. -/
def verifySterilizationOfJson (j : Json) : Except String VerifiedSterilization := do
  let c ← fromJson? (α := SterilizationLit) j
  verifySterilization c

/-- Parse a JSON string and `verifySterilization` it. -/
def verifySterilizationJson (s : String) : Except String VerifiedSterilization := do
  let j ← Json.parse s
  verifySterilizationOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.IndustrialBiotechSterilization

open Englib.Run Englib.Cert

/-- Checks `sterilization` certificates. -/
def checkSterilization : KindCheck := .json fun j => do
  let V ← verifySterilizationOfJson j
  pure ("target-reached",
    s!"  ({V.n} reductions; ",
    ["D-value measured for the organism and the conditions"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "sterilization", check := checkSterilization }]

end Englib.Cert.Kinds.IndustrialBiotechSterilization
