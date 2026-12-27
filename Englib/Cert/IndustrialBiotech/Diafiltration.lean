/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.Elementary.Exp.Defs

/-!
# Diafiltration certificates (JSON)

A `diafiltration` certificate claims that washing with a number of diavolumes leaves at most a
concentration of a small solute, and so with any more (`Englib.IndustrialBiotech.Diafiltration`):
`C₀ e^(−N s)`, with the exponential bounded exactly.

```json
{ "kind": "diafiltration", "initial": {...}, "diavolumes": {...}, "sieving": {...}, "maxLeft":
  {...} }
```

Units: concentration units; diavolumes and sieving have none.

## Main definitions

* `Cert.DiafiltrationLit`, `Cert.VerifiedDiafiltration`, `Cert.verifyDiafiltrationJson`.

## Main statements

* `Cert.VerifiedDiafiltration.washed` (in `Englib.Cert.IndustrialBiotech.Diafiltration.Meaning`):
  **at most the concentration claimed is left**.

## Tags

certificate, JSON, diafiltration, ultrafiltration, buffer exchange
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure DiafiltrationLit where
  /-- Must be `"diafiltration"`. -/
  kind : String
  /-- Initial concentration. -/
  initial : RatLit
  /-- Diavolumes. -/
  diavolumes : RatLit
  /-- Sieving coefficient. -/
  sieving : RatLit
  /-- Largest concentration claimed. -/
  maxLeft : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: data not negative and the upper bound of what is left at most the claim. -/
def DiafiltrationCheck (C0 N s C : Rat) : Prop :=
  0 ≤ C0 ∧ 0 ≤ s ∧ C0 * ExpBounds.expHiQ (-(N * s)) ≤ C

instance (C0 N s C : Rat) : Decidable (DiafiltrationCheck C0 N s C) := by
  unfold DiafiltrationCheck; infer_instance

/-- A verified `diafiltration` certificate. -/
structure VerifiedDiafiltration where
  /-- Initial concentration. -/
  C0 : Rat
  /-- Diavolumes. -/
  N : Rat
  /-- Sieving coefficient. -/
  s : Rat
  /-- Largest concentration claimed. -/
  C : Rat
  /-- **Proof** of the check. -/
  ok : DiafiltrationCheck C0 N s C
  /-- **Proof** that the inputs are possible: no amount is negative, every share is in `[0, 1]`. -/
  possible : Possible [] [("sieving", s)]

/-- Validate a raw `diafiltration` certificate. -/
def verifyDiafiltration (cert : DiafiltrationLit) : Except String VerifiedDiafiltration := do
  unless cert.kind = "diafiltration" do
    throw s!"kind: expected \"diafiltration\", got \"{cert.kind}\""
  checkVector "data" #[cert.initial, cert.diavolumes, cert.sieving, cert.maxLeft] 4
  let C0 := cert.initial.toRat
  let N := cert.diavolumes.toRat
  let s := cert.sieving.toRat
  let C := cert.maxLeft.toRat
  let hs ← possible? [] [("sieving", s)]
  if hok : DiafiltrationCheck C0 N s C then
    pure ⟨C0, N, s, C, hok, hs.down⟩
  else
    unless decide (0 ≤ C0 ∧ 0 ≤ s) do throw "initial, sieving: must not be negative"
    throw s!"left: up to {showShort (C0 * ExpBounds.expHiQ (-(N * s)))}, above the {showShort C} \
      claimed. More diavolumes lower it"

/-- `verifyDiafiltration` of a certificate's JSON value. -/
def verifyDiafiltrationOfJson (j : Json) : Except String VerifiedDiafiltration := do
  let cert ← fromJson? (α := DiafiltrationLit) j
  verifyDiafiltration cert

/-- Parse a JSON string and `verifyDiafiltration` it. -/
def verifyDiafiltrationJson (s : String) : Except String VerifiedDiafiltration := do
  let j ← Json.parse s
  verifyDiafiltrationOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.IndustrialBiotechDiafiltration

open Englib.Run Englib.Cert

/-- Checks `diafiltration` certificates. -/
def checkDiafiltration : KindCheck := .json fun j => do
  let V ← verifyDiafiltrationOfJson j
  pure ("washed",
    s!"  (left ≤ {showShort (V.C0 * ExpBounds.expHiQ (-(V.N * V.s)))}; ",
    ["constant-volume diafiltration in a well-mixed tank with a constant sieving coefficient",
      "binding of the solute to the product slows the wash-out"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "diafiltration", check := checkDiafiltration }]

end Englib.Cert.Kinds.IndustrialBiotechDiafiltration
