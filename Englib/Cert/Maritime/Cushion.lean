/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Maritime.Submersible.Defs

/-!
# Hovercraft cushion certificates (JSON)

A `hover-cushion` certificate claims that the air cushion of a hovercraft (or an air-cushion pallet)
needs at most a given pressure to carry a weight, and so does any larger cushion
(`Englib.Maritime.Submersible`): the pressure is `W / A`.

```json
{ "kind": "hover-cushion", "weight": {...}, "area": {...}, "maxPressure": {...} }
```

Units: N, m², Pa.

## Main definitions

* `Cert.CushionLit`, `Cert.VerifiedCushion`, `Cert.verifyCushionJson`.

## Main statements

* `Cert.VerifiedCushion.pressure_le` (in `Englib.Cert.Maritime.Cushion.Meaning`): **the cushion
  carries the weight within the pressure**.

## Tags

certificate, JSON, hovercraft, air cushion, pressure
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure CushionLit where
  /-- Must be `"hover-cushion"`. -/
  kind : String
  /-- Weight carried (N). -/
  weight : RatLit
  /-- Cushion area (m²). -/
  area : RatLit
  /-- Largest pressure the fans give (Pa). -/
  maxPressure : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: physical data and `W / A ≤ p`. -/
def CushionCheck (W A p : Rat) : Prop :=
  0 ≤ W ∧ 0 < A ∧ Submersible.cushionQ W A ≤ p

instance (W A p : Rat) : Decidable (CushionCheck W A p) := by
  unfold CushionCheck; infer_instance

/-- A verified `hover-cushion` certificate. -/
structure VerifiedCushion where
  /-- Weight carried (N). -/
  W : Rat
  /-- Cushion area (m²). -/
  A : Rat
  /-- Largest pressure the fans give (Pa). -/
  p : Rat
  /-- **Proof** of the check. -/
  ok : CushionCheck W A p

/-- Validate a raw `hover-cushion` certificate. -/
def verifyCushion (cert : CushionLit) : Except String VerifiedCushion := do
  unless cert.kind = "hover-cushion" do
    throw s!"kind: expected \"hover-cushion\", got \"{cert.kind}\""
  checkVector "data" #[cert.weight, cert.area, cert.maxPressure] 3
  let W := cert.weight.toRat
  let A := cert.area.toRat
  let p := cert.maxPressure.toRat
  if hok : CushionCheck W A p then
    pure ⟨W, A, p, hok⟩
  else
    unless decide (0 ≤ W) do throw "weight: must not be negative"
    unless decide (0 < A) do throw "area: must be positive"
    throw s!"cushion: {showShort (Submersible.cushionQ W A)} Pa needed, more than the \
      {showShort p} Pa claimed. An area of {showShort (W / p)} m² is enough"

/-- `verifyCushion` of a certificate's JSON value. -/
def verifyCushionOfJson (j : Json) : Except String VerifiedCushion := do
  let cert ← fromJson? (α := CushionLit) j
  verifyCushion cert

/-- Parse a JSON string and `verifyCushion` it. -/
def verifyCushionJson (s : String) : Except String VerifiedCushion := do
  let j ← Json.parse s
  verifyCushionOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.MaritimeCushion

open Englib.Run Englib.Cert

/-- Checks `hover-cushion` certificates. -/
def checkCushion : KindCheck := .json fun j => do
  let V ← verifyCushionOfJson j
  pure ("pressure-ok",
    s!"  ({showShort (Submersible.cushionQ V.W V.A)} Pa; ",
    ["static lift: the air escaping under the skirt needs flow, which is another check",
      "the whole weight on the cushion"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "hover-cushion", check := checkCushion }]

end Englib.Cert.Kinds.MaritimeCushion
