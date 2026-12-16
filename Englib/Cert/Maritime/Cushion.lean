/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Maritime.Submersible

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

* `Cert.VerifiedCushion.pressure_le`: **the cushion carries the weight within the pressure**.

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
def CushionCheck (W A p : ℚ) : Prop :=
  0 ≤ W ∧ 0 < A ∧ Submersible.cushion W A ≤ p

instance (W A p : ℚ) : Decidable (CushionCheck W A p) := by
  unfold CushionCheck; infer_instance

/-- A verified `hover-cushion` certificate. -/
structure VerifiedCushion where
  /-- Weight carried (N). -/
  W : ℚ
  /-- Cushion area (m²). -/
  A : ℚ
  /-- Largest pressure the fans give (Pa). -/
  p : ℚ
  /-- **Proof** of the check. -/
  ok : CushionCheck W A p

/-- **The cushion carries the weight within the pressure**, with this area and any larger one. -/
theorem VerifiedCushion.pressure_le (V : VerifiedCushion) {A' : ℚ} (h : V.A ≤ A') :
    Submersible.cushion V.W A' ≤ V.p :=
  (Submersible.cushion_anti V.ok.1 V.ok.2.1 h).trans V.ok.2.2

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
    throw s!"cushion: {showShort (Submersible.cushion W A)} Pa needed, more than the \
      {showShort p} Pa claimed. An area of {showShort (W / p)} m² is enough"

/-- Parse a JSON string and `verifyCushion` it. -/
def verifyCushionJson (s : String) : Except String VerifiedCushion := do
  let j ← Json.parse s
  let cert ← fromJson? (α := CushionLit) j
  verifyCushion cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.MaritimeCushion

open Englib.Run Englib.Cert

/-- Checks `hover-cushion` certificates. -/
def checkCushion : KindCheck := .simple fun contents => do
  let V ← verifyCushionJson contents
  pure ("pressure-ok",
    s!"  ({showShort (Submersible.cushion V.W V.A)} Pa; ",
    ["static lift: the air escaping under the skirt needs flow, which is another check",
      "the whole weight on the cushion"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "hover-cushion", check := checkCushion }]

end Englib.Cert.Kinds.MaritimeCushion
