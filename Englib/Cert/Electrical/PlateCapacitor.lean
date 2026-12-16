/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Electrical.Electromagnetics

/-!
# Plate capacitor certificates (JSON)

A `plate-capacitor` certificate claims that two parallel plates hold at least a capacitance
(`Englib.Electrical.Electromagnetics`): `C = ε A / d`, and half the gap doubles it.

```json
{ "kind": "plate-capacitor", "permittivity": {...}, "area": {...}, "gap": {...}, "minCapacitance":
  {...} }
```

Units: F/m, m², m, F.

## Main definitions

* `Cert.PlateCapacitorLit`, `Cert.VerifiedPlateCapacitor`, `Cert.verifyPlateCapacitorJson`.

## Main statements

* `Cert.VerifiedPlateCapacitor.holds`: **the plates hold at least the capacitance claimed**.

## Tags

certificate, JSON, capacitor, capacitance, permittivity
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure PlateCapacitorLit where
  /-- Must be `"plate-capacitor"`. -/
  kind : String
  /-- Permittivity of the dielectric (F/m). -/
  permittivity : RatLit
  /-- Plate area (m²). -/
  area : RatLit
  /-- Gap (m). -/
  gap : RatLit
  /-- Smallest capacitance claimed (F). -/
  minCapacitance : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: a positive gap and the capacitance at least the claim. -/
def PlateCapacitorCheck (eps A d C : ℚ) : Prop :=
  0 < d ∧ C ≤ Electromagnetics.plate eps A d

instance (eps A d C : ℚ) : Decidable (PlateCapacitorCheck eps A d C) := by
  unfold PlateCapacitorCheck; infer_instance

/-- A verified `plate-capacitor` certificate. -/
structure VerifiedPlateCapacitor where
  /-- Permittivity of the dielectric (F/m). -/
  eps : ℚ
  /-- Plate area (m²). -/
  A : ℚ
  /-- Gap (m). -/
  d : ℚ
  /-- Smallest capacitance claimed (F). -/
  C : ℚ
  /-- **Proof** of the check. -/
  ok : PlateCapacitorCheck eps A d C

/-- **The plates hold at least the capacitance claimed**; half the gap doubles it. -/
theorem VerifiedPlateCapacitor.holds (V : VerifiedPlateCapacitor) :
    V.C ≤ Electromagnetics.plate V.eps V.A V.d ∧
      Electromagnetics.plate V.eps V.A (V.d / 2) = 2 * Electromagnetics.plate V.eps V.A V.d :=
  ⟨V.ok.2, Electromagnetics.plate_gap _ _ _⟩

/-- Validate a raw `plate-capacitor` certificate. -/
def verifyPlateCapacitor (cert : PlateCapacitorLit) : Except String VerifiedPlateCapacitor := do
  unless cert.kind = "plate-capacitor" do
    throw s!"kind: expected \"plate-capacitor\", got \"{cert.kind}\""
  checkVector "data" #[cert.permittivity, cert.area, cert.gap, cert.minCapacitance] 4
  let eps := cert.permittivity.toRat
  let A := cert.area.toRat
  let d := cert.gap.toRat
  let C := cert.minCapacitance.toRat
  if hok : PlateCapacitorCheck eps A d C then
    pure ⟨eps, A, d, C, hok⟩
  else
    unless decide (0 < d) do throw "gap: must be positive"
    let got := Electromagnetics.plate eps A d
    throw s!"capacitance: {showShort got} F, less than the {showShort C} F \
      claimed{beyondText got C}"

/-- Parse a JSON string and `verifyPlateCapacitor` it. -/
def verifyPlateCapacitorJson (s : String) : Except String VerifiedPlateCapacitor := do
  let j ← Json.parse s
  let cert ← fromJson? (α := PlateCapacitorLit) j
  verifyPlateCapacitor cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ElectricalPlateCapacitor

open Englib.Run Englib.Cert

/-- Checks `plate-capacitor` certificates. -/
def checkPlateCapacitor : KindCheck := .simple fun contents => do
  let V ← verifyPlateCapacitorJson contents
  pure ("capacitance-ok",
    s!"  ({showShort (Electromagnetics.plate V.eps V.A V.d)} F; ",
    ["plates large against the gap: fringing fields add capacitance",
      "the permittivity at the working frequency and temperature"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "plate-capacitor", check := checkPlateCapacitor }]

end Englib.Cert.Kinds.ElectricalPlateCapacitor
