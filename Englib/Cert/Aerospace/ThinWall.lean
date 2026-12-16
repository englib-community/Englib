/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Aerospace.ThinWall

/-!
# Torsion box certificates (JSON)

A `torsion-box` certificate claims that the shear stress in a closed thin-walled section (a wing
box, a tube) under a torque stays within an allowed stress.

```json
{ "kind": "torsion-box", "torque": {}, "area": {}, "thickness": {}, "allowable": {} }
```

Units: N·m, m² (area enclosed by the wall), m, Pa. The allowed stress comes from the material data
and the rules followed.

## Main definitions

* `Cert.TorsionBoxLit`, `Cert.VerifiedTorsionBox`, `Cert.verifyTorsionBoxJson`.

## Main statements

* `Cert.VerifiedTorsionBox.within`: **the stress `T / (2 A t)` is at most the allowed one**.
* `Cert.VerifiedTorsionBox.torque_le`: the torque is at most `2 A t τa`.

## Tags

certificate, JSON, torsion, thin-walled section, Bredt
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure TorsionBoxLit where
  /-- Must be `"torsion-box"`. -/
  kind : String
  /-- Torque (N·m). -/
  torque : RatLit
  /-- Enclosed area (m²). -/
  area : RatLit
  /-- Wall thickness (m). -/
  thickness : RatLit
  /-- Allowed shear stress (Pa). -/
  allowable : RatLit
  deriving FromJson, ToJson, Repr

/-- A verified torsion box certificate. -/
structure VerifiedTorsionBox where
  /-- Torque. -/
  T : ℚ
  /-- Enclosed area. -/
  A : ℚ
  /-- Thickness. -/
  t : ℚ
  /-- Allowed stress. -/
  τa : ℚ
  /-- **Proof** of the check. -/
  ok : 0 < A ∧ 0 < t ∧ ThinWall.shearStress T A t ≤ τa

/-- **The shear stress is at most the allowed one.** -/
theorem VerifiedTorsionBox.within (V : VerifiedTorsionBox) :
    ThinWall.shearStress V.T V.A V.t ≤ V.τa :=
  V.ok.2.2

/-- The torque is at most `2 A t τa`. -/
theorem VerifiedTorsionBox.torque_le (V : VerifiedTorsionBox) : V.T ≤ 2 * V.A * V.t * V.τa :=
  (ThinWall.stress_le_iff V.ok.1 V.ok.2.1).1 V.ok.2.2

/-- Pascals in one megapascal. -/
def pascalsPerMPa : ℚ := 1000000

/-- The shear stress in MPa as a function of torque, enclosed area and wall thickness, and those
inputs by name, for advice (`adviseOk`, `adviseFail`). -/
def torsionModel (T A t : ℚ) : (Array ℚ → ℚ) × Array (String × ℚ) :=
  (fun xs => ThinWall.shearStress (xs.getD 0 0) (xs.getD 1 0) (xs.getD 2 0) / pascalsPerMPa,
    #[("torque", T), ("enclosed area", A), ("wall thickness", t)])

/-- Validate a raw `torsion-box` certificate. -/
def verifyTorsionBox (c : TorsionBoxLit) : Except String VerifiedTorsionBox := do
  unless c.kind = "torsion-box" do throw s!"kind: expected \"torsion-box\", got \"{c.kind}\""
  checkVector "data" #[c.torque, c.area, c.thickness, c.allowable] 4
  let T := c.torque.toRat
  let A := c.area.toRat
  let t := c.thickness.toRat
  let τa := c.allowable.toRat
  if h : 0 < A ∧ 0 < t ∧ ThinWall.shearStress T A t ≤ τa then pure ⟨T, A, t, τa, h⟩
  else
    unless decide (0 < A ∧ 0 < t) do throw "area, thickness: must be positive"
    let (f, xs) := torsionModel T A t
    let τ := ThinWall.shearStress T A t / pascalsPerMPa
    throw s!"the shear stress is {showDecUp τ 2} MPa, more than the \
      {showDec (τa / pascalsPerMPa) 2} MPa allowed{beyondText τ (τa / pascalsPerMPa)}.\
      {adviseFail f xs (τa / pascalsPerMPa) true}"

/-- Parse a JSON string and `verifyTorsionBox` it. -/
def verifyTorsionBoxJson (s : String) : Except String VerifiedTorsionBox := do
  let j ← Json.parse s
  let c ← fromJson? (α := TorsionBoxLit) j
  verifyTorsionBox c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.AerospaceThinWall

open Englib.Run Englib.Cert

/-- Checks `torsion-box` certificates. -/
def checkTorsionBox : KindCheck := .simple fun contents => do
  let V ← verifyTorsionBoxJson contents
  pure ("within-allowable",
    s!"  (wall {showShort V.t} m; {(fun (f, xs) => adviseOk f xs (V.τa / pascalsPerMPa) true
      "shear stress in MPa") (torsionModel V.T V.A V.t)}; ",
    ["allowed shear stress of the material", "torque from the load cases"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "torsion-box", check := checkTorsionBox }]

end Englib.Cert.Kinds.AerospaceThinWall
