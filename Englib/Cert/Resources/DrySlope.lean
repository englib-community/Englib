/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Resources.Geomechanics.Slope

/-!
# Dry infinite slope certificates (JSON)

A `dry-slope` certificate claims that a long dry slope of cohesionless material stands, with a
safety factor of at least 1 (`Englib.Resources.Geomechanics.Slope`): exactly when its gradient is at
most the friction coefficient `tan φ`, whatever the depth.

```json
{ "kind": "dry-slope", "unitWeight": {...}, "depth": {...}, "friction": {...}, "gradient": {...} }
```

Units: kN/m³, m; gradient and friction have none.

## Main definitions

* `Cert.DrySlopeLit`, `Cert.VerifiedDrySlope`, `Cert.verifyDrySlopeJson`.

## Main statements

* `Cert.VerifiedDrySlope.stands`: **the slope stands**.

## Tags

certificate, JSON, slope stability, infinite slope, friction angle
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure DrySlopeLit where
  /-- Must be `"dry-slope"`. -/
  kind : String
  /-- Unit weight (kN/m³). -/
  unitWeight : RatLit
  /-- Depth of the slip plane (m). -/
  depth : RatLit
  /-- Friction coefficient tan φ. -/
  friction : RatLit
  /-- Gradient tan β. -/
  gradient : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: positive weight, depth and gradient, and the gradient at most the friction. -/
def DrySlopeCheck (gam z mu s : ℚ) : Prop :=
  0 < gam * z ∧ 0 < s ∧ s ≤ mu

instance (gam z mu s : ℚ) : Decidable (DrySlopeCheck gam z mu s) := by
  unfold DrySlopeCheck; infer_instance

/-- A verified `dry-slope` certificate. -/
structure VerifiedDrySlope where
  /-- Unit weight (kN/m³). -/
  gam : ℚ
  /-- Depth of the slip plane (m). -/
  z : ℚ
  /-- Friction coefficient tan φ. -/
  mu : ℚ
  /-- Gradient tan β. -/
  s : ℚ
  /-- **Proof** of the check. -/
  ok : DrySlopeCheck gam z mu s

/-- **The slope stands**: its safety factor is at least 1. -/
theorem VerifiedDrySlope.stands (V : VerifiedDrySlope) : 1 ≤ Slope.safety 0 V.gam V.z V.mu V.s :=
  (Slope.stable_iff V.ok.1 V.ok.2.1).2 V.ok.2.2

/-- Validate a raw `dry-slope` certificate. -/
def verifyDrySlope (cert : DrySlopeLit) : Except String VerifiedDrySlope := do
  unless cert.kind = "dry-slope" do
    throw s!"kind: expected \"dry-slope\", got \"{cert.kind}\""
  checkVector "data" #[cert.unitWeight, cert.depth, cert.friction, cert.gradient] 4
  let gam := cert.unitWeight.toRat
  let z := cert.depth.toRat
  let mu := cert.friction.toRat
  let s := cert.gradient.toRat
  if hok : DrySlopeCheck gam z mu s then
    pure ⟨gam, z, mu, s, hok⟩
  else
    unless decide (0 < gam * z) do throw "unitWeight, depth: must be positive"
    unless decide (0 < s) do throw "gradient: must be positive"
    throw s!"slope: gradient {showShort s} steeper than the friction {showShort mu}: safety factor \
      {showShort (mu / s)}, below 1"

/-- Parse a JSON string and `verifyDrySlope` it. -/
def verifyDrySlopeJson (s : String) : Except String VerifiedDrySlope := do
  let j ← Json.parse s
  let cert ← fromJson? (α := DrySlopeLit) j
  verifyDrySlope cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ResourcesDrySlope

open Englib.Run Englib.Cert

/-- Checks `dry-slope` certificates. -/
def checkDrySlope : KindCheck := .simple fun contents => do
  let V ← verifyDrySlopeJson contents
  pure ("stands",
    s!"  (safety {showShort (V.mu / V.s)}; ",
    ["dry, cohesionless and long: water in the slope lowers the safety factor",
      "a factor of 1 is a limit: the margin required comes from the code or method used"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "dry-slope", check := checkDrySlope }]

end Englib.Cert.Kinds.ResourcesDrySlope
