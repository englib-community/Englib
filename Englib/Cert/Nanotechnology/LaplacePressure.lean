/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Nanotechnology.Laplace

/-!
# Laplace pressure certificates (JSON)

A `laplace-pressure` certificate claims that the pressure inside a droplet or bubble exceeds the
outside by at most a value, and so for any larger one (`Englib.Nanotechnology.Laplace`): `2 γ / r`.

```json
{ "kind": "laplace-pressure", "tension": {...}, "radius": {...}, "maxPressure": {...} }
```

Units: N/m, m, Pa.

## Main definitions

* `Cert.LaplacePressureLit`, `Cert.VerifiedLaplacePressure`, `Cert.verifyLaplacePressureJson`.

## Main statements

* `Cert.VerifiedLaplacePressure.within`: **the pressure jump is at most the value claimed**.

## Tags

certificate, JSON, Laplace pressure, nanobubble, surface tension
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure LaplacePressureLit where
  /-- Must be `"laplace-pressure"`. -/
  kind : String
  /-- Surface tension (N/m). -/
  tension : RatLit
  /-- Radius (m). -/
  radius : RatLit
  /-- Largest pressure jump claimed (Pa). -/
  maxPressure : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: tension not negative, positive radius, jump at most the claim. -/
def LaplacePressureCheck (gam r p : ℚ) : Prop :=
  0 ≤ gam ∧ 0 < r ∧ Laplace.pressure gam r ≤ p

instance (gam r p : ℚ) : Decidable (LaplacePressureCheck gam r p) := by
  unfold LaplacePressureCheck; infer_instance

/-- A verified `laplace-pressure` certificate. -/
structure VerifiedLaplacePressure where
  /-- Surface tension (N/m). -/
  gam : ℚ
  /-- Radius (m). -/
  r : ℚ
  /-- Largest pressure jump claimed (Pa). -/
  p : ℚ
  /-- **Proof** of the check. -/
  ok : LaplacePressureCheck gam r p

/-- **The pressure jump is at most the value claimed**, for this radius and any larger. -/
theorem VerifiedLaplacePressure.within (V : VerifiedLaplacePressure) {r' : ℚ} (h : V.r ≤ r') :
    Laplace.pressure V.gam r' ≤ V.p :=
  (Laplace.pressure_anti V.ok.1 V.ok.2.1 h).trans V.ok.2.2

/-- Validate a raw `laplace-pressure` certificate. -/
def verifyLaplacePressure (cert : LaplacePressureLit) : Except String VerifiedLaplacePressure := do
  unless cert.kind = "laplace-pressure" do
    throw s!"kind: expected \"laplace-pressure\", got \"{cert.kind}\""
  checkVector "data" #[cert.tension, cert.radius, cert.maxPressure] 3
  let gam := cert.tension.toRat
  let r := cert.radius.toRat
  let p := cert.maxPressure.toRat
  if hok : LaplacePressureCheck gam r p then
    pure ⟨gam, r, p, hok⟩
  else
    unless decide (0 ≤ gam) do throw "tension: must not be negative"
    unless decide (0 < r) do throw "radius: must be positive"
    throw s!"pressure: {showShort (Laplace.pressure gam r)} Pa, above the {showShort p} Pa claimed"

/-- Parse a JSON string and `verifyLaplacePressure` it. -/
def verifyLaplacePressureJson (s : String) : Except String VerifiedLaplacePressure := do
  let j ← Json.parse s
  let cert ← fromJson? (α := LaplacePressureLit) j
  verifyLaplacePressure cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.NanotechnologyLaplacePressure

open Englib.Run Englib.Cert

/-- Checks `laplace-pressure` certificates. -/
def checkLaplacePressure : KindCheck := .simple fun contents => do
  let V ← verifyLaplacePressureJson contents
  pure ("within",
    s!"  ({showShort (Laplace.pressure V.gam V.r)} Pa; ",
    ["a sphere with a constant surface tension",
      "at a few nanometres the surface tension itself changes with size"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "laplace-pressure", check := checkLaplacePressure }]

end Englib.Cert.Kinds.NanotechnologyLaplacePressure
