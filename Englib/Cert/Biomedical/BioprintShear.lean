/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.Elementary.Trig.Defs

/-!
# Bioprinting nozzle shear certificates (JSON)

A `bioprint-shear` certificate claims that cells pushed through a printing nozzle feel at most a
wall shear stress (`Englib.Biomedical.Bioprinting`): for a Newtonian ink in a round nozzle, `τ = 4 μ
Q / (π r³)`, bounded here with an exact lower bound on π.

```json
{ "kind": "bioprint-shear", "viscosity": {...}, "flow": {...}, "radius": {...}, "maxShear": {...}
  }
```

Units: Pa·s, m³/s, m, Pa.

## Main definitions

* `Cert.BioprintShearLit`, `Cert.VerifiedBioprintShear`, `Cert.verifyBioprintShearJson`.

## Main statements

* `Cert.VerifiedBioprintShear.shear_le` (in `Englib.Cert.Biomedical.BioprintShear.Meaning`): **the
  cells feel at most the shear claimed**.

## Tags

certificate, JSON, bioprinting, wall shear, nozzle
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure BioprintShearLit where
  /-- Must be `"bioprint-shear"`. -/
  kind : String
  /-- Viscosity of the ink (Pa·s). -/
  viscosity : RatLit
  /-- Flow (m³/s). -/
  flow : RatLit
  /-- Nozzle radius (m). -/
  radius : RatLit
  /-- Largest wall shear claimed (Pa). -/
  maxShear : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: physical data and the shear (with π bounded from below) at most the claim. -/
def BioprintShearCheck (mu Q r tmax : Rat) : Prop :=
  0 ≤ mu ∧ 0 ≤ Q ∧ 0 < r ∧ 4 * mu * Q / (TrigBounds.piLo * r ^ 3) ≤ tmax

instance (mu Q r tmax : Rat) : Decidable (BioprintShearCheck mu Q r tmax) := by
  unfold BioprintShearCheck; infer_instance

/-- A verified `bioprint-shear` certificate. -/
structure VerifiedBioprintShear where
  /-- Viscosity of the ink (Pa·s). -/
  mu : Rat
  /-- Flow (m³/s). -/
  Q : Rat
  /-- Nozzle radius (m). -/
  r : Rat
  /-- Largest wall shear claimed (Pa). -/
  tmax : Rat
  /-- **Proof** of the check. -/
  ok : BioprintShearCheck mu Q r tmax

/-- Validate a raw `bioprint-shear` certificate. -/
def verifyBioprintShear (cert : BioprintShearLit) : Except String VerifiedBioprintShear := do
  unless cert.kind = "bioprint-shear" do
    throw s!"kind: expected \"bioprint-shear\", got \"{cert.kind}\""
  checkVector "data" #[cert.viscosity, cert.flow, cert.radius, cert.maxShear] 4
  let mu := cert.viscosity.toRat
  let Q := cert.flow.toRat
  let r := cert.radius.toRat
  let tmax := cert.maxShear.toRat
  if hok : BioprintShearCheck mu Q r tmax then
    pure ⟨mu, Q, r, tmax, hok⟩
  else
    unless decide (0 ≤ mu ∧ 0 ≤ Q) do throw "viscosity, flow: must not be negative"
    unless decide (0 < r) do throw "radius: must be positive"
    throw s!"shear: about {showShort (4 * mu * Q / (TrigBounds.piLo * r ^ 3))} Pa, above the \
      {showShort tmax} Pa claimed. Half the flow halves it"

/-- `verifyBioprintShear` of a certificate's JSON value. -/
def verifyBioprintShearOfJson (j : Json) : Except String VerifiedBioprintShear := do
  let cert ← fromJson? (α := BioprintShearLit) j
  verifyBioprintShear cert

/-- Parse a JSON string and `verifyBioprintShear` it. -/
def verifyBioprintShearJson (s : String) : Except String VerifiedBioprintShear := do
  let j ← Json.parse s
  verifyBioprintShearOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.BiomedicalBioprintShear

open Englib.Run Englib.Cert

/-- Checks `bioprint-shear` certificates. -/
def checkBioprintShear : KindCheck := .json fun j => do
  let V ← verifyBioprintShearOfJson j
  pure ("shear-ok",
    s!"  (shear ≤ {showShort (4 * V.mu * V.Q / (TrigBounds.piLo * V.r ^ 3))} Pa; ",
    ["a Newtonian ink in a long round nozzle: most bioinks thin with shear and lower it",
      "the shear cells survive comes from tests on these cells, not from this check"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "bioprint-shear", check := checkBioprintShear }]

end Englib.Cert.Kinds.BiomedicalBioprintShear
