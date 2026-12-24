/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.Constants.Defs
public import Englib.Core.Elementary.Trig.Defs

/-!
# Nanoparticle diffusion certificates (JSON)

A `particle-diffusion` certificate claims that a nanoparticle (or a virus, or a protein) diffuses at
least at a given rate in a liquid, and so does any smaller one
(`Englib.EnvironmentalBiotech.NanoDiffusion`, Stokes–Einstein): `D = k_B T / (6 π η r)`. The checker
uses a rational upper bound of `π` and the exact SI value `Constants.boltzmann`.

```json
{ "kind": "particle-diffusion", "temperature": {...}, "viscosity": {...}, "radius": {...},
  "minDiffusivity": {...} }
```

Units: SI (K, Pa·s, m, m²/s).

## Main definitions

* `Cert.ParticleDiffusionLit`, `Cert.VerifiedParticleDiffusion`, `Cert.verifyParticleDiffusionJson`.

## Main statements

* `Cert.VerifiedParticleDiffusion.coeff_ge` (in
  `Englib.Cert.EnvironmentalBiotech.ParticleDiffusion.Meaning`): **the particle diffuses at least at
  the rate
  claimed**, and so does any smaller one.

## Tags

certificate, JSON, Stokes-Einstein, diffusion, nanoparticle
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure ParticleDiffusionLit where
  /-- Must be `"particle-diffusion"`. -/
  kind : String
  /-- Temperature (K). -/
  temperature : RatLit
  /-- Viscosity of the liquid (Pa·s). -/
  viscosity : RatLit
  /-- Radius of the particle (m). -/
  radius : RatLit
  /-- Smallest diffusion coefficient claimed (m²/s). -/
  minDiffusivity : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: positive data and `6 π η r D_min ≤ k_B T`, with `π` bounded above. -/
def ParticleDiffusionCheck (T eta r Dmin : Rat) : Prop :=
  0 < T ∧ 0 < eta ∧ 0 < r ∧ 0 ≤ Dmin ∧
    6 * TrigBounds.piHi * eta * r * Dmin ≤ Constants.boltzmann * T

instance (T eta r Dmin : Rat) : Decidable (ParticleDiffusionCheck T eta r Dmin) := by
  unfold ParticleDiffusionCheck; infer_instance

/-- A verified `particle-diffusion` certificate. -/
structure VerifiedParticleDiffusion where
  /-- Temperature (K). -/
  T : Rat
  /-- Viscosity of the liquid (Pa·s). -/
  eta : Rat
  /-- Radius of the particle (m). -/
  r : Rat
  /-- Smallest diffusion coefficient claimed (m²/s). -/
  Dmin : Rat
  /-- **Proof** of the check. -/
  ok : ParticleDiffusionCheck T eta r Dmin

/-- Validate a raw `particle-diffusion` certificate. -/
def verifyParticleDiffusion (cert : ParticleDiffusionLit) :
    Except String VerifiedParticleDiffusion := do
  unless cert.kind = "particle-diffusion" do
    throw s!"kind: expected \"particle-diffusion\", got \"{cert.kind}\""
  checkVector "data" #[cert.temperature, cert.viscosity, cert.radius, cert.minDiffusivity] 4
  let T := cert.temperature.toRat
  let eta := cert.viscosity.toRat
  let r := cert.radius.toRat
  let Dmin := cert.minDiffusivity.toRat
  if hok : ParticleDiffusionCheck T eta r Dmin then
    pure ⟨T, eta, r, Dmin, hok⟩
  else
    unless decide (0 < T ∧ 0 < eta ∧ 0 < r) do
      throw "temperature, viscosity, radius: must be positive"
    unless decide (0 ≤ Dmin) do throw "minDiffusivity: must not be negative"
    throw s!"diffusion: at most \
      {showShort (Constants.boltzmann * T / (6 * TrigBounds.piLo * eta * r))} m²/s, below the \
      {showShort Dmin} claimed"

/-- `verifyParticleDiffusion` of a certificate's JSON value. -/
def verifyParticleDiffusionOfJson (j : Json) : Except String VerifiedParticleDiffusion := do
  let cert ← fromJson? (α := ParticleDiffusionLit) j
  verifyParticleDiffusion cert

/-- Parse a JSON string and `verifyParticleDiffusion` it. -/
def verifyParticleDiffusionJson (s : String) : Except String VerifiedParticleDiffusion := do
  let j ← Json.parse s
  verifyParticleDiffusionOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.EnvironmentalBiotechParticleDiffusion

open Englib.Run Englib.Cert

/-- Checks `particle-diffusion` certificates. -/
def checkParticleDiffusion : KindCheck := .json fun j => do
  let V ← verifyParticleDiffusionOfJson j
  pure ("diffusion-ok",
    s!"  (about {showShort (Constants.boltzmann * V.T / (6 * TrigBounds.piHi * V.eta * V.r))} \
      m²/s; ",
    ["a sphere much larger than the liquid molecules, in a dilute suspension",
      "the hydrodynamic radius, including any coating or shell of water"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "particle-diffusion", check := checkParticleDiffusion }]

end Englib.Cert.Kinds.EnvironmentalBiotechParticleDiffusion
