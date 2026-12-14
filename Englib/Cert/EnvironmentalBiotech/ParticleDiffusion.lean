/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.EnvironmentalBiotech.NanoDiffusion
public import Englib.Core.Elementary.Trig

/-!
# Nanoparticle diffusion certificates (JSON)

A `particle-diffusion` certificate claims that a nanoparticle (or a virus, or a protein) diffuses at
least at a given rate in a liquid, and so does any smaller one
(`Englib.EnvironmentalBiotech.NanoDiffusion`, Stokes–Einstein): `D = k_B T / (6 π η r)`. The checker
uses a rational upper bound of `π`; the Boltzmann constant is an input, with its source.

```json
{ "kind": "particle-diffusion", "boltzmann": {...}, "temperature": {...}, "viscosity": {...},
  "radius": {...}, "minDiffusivity": {...} }
```

Units: SI (J/K, K, Pa·s, m, m²/s).

## Main definitions

* `Cert.ParticleDiffusionLit`, `Cert.VerifiedParticleDiffusion`, `Cert.verifyParticleDiffusionJson`.

## Main statements

* `Cert.VerifiedParticleDiffusion.coeff_ge`: **the particle diffuses at least at the rate
  claimed**, and so does any smaller one.

## Tags

certificate, JSON, Stokes-Einstein, diffusion, nanoparticle
-/

@[expose] public section

open Lean

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure ParticleDiffusionLit where
  /-- Must be `"particle-diffusion"`. -/
  kind : String
  /-- Boltzmann constant (J/K). -/
  boltzmann : RatLit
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
def ParticleDiffusionCheck (kB T eta r Dmin : ℚ) : Prop :=
  0 < kB ∧ 0 < T ∧ 0 < eta ∧ 0 < r ∧ 0 ≤ Dmin ∧ 6 * TrigBounds.piHi * eta * r * Dmin ≤ kB * T

instance (kB T eta r Dmin : ℚ) : Decidable (ParticleDiffusionCheck kB T eta r Dmin) := by
  unfold ParticleDiffusionCheck; infer_instance

/-- A verified `particle-diffusion` certificate. -/
structure VerifiedParticleDiffusion where
  /-- Boltzmann constant (J/K). -/
  kB : ℚ
  /-- Temperature (K). -/
  T : ℚ
  /-- Viscosity of the liquid (Pa·s). -/
  eta : ℚ
  /-- Radius of the particle (m). -/
  r : ℚ
  /-- Smallest diffusion coefficient claimed (m²/s). -/
  Dmin : ℚ
  /-- **Proof** of the check. -/
  ok : ParticleDiffusionCheck kB T eta r Dmin

/-- **The particle diffuses at least at the rate claimed**, and so does any smaller one. -/
theorem VerifiedParticleDiffusion.coeff_ge (V : VerifiedParticleDiffusion) {s : ℝ} (hs : 0 < s)
    (h : s ≤ V.r) : (V.Dmin : ℝ) ≤ NanoDiffusion.coeff V.kB V.T V.eta s := by
  obtain ⟨hk, hT, he, hr, hD, hc⟩ := V.ok
  have hk' : (0 : ℝ) < V.kB := by exact_mod_cast hk
  have hT' : (0 : ℝ) < V.T := by exact_mod_cast hT
  have he' : (0 : ℝ) < V.eta := by exact_mod_cast he
  have hD' : (0 : ℝ) ≤ V.Dmin := by exact_mod_cast hD
  have hc' : 6 * (TrigBounds.piHi : ℝ) * V.eta * V.r * V.Dmin ≤ V.kB * V.T := by exact_mod_cast hc
  have hpi := TrigBounds.lt_piHi
  unfold NanoDiffusion.coeff
  rw [le_div_iff₀ (by positivity)]
  have hp0 := Real.pi_pos
  have a1 : Real.pi * s ≤ (TrigBounds.piHi : ℝ) * V.r :=
    mul_le_mul hpi.le h hs.le (by linarith)
  have a2 := mul_le_mul_of_nonneg_left a1 (by positivity : (0 : ℝ) ≤ 6 * V.eta * V.Dmin)
  nlinarith

/-- Validate a raw `particle-diffusion` certificate. -/
def verifyParticleDiffusion (cert : ParticleDiffusionLit) :
    Except String VerifiedParticleDiffusion := do
  unless cert.kind = "particle-diffusion" do
    throw s!"kind: expected \"particle-diffusion\", got \"{cert.kind}\""
  checkVector "data" #[cert.boltzmann, cert.temperature, cert.viscosity, cert.radius,
    cert.minDiffusivity] 5
  let kB := cert.boltzmann.toRat
  let T := cert.temperature.toRat
  let eta := cert.viscosity.toRat
  let r := cert.radius.toRat
  let Dmin := cert.minDiffusivity.toRat
  if hok : ParticleDiffusionCheck kB T eta r Dmin then
    pure ⟨kB, T, eta, r, Dmin, hok⟩
  else
    unless decide (0 < kB ∧ 0 < T ∧ 0 < eta ∧ 0 < r) do
      throw "boltzmann, temperature, viscosity, radius: must be positive"
    unless decide (0 ≤ Dmin) do throw "minDiffusivity: must not be negative"
    throw s!"diffusion: at most {showShort (kB * T / (6 * TrigBounds.piLo * eta * r))} m²/s, below \
      the {showShort Dmin} claimed"

/-- Parse a JSON string and `verifyParticleDiffusion` it. -/
def verifyParticleDiffusionJson (s : String) : Except String VerifiedParticleDiffusion := do
  let j ← Json.parse s
  let cert ← fromJson? (α := ParticleDiffusionLit) j
  verifyParticleDiffusion cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.EnvironmentalBiotechParticleDiffusion

open Lean Englib.Cert

/-- Checks `particle-diffusion` certificates. -/
def checkParticleDiffusion : KindCheck := .simple fun contents => do
  let V ← verifyParticleDiffusionJson contents
  pure ("diffusion-ok",
    s!"  (about {showShort (V.kB * V.T / (6 * TrigBounds.piHi * V.eta * V.r))} m²/s; ",
    ["a sphere much larger than the liquid molecules, in a dilute suspension",
      "the hydrodynamic radius, including any coating or shell of water"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "particle-diffusion", check := checkParticleDiffusion }]

end Englib.Cert.Kinds.EnvironmentalBiotechParticleDiffusion
