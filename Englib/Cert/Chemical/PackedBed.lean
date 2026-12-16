/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Chemical.PackedBed

/-!
# Packed bed pressure drop certificates (JSON)

A `packed-bed` certificate claims that a fluid crossing a bed of particles (a catalyst bed, a
filter, an adsorber) loses at most a given pressure, by Ergun's equation
(`Englib.Chemical.PackedBed`, constants 150 and 1.75):

```json
{ "kind": "packed-bed", "viscosity": {...}, "density": {...}, "voidFraction": {...},
  "particleDiameter": {...}, "speed": {...}, "length": {...}, "maxPressureDrop": {...} }
```

Units: Pa·s, kg/m³, no unit, m, m/s (superficial: flow over the whole cross-section), m, Pa.

## Main definitions

* `Cert.PackedBedLit`, `Cert.VerifiedPackedBed`, `Cert.verifyPackedBedJson`.

## Main statements

* `Cert.VerifiedPackedBed.drop_le`: **the pressure drop is at most the one claimed**, at the
  speed given and at every lower one.

## Tags

certificate, JSON, Ergun, packed bed, pressure drop
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure PackedBedLit where
  /-- Must be `"packed-bed"`. -/
  kind : String
  /-- Viscosity of the fluid (Pa·s). -/
  viscosity : RatLit
  /-- Density of the fluid (kg/m³). -/
  density : RatLit
  /-- Void fraction of the bed. -/
  voidFraction : RatLit
  /-- Particle diameter (m). -/
  particleDiameter : RatLit
  /-- Superficial speed (m/s), the highest of the operation. -/
  speed : RatLit
  /-- Bed length along the flow (m). -/
  length : RatLit
  /-- Largest pressure drop claimed (Pa). -/
  maxPressureDrop : RatLit
  deriving FromJson, ToJson, Repr

/-- The pressure drop across the bed with Ergun's constants (Pa). -/
def bedDrop (μ ρ ε d v L : ℚ) : ℚ :=
  L * PackedBed.gradient PackedBed.ergunA PackedBed.ergunB μ ρ ε d v

/-- The check: physical data and the pressure drop at most the claim. -/
def PackedBedCheck (μ ρ ε d v L Δp : ℚ) : Prop :=
  0 ≤ μ ∧ 0 ≤ ρ ∧ 0 < ε ∧ ε ≤ 1 ∧ 0 < d ∧ 0 ≤ v ∧ 0 ≤ L ∧ bedDrop μ ρ ε d v L ≤ Δp

instance (μ ρ ε d v L Δp : ℚ) : Decidable (PackedBedCheck μ ρ ε d v L Δp) := by
  unfold PackedBedCheck; infer_instance

/-- A verified `packed-bed` certificate. -/
structure VerifiedPackedBed where
  /-- Viscosity (Pa·s). -/
  μ : ℚ
  /-- Density (kg/m³). -/
  ρ : ℚ
  /-- Void fraction. -/
  ε : ℚ
  /-- Particle diameter (m). -/
  d : ℚ
  /-- Superficial speed (m/s). -/
  v : ℚ
  /-- Bed length (m). -/
  L : ℚ
  /-- Pressure drop claimed (Pa). -/
  Δp : ℚ
  /-- **Proof** of the check. -/
  ok : PackedBedCheck μ ρ ε d v L Δp

/-- **The pressure drop is at most the one claimed**, at every superficial speed from 0 to the
one given (Ergun's equation). -/
theorem VerifiedPackedBed.drop_le (V : VerifiedPackedBed) {w : ℚ} (h0 : 0 ≤ w) (hw : w ≤ V.v) :
    V.L * PackedBed.gradient PackedBed.ergunA PackedBed.ergunB V.μ V.ρ V.ε V.d w ≤ V.Δp := by
  obtain ⟨hμ, hρ, hε, hε1, hd, -, hL, h⟩ := V.ok
  refine le_trans (mul_le_mul_of_nonneg_left ?_ hL) h
  exact PackedBed.gradient_mono (by norm_num [PackedBed.ergunA])
    (by norm_num [PackedBed.ergunB]) hμ hρ hε hε1 hd h0 hw

/-- Validate a raw `packed-bed` certificate. -/
def verifyPackedBed (c : PackedBedLit) : Except String VerifiedPackedBed := do
  unless c.kind = "packed-bed" do
    throw s!"kind: expected \"packed-bed\", got \"{c.kind}\""
  checkVector "data" #[c.viscosity, c.density, c.voidFraction, c.particleDiameter, c.speed,
    c.length, c.maxPressureDrop] 7
  let μ := c.viscosity.toRat
  let ρ := c.density.toRat
  let ε := c.voidFraction.toRat
  let d := c.particleDiameter.toRat
  let v := c.speed.toRat
  let L := c.length.toRat
  let Δp := c.maxPressureDrop.toRat
  if h : PackedBedCheck μ ρ ε d v L Δp then
    pure ⟨μ, ρ, ε, d, v, L, Δp, h⟩
  else
    unless decide (0 ≤ μ ∧ 0 ≤ ρ ∧ 0 ≤ v ∧ 0 ≤ L) do
      throw "viscosity, density, speed, length: must not be negative"
    unless decide (0 < ε ∧ ε ≤ 1) do throw "voidFraction: must be above 0 and at most 1"
    unless decide (0 < d) do throw "particleDiameter: must be positive"
    let drop := bedDrop μ ρ ε d v L
    throw s!"pressure drop: the bed loses {showShort drop} Pa, more than the {showShort Δp} Pa \
      claimed{beyondText drop Δp}. Larger particles, a shorter bed or a slower flow (a wider \
      vessel) lower it"

/-- Parse a JSON string and `verifyPackedBed` it. -/
def verifyPackedBedJson (s : String) : Except String VerifiedPackedBed := do
  let j ← Json.parse s
  let c ← fromJson? (α := PackedBedLit) j
  verifyPackedBed c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ChemicalPackedBed

open Englib.Run Englib.Cert

/-- Checks `packed-bed` certificates. -/
def checkPackedBed : KindCheck := .simple fun contents => do
  let V ← verifyPackedBedJson contents
  pure ("drop-ok",
    s!"  ({showShort (bedDrop V.μ V.ρ V.ε V.d V.v V.L)} Pa, {showShort V.Δp} Pa allowed; ",
    ["Ergun's equation (empirical, constants 150 and 1.75), particles of one size",
      "the void fraction measured for the bed as packed"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "packed-bed", check := checkPackedBed }]

end Englib.Cert.Kinds.ChemicalPackedBed
