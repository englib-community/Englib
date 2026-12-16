/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.EnvironmentalBiotech.Chemostat

/-!
# Chemostat biomass certificates (JSON)

A `chemostat-biomass` certificate claims that a continuous culture (a chemostat, an activated sludge
tank without recycle) keeps at least a given biomass at steady state instead of washing out
(`Englib.EnvironmentalBiotech.Chemostat`, Monod kinetics): the substrate settles at `S* = K_s D /
(μ_max − D)` and the biomass at `X* = Y (S_in − S*)`.

```json
{ "kind": "chemostat-biomass", "muMax": {...}, "halfSaturation": {...}, "yield": {...},
  "dilution": {...}, "feed": {...}, "minBiomass": {...} }
```

Units: 1/h for `μ_max` and `D`; one concentration unit for `K_s`, `S_in` and the biomass.

## Main definitions

* `Cert.ChemostatBiomassLit`, `Cert.VerifiedChemostatBiomass`, `Cert.verifyChemostatBiomassJson`.

## Main statements

* `Cert.VerifiedChemostatBiomass.steady`: **the culture has a steady state with at least the
  biomass claimed**.

## Tags

certificate, JSON, chemostat, washout, Monod, continuous culture
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure ChemostatBiomassLit where
  /-- Must be `"chemostat-biomass"`. -/
  kind : String
  /-- Maximum specific growth rate. -/
  muMax : RatLit
  /-- Half-saturation constant. -/
  halfSaturation : RatLit
  /-- Yield (biomass per substrate). -/
  yield : RatLit
  /-- Dilution rate (flow / volume). -/
  dilution : RatLit
  /-- Substrate in the feed. -/
  feed : RatLit
  /-- Smallest steady biomass claimed. -/
  minBiomass : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: physical data, `D < μ_max`, and `X* ≥` the claim. -/
def ChemostatBiomassCheck (mu Ks Y D Sin X : ℚ) : Prop :=
  0 < Ks ∧ 0 ≤ D ∧ D < mu ∧ 0 < Y ∧ X ≤ (Chemostat.mk mu Ks Y D Sin).xStar

instance (mu Ks Y D Sin X : ℚ) : Decidable (ChemostatBiomassCheck mu Ks Y D Sin X) := by
  unfold ChemostatBiomassCheck; infer_instance

/-- A verified `chemostat-biomass` certificate. -/
structure VerifiedChemostatBiomass where
  /-- Maximum specific growth rate. -/
  mu : ℚ
  /-- Half-saturation constant. -/
  Ks : ℚ
  /-- Yield (biomass per substrate). -/
  Y : ℚ
  /-- Dilution rate (flow / volume). -/
  D : ℚ
  /-- Substrate in the feed. -/
  Sin : ℚ
  /-- Smallest steady biomass claimed. -/
  X : ℚ
  /-- **Proof** of the check. -/
  ok : ChemostatBiomassCheck mu Ks Y D Sin X

/-- **The culture has a steady state with at least the biomass claimed.** -/
theorem VerifiedChemostatBiomass.steady (V : VerifiedChemostatBiomass) :
    let c : Chemostat ℚ := ⟨V.mu, V.Ks, V.Y, V.D, V.Sin⟩
    c.dS c.sStar c.xStar = 0 ∧ c.dX c.sStar c.xStar = 0 ∧ V.X ≤ c.xStar := by
  obtain ⟨hK, hD, hDm, hY, hX⟩ := V.ok
  exact ⟨(Chemostat.star_steady (c := ⟨V.mu, V.Ks, V.Y, V.D, V.Sin⟩) hK hD hDm hY.ne').1,
    (Chemostat.star_steady (c := ⟨V.mu, V.Ks, V.Y, V.D, V.Sin⟩) hK hD hDm hY.ne').2, hX⟩

/-- Validate a raw `chemostat-biomass` certificate. -/
def verifyChemostatBiomass (cert : ChemostatBiomassLit) :
    Except String VerifiedChemostatBiomass := do
  unless cert.kind = "chemostat-biomass" do
    throw s!"kind: expected \"chemostat-biomass\", got \"{cert.kind}\""
  checkVector "data" #[cert.muMax, cert.halfSaturation, cert.yield, cert.dilution, cert.feed,
    cert.minBiomass] 6
  let mu := cert.muMax.toRat
  let Ks := cert.halfSaturation.toRat
  let Y := cert.yield.toRat
  let D := cert.dilution.toRat
  let Sin := cert.feed.toRat
  let X := cert.minBiomass.toRat
  if hok : ChemostatBiomassCheck mu Ks Y D Sin X then
    pure ⟨mu, Ks, Y, D, Sin, X, hok⟩
  else
    unless decide (0 < Ks ∧ 0 < Y) do throw "halfSaturation, yield: must be positive"
    unless decide (0 ≤ D) do throw "dilution: must not be negative"
    unless decide (D < mu) do throw "dilution: at or above muMax every culture washes out"
    let c : Chemostat ℚ := ⟨mu, Ks, Y, D, Sin⟩
    throw s!"biomass: {showShort c.xStar} at steady state, less than the {showShort X} claimed. \
      A lower dilution rate or a richer feed raises it"

/-- Parse a JSON string and `verifyChemostatBiomass` it. -/
def verifyChemostatBiomassJson (s : String) : Except String VerifiedChemostatBiomass := do
  let j ← Json.parse s
  let cert ← fromJson? (α := ChemostatBiomassLit) j
  verifyChemostatBiomass cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.EnvironmentalBiotechChemostatBiomass

open Englib.Run Englib.Cert

/-- Checks `chemostat-biomass` certificates. -/
def checkChemostatBiomass : KindCheck := .simple fun contents => do
  let V ← verifyChemostatBiomassJson contents
  pure ("biomass-ok",
    s!"  (steady biomass {showShort (Chemostat.mk V.mu V.Ks V.Y V.D V.Sin).xStar}; ",
    ["a well-mixed tank with Monod kinetics and a constant yield",
      "the steady state is reached: start-up and stability are other checks"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "chemostat-biomass", check := checkChemostatBiomass }]

end Englib.Cert.Kinds.EnvironmentalBiotechChemostatBiomass
