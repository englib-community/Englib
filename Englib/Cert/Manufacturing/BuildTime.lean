/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Manufacturing.Additive

/-!
# Additive build time certificates (JSON)

A `build-time` certificate claims that printing a part layer by layer takes at most a time
(`Englib.Manufacturing.Additive`): the part needs `⌈h / t⌉` layers of thickness `t`, each taking a
time `τ`, and these layers cover the height.

```json
{ "kind": "build-time", "height": {...}, "layer": {...}, "timePerLayer": {...}, "maxTime": {...} }
```

Units: mm for heights, one time unit for `τ` and the claim.

## Main definitions

* `Cert.BuildTimeLit`, `Cert.VerifiedBuildTime`, `Cert.verifyBuildTimeJson`.

## Main statements

* `Cert.VerifiedBuildTime.fits`: **the build takes at most the time claimed**.

## Tags

certificate, JSON, additive manufacturing, 3D printing, build time
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure BuildTimeLit where
  /-- Must be `"build-time"`. -/
  kind : String
  /-- Height of the part (mm). -/
  height : RatLit
  /-- Layer thickness (mm). -/
  layer : RatLit
  /-- Time per layer. -/
  timePerLayer : RatLit
  /-- Longest build time claimed. -/
  maxTime : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: a positive layer and the build time at most the claim. -/
def BuildTimeCheck (h t tau T : ℚ) : Prop :=
  0 < t ∧ Additive.buildTime h t tau ≤ T

instance (h t tau T : ℚ) : Decidable (BuildTimeCheck h t tau T) := by
  unfold BuildTimeCheck; infer_instance

/-- A verified `build-time` certificate. -/
structure VerifiedBuildTime where
  /-- Height of the part (mm). -/
  h : ℚ
  /-- Layer thickness (mm). -/
  t : ℚ
  /-- Time per layer. -/
  tau : ℚ
  /-- Longest build time claimed. -/
  T : ℚ
  /-- **Proof** of the check. -/
  ok : BuildTimeCheck h t tau T

/-- **The build takes at most the time claimed**, and its layers cover the part. -/
theorem VerifiedBuildTime.fits (V : VerifiedBuildTime) :
    Additive.buildTime V.h V.t V.tau ≤ V.T ∧ V.h ≤ Additive.layers V.h V.t * V.t :=
  ⟨V.ok.2, Additive.layers_cover V.ok.1⟩

/-- Validate a raw `build-time` certificate. -/
def verifyBuildTime (cert : BuildTimeLit) : Except String VerifiedBuildTime := do
  unless cert.kind = "build-time" do
    throw s!"kind: expected \"build-time\", got \"{cert.kind}\""
  checkVector "data" #[cert.height, cert.layer, cert.timePerLayer, cert.maxTime] 4
  let h := cert.height.toRat
  let t := cert.layer.toRat
  let tau := cert.timePerLayer.toRat
  let T := cert.maxTime.toRat
  if hok : BuildTimeCheck h t tau T then
    pure ⟨h, t, tau, T, hok⟩
  else
    unless decide (0 < t) do throw "layer: must be positive"
    throw s!"build: {Additive.layers h t} layers take \
      {showShort (Additive.buildTime h t tau)}, more than the {showShort T} claimed"

/-- Parse a JSON string and `verifyBuildTime` it. -/
def verifyBuildTimeJson (s : String) : Except String VerifiedBuildTime := do
  let j ← Json.parse s
  let cert ← fromJson? (α := BuildTimeLit) j
  verifyBuildTime cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ManufacturingBuildTime

open Englib.Run Englib.Cert

/-- Checks `build-time` certificates. -/
def checkBuildTime : KindCheck := .simple fun contents => do
  let V ← verifyBuildTimeJson contents
  pure ("time-ok",
    s!"  ({Additive.layers V.h V.t} layers; ",
    ["one time per layer: real layers take longer as their area grows",
      "supports, cooling and post-processing are not counted"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "build-time", check := checkBuildTime }]

end Englib.Cert.Kinds.ManufacturingBuildTime
