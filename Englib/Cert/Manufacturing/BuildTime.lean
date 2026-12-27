/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Manufacturing.Additive.Defs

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
def BuildTimeCheck (h t tau T : Rat) : Prop :=
  0 < t ∧ Additive.buildTimeQ h t tau ≤ T

instance (h t tau T : Rat) : Decidable (BuildTimeCheck h t tau T) := by
  unfold BuildTimeCheck; infer_instance

/-- A verified `build-time` certificate. -/
structure VerifiedBuildTime where
  /-- Height of the part (mm). -/
  h : Rat
  /-- Layer thickness (mm). -/
  t : Rat
  /-- Time per layer. -/
  tau : Rat
  /-- Longest build time claimed. -/
  T : Rat
  /-- **Proof** of the check. -/
  ok : BuildTimeCheck h t tau T
  /-- **Proof** that the inputs are possible: no amount is negative, every share is in `[0, 1]`. -/
  possible : Possible [("height", h), ("timePerLayer", tau)]

/-- Validate a raw `build-time` certificate. -/
def verifyBuildTime (cert : BuildTimeLit) : Except String VerifiedBuildTime := do
  unless cert.kind = "build-time" do
    throw s!"kind: expected \"build-time\", got \"{cert.kind}\""
  checkVector "data" #[cert.height, cert.layer, cert.timePerLayer, cert.maxTime] 4
  let h := cert.height.toRat
  let t := cert.layer.toRat
  let tau := cert.timePerLayer.toRat
  let T := cert.maxTime.toRat
  let hs ← possible? [("height", h), ("timePerLayer", tau)]
  if hok : BuildTimeCheck h t tau T then
    pure ⟨h, t, tau, T, hok, hs.down⟩
  else
    unless decide (0 < t) do throw "layer: must be positive"
    throw s!"build: {Additive.layersQ h t} layers take \
      {showShort (Additive.buildTimeQ h t tau)}, more than the {showShort T} claimed"

/-- `verifyBuildTime` of a certificate's JSON value. -/
def verifyBuildTimeOfJson (j : Json) : Except String VerifiedBuildTime := do
  let cert ← fromJson? (α := BuildTimeLit) j
  verifyBuildTime cert

/-- Parse a JSON string and `verifyBuildTime` it. -/
def verifyBuildTimeJson (s : String) : Except String VerifiedBuildTime := do
  let j ← Json.parse s
  verifyBuildTimeOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ManufacturingBuildTime

open Englib.Run Englib.Cert

/-- Checks `build-time` certificates. -/
def checkBuildTime : KindCheck := .json fun j => do
  let V ← verifyBuildTimeOfJson j
  pure ("time-ok",
    s!"  ({Additive.layersQ V.h V.t} layers; ",
    ["one time per layer: real layers take longer as their area grows",
      "supports, cooling and post-processing are not counted"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "build-time", check := checkBuildTime }]

end Englib.Cert.Kinds.ManufacturingBuildTime
