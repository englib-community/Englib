/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Communications.Diffusion.Defs

/-!
# Molecular message time certificates (JSON)

A `diffusion-time` certificate claims that molecules sent as a message (molecular communication,
signalling in tissue or in a microfluidic chip) cover a distance within a time, and so every shorter
distance (`Englib.Communications.Diffusion`): the typical time is `x² / (2 D)`.

```json
{ "kind": "diffusion-time", "distance": {...}, "diffusivity": {...}, "maxTime": {...} }
```

Units: SI (m, m²/s, s), or any consistent set.

## Main definitions

* `Cert.DiffusionTimeLit`, `Cert.VerifiedDiffusionTime`, `Cert.verifyDiffusionTimeJson`.

## Main statements

* `Cert.VerifiedDiffusionTime.time_le` (in `Englib.Cert.Communications.DiffusionTime.Meaning`):
  **the message arrives within the time claimed**, over
  this distance and every shorter one.

## Tags

certificate, JSON, diffusion, molecular communication
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure DiffusionTimeLit where
  /-- Must be `"diffusion-time"`. -/
  kind : String
  /-- Distance (m). -/
  distance : RatLit
  /-- Diffusion coefficient (m²/s). -/
  diffusivity : RatLit
  /-- Largest time claimed (s). -/
  maxTime : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: a positive diffusion coefficient and `x² / (2 D) ≤ t_max`. -/
def DiffusionTimeCheck (x Dc tmax : Rat) : Prop :=
  0 < Dc ∧ Diffusion.timeQ x Dc ≤ tmax

instance (x Dc tmax : Rat) : Decidable (DiffusionTimeCheck x Dc tmax) := by
  unfold DiffusionTimeCheck; infer_instance

/-- A verified `diffusion-time` certificate. -/
structure VerifiedDiffusionTime where
  /-- Distance (m). -/
  x : Rat
  /-- Diffusion coefficient (m²/s). -/
  Dc : Rat
  /-- Largest time claimed (s). -/
  tmax : Rat
  /-- **Proof** of the check. -/
  ok : DiffusionTimeCheck x Dc tmax

/-- Validate a raw `diffusion-time` certificate. -/
def verifyDiffusionTime (c : DiffusionTimeLit) : Except String VerifiedDiffusionTime := do
  unless c.kind = "diffusion-time" do
    throw s!"kind: expected \"diffusion-time\", got \"{c.kind}\""
  checkVector "data" #[c.distance, c.diffusivity, c.maxTime] 3
  let x := c.distance.toRat
  let Dc := c.diffusivity.toRat
  let tmax := c.maxTime.toRat
  if h : DiffusionTimeCheck x Dc tmax then
    pure ⟨x, Dc, tmax, h⟩
  else
    unless decide (0 < Dc) do throw "diffusivity: must be positive"
    throw s!"time: {showShort (Diffusion.timeQ x Dc)} s, above the {showShort tmax} s claimed. \
      Twice the distance takes four times as long"

/-- `verifyDiffusionTime` of a certificate's JSON value. -/
def verifyDiffusionTimeOfJson (j : Json) : Except String VerifiedDiffusionTime := do
  let c ← fromJson? (α := DiffusionTimeLit) j
  verifyDiffusionTime c

/-- Parse a JSON string and `verifyDiffusionTime` it. -/
def verifyDiffusionTimeJson (s : String) : Except String VerifiedDiffusionTime := do
  let j ← Json.parse s
  verifyDiffusionTimeOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.CommunicationsDiffusionTime

open Englib.Run Englib.Cert

/-- Checks `diffusion-time` certificates. -/
def checkDiffusionTime : KindCheck := .json fun j => do
  let V ← verifyDiffusionTimeOfJson j
  pure ("in-time",
    s!"  ({showShort (Diffusion.timeQ V.x V.Dc)} s; ",
    ["free diffusion in one dimension: no flow, no binding, no decay of the molecules",
      "x²/(2D) is the typical time: some molecules arrive earlier, many later"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "diffusion-time", check := checkDiffusionTime }]

end Englib.Cert.Kinds.CommunicationsDiffusionTime
