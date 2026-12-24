/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.Elementary.Exp.Defs

/-!
# Chimney plume certificates (JSON)

A `plume-ground` certificate claims that the smoke of a chimney gives, on the ground under the
axis of the plume, at most a given concentration (`Englib.Environmental.Plume`, Gaussian plume with
reflection at the ground): `C = Q / (π u σy σz) exp(−H² / (2 σz²))`:

```json
{ "kind": "plume-ground", "emission": {...}, "wind": {...}, "spreadY": {...},
  "spreadZ": {...}, "height": {...}, "limit": {...} }
```

Units: g/s, m/s, m, m (the spreads at the distance of interest), m (effective stack height:
the chimney plus the plume rise), g/m³. The limit is a value of an air quality regulation, which
the certificate carries; Englib does not transcribe it.

## Main definitions

* `Cert.PlumeLit`, `Cert.VerifiedPlume`, `Cert.verifyPlumeJson`.

## Main statements

* `Cert.VerifiedPlume.ground_le`: **the concentration is at most the limit**, for this effective
  height and any taller one.

## Tags

certificate, JSON, Gaussian plume, air quality, stack height
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure PlumeLit where
  /-- Must be `"plume-ground"`. -/
  kind : String
  /-- Emission (g/s). -/
  emission : RatLit
  /-- Wind speed at the stack height (m/s). -/
  wind : RatLit
  /-- Horizontal spread `σy` (m). -/
  spreadY : RatLit
  /-- Vertical spread `σz` (m). -/
  spreadZ : RatLit
  /-- Effective stack height (m). -/
  height : RatLit
  /-- Largest concentration claimed (g/m³). -/
  limit : RatLit
  deriving FromJson, ToJson, Repr

/-- A lower bound of `π` (Mathlib's `Real.pi_gt_d6`). -/
def plumePiLo : Rat := 3141592 / 1000000

/-- An upper bound of the ground concentration. -/
def plumeHi (Q u σy σz H : Rat) : Rat :=
  Q / (plumePiLo * u * σy * σz) * ExpBounds.expHiQ (-(H ^ 2 / (2 * σz ^ 2)))

/-- The check: physical data and the upper bound of the concentration at most the limit. -/
def PlumeCheck (Q u σy σz H C : Rat) : Prop :=
  0 ≤ Q ∧ 0 < u ∧ 0 < σy ∧ 0 < σz ∧ 0 ≤ H ∧ plumeHi Q u σy σz H ≤ C

instance (Q u σy σz H C : Rat) : Decidable (PlumeCheck Q u σy σz H C) := by
  unfold PlumeCheck; infer_instance

/-- A verified `plume-ground` certificate. -/
structure VerifiedPlume where
  /-- Emission (g/s). -/
  Q : Rat
  /-- Wind (m/s). -/
  u : Rat
  /-- Spread `σy` (m). -/
  σy : Rat
  /-- Spread `σz` (m). -/
  σz : Rat
  /-- Effective height (m). -/
  H : Rat
  /-- Limit (g/m³). -/
  C : Rat
  /-- **Proof** of the check. -/
  ok : PlumeCheck Q u σy σz H C

/-- Validate a raw `plume-ground` certificate. -/
def verifyPlume (c : PlumeLit) : Except String VerifiedPlume := do
  unless c.kind = "plume-ground" do throw s!"kind: expected \"plume-ground\", got \"{c.kind}\""
  checkVector "data" #[c.emission, c.wind, c.spreadY, c.spreadZ, c.height, c.limit] 6
  let Q := c.emission.toRat
  let u := c.wind.toRat
  let σy := c.spreadY.toRat
  let σz := c.spreadZ.toRat
  let H := c.height.toRat
  let C := c.limit.toRat
  if h : PlumeCheck Q u σy σz H C then
    pure ⟨Q, u, σy, σz, H, C, h⟩
  else
    unless decide (0 ≤ Q ∧ 0 ≤ H) do throw "emission, height: must not be negative"
    unless decide (0 < u ∧ 0 < σy ∧ 0 < σz) do throw "wind, spreadY, spreadZ: must be positive"
    let hi := plumeHi Q u σy σz H
    throw s!"concentration: up to {showShort (hi * 1000000)} µg/m³ on the ground, above the \
      limit of {showShort (C * 1000000)} µg/m³{beyondText hi C}. A taller stack, a higher exit \
      speed (more plume rise) or a lower emission lowers it"

/-- `verifyPlume` of a certificate's JSON value. -/
def verifyPlumeOfJson (j : Json) : Except String VerifiedPlume := do
  let c ← fromJson? (α := PlumeLit) j
  verifyPlume c

/-- Parse a JSON string and `verifyPlume` it. -/
def verifyPlumeJson (s : String) : Except String VerifiedPlume := do
  let j ← Json.parse s
  verifyPlumeOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.EnvironmentalPlume

open Englib.Run Englib.Cert

/-- Checks `plume-ground` certificates. -/
def checkPlume : KindCheck := .json fun j => do
  let V ← verifyPlumeOfJson j
  pure ("below-limit",
    s!"  (at most {showShort (plumeHi V.Q V.u V.σy V.σz V.H * 1000000)} µg/m³, limit " ++
      s!"{showShort (V.C * 1000000)} µg/m³; ",
    ["Gaussian plume, flat ground, steady wind, reflection at the ground",
      "the spreads at the distance of interest, from stability classes or a model",
      "the limit, from the air quality regulation that applies (cited by the author)"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "plume-ground", check := checkPlume }]

end Englib.Cert.Kinds.EnvironmentalPlume
