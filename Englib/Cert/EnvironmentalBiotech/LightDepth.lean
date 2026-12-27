/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Core.Elementary.Exp.Defs

/-!
# Light at depth certificates (JSON)

A `light-depth` certificate claims that in a pond, a lake or a photobioreactor enough light
reaches a depth for algae or plants to grow, and so every shallower depth
(`Englib.EnvironmentalBiotech.LightDepth`): the light falls as `I₀ e^(−k z)` (Beer–Lambert).

```json
{ "kind": "light-depth", "surface": {...}, "attenuation": {...}, "depth": {...}, "minLight": {...}
  }
```

Units: µmol/m²/s (or W/m²) for the light, 1/m, m.

## Main definitions

* `Cert.LightDepthLit`, `Cert.VerifiedLightDepth`, `Cert.verifyLightDepthJson`.

## Main statements

* `Cert.VerifiedLightDepth.light_ge` (in `Englib.Cert.EnvironmentalBiotech.LightDepth.Meaning`):
  **at least the light claimed reaches the depth**, and
  every shallower one.

## Tags

certificate, JSON, Beer-Lambert, light attenuation, algae, photobioreactor
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure LightDepthLit where
  /-- Must be `"light-depth"`. -/
  kind : String
  /-- Light just below the surface. -/
  surface : RatLit
  /-- Attenuation coefficient (1/m). -/
  attenuation : RatLit
  /-- Depth (m). -/
  depth : RatLit
  /-- Smallest light claimed at the depth. -/
  minLight : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: physical data and a rational lower bound of the light at least the claim. -/
def LightDepthCheck (I0 k z Ic : Rat) : Prop :=
  0 ≤ I0 ∧ 0 ≤ k ∧ Ic ≤ I0 * ExpBounds.expLoQ (-(k * z))

instance (I0 k z Ic : Rat) : Decidable (LightDepthCheck I0 k z Ic) := by
  unfold LightDepthCheck; infer_instance

/-- A verified `light-depth` certificate. -/
structure VerifiedLightDepth where
  /-- Light just below the surface. -/
  I0 : Rat
  /-- Attenuation coefficient (1/m). -/
  k : Rat
  /-- Depth (m). -/
  z : Rat
  /-- Smallest light claimed at the depth. -/
  Ic : Rat
  /-- **Proof** of the check. -/
  ok : LightDepthCheck I0 k z Ic
  /-- **Proof** that the inputs are possible: no amount is negative, every share is in `[0, 1]`. -/
  possible : Possible [("depth", z)]

/-- Validate a raw `light-depth` certificate. -/
def verifyLightDepth (c : LightDepthLit) : Except String VerifiedLightDepth := do
  unless c.kind = "light-depth" do
    throw s!"kind: expected \"light-depth\", got \"{c.kind}\""
  checkVector "data" #[c.surface, c.attenuation, c.depth, c.minLight] 4
  let I0 := c.surface.toRat
  let k := c.attenuation.toRat
  let z := c.depth.toRat
  let Ic := c.minLight.toRat
  let hs ← possible? [("depth", z)]
  if h : LightDepthCheck I0 k z Ic then
    pure ⟨I0, k, z, Ic, h, hs.down⟩
  else
    unless decide (0 ≤ I0 ∧ 0 ≤ k) do throw "surface, attenuation: must not be negative"
    let got := I0 * ExpBounds.expHiQ (-(k * z))
    throw s!"light: at most {showShort got} reaches {showShort z} m, less than the \
      {showShort Ic} claimed{beyondText got Ic}. Clearer water or a shallower depth helps"

/-- `verifyLightDepth` of a certificate's JSON value. -/
def verifyLightDepthOfJson (j : Json) : Except String VerifiedLightDepth := do
  let c ← fromJson? (α := LightDepthLit) j
  verifyLightDepth c

/-- Parse a JSON string and `verifyLightDepth` it. -/
def verifyLightDepthJson (s : String) : Except String VerifiedLightDepth := do
  let j ← Json.parse s
  verifyLightDepthOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.EnvironmentalBiotechLightDepth

open Englib.Run Englib.Cert

/-- Checks `light-depth` certificates. -/
def checkLightDepth : KindCheck := .json fun j => do
  let V ← verifyLightDepthOfJson j
  pure ("light-ok",
    s!"  (at least {showShort (V.I0 * ExpBounds.expLoQ (-(V.k * V.z)))} at " ++
      s!"{showShort V.z} m; ",
    ["light falling as e^(-k z) with one attenuation coefficient",
      "the surface light as given: clouds, season and self-shading change it"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "light-depth", check := checkLightDepth }]

end Englib.Cert.Kinds.EnvironmentalBiotechLightDepth
