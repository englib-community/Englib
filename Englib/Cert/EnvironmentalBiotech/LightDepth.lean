/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.EnvironmentalBiotech.LightDepth
public import Englib.Core.Elementary.Exp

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

* `Cert.VerifiedLightDepth.light_ge`: **at least the light claimed reaches the depth**, and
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
def LightDepthCheck (I0 k z Ic : ℚ) : Prop :=
  0 ≤ I0 ∧ 0 ≤ k ∧ Ic ≤ I0 * ExpBounds.expLo (-(k * z))

instance (I0 k z Ic : ℚ) : Decidable (LightDepthCheck I0 k z Ic) := by
  unfold LightDepthCheck; infer_instance

/-- A verified `light-depth` certificate. -/
structure VerifiedLightDepth where
  /-- Light just below the surface. -/
  I0 : ℚ
  /-- Attenuation coefficient (1/m). -/
  k : ℚ
  /-- Depth (m). -/
  z : ℚ
  /-- Smallest light claimed at the depth. -/
  Ic : ℚ
  /-- **Proof** of the check. -/
  ok : LightDepthCheck I0 k z Ic

/-- **At least the light claimed reaches the depth**, and every shallower one. -/
theorem VerifiedLightDepth.light_ge (V : VerifiedLightDepth) {y : ℝ} (hy : y ≤ V.z) :
    (V.Ic : ℝ) ≤ LightDepth.light V.I0 V.k y := by
  obtain ⟨hI, hk, h⟩ := V.ok
  have hI' : (0 : ℝ) ≤ V.I0 := by exact_mod_cast hI
  have hk' : (0 : ℝ) ≤ V.k := by exact_mod_cast hk
  have e := ExpBounds.expLo_le (-(V.k * V.z))
  have h' : (V.Ic : ℝ) ≤ V.I0 * ExpBounds.expLo (-(V.k * V.z)) := by exact_mod_cast h
  refine h'.trans ?_
  unfold LightDepth.light
  refine mul_le_mul_of_nonneg_left (e.trans ?_) hI'
  push_cast
  exact Real.exp_le_exp.2 (by nlinarith)

/-- Validate a raw `light-depth` certificate. -/
def verifyLightDepth (c : LightDepthLit) : Except String VerifiedLightDepth := do
  unless c.kind = "light-depth" do
    throw s!"kind: expected \"light-depth\", got \"{c.kind}\""
  checkVector "data" #[c.surface, c.attenuation, c.depth, c.minLight] 4
  let I0 := c.surface.toRat
  let k := c.attenuation.toRat
  let z := c.depth.toRat
  let Ic := c.minLight.toRat
  if h : LightDepthCheck I0 k z Ic then
    pure ⟨I0, k, z, Ic, h⟩
  else
    unless decide (0 ≤ I0 ∧ 0 ≤ k) do throw "surface, attenuation: must not be negative"
    let got := I0 * ExpBounds.expHi (-(k * z))
    throw s!"light: at most {showShort got} reaches {showShort z} m, less than the \
      {showShort Ic} claimed{beyondText got Ic}. Clearer water or a shallower depth helps"

/-- Parse a JSON string and `verifyLightDepth` it. -/
def verifyLightDepthJson (s : String) : Except String VerifiedLightDepth := do
  let j ← Json.parse s
  let c ← fromJson? (α := LightDepthLit) j
  verifyLightDepth c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.EnvironmentalBiotechLightDepth

open Englib.Run Englib.Cert

/-- Checks `light-depth` certificates. -/
def checkLightDepth : KindCheck := .simple fun contents => do
  let V ← verifyLightDepthJson contents
  pure ("light-ok",
    s!"  (at least {showShort (V.I0 * ExpBounds.expLo (-(V.k * V.z)))} at " ++
      s!"{showShort V.z} m; ",
    ["light falling as e^(-k z) with one attenuation coefficient",
      "the surface light as given: clouds, season and self-shading change it"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "light-depth", check := checkLightDepth }]

end Englib.Cert.Kinds.EnvironmentalBiotechLightDepth
