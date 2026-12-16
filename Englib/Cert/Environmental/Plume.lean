/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Environmental.Plume
public import Englib.Core.Elementary.Exp
public import Mathlib.Analysis.Real.Pi.Bounds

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
def plumePiLo : ℚ := 3141592 / 1000000

/-- An upper bound of the ground concentration. -/
def plumeHi (Q u σy σz H : ℚ) : ℚ :=
  Q / (plumePiLo * u * σy * σz) * ExpBounds.expHi (-(H ^ 2 / (2 * σz ^ 2)))

/-- The check: physical data and the upper bound of the concentration at most the limit. -/
def PlumeCheck (Q u σy σz H C : ℚ) : Prop :=
  0 ≤ Q ∧ 0 < u ∧ 0 < σy ∧ 0 < σz ∧ 0 ≤ H ∧ plumeHi Q u σy σz H ≤ C

instance (Q u σy σz H C : ℚ) : Decidable (PlumeCheck Q u σy σz H C) := by
  unfold PlumeCheck; infer_instance

/-- A verified `plume-ground` certificate. -/
structure VerifiedPlume where
  /-- Emission (g/s). -/
  Q : ℚ
  /-- Wind (m/s). -/
  u : ℚ
  /-- Spread `σy` (m). -/
  σy : ℚ
  /-- Spread `σz` (m). -/
  σz : ℚ
  /-- Effective height (m). -/
  H : ℚ
  /-- Limit (g/m³). -/
  C : ℚ
  /-- **Proof** of the check. -/
  ok : PlumeCheck Q u σy σz H C

lemma plume_le_hi {Q u σy σz H : ℚ} (hQ : 0 ≤ Q) (hu : 0 < u) (hy : 0 < σy) (hz : 0 < σz) :
    Plume.ground Q u σy σz H ≤ (plumeHi Q u σy σz H : ℝ) := by
  have hpi : (plumePiLo : ℝ) ≤ Real.pi := by
    have := Real.pi_gt_d6
    simp only [plumePiLo]; push_cast; linarith
  have hp0 : (0 : ℝ) < plumePiLo := by simp only [plumePiLo]; norm_num
  have e := ExpBounds.le_expHi (-(H ^ 2 / (2 * σz ^ 2)))
  have hu' : (0 : ℝ) < u := by exact_mod_cast hu
  have hy' : (0 : ℝ) < σy := by exact_mod_cast hy
  have hz' : (0 : ℝ) < σz := by exact_mod_cast hz
  have hQ' : (0 : ℝ) ≤ Q := by exact_mod_cast hQ
  unfold Plume.ground plumeHi
  push_cast at e ⊢
  have a : (Q : ℝ) / (Real.pi * u * σy * σz) ≤ Q / (plumePiLo * u * σy * σz) :=
    div_le_div_of_nonneg_left hQ' (by positivity)
      (by gcongr)
  exact mul_le_mul a e (Real.exp_pos _).le (by positivity)

/-- **The concentration is at most the limit**, for any effective height `H' ≥ H`. -/
theorem VerifiedPlume.ground_le (V : VerifiedPlume) {H' : ℝ} (hH : (V.H : ℝ) ≤ H') :
    Plume.ground V.Q V.u V.σy V.σz H' ≤ V.C := by
  obtain ⟨hQ, hu, hy, hz, hH0, h⟩ := V.ok
  have a := Plume.ground_anti (Q := V.Q) (u := V.u) (σy := V.σy) (σz := V.σz)
    (by exact_mod_cast hQ) (by exact_mod_cast hu) (by exact_mod_cast hy) (by exact_mod_cast hz)
    (by exact_mod_cast hH0) hH
  have b := plume_le_hi (H := V.H) hQ hu hy hz
  have c : ((plumeHi V.Q V.u V.σy V.σz V.H : ℚ) : ℝ) ≤ V.C := by exact_mod_cast h
  exact a.trans (b.trans c)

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

/-- Parse a JSON string and `verifyPlume` it. -/
def verifyPlumeJson (s : String) : Except String VerifiedPlume := do
  let j ← Json.parse s
  let c ← fromJson? (α := PlumeLit) j
  verifyPlume c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.EnvironmentalPlume

open Englib.Run Englib.Cert

/-- Checks `plume-ground` certificates. -/
def checkPlume : KindCheck := .simple fun contents => do
  let V ← verifyPlumeJson contents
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
