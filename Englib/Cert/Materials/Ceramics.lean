/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Materials.Ceramics
public import Englib.Core.Elementary.Exp

/-!
# Brittle part survival certificates (JSON)

A `weibull-survival` certificate claims that a brittle part (ceramic, glass) under a uniform
stress holds with at least a given chance, by Weibull's law (`Englib.Materials.Ceramics`):
`P = exp(−(V / V₀) (σ / σ₀)ᵐ)`, with the constants `V₀`, `σ₀` and `m` of the material from tests
on many samples:

```json
{ "kind": "weibull-survival", "referenceVolume": {...}, "referenceStress": {...},
  "weibullModulus": 10, "volume": {...}, "stress": {...}, "minSurvival": {...} }
```

Units: any one volume unit for both volumes, any one stress unit for both stresses; the modulus
is a whole number; the chance a fraction (0.999 for 99.9%).

## Main definitions

* `Cert.WeibullLit`, `Cert.VerifiedWeibull`, `Cert.verifyWeibullJson`.

## Main statements

* `Cert.VerifiedWeibull.survive_ge`: **the part holds with at least the chance claimed**, for
  every smaller volume and lower stress too.

## Tags

certificate, JSON, Weibull, ceramics, brittle fracture, reliability
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure WeibullLit where
  /-- Must be `"weibull-survival"`. -/
  kind : String
  /-- Volume of the test samples, `V₀`. -/
  referenceVolume : RatLit
  /-- Stress at which the samples hold with chance `1/e`, `σ₀`. -/
  referenceStress : RatLit
  /-- Weibull modulus `m` (a whole number). -/
  weibullModulus : Nat
  /-- Volume of the part under stress. -/
  volume : RatLit
  /-- Stress in the part (the same everywhere). -/
  stress : RatLit
  /-- Smallest chance of survival claimed. -/
  minSurvival : RatLit
  deriving FromJson, ToJson, Repr

/-- The exponent `(V / V₀) (σ / σ₀)ᵐ`. -/
def weibullRisk (V₀ σ₀ : ℚ) (m : ℕ) (V σ : ℚ) : ℚ := 1 / V₀ * V * (σ / σ₀) ^ m

/-- A lower bound of the chance of survival. -/
def weibullLo (V₀ σ₀ : ℚ) (m : ℕ) (V σ : ℚ) : ℚ := ExpBounds.expLo (-weibullRisk V₀ σ₀ m V σ)

/-- A verified `weibull-survival` certificate. -/
structure VerifiedWeibull where
  /-- Reference volume. -/
  V₀ : ℚ
  /-- Reference stress. -/
  σ₀ : ℚ
  /-- Weibull modulus. -/
  m : ℕ
  /-- Volume of the part. -/
  V : ℚ
  /-- Stress in the part. -/
  σ : ℚ
  /-- Chance claimed. -/
  P : ℚ
  /-- **Checked**: positive references, no negative volume or stress. -/
  hdata : 0 < V₀ ∧ 0 < σ₀ ∧ 0 ≤ V ∧ 0 ≤ σ
  /-- **Checked**: the lower bound of the chance reaches the claim. -/
  ok : P ≤ weibullLo V₀ σ₀ m V σ

/-- **The part holds with at least the chance claimed**, and so does any part of the same
material with a smaller volume `W ≤ V` under a lower stress `t ≤ σ` (Weibull's law). -/
theorem VerifiedWeibull.survive_ge (C : VerifiedWeibull) {W t : ℚ} (hW : 0 ≤ W) (hWV : W ≤ C.V)
    (ht : 0 ≤ t) (htσ : t ≤ C.σ) :
    (C.P : ℝ) ≤ Ceramics.survive (1 / C.V₀) C.m W (t / C.σ₀) := by
  obtain ⟨h0, hs0, -, -⟩ := C.hdata
  have e := ExpBounds.expLo_le (-weibullRisk C.V₀ C.σ₀ C.m C.V C.σ)
  have p : (C.P : ℝ) ≤ (weibullLo C.V₀ C.σ₀ C.m C.V C.σ : ℚ) := by exact_mod_cast C.ok
  have a : (C.P : ℝ) ≤ Ceramics.survive (1 / C.V₀) C.m C.V (C.σ / C.σ₀) := by
    refine p.trans (le_of_le_of_eq e ?_)
    simp only [weibullRisk, Ceramics.survive]
    push_cast
    ring_nf
  refine a.trans (Ceramics.survive_anti C.m (by positivity) (by exact_mod_cast hW)
    (by exact_mod_cast hWV) (by positivity) ?_)
  exact div_le_div_of_nonneg_right (by exact_mod_cast htσ) (by exact_mod_cast hs0.le)

/-- Validate a raw `weibull-survival` certificate. -/
def verifyWeibull (c : WeibullLit) : Except String VerifiedWeibull := do
  unless c.kind = "weibull-survival" do
    throw s!"kind: expected \"weibull-survival\", got \"{c.kind}\""
  checkVector "data" #[c.referenceVolume, c.referenceStress, c.volume, c.stress,
    c.minSurvival] 5
  let V₀ := c.referenceVolume.toRat
  let σ₀ := c.referenceStress.toRat
  let m := c.weibullModulus
  let V := c.volume.toRat
  let σ := c.stress.toRat
  let P := c.minSurvival.toRat
  if h : (0 < V₀ ∧ 0 < σ₀ ∧ 0 ≤ V ∧ 0 ≤ σ) ∧ P ≤ weibullLo V₀ σ₀ m V σ then
    pure ⟨V₀, σ₀, m, V, σ, P, h.1, h.2⟩
  else
    unless decide (0 < V₀ ∧ 0 < σ₀) do
      throw "referenceVolume, referenceStress: must be positive"
    unless decide (0 ≤ V ∧ 0 ≤ σ) do throw "volume, stress: must not be negative"
    let lo := weibullLo V₀ σ₀ m V σ
    throw s!"survival: the part is only shown to hold with a chance of \
      {showShort (lo * 100)}%, less than the {showShort (P * 100)}% claimed (one part in \
      about {showShort (1 / (1 - lo))} may break). A lower stress or a smaller stressed volume \
      raises it"

/-- Parse a JSON string and `verifyWeibull` it. -/
def verifyWeibullJson (s : String) : Except String VerifiedWeibull := do
  let j ← Json.parse s
  let c ← fromJson? (α := WeibullLit) j
  verifyWeibull c

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.MaterialsCeramics

open Englib.Run Englib.Cert

/-- Checks `weibull-survival` certificates. -/
def checkWeibull : KindCheck := .simple fun contents => do
  let C ← verifyWeibullJson contents
  pure ("survival-ok",
    s!"  (chance of survival at least " ++
      s!"{showShort (weibullLo C.V₀ C.σ₀ C.m C.V C.σ * 100)}%, " ++
      s!"{showShort (C.P * 100)}% claimed; ",
    ["Weibull's law with the constants of the material from tests on many samples",
      "the same stress in the whole volume (otherwise use the highest stress)"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "weibull-survival", check := checkWeibull }]

end Englib.Cert.Kinds.MaterialsCeramics
