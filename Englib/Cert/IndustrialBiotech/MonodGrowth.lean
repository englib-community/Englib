/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.IndustrialBiotech.Monod
public import Englib.Core.Saturation

/-!
# Monod growth certificates (JSON)

A `monod-growth` certificate claims that microbes grow at least at a given specific rate at a
substrate concentration, and at every higher one (`Englib.IndustrialBiotech.Monod`): the rate is
`μ_max S / (K_s + S)`, never above `μ_max`.

```json
{ "kind": "monod-growth", "muMax": {...}, "halfSaturation": {...}, "substrate": {...}, "minRate":
  {...} }
```

Units: 1/h for the rates; one concentration unit for `K_s` and `S`.

## Main definitions

* `Cert.MonodGrowthLit`, `Cert.VerifiedMonodGrowth`, `Cert.verifyMonodGrowthJson`.

## Main statements

* `Cert.VerifiedMonodGrowth.rate_ge`: **the microbes grow at least at the rate claimed**, at this
  concentration and every higher one.

## Tags

certificate, JSON, Monod, microbial growth
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure MonodGrowthLit where
  /-- Must be `"monod-growth"`. -/
  kind : String
  /-- Maximum specific growth rate. -/
  muMax : RatLit
  /-- Half-saturation constant. -/
  halfSaturation : RatLit
  /-- Substrate concentration. -/
  substrate : RatLit
  /-- Smallest growth rate claimed. -/
  minRate : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: physical data and the rate at least the claim. -/
def MonodGrowthCheck (mu Ks S r : ℚ) : Prop :=
  0 ≤ mu ∧ 0 < Ks ∧ 0 ≤ S ∧ r ≤ Monod.rate mu Ks S

instance (mu Ks S r : ℚ) : Decidable (MonodGrowthCheck mu Ks S r) := by
  unfold MonodGrowthCheck; infer_instance

/-- A verified `monod-growth` certificate. -/
structure VerifiedMonodGrowth where
  /-- Maximum specific growth rate. -/
  mu : ℚ
  /-- Half-saturation constant. -/
  Ks : ℚ
  /-- Substrate concentration. -/
  S : ℚ
  /-- Smallest growth rate claimed. -/
  r : ℚ
  /-- **Proof** of the check. -/
  ok : MonodGrowthCheck mu Ks S r

/-- **The microbes grow at least at the rate claimed**, at this concentration and every higher
one; the claim is at most `μ_max`. -/
theorem VerifiedMonodGrowth.rate_ge (V : VerifiedMonodGrowth) {T : ℚ} (h : V.S ≤ T) :
    V.r ≤ Monod.rate V.mu V.Ks T ∧ V.r ≤ V.mu :=
  ⟨V.ok.2.2.2.trans (saturation_le_saturation V.ok.1 V.ok.2.1 V.ok.2.2.1 h),
    V.ok.2.2.2.trans (Monod.rate_le V.ok.1 V.ok.2.1 V.ok.2.2.1)⟩

/-- Validate a raw `monod-growth` certificate. -/
def verifyMonodGrowth (cert : MonodGrowthLit) : Except String VerifiedMonodGrowth := do
  unless cert.kind = "monod-growth" do
    throw s!"kind: expected \"monod-growth\", got \"{cert.kind}\""
  checkVector "data" #[cert.muMax, cert.halfSaturation, cert.substrate, cert.minRate] 4
  let mu := cert.muMax.toRat
  let Ks := cert.halfSaturation.toRat
  let S := cert.substrate.toRat
  let r := cert.minRate.toRat
  if hok : MonodGrowthCheck mu Ks S r then
    pure ⟨mu, Ks, S, r, hok⟩
  else
    unless decide (0 ≤ mu ∧ 0 ≤ S) do throw "muMax, substrate: must not be negative"
    unless decide (0 < Ks) do throw "halfSaturation: must be positive"
    let got := Monod.rate mu Ks S
    let need := if r < mu then
      s!" A concentration of {showShort (Ks * r / (mu - r))} reaches it" else
      " No concentration reaches it: the rate stays below muMax"
    throw s!"growth: {showShort got} per hour, less than the {showShort r} claimed.{need}"

/-- Parse a JSON string and `verifyMonodGrowth` it. -/
def verifyMonodGrowthJson (s : String) : Except String VerifiedMonodGrowth := do
  let j ← Json.parse s
  let cert ← fromJson? (α := MonodGrowthLit) j
  verifyMonodGrowth cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.IndustrialBiotechMonodGrowth

open Englib.Run Englib.Cert

/-- Checks `monod-growth` certificates. -/
def checkMonodGrowth : KindCheck := .simple fun contents => do
  let V ← verifyMonodGrowthJson contents
  pure ("growth-ok",
    s!"  ({showShort (Monod.rate V.mu V.Ks V.S)} per hour; ",
    ["Monod kinetics with one limiting substrate; no inhibition",
      "muMax and Ks measured at the temperature and pH of use"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "monod-growth", check := checkMonodGrowth }]

end Englib.Cert.Kinds.IndustrialBiotechMonodGrowth
