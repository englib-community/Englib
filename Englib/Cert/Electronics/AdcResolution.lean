/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Electronics.Quantizer

/-!
# ADC resolution certificates (JSON)

An `adc-resolution` certificate claims that an analogue-to-digital converter with `b` bits over a
full scale `F` has a step (one least significant bit) at most a given size, and so does any
converter with more bits (`Englib.Electronics.Quantizer`): the step is `F / 2ᵇ`, and the error of
rounding down is below one step.

```json
{ "kind": "adc-resolution", "fullScale": {...}, "bits": 1, "maxStep": {...} }
```

Units: the unit of the full scale (V).

## Main definitions

* `Cert.AdcResolutionLit`, `Cert.VerifiedAdcResolution`, `Cert.verifyAdcResolutionJson`.

## Main statements

* `Cert.VerifiedAdcResolution.step_le`: **the step is at most the claim**, and every reading is
  within one step.

## Tags

certificate, JSON, ADC, quantization, resolution
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure AdcResolutionLit where
  /-- Must be `"adc-resolution"`. -/
  kind : String
  /-- Full scale. -/
  fullScale : RatLit
  /-- Number of bits. -/
  bits : Nat
  /-- Largest step claimed. -/
  maxStep : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: a positive full scale and `F / 2ᵇ ≤ q`. -/
def AdcResolutionCheck (F : ℚ) (b : ℕ) (q : ℚ) : Prop :=
  0 < F ∧ Quantizer.lsb F b ≤ q

instance (F : ℚ) (b : ℕ) (q : ℚ) : Decidable (AdcResolutionCheck F b q) := by
  unfold AdcResolutionCheck; infer_instance

/-- A verified `adc-resolution` certificate. -/
structure VerifiedAdcResolution where
  /-- Full scale. -/
  F : ℚ
  /-- Number of bits. -/
  b : ℕ
  /-- Largest step claimed. -/
  q : ℚ
  /-- **Proof** of the check. -/
  ok : AdcResolutionCheck F b q

/-- **The step is at most the claim** with these bits and any more, and every reading is within
one step below the input. -/
theorem VerifiedAdcResolution.step_le (V : VerifiedAdcResolution) {c : ℕ} (h : V.b ≤ c) (x : ℚ) :
    Quantizer.lsb V.F c ≤ V.q ∧
      0 ≤ x - Quantizer.code x (Quantizer.lsb V.F V.b) * Quantizer.lsb V.F V.b ∧
      x - Quantizer.code x (Quantizer.lsb V.F V.b) * Quantizer.lsb V.F V.b < V.q := by
  obtain ⟨hF, hq⟩ := V.ok
  have hl : 0 < Quantizer.lsb V.F V.b := by unfold Quantizer.lsb; positivity
  obtain ⟨e0, e1⟩ := Quantizer.error_bounds (V := x) hl
  refine ⟨le_trans ?_ hq, e0, e1.trans_le hq⟩
  unfold Quantizer.lsb
  exact div_le_div_of_nonneg_left hF.le (by positivity) (pow_le_pow_right₀ (by norm_num) h)

/-- Validate a raw `adc-resolution` certificate. -/
def verifyAdcResolution (cert : AdcResolutionLit) : Except String VerifiedAdcResolution := do
  unless cert.kind = "adc-resolution" do
    throw s!"kind: expected \"adc-resolution\", got \"{cert.kind}\""
  checkVector "data" #[cert.fullScale, cert.maxStep] 2
  let F := cert.fullScale.toRat
  let b := cert.bits
  let q := cert.maxStep.toRat
  if hok : AdcResolutionCheck F b q then
    pure ⟨F, b, q, hok⟩
  else
    unless decide (0 < F) do throw "fullScale: must be positive"
    throw s!"step: {showShort (Quantizer.lsb F b)} with {b} bits, larger than the {showShort q} \
      claimed. Each more bit halves it"

/-- Parse a JSON string and `verifyAdcResolution` it. -/
def verifyAdcResolutionJson (s : String) : Except String VerifiedAdcResolution := do
  let j ← Json.parse s
  let cert ← fromJson? (α := AdcResolutionLit) j
  verifyAdcResolution cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.ElectronicsAdcResolution

open Englib.Run Englib.Cert

/-- Checks `adc-resolution` certificates. -/
def checkAdcResolution : KindCheck := .simple fun contents => do
  let V ← verifyAdcResolutionJson contents
  pure ("resolution-ok",
    s!"  (step {showShort (Quantizer.lsb V.F V.b)}; ",
    ["an ideal converter: noise, offset and nonlinearity make the effective bits fewer",
      "the input within the full scale"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "adc-resolution", check := checkAdcResolution }]

end Englib.Cert.Kinds.ElectronicsAdcResolution
