/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.EnvironmentalBiotech.Screening

/-!
# Screening hit certificates (JSON)

A `screening-hits` certificate claims that screening `n` independent samples (soils, strains,
compounds), each active with probability `p`, finds at least one hit with at least a given chance,
and so does screening more (`Englib.EnvironmentalBiotech.Screening`): the chance is `1 − (1 − p)ⁿ`.

```json
{ "kind": "screening-hits", "probability": {...}, "samples": 1, "minChance": {...} }
```

Units: probabilities.

## Main definitions

* `Cert.ScreeningHitsLit`, `Cert.VerifiedScreeningHits`, `Cert.verifyScreeningHitsJson`.

## Main statements

* `Cert.VerifiedScreeningHits.chance_ge`: **the chance of a hit is at least the claim**, with
  these samples and any more.

## Tags

certificate, JSON, screening, bioprospecting, probability
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure ScreeningHitsLit where
  /-- Must be `"screening-hits"`. -/
  kind : String
  /-- Chance that one sample is active. -/
  probability : RatLit
  /-- Number of samples. -/
  samples : Nat
  /-- Smallest chance of a hit claimed. -/
  minChance : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: `0 ≤ p ≤ 1` and the chance at least the claim. -/
def ScreeningHitsCheck (p : ℚ) (n : ℕ) (q : ℚ) : Prop :=
  0 ≤ p ∧ p ≤ 1 ∧ q ≤ Screening.hit p n

instance (p : ℚ) (n : ℕ) (q : ℚ) : Decidable (ScreeningHitsCheck p n q) := by
  unfold ScreeningHitsCheck; infer_instance

/-- A verified `screening-hits` certificate. -/
structure VerifiedScreeningHits where
  /-- Chance that one sample is active. -/
  p : ℚ
  /-- Number of samples. -/
  n : ℕ
  /-- Smallest chance of a hit claimed. -/
  q : ℚ
  /-- **Proof** of the check. -/
  ok : ScreeningHitsCheck p n q

/-- **The chance of a hit is at least the claim**, with these samples and any more. -/
theorem VerifiedScreeningHits.chance_ge (V : VerifiedScreeningHits) {m : ℕ} (h : V.n ≤ m) :
    V.q ≤ Screening.hit V.p m :=
  V.ok.2.2.trans (Screening.hit_mono V.ok.1 V.ok.2.1 h)

/-- Validate a raw `screening-hits` certificate. -/
def verifyScreeningHits (cert : ScreeningHitsLit) : Except String VerifiedScreeningHits := do
  unless cert.kind = "screening-hits" do
    throw s!"kind: expected \"screening-hits\", got \"{cert.kind}\""
  checkVector "data" #[cert.probability, cert.minChance] 2
  let p := cert.probability.toRat
  let n := cert.samples
  let q := cert.minChance.toRat
  if hok : ScreeningHitsCheck p n q then
    pure ⟨p, n, q, hok⟩
  else
    unless decide (0 ≤ p ∧ p ≤ 1) do throw "probability: must be between 0 and 1"
    throw s!"screening: a {showShort (Screening.hit p n * 100)}% chance of a hit with {n} samples, \
      less than the {showShort (q * 100)}% claimed"

/-- Parse a JSON string and `verifyScreeningHits` it. -/
def verifyScreeningHitsJson (s : String) : Except String VerifiedScreeningHits := do
  let j ← Json.parse s
  let cert ← fromJson? (α := ScreeningHitsLit) j
  verifyScreeningHits cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.EnvironmentalBiotechScreeningHits

open Englib.Run Englib.Cert

/-- Checks `screening-hits` certificates. -/
def checkScreeningHits : KindCheck := .simple fun contents => do
  let V ← verifyScreeningHitsJson contents
  pure ("chance-ok",
    s!"  ({showShort (Screening.hit V.p V.n * 100)}% with {V.n} samples; ",
    ["independent samples with the same chance",
      "a perfect assay: no false negatives"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "screening-hits", check := checkScreeningHits }]

end Englib.Cert.Kinds.EnvironmentalBiotechScreeningHits
