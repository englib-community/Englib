/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.EnvironmentalBiotech.Screening.Defs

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

* `Cert.VerifiedScreeningHits.chance_ge` (in
  `Englib.Cert.EnvironmentalBiotech.ScreeningHits.Meaning`): **the chance of a hit is at least the
  claim**, with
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
def ScreeningHitsCheck (p : Rat) (n : Nat) (q : Rat) : Prop :=
  0 ≤ p ∧ p ≤ 1 ∧ q ≤ Screening.hitQ p n

instance (p : Rat) (n : Nat) (q : Rat) : Decidable (ScreeningHitsCheck p n q) := by
  unfold ScreeningHitsCheck; infer_instance

/-- A verified `screening-hits` certificate. -/
structure VerifiedScreeningHits where
  /-- Chance that one sample is active. -/
  p : Rat
  /-- Number of samples. -/
  n : Nat
  /-- Smallest chance of a hit claimed. -/
  q : Rat
  /-- **Proof** of the check. -/
  ok : ScreeningHitsCheck p n q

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
    throw s!"screening: a {showShort (Screening.hitQ p n * 100)}% chance of a hit with {n} \
      samples, \
      less than the {showShort (q * 100)}% claimed"

/-- `verifyScreeningHits` of a certificate's JSON value. -/
def verifyScreeningHitsOfJson (j : Json) : Except String VerifiedScreeningHits := do
  let cert ← fromJson? (α := ScreeningHitsLit) j
  verifyScreeningHits cert

/-- Parse a JSON string and `verifyScreeningHits` it. -/
def verifyScreeningHitsJson (s : String) : Except String VerifiedScreeningHits := do
  let j ← Json.parse s
  verifyScreeningHitsOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.EnvironmentalBiotechScreeningHits

open Englib.Run Englib.Cert

/-- Checks `screening-hits` certificates. -/
def checkScreeningHits : KindCheck := .json fun j => do
  let V ← verifyScreeningHitsOfJson j
  pure ("chance-ok",
    s!"  ({showShort (Screening.hitQ V.p V.n * 100)}% with {V.n} samples; ",
    ["independent samples with the same chance",
      "a perfect assay: no false negatives"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "screening-hits", check := checkScreeningHits }]

end Englib.Cert.Kinds.EnvironmentalBiotechScreeningHits
