/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.EnvironmentalBiotech.PredatorPrey.Defs

/-!
# Biological control balance certificates (JSON)

A `pest-balance` certificate claims that a natural enemy released against a pest holds the pest at
most at a given level at the balance point, and so does any enemy converting prey more efficiently
(`Englib.EnvironmentalBiotech.PredatorPrey`, Lotka–Volterra): the pest settles at `d / (c b)`.

```json
{ "kind": "pest-balance", "growth": {...}, "attack": {...}, "conversion": {...}, "death": {...},
  "maxPest": {...} }
```

Units: per time for the rates; pests per area for the level.

## Main definitions

* `Cert.PestBalanceLit`, `Cert.VerifiedPestBalance`, `Cert.verifyPestBalanceJson`.

## Main statements

* `Cert.VerifiedPestBalance.balance` (in `Englib.Cert.EnvironmentalBiotech.PestBalance.Meaning`):
  **at the balance point the pest is at most at the level
  claimed**.

## Tags

certificate, JSON, biological control, Lotka-Volterra, predator-prey
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure PestBalanceLit where
  /-- Must be `"pest-balance"`. -/
  kind : String
  /-- Growth rate of the pest. -/
  growth : RatLit
  /-- Attack rate of the enemy. -/
  attack : RatLit
  /-- Conversion of prey into enemies. -/
  conversion : RatLit
  /-- Death rate of the enemy. -/
  death : RatLit
  /-- Largest pest level claimed. -/
  maxPest : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: physical data and `d / (c b)` at most the claim. -/
def PestBalanceCheck (a b cv d P : Rat) : Prop :=
  0 ≤ a ∧ 0 ≤ d ∧ 0 < b ∧ 0 < cv ∧ PredatorPrey.pestStarQ b cv d ≤ P

instance (a b cv d P : Rat) : Decidable (PestBalanceCheck a b cv d P) := by
  unfold PestBalanceCheck; infer_instance

/-- A verified `pest-balance` certificate. -/
structure VerifiedPestBalance where
  /-- Growth rate of the pest. -/
  a : Rat
  /-- Attack rate of the enemy. -/
  b : Rat
  /-- Conversion of prey into enemies. -/
  cv : Rat
  /-- Death rate of the enemy. -/
  d : Rat
  /-- Largest pest level claimed. -/
  P : Rat
  /-- **Proof** of the check. -/
  ok : PestBalanceCheck a b cv d P

/-- Validate a raw `pest-balance` certificate. -/
def verifyPestBalance (cert : PestBalanceLit) : Except String VerifiedPestBalance := do
  unless cert.kind = "pest-balance" do
    throw s!"kind: expected \"pest-balance\", got \"{cert.kind}\""
  checkVector "data" #[cert.growth, cert.attack, cert.conversion, cert.death, cert.maxPest] 5
  let a := cert.growth.toRat
  let b := cert.attack.toRat
  let cv := cert.conversion.toRat
  let d := cert.death.toRat
  let P := cert.maxPest.toRat
  if hok : PestBalanceCheck a b cv d P then
    pure ⟨a, b, cv, d, P, hok⟩
  else
    unless decide (0 ≤ a ∧ 0 ≤ d) do throw "growth, death: must not be negative"
    unless decide (0 < b ∧ 0 < cv) do throw "attack, conversion: must be positive"
    throw s!"pest: {showShort (PredatorPrey.pestStarQ b cv d)} at balance, above the {showShort P} \
      claimed"

/-- `verifyPestBalance` of a certificate's JSON value. -/
def verifyPestBalanceOfJson (j : Json) : Except String VerifiedPestBalance := do
  let cert ← fromJson? (α := PestBalanceLit) j
  verifyPestBalance cert

/-- Parse a JSON string and `verifyPestBalance` it. -/
def verifyPestBalanceJson (s : String) : Except String VerifiedPestBalance := do
  let j ← Json.parse s
  verifyPestBalanceOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.EnvironmentalBiotechPestBalance

open Englib.Run Englib.Cert

/-- Checks `pest-balance` certificates. -/
def checkPestBalance : KindCheck := .json fun j => do
  let V ← verifyPestBalanceOfJson j
  pure ("pest-held",
    s!"  (pest at {showShort (PredatorPrey.pestStarQ V.b V.cv V.d)}; ",
    ["Lotka-Volterra: the populations cycle around the balance point rather than settle",
      "one pest, one enemy, no refuges or other prey"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "pest-balance", check := checkPestBalance }]

end Englib.Cert.Kinds.EnvironmentalBiotechPestBalance
