/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Finance.CapitalRatio.Defs

/-!
# Capital ratio certificates (JSON)

A `capital-ratio` certificate claims that a bank's capital is at least a minimum share of its
risk-weighted assets (`Englib.Finance.CapitalRatio`): each exposure `aᵢ` counts with its risk
weight `wᵢ`, and the ratio is `C / Σ wᵢ aᵢ`:

```json
{ "kind": "capital-ratio", "capital": {...}, "exposures": [...], "weights": [...],
  "minimum": {...} }
```

Units: one currency for the capital and the exposures; the weights and the minimum are fractions.
The weights and the minimum come from the prudential rules that apply, which the certificate
carries; Englib does not transcribe them.

## Main definitions

* `Cert.CapitalRatioLit`, `Cert.VerifiedCapitalRatio`, `Cert.verifyCapitalRatioJson`.

## Main statements

* `Cert.VerifiedCapitalRatio.ratio_ge` (in `Englib.Cert.Finance.CapitalRatio.Meaning`): **the ratio
  is at least the minimum**.
* `Cert.VerifiedCapitalRatio.rwa_le_of_le` (in `Englib.Cert.Finance.CapitalRatio.Meaning`): with
  these weights or any lower ones, the
  risk-weighted assets stay within what the capital covers.

## Tags

certificate, JSON, capital ratio, risk-weighted assets, bank
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure CapitalRatioLit where
  /-- Must be `"capital-ratio"`. -/
  kind : String
  /-- Capital. -/
  capital : RatLit
  /-- Exposures. -/
  exposures : Array RatLit
  /-- Risk weights (one per exposure). -/
  weights : Array RatLit
  /-- Smallest ratio required. -/
  minimum : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: exposures not negative, positive risk-weighted assets, a positive minimum, and
the minimum times the risk-weighted assets at most the capital. -/
def CapitalRatioCheck {n : Nat} (C : Rat) (a w : Fin n → Rat) (k : Rat) : Prop :=
  (∀ i, 0 ≤ a i) ∧ 0 < CapitalRatio.rwaQ w a ∧ 0 < k ∧ k * CapitalRatio.rwaQ w a ≤ C

instance {n : Nat} (C : Rat) (a w : Fin n → Rat) (k : Rat) :
    Decidable (CapitalRatioCheck C a w k) := by
  unfold CapitalRatioCheck; infer_instance

/-- A verified `capital-ratio` certificate. -/
structure VerifiedCapitalRatio where
  /-- Number of exposures. -/
  n : Nat
  /-- Capital. -/
  C : Rat
  /-- Exposures. -/
  a : Fin n → Rat
  /-- Weights. -/
  w : Fin n → Rat
  /-- Minimum ratio. -/
  k : Rat
  /-- **Proof** of the check. -/
  ok : CapitalRatioCheck C a w k
  /-- **Proof** that the inputs are possible: no amount is negative, every share is in `[0, 1]`. -/
  possible : Possible (amountsOf "weights" w)

/-- Validate a raw `capital-ratio` certificate. -/
def verifyCapitalRatio (c : CapitalRatioLit) : Except String VerifiedCapitalRatio := do
  unless c.kind = "capital-ratio" do
    throw s!"kind: expected \"capital-ratio\", got \"{c.kind}\""
  let n := c.exposures.size
  if n = 0 then throw "exposures: no exposure given"
  checkVector "exposures" c.exposures n
  checkVector "weights" c.weights n
  checkVector "data" #[c.capital, c.minimum] 2
  let a : Fin n → Rat := fun i => vecEntry c.exposures i
  let w : Fin n → Rat := fun i => vecEntry c.weights i
  let C := c.capital.toRat
  let k := c.minimum.toRat
  let hs ← possible? (amountsOf "weights" w)
  if h : CapitalRatioCheck C a w k then pure ⟨n, C, a, w, k, h, hs.down⟩
  else
    unless decide (∀ i, 0 ≤ a i) do throw "exposures: an exposure is negative"
    let R := CapitalRatio.rwaQ w a
    unless decide (0 < R) do throw "weights: the risk-weighted assets are not positive"
    unless decide (0 < k) do throw "minimum: must be positive"
    throw s!"ratio: the capital is {showShort (C / R * 100)}% of the risk-weighted assets \
      ({showShort R}), below the minimum of {showShort (k * 100)}%. It needs \
      {showShort (k * R - C)} more capital, or less risk-weighted assets"

/-- `verifyCapitalRatio` of a certificate's JSON value. -/
def verifyCapitalRatioOfJson (j : Json) : Except String VerifiedCapitalRatio := do
  let c ← fromJson? (α := CapitalRatioLit) j
  verifyCapitalRatio c

/-- Parse a JSON string and `verifyCapitalRatio` it. -/
def verifyCapitalRatioJson (s : String) : Except String VerifiedCapitalRatio := do
  let j ← Json.parse s
  verifyCapitalRatioOfJson j

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.FinanceCapitalRatio

open Englib.Run Englib.Cert

/-- Checks `capital-ratio` certificates. -/
def checkCapitalRatio : KindCheck := .json fun j => do
  let V ← verifyCapitalRatioOfJson j
  pure ("ratio-ok",
    s!"  ({showShort (CapitalRatio.ratioQ V.C V.w V.a * 100)}%, minimum " ++
      s!"{showShort (V.k * 100)}%; ",
    ["the weights and the minimum from the prudential rules that apply (cited by the author)",
      "the exposures and the capital as reported; no stress scenario"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "capital-ratio", check := checkCapitalRatio }]

end Englib.Cert.Kinds.FinanceCapitalRatio
