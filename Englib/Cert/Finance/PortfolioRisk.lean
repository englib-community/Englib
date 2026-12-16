/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Basic
public import Englib.Finance.Portfolio

/-!
# Two-asset portfolio risk certificates (JSON)

A `portfolio-risk` certificate claims that a two-asset portfolio has at most a volatility
(`Englib.Finance.Portfolio`): its variance is at most the square of the volatility claimed, and
never more than that of the weighted volatilities.

```json
{ "kind": "portfolio-risk", "weight": {...}, "vol1": {...}, "vol2": {...}, "correlation": {...},
  "maxVol": {...} }
```

Units: volatilities over one period, as fractions.

## Main definitions

* `Cert.PortfolioRiskLit`, `Cert.VerifiedPortfolioRisk`, `Cert.verifyPortfolioRiskJson`.

## Main statements

* `Cert.VerifiedPortfolioRisk.risk_le`: **the variance is at most the square of the volatility
  claimed**.

## Tags

certificate, JSON, portfolio, volatility, diversification
-/

@[expose] public section

open Englib.Run

namespace Englib.Cert

/-- Raw (untrusted) certificate. -/
structure PortfolioRiskLit where
  /-- Must be `"portfolio-risk"`. -/
  kind : String
  /-- Share of the first asset. -/
  weight : RatLit
  /-- Volatility of the first asset. -/
  vol1 : RatLit
  /-- Volatility of the second asset. -/
  vol2 : RatLit
  /-- Correlation. -/
  correlation : RatLit
  /-- Largest volatility claimed. -/
  maxVol : RatLit
  deriving FromJson, ToJson, Repr

/-- The check: shares in `[0, 1]`, volatilities not negative, `−1 ≤ ρ ≤ 1` and the variance at
most `v²`. -/
def PortfolioRiskCheck (w s1 s2 rho v : ℚ) : Prop :=
  0 ≤ w ∧ w ≤ 1 ∧ 0 ≤ s1 ∧ 0 ≤ s2 ∧ -1 ≤ rho ∧ rho ≤ 1 ∧ 0 ≤ v ∧
    Portfolio.variance w s1 s2 rho ≤ v ^ 2

instance (w s1 s2 rho v : ℚ) : Decidable (PortfolioRiskCheck w s1 s2 rho v) := by
  unfold PortfolioRiskCheck; infer_instance

/-- A verified `portfolio-risk` certificate. -/
structure VerifiedPortfolioRisk where
  /-- Share of the first asset. -/
  w : ℚ
  /-- Volatility of the first asset. -/
  s1 : ℚ
  /-- Volatility of the second asset. -/
  s2 : ℚ
  /-- Correlation. -/
  rho : ℚ
  /-- Largest volatility claimed. -/
  v : ℚ
  /-- **Proof** of the check. -/
  ok : PortfolioRiskCheck w s1 s2 rho v

/-- **The variance is at most the square of the volatility claimed**, and at most that of the
weighted volatilities. -/
theorem VerifiedPortfolioRisk.risk_le (V : VerifiedPortfolioRisk) :
    Portfolio.variance V.w V.s1 V.s2 V.rho ≤ V.v ^ 2 ∧
      Portfolio.variance V.w V.s1 V.s2 V.rho ≤ (V.w * V.s1 + (1 - V.w) * V.s2) ^ 2 := by
  obtain ⟨hw0, hw1, h1, h2, _, hρ, _, hv⟩ := V.ok
  exact ⟨hv, Portfolio.variance_le hw0 hw1 h1 h2 hρ⟩

/-- Validate a raw `portfolio-risk` certificate. -/
def verifyPortfolioRisk (cert : PortfolioRiskLit) : Except String VerifiedPortfolioRisk := do
  unless cert.kind = "portfolio-risk" do
    throw s!"kind: expected \"portfolio-risk\", got \"{cert.kind}\""
  checkVector "data" #[cert.weight, cert.vol1, cert.vol2, cert.correlation, cert.maxVol] 5
  let w := cert.weight.toRat
  let s1 := cert.vol1.toRat
  let s2 := cert.vol2.toRat
  let rho := cert.correlation.toRat
  let v := cert.maxVol.toRat
  if hok : PortfolioRiskCheck w s1 s2 rho v then
    pure ⟨w, s1, s2, rho, v, hok⟩
  else
    unless decide (0 ≤ w ∧ w ≤ 1) do throw "weight: must be between 0 and 1"
    unless decide (0 ≤ s1 ∧ 0 ≤ s2) do throw "vol1, vol2: must not be negative"
    unless decide (-1 ≤ rho ∧ rho ≤ 1) do throw "correlation: must be between -1 and 1"
    unless decide (0 ≤ v) do throw "maxVol: must not be negative"
    throw s!"variance: {showShort (Portfolio.variance w s1 s2 rho)}, above \
      {showShort (v ^ 2)}, the square of the volatility claimed"

/-- Parse a JSON string and `verifyPortfolioRisk` it. -/
def verifyPortfolioRiskJson (s : String) : Except String VerifiedPortfolioRisk := do
  let j ← Json.parse s
  let cert ← fromJson? (α := PortfolioRiskLit) j
  verifyPortfolioRisk cert

end Englib.Cert

/-! ### Command-line checker

The handlers of this module's certificate kinds, collected by the generated
`Englib.Cert.Registry` for `Englib.Cert.Check`. -/

namespace Englib.Cert.Kinds.FinancePortfolioRisk

open Englib.Run Englib.Cert

/-- Checks `portfolio-risk` certificates. -/
def checkPortfolioRisk : KindCheck := .simple fun contents => do
  let V ← verifyPortfolioRiskJson contents
  pure ("risk-ok",
    s!"  (variance {showShort (Portfolio.variance V.w V.s1 V.s2 V.rho)}; ",
    ["variance as the measure of risk; fat tails and crisis correlations are not in it",
      "volatilities and correlation estimated over one period"])

/-- The certificate kinds of this module, with their handlers and help lines. -/
def kinds : List KindEntry := [
  { kind := "portfolio-risk", check := checkPortfolioRisk }]

end Englib.Cert.Kinds.FinancePortfolioRisk
