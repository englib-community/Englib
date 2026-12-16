/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
module

public import Englib.Cert.Finance.PortfolioRisk
public import Englib.Finance.Portfolio

/-!
# Two-asset portfolio risk certificates: what a verified one means

The theorems about verified certificates that need Mathlib, apart from the checker so that the
checker runs without it.

## Main statements

* `Cert.VerifiedPortfolioRisk.risk_le`.
-/

@[expose] public section

open Englib.Run Englib.Cert

namespace Englib.Cert

/-- **The variance is at most the square of the volatility claimed**, and at most that of the
weighted volatilities. -/
theorem VerifiedPortfolioRisk.risk_le (V : VerifiedPortfolioRisk) :
    Portfolio.variance V.w V.s1 V.s2 V.rho ≤ V.v ^ 2 ∧
      Portfolio.variance V.w V.s1 V.s2 V.rho ≤ (V.w * V.s1 + (1 - V.w) * V.s2) ^ 2 := by
  obtain ⟨hw0, hw1, h1, h2, _, hρ, _, hv⟩ := V.ok
  exact ⟨hv, Portfolio.variance_le hw0 hw1 h1 h2 hρ⟩

end Englib.Cert
