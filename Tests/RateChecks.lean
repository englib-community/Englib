/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: Finance (real rate, portfolio risk, expected loss, compound return)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/- Fisher: (0.05 − 0.02) / 1.02 = 1/34. -/
#guard RealRate.real (5 / 100 : ℚ) (2 / 100) = 1 / 34
#guard decide (Cert.RealRateCheck (5 / 100) (2 / 100) (1 / 34))
#guard !decide (Cert.RealRateCheck (5 / 100) (2 / 100) (3 / 100))

/- Portfolio: w = 1/2, σ = 1/5 and 1/5, ρ = 0: variance 1/50. -/
#guard Portfolio.variance (1 / 2 : ℚ) (1 / 5) (1 / 5) 0 = 1 / 50
#guard decide (Cert.PortfolioRiskCheck (1 / 2) (1 / 5) (1 / 5) 0 (15 / 100))
#guard !decide (Cert.PortfolioRiskCheck (1 / 2) (1 / 5) (1 / 5) 0 (14 / 100))

/- Expected loss: 0.02 × 0.45 × 1 000 000 = 9000. -/
#guard decide (Cert.ExpectedLossCheck (2 / 100) (45 / 100) 1000000 9000)
#guard !decide (Cert.ExpectedLossCheck (2 / 100) (45 / 100) 1000000 8999)

/- Compound: 1.1 × 0.95 − 1 = 0.045. -/
#guard Returns.compound (1 / 10 : ℚ) (-5 / 100) = 9 / 200
#guard decide (Cert.CompoundReturnCheck (1 / 10) (-5 / 100) (9 / 200))
#guard !decide (Cert.CompoundReturnCheck (1 / 10) (-5 / 100) (1 / 20))

end Englib.Tests
