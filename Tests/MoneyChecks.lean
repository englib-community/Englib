/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: Finance (savings, forward rate, carbon abatement, insurance pool)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/- Savings: 1000 × 1.1² = 1210. -/
#guard Savings.compound (1000 : ℚ) (1 / 10) 2 = 1210
#guard decide (Cert.SavingsGoalCheck 1000 (1 / 10) 2 1210)
#guard !decide (Cert.SavingsGoalCheck 1000 (1 / 10) 2 1211)

/- Forward: 1.1 × 1.05 / 1.03. -/
#guard decide (Cert.ForwardRateCheck (11 / 10) (5 / 100) (3 / 100) (112 / 100) (113 / 100))
#guard !decide (Cert.ForwardRateCheck (11 / 10) (5 / 100) (6 / 100) (112 / 100) (113 / 100))

/- Abatement: 2 000 000 / 40 000 = 50 per tonne. -/
#guard decide (Cert.CarbonAbatementCheck 2000000 40000 50)
#guard !decide (Cert.CarbonAbatementCheck 2000000 40000 49)

/- Pool: 10⁸ / 10⁴ = 10⁴. -/
#guard decide (Cert.InsurancePoolCheck 100000000 10000 10000)
#guard !decide (Cert.InsurancePoolCheck 100000000 9999 10000)

end Englib.Tests
