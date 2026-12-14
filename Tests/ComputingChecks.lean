/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: Computing (Amdahl speed-up, ADC resolution, quantum gate budget)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/- Amdahl: 1 / (0.05 + 0.95 / 16) = 64 / 7. -/
#guard Parallel.speedup (95 / 100 : ℚ) 16 = 64 / 7
#guard decide (Cert.AmdahlCheck (95 / 100) 16 (64 / 7))
#guard !decide (Cert.AmdahlCheck (95 / 100) 16 10)

/- ADC: 4 / 2⁴ = 1/4. -/
#guard decide (Cert.AdcResolutionCheck 4 4 (1 / 4))
#guard !decide (Cert.AdcResolutionCheck 4 3 (1 / 4))

/- Gates: 100 × 0.001 = 0.1 ≤ 1 − 0.9. -/
#guard decide (Cert.GateBudgetCheck 100 (1 / 1000) (9 / 10))
#guard !decide (Cert.GateBudgetCheck 101 (1 / 1000) (9 / 10))

end Englib.Tests
