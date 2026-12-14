/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: Environmental (box model, lake balance, compost ratio, cancer risk)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/- Box: 0 + 1 × 100 / (1 × 10) = 10. -/
#guard BoxModel.concentration (0 : ℚ) 1 100 1 10 = 10
#guard decide (Cert.BoxModelCheck 0 1 100 1 10 10)
#guard !decide (Cert.BoxModelCheck 0 1 100 1 10 9)

/- Lake: 100 / (10 + 1/10 × 100) = 5. -/
#guard LakeBalance.concentration (100 : ℚ) 10 (1 / 10) 100 = 5
#guard decide (Cert.LakeBalanceCheck 100 10 (1 / 10) 100 5)
#guard !decide (Cert.LakeBalanceCheck 100 10 (1 / 10) 100 4)

/- Compost: (1 × 40 + 1 × 20) / (1 × 1 + 1 × 2) = 20. -/
#guard CarbonNitrogen.ratio (1 : ℚ) 40 1 1 20 2 = 20
#guard decide (Cert.CarbonNitrogenCheck 1 40 1 1 20 2 15 25)
#guard !decide (Cert.CarbonNitrogenCheck 1 40 1 1 20 2 25 35)

/- Risk: 2 × (1 × 1 × 1 × 1 / (1 × 4)) = 1/2. -/
#guard CancerRisk.risk (2 : ℚ) 1 1 1 1 1 4 = 1 / 2
#guard decide (Cert.CancerRiskCheck 2 1 1 1 1 1 4 (1 / 2))
#guard !decide (Cert.CancerRiskCheck 2 1 1 1 1 1 4 (1 / 3))

end Englib.Tests
