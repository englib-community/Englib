/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: Building (rain harvest, hot water, solar gain, cost index)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/- Rain: 0.8 × 150 × 0.6 = 72 m³. -/
#guard RainHarvest.collected (8 / 10 : ℚ) 150 (6 / 10) = 72
#guard decide (Cert.RainHarvestCheck (8 / 10) 150 (6 / 10) 72)
#guard !decide (Cert.RainHarvestCheck (8 / 10) 150 (6 / 10) 73)

/- Hot water: 10 × 4 × 5 / (1/2) = 400. -/
#guard decide (Cert.HotWaterCheck 10 4 5 (1 / 2) 400)
#guard !decide (Cert.HotWaterCheck 10 4 5 (1 / 2) 399)

/- Solar: 0.5 × 0.6 × 4 × 600 = 720 W. -/
#guard decide (Cert.SolarGainCheck (1 / 2) (6 / 10) 4 600 720)
#guard !decide (Cert.SolarGainCheck 1 (6 / 10) 4 600 720)

/- Index: 100 × 112 / 100 = 112, in two steps too. -/
#guard CostIndex.update (CostIndex.update (100 : ℚ) 100 105) 105 112 = 112
#guard decide (Cert.CostIndexCheck 100 100 112 112)
#guard !decide (Cert.CostIndexCheck 100 100 112 111)

end Englib.Tests
