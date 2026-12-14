/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: Maritime (wave speed, diving depth, fuel range, mooring wind)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/- Waves: g / k = 10 / (1/10) = 100, speed 10. -/
#guard decide (Cert.WaveSpeedCheck 10 (1 / 10) 10 10)
#guard !decide (Cert.WaveSpeedCheck 10 (1 / 10) 11 12)

/- Depth: 1000 × 10 × 100 = 10⁶ Pa. -/
#guard DiveDepth.pressure (1000 : ℚ) 10 100 = 1000000
#guard decide (Cert.DiveDepthCheck 1000 10 100 1000000)
#guard !decide (Cert.DiveDepthCheck 1000 10 100 999999)

/- Range: 10 × 100 / 2 = 500. -/
#guard Endurance.range (10 : ℚ) 100 2 = 500
#guard decide (Cert.FuelRangeCheck 10 100 2 500)
#guard !decide (Cert.FuelRangeCheck 10 100 2 501)

/- Wind: 1 × 1 × 2 × 10² / 2 = 100. -/
#guard Mooring.windLoad (1 : ℚ) 1 2 10 = 100
#guard decide (Cert.MooringWindCheck 1 1 2 10 100)
#guard !decide (Cert.MooringWindCheck 1 1 2 10 99)

end Englib.Tests
