/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: Vehicles (electric range, cornering, road power)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/- Range: 194.4 MJ over 176.58 + 0.3864 × 30² = 524.34 N: about 370.75 km. -/
#guard decide (Cert.EvRangeCheck 194400000 (17658 / 100) (3864 / 10000) 30 370000)
#guard !decide (Cert.EvRangeCheck 194400000 (17658 / 100) (3864 / 10000) 30 371000)

/- Curve: 18² = 324 ≤ 0.8 × 9.81 × 50 = 392.4; 21² = 441 slides. -/
#guard decide (Cert.CorneringCheck (8 / 10) (981 / 100) 50 18 (16 / 10) (55 / 100))
#guard !decide (Cert.CorneringCheck (8 / 10) (981 / 100) 50 21 (16 / 10) (55 / 100))
/- A tall van tips: 324 × 1.1 = 356.4 > 9.81 × 50 × 0.7 = 343.35, though it would not slide. -/
#guard !decide (Cert.CorneringCheck 1 (981 / 100) 50 18 (14 / 10) (11 / 10))
#guard decide ((18 : ℚ) ^ 2 ≤ 1 * (981 / 100) * 50)

/- Top speed: (176.58 + 0.3864 × 2500) × 50 = 57129 W. -/
#guard RoadLoad.power (1 / 100 : ℚ) 1800 (981 / 100) (3864 / 10000) 50 = 57129
#guard decide (Cert.RoadPowerCheck (1 / 100) 1800 (981 / 100) (3864 / 10000) 50 57129)
#guard !decide (Cert.RoadPowerCheck (1 / 100) 1800 (981 / 100) (3864 / 10000) 50 57128)

end Englib.Tests
