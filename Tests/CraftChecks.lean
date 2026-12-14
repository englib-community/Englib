/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: Aerospace (turn radius, rocket thrust, eclipse battery, light tie)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/- Turn: n = 5/4, √(n² − 1) = 3/4 exactly: R = 9 / (1 × 3/4) = 12. -/
#guard decide (Cert.TurnRadiusCheck 3 1 (5 / 4) 12)
#guard !decide (Cert.TurnRadiusCheck 3 1 (5 / 4) (119 / 10))
#guard !decide (Cert.TurnRadiusCheck 3 1 1 12)

/- Thrust: 2 × 3 + (5 − 1) × 1 = 10; in vacuum 11. -/
#guard RocketThrust.thrust (2 : ℚ) 3 5 1 1 = 10
#guard decide (Cert.RocketThrustCheck 2 3 5 1 1 10)
#guard !decide (Cert.RocketThrustCheck 2 3 5 2 1 10)

/- Battery: 500 × 0.6 = 300 ≤ 0.4 × 0.95 × 1000 = 380. -/
#guard decide (Cert.EclipseBatteryCheck 500 (6 / 10) (4 / 10) (95 / 100) 1000)
#guard !decide (Cert.EclipseBatteryCheck 500 (6 / 10) (4 / 10) (95 / 100) 789)

/- Tie: 2 × 3 × 10 / 5 = 12. -/
#guard decide (Cert.LightTieCheck 2 5 3 10 12)
#guard !decide (Cert.LightTieCheck 2 5 3 10 11)

end Englib.Tests
