/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: Electrical (plate capacitor, DC motor, load power, line loss)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/- Capacitor: 2 × 3 / (1 / 2) = 12. -/
#guard decide (Cert.PlateCapacitorCheck 2 3 (1 / 2) 12)
#guard !decide (Cert.PlateCapacitorCheck 2 3 (1 / 2) 13)

/- Motor: 24 / 0.05 − 0.5 × 0.2 / 0.0025 = 440 rad/s. -/
#guard decide (Cert.DcMotorSpeedCheck 24 (1 / 2) (5 / 100) (2 / 10) 440)
#guard !decide (Cert.DcMotorSpeedCheck 24 (1 / 2) (5 / 100) (2 / 10) 441)

/- Load: 144 × 4 / 36 = 16 W; matched 144 / 8 = 18 W. -/
#guard MaxPower.power (12 : ℚ) 2 2 = 18
#guard decide (Cert.LoadPowerCheck 12 2 4 16)
#guard !decide (Cert.LoadPowerCheck 12 2 10 15)

/- Line: 1 × (3² + 4²) / 5² = 1. -/
#guard decide (Cert.LineLossCheck 1 3 4 5 1)
#guard !decide (Cert.LineLossCheck 1 3 4 5 (99 / 100))

end Englib.Tests
