/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: Automotive (rollover, crash pulse, regenerative braking, charging time)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/- Rollover: 10 × 2 / (2 × 1/2) = 20. -/
#guard Rollover.threshold (10 : ℚ) 2 (1 / 2) = 20
#guard decide (Cert.RolloverThresholdCheck 10 2 (1 / 2) 20)
#guard !decide (Cert.RolloverThresholdCheck 10 2 (1 / 2) 21)

/- Crash pulse: 10² / (2 × 1/2) = 100. -/
#guard CrashPulse.deceleration (10 : ℚ) (1 / 2) = 100
#guard decide (Cert.CrashPulseCheck 10 (1 / 2) 100)
#guard !decide (Cert.CrashPulseCheck 10 (1 / 2) 99)

/- Regen: 1/2 × 1000 × (10² − 0) / 2 = 25 000. -/
#guard Regen.recovered (1 / 2 : ℚ) 1000 10 0 = 25000
#guard decide (Cert.RegenEnergyCheck (1 / 2) 1000 10 0 25000)
#guard !decide (Cert.RegenEnergyCheck (1 / 2) 1000 0 10 0)

/- Charge: 50 / (50 × 1/2) = 2. -/
#guard ChargeTime.time (50 : ℚ) 50 (1 / 2) = 2
#guard decide (Cert.ChargeTimeCheck 50 50 (1 / 2) 2)
#guard !decide (Cert.ChargeTimeCheck 50 50 (1 / 2) (19 / 10))

end Englib.Tests
