/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: Vehicles (tractive force, speedometer, engine efficiency, tie mass)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/- Tractive force: 300 × 12 × 0.9 / 0.32 = 10125 N. -/
#guard Gearing.force (300 : ℚ) 12 (9 / 10) (32 / 100) = 10125
#guard decide (Cert.TractiveCheck 300 12 (9 / 10) (32 / 100) 10125)
#guard !decide (Cert.TractiveCheck 300 12 (9 / 10) (32 / 100) 10126)

/- Speedometer: same tyres, no error. -/
#guard decide (Cert.SpeedometerCheck 100 600 600 100)
#guard !decide (Cert.SpeedometerCheck 100 600 601 100)

/- Engine: 3600 / (200 × 45) = 0.4. -/
#guard decide (Cert.EngineEfficiencyCheck 200 45 (4 / 10))
#guard !decide (Cert.EngineEfficiencyCheck 201 45 (4 / 10))

/- Tie: 2700 × 10⁷ × 0.25 / (70 × 10⁹) = 27 / 280 kg. -/
#guard decide (Cert.TieMassCheck 2700 70000000000 10000000 (1 / 2) (27 / 280))
#guard !decide (Cert.TieMassCheck 2700 70000000000 10000000 (1 / 2) (26 / 280))

end Englib.Tests
