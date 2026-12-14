/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: Chemical processes (reactor temperature, sludge age, battery pack, mixing)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/- Reactor: (300 + 2 × 290 + 200 × 0.9) / 3 = 1060 / 3 K. -/
#guard decide (Cert.ReactorTemperatureCheck 300 290 200 2 (9 / 10) (1060 / 3))
#guard !decide (Cert.ReactorTemperatureCheck 300 290 200 2 (9 / 10) 353)

/- Sludge: age 9000 / 400 = 22.5 days; ratio 2500 / 9000 = 5 / 18 per day. -/
#guard Sludge.sludgeAge (3000 : ℚ) 3 40 10 = 45 / 2
#guard decide (Cert.SludgeAgeCheck 3000 3 40 10 10000 (1 / 4) (45 / 2) (5 / 18))
#guard !decide (Cert.SludgeAgeCheck 3000 3 40 10 10000 (1 / 4) 23 (5 / 18))

/- Pack: 14 × 3.6 × 4 × 3 = 604.8 Wh; 12 / 10 h. -/
#guard BatteryPack.energy 14 4 (36 / 10 : ℚ) 3 = 3024 / 5
#guard decide (Cert.BatteryPackCheck 14 4 (36 / 10) 3 10 (3024 / 5) (6 / 5))
#guard !decide (Cert.BatteryPackCheck 14 4 (36 / 10) 3 12 600 (6 / 5))

/- Mix: (500 + 200) / 500 = 1.4. -/
#guard decide (Cert.StreamMixCheck 100 5 400 (1 / 2) (7 / 5))
#guard !decide (Cert.StreamMixCheck 100 5 400 (1 / 2) (139 / 100))

end Englib.Tests
