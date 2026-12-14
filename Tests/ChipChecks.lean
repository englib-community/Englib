/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: Electronics (switching power, solar cell, current loop)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/- Switching: 0.5 × 2 × 3² × 10 = 90; half the voltage, a quarter. -/
#guard Switching.power (1 / 2 : ℚ) 2 3 10 = 90
#guard Switching.power (1 / 2 : ℚ) 2 (3 / 2) 10 = 90 / 4
#guard decide (Cert.SwitchingPowerCheck (1 / 2) 2 3 10 90)
#guard !decide (Cert.SwitchingPowerCheck (1 / 2) 2 3 10 89)

/- Solar: 5.2 / 24.4 ≈ 21.3%; Pmax above Voc Isc is refused. -/
#guard decide
  (Cert.SolarEfficiencyCheck (52 / 10) (68 / 100) (98 / 10) 1000 (244 / 10000) (21 / 100))
#guard !decide (Cert.SolarEfficiencyCheck 7 (68 / 100) (98 / 10) 1000 (244 / 10000) (21 / 100))

/- Loop: (24 − 12) / 20 = 0.6 kΩ. -/
#guard decide (Cert.LoopLoadCheck 24 12 20 (3 / 5))
#guard !decide (Cert.LoopLoadCheck 24 12 20 (61 / 100))

end Englib.Tests
