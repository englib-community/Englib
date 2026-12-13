/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: Flight performance (range, orbit transfer, stagnation temperature)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/- Breguet range: 230 m/s, `c` = 1.6e-4 /s, `L/D` = 17, 700 kN to 560 kN: about 5453 km. -/
#guard decide (Cert.RangeCheck 230 (16 / 100000) 17 700000 560000 5450000)
#guard !decide (Cert.RangeCheck 230 (16 / 100000) 17 700000 560000 5460000)
/- No fuel burnt: refused. -/
#guard !decide (Cert.RangeCheck 230 (16 / 100000) 17 560000 700000 0)

/- Hohmann transfer from 6800 km to 42000 km with `μ` = 4e14 m³/s²: about 3849.74 m/s. -/
#guard decide (Cert.TransferCheck 400000000000000 6800000 42000000 3850)
#guard !decide (Cert.TransferCheck 400000000000000 6800000 42000000 3849)
/- The final orbit must be the higher one. -/
#guard !decide (Cert.TransferCheck 400000000000000 42000000 6800000 100000)

/- Stagnation temperature at Mach 2.2 in air at 220 K, `γ` = 1.4: 432.96 K exactly. -/
#guard decide (Cert.StagnationCheck 220 (7 / 5) (11 / 5) (43296 / 100))
#guard !decide (Cert.StagnationCheck 220 (7 / 5) (11 / 5) (43295 / 100))
/- At Mach 5, six times the air temperature (`Stagnation.mach5`). -/
#guard decide (Cert.StagnationCheck 220 (7 / 5) 5 1320)

end Englib.Tests
