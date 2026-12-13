/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: Environment (plume, landfill, energy payback)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/- Plume: about 87.4 µg/m³ with an effective height of 100 m; about 646 µg/m³ at 60 m. -/
#guard decide (Cert.PlumeCheck 100 5 80 40 100 (875 / 10000000))
#guard !decide (Cert.PlumeCheck 100 5 80 40 100 (874 / 10000000))
#guard !decide (Cert.PlumeCheck 100 5 80 40 60 (1 / 10000))

/- Landfill: 1.6e6 t over 35000 t a year: 45.71 years; 32 years without recycling. -/
#guard Landfill.life (2000000 : ℚ) (8 / 10) 50000 (3 / 10) = 320 / 7
#guard Landfill.life (2000000 : ℚ) (8 / 10) 50000 0 = 32

/- Payback: 2 years; return 12.5 over 25 years. -/
#guard EnergyPayback.payback (3000 : ℚ) 1500 = 2
#guard EnergyPayback.returnRatio (3000 : ℚ) 1500 25 = 25 / 2

end Englib.Tests
