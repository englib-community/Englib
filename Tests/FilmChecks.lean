/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: Materials (space charge, elastic strain, carrier density, Hall–Petch)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/- Mott–Gurney: 9/8 × 8 × 1 × 2² / 1³ = 36. -/
#guard SpaceCharge.current (8 : ℚ) 1 2 1 = 36
#guard decide (Cert.SpaceChargeCheck 8 1 2 1 36)
#guard !decide (Cert.SpaceChargeCheck 8 1 2 2 36)

/- Hooke: E = 10, ν = 1/4, stresses 4, 0, 0: strains 2/5, −1/10, −1/10. -/
#guard decide (Cert.ElasticStrainCheck 10 (1 / 4) 4 0 0 (2 / 5))
#guard !decide (Cert.ElasticStrainCheck 10 (1 / 4) 4 0 0 (39 / 100))
#guard !decide (Cert.ElasticStrainCheck 10 (6 / 10) 4 0 0 1)

/- Carriers: N = 3, i = 2: n = (3 + 5) / 2 = 4. -/
#guard decide (Cert.CarrierDensityCheck 3 2 4)
#guard !decide (Cert.CarrierDensityCheck 3 2 (401 / 100))

/- Hall–Petch: 10 + 6 / √4 = 13, with √4 bounded from above. -/
#guard decide (Cert.HallPetchCheck 10 6 4 (129 / 10))
#guard !decide (Cert.HallPetchCheck 10 6 4 13)

end Englib.Tests
