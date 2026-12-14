/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: Nanotechnology (confinement, Coulomb blockade, Laplace pressure, film thickness)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/- Box: h² / 8 ≈ 5.49 × 10⁻⁶⁸ J for 1 kg in 1 m, with the exact Planck constant. -/
#guard decide (Cert.ConfinementEnergyCheck 1 1 1 (1 / 10 ^ 67))
#guard !decide (Cert.ConfinementEnergyCheck 1 1 1 (1 / 10 ^ 68))
#guard !decide (Cert.ConfinementEnergyCheck 1 1 0 1)

/- Charging: 2² / (2 × 1) = 2. -/
#guard CoulombBlockade.charging (2 : ℚ) 1 = 2
/- An island of 1 aF at 77 K: the charging energy is about 12.07 times `k_B T`. -/
#guard decide (Cert.CoulombBlockadeCheck (1 / 10 ^ 18) 77 12)
#guard !decide (Cert.CoulombBlockadeCheck (1 / 10 ^ 18) 77 13)

/- Laplace: 2 × 3 / 2 = 3. -/
#guard Laplace.pressure (3 : ℚ) 2 = 3
#guard decide (Cert.LaplacePressureCheck 3 2 3)
#guard !decide (Cert.LaplacePressureCheck 3 2 2)

/- Film: 2 × 50 = 100. -/
#guard decide (Cert.FilmThicknessCheck 2 50 100 100)
#guard !decide (Cert.FilmThicknessCheck 2 50 101 110)

end Englib.Tests
