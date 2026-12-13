/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: Farm equipment and instruments (drying, Wheatstone bridge, silo)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/- Drying: 10000 × 0.11 / 0.86 ≈ 1279 kg of water. -/
#guard Drying.removed (10000 : ℚ) (25 / 100) (14 / 100) = 10000 - 10000 * (75 / 100) / (86 / 100)
#guard decide (Cert.DryingCheck 10000 (25 / 100) (14 / 100) 1280)
#guard !decide (Cert.DryingCheck 10000 (25 / 100) (14 / 100) 1279)

/- Bridge: balanced when R1 R3 = R2 R4. -/
#guard Wheatstone.out (5 : ℚ) 350 350 350 350 = 0
#guard decide (Cert.WheatstoneCheck 5 (3507 / 10) 350 350 350 (24 / 10000) (26 / 10000))

/- Silo: (8000 / 0.3)(1 − e^(−3)) ≈ 25339 Pa; never above 26667 Pa. -/
#guard decide (Cert.SiloCheck 8000 (3 / 10) 10 25340)
#guard !decide (Cert.SiloCheck 8000 (3 / 10) 10 25338)

end Englib.Tests
