/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: Ships (trim, hull girder, voyage fuel)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/- Trim: 200 × 40 + (−150) × (−30) + 80 × 5 = 12900 t·m over 450: 28.67 cm by the head. -/
#guard Trim.change (n := 3) ![200, -150, 80] ![40, -30, 5] (450 : ℚ) = 12900 / 450
#guard decide (|(12900 : ℚ)| ≤ 29 * 450)
#guard !decide (|(12900 : ℚ)| ≤ 28 * 450)

/- Hull girder: 3 GN·m over 20 m³ is 150 MPa; over 16 m³, 187.5 MPa. -/
#guard HullGirder.stress (12 * 10 ^ 8 : ℚ) (18 * 10 ^ 8) 20 = 150 * 10 ^ 6
#guard HullGirder.stress (12 * 10 ^ 8 : ℚ) (18 * 10 ^ 8) 16 = 1875 * 10 ^ 5

/- Fuel: 0.0025 × 14² × 3000 = 1470 t; at 15 kn, 1687.5 t. -/
#guard SlowSteaming.trip (25 / 10000 : ℚ) 14 3000 = 1470
#guard decide (Cert.VoyageCheck (25 / 10000) 14 3000 1500)
#guard !decide (Cert.VoyageCheck (25 / 10000) 15 3000 1500)

end Englib.Tests
