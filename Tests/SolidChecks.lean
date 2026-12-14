/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: Materials (lattice match, wood shrinkage, stretchable conductor, piezo stack)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/- Vegard: halfway between 5 and 6 is 5.5. -/
#guard decide (Cert.LatticeMatchCheck 5 6 (1 / 2) (55 / 10) 0)
#guard !decide (Cert.LatticeMatchCheck 5 6 (6 / 10) (55 / 10) (1 / 20))

/- Wood: 200 × 0.08 × (0.28 − 0.12) / 0.28 = 64 / 7 mm; none above saturation. -/
#guard WoodMoisture.shrink (200 : ℚ) (8 / 100) (28 / 100) (35 / 100) (30 / 100) = 0
#guard decide (Cert.WoodShrinkageCheck 200 (8 / 100) (28 / 100) (35 / 100) (12 / 100) (64 / 7))
#guard !decide (Cert.WoodShrinkageCheck 200 (8 / 100) (28 / 100) (35 / 100) (12 / 100) 9)

/- Stretch: 10 × 1.3² = 16.9 ohm. -/
#guard decide (Cert.StretchResistanceCheck 10 (13 / 10) (169 / 10))
#guard !decide (Cert.StretchResistanceCheck 10 (13 / 10) (168 / 10))

/- Piezo: 100 × 5 × 10⁻¹⁰ × 100 = 5 µm. -/
#guard decide (Cert.PiezoStrokeCheck 100 (5 / 10000000000) 100 (5 / 1000000))
#guard !decide (Cert.PiezoStrokeCheck 99 (5 / 10000000000) 100 (5 / 1000000))

end Englib.Tests
