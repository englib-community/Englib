/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: Fluids and heat (radiation, drag power, settling, reverse osmosis)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/- Radiation: no loss when the surface is at the temperature of the surroundings. -/
#guard decide (Cert.RadiationLossCheck (9 / 10) 2 293 293 0)
#guard decide (Cert.RadiationLossCheck (9 / 10) 2 373 293 1250)
#guard !decide (Cert.RadiationLossCheck (9 / 10) 2 373 293 1200)

/- Drag: 1.2 × 0.3 × 2.2 × 30³ / 2 = 10692 W. -/
#guard Drag.power (12 / 10 : ℚ) (3 / 10) (22 / 10) 30 = 10692
#guard decide (Cert.DragPowerCheck (12 / 10) (3 / 10) (22 / 10) 30 10692)
#guard !decide (Cert.DragPowerCheck (12 / 10) (3 / 10) (22 / 10) 30 10691)

/- Settling: v = 18 × 1 × 1² / (18 × 1) = 1; u H / L = 1. -/
#guard decide (Cert.SettlingCaptureCheck 18 1 1 1 1 1 1)
#guard !decide (Cert.SettlingCaptureCheck 18 1 1 1 2 1 1)

/- Osmosis: 1 × (10 − 2 × 1 × R × 0.1) ≈ 8.337 with the exact gas constant `R`. -/
#guard decide (Cert.ReverseOsmosisCheck 1 10 2 1 (1 / 10) (833 / 100))
#guard !decide (Cert.ReverseOsmosisCheck 1 10 2 1 (1 / 10) (834 / 100))

end Englib.Tests
