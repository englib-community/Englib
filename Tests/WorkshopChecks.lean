/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: Manufacturing (build time, machining cost, lithography, gauge temperature)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/- Build: 250 layers × 12 s; 0.15 mm layers need 334. -/
#guard Additive.layers 50 (2 / 10) = 250
#guard Additive.layers 50 (15 / 100) = 334
#guard decide (Cert.BuildTimeCheck 50 (2 / 10) 12 3000)
#guard !decide (Cert.BuildTimeCheck 50 (15 / 100) 12 3000)

/- Cost: 600 / 200 + 10⁻⁷ × 200³ = 3.8. -/
#guard Machining.cost (600 : ℚ) (1 / 10000000) 3 200 = 19 / 5
#guard decide (Cert.MachiningCostCheck 600 (1 / 10000000) 3 200 (19 / 5))
#guard !decide (Cert.MachiningCostCheck 600 (1 / 10000000) 3 300 4)

/- Lithography: resolution 0.3 × 193 / 1.5 = 38.6 nm; focus 0.5 × 193 / 2.25. -/
#guard decide (Cert.LithographyResolutionCheck (3 / 10) (1 / 2) 193 (3 / 2) (193 / 5) 42)
#guard !decide (Cert.LithographyResolutionCheck (3 / 10) (1 / 2) 193 (3 / 2) 38 42)

/- Gauge: same expansion, no error. -/
#guard decide (Cert.GaugeTemperatureCheck 100 (1 / 100000) (1 / 100000) 5 0)
#guard !decide (Cert.GaugeTemperatureCheck 100 (2 / 100000) (1 / 100000) 5 0)

end Englib.Tests
