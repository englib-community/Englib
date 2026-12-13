/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: Environmental biotechnology (lagoon, detection limit, light at depth)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/- Lagoon: 200 / (1 + 0.3 × 20) = 28.57 mg/L; 50 mg/L with 10 days. -/
#guard Lagoon.out (200 : ℚ) (3 / 10) 20 = 200 / 7
#guard decide (Cert.LagoonCheck 200 (3 / 10) 20 30)
#guard !decide (Cert.LagoonCheck 200 (3 / 10) 10 30)

/- Detection: limit 3 × 0.002 / 0.4 = 0.015 mg/L. -/
#guard Detection.limit (3 : ℚ) (2 / 1000) (4 / 10) = 15 / 1000
#guard decide (Cert.DetectionCheck (5 / 100) (4 / 10) (2 / 1000) 3 (15 / 1000))
#guard !decide (Cert.DetectionCheck (5 / 100) (4 / 10) (2 / 1000) 3 (1 / 100))

/- Light: 1500 e^(−2.4) ≈ 136.08; 1500 e^(−4) ≈ 27.47. -/
#guard decide (Cert.LightDepthCheck 1500 (8 / 10) 3 136)
#guard !decide (Cert.LightDepthCheck 1500 (8 / 10) 3 (13608 / 100))
#guard !decide (Cert.LightDepthCheck 1500 (8 / 10) 5 100)

end Englib.Tests
