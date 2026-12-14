/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: Building (luminaire count, crew duration, earned value)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/- Lumen method: 21 × 4000 × 0.6 × 0.8 / 80 = 504 lux; 20 luminaires give 480. -/
#guard Lighting.illuminance 21 4000 (6 / 10) (8 / 10) 80 = 504
#guard decide (Cert.LightingCountCheck 21 4000 (6 / 10) (8 / 10) 80 500)
#guard !decide (Cert.LightingCountCheck 20 4000 (6 / 10) (8 / 10) 80 500)

/- Crews: 1200 / (3 × 20) = 20 days. -/
#guard decide (Cert.CrewDurationCheck 1200 3 20 20)
#guard !decide (Cert.CrewDurationCheck 1200 3 20 19)

/- Earned value: 1000 × 420 / 400 = 1050. -/
#guard EarnedValue.estimate (1000 : ℚ) 400 420 = 1050
#guard decide (Cert.EarnedValueCheck 1000 400 420 1050)
#guard !decide (Cert.EarnedValueCheck 1000 400 420 1049)

end Englib.Tests
