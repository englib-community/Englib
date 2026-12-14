/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: Other engineering (field capacity, strain gauge, RTD, chute, drawbar power)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/- Field: 3 × 8000 × 3/4 = 18 000. -/
#guard FieldCapacity.rate (3 : ℚ) 8000 (3 / 4) = 18000
#guard decide (Cert.FieldCapacityCheck 3 8000 (3 / 4) 18000)
#guard !decide (Cert.FieldCapacityCheck 3 8000 (3 / 4) 18001)

/- Gauge: 24/10000 / (2 × 120) = 10⁻⁵. -/
#guard StrainGauge.change (2 : ℚ) (1 / 100000) 120 = 24 / 10000
#guard decide (Cert.StrainGaugeCheck 2 120 (24 / 10000) (1 / 100000))
#guard !decide (Cert.StrainGaugeCheck 2 120 (3 / 1000) (1 / 100000))

/- RTD: (110 / 100 − 1) / (1/100) = 10. -/
#guard Rtd.temperature (100 : ℚ) (1 / 100) 110 = 10
#guard decide (Cert.RtdTemperatureCheck 100 (1 / 100) 110 10)
#guard !decide (Cert.RtdTemperatureCheck 100 (1 / 100) 110 11)

/- Chute: 10 × (3/5 − 1/2 × 4/5) = 2. -/
#guard Chute.accel (10 : ℚ) (3 / 5) (4 / 5) (1 / 2) = 2
#guard decide (Cert.ChuteSlideCheck 10 (3 / 5) (4 / 5) (1 / 2) 2)
#guard !decide (Cert.ChuteSlideCheck 10 (3 / 5) (4 / 5) (3 / 4) 1)

/- Drawbar: 1000 × 2 / (1/2) = 4000. -/
#guard Tractive.engine (1000 : ℚ) 2 (1 / 2) = 4000
#guard decide (Cert.DrawbarPowerCheck 1000 2 (1 / 2) 4000)
#guard !decide (Cert.DrawbarPowerCheck 1000 2 (1 / 2) 3999)

end Englib.Tests
