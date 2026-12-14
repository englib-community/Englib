/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: Instruments and models (calibration, packing, lag, Froude)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/- Calibration: 4 mA → 0, 20 mA → 10, so 12 mA → 5. -/
#guard Calibration.value (4 : ℚ) 0 20 10 12 = 5
#guard decide (Cert.CalibrationLineCheck 4 0 20 10 4 20 0 10)
#guard !decide (Cert.CalibrationLineCheck 4 0 20 10 4 22 0 10)

/- Packing: 2650 × 0.6 = 1590; void ratio 2/3. -/
#guard decide (Cert.PackingDensityCheck 2650 (4 / 10) 1590 1590 (2 / 3))
#guard !decide (Cert.PackingDensityCheck 2650 (4 / 10) 1590 1590 (66 / 100))

/- Lag: 50 e^(−6) ≈ 0.124. -/
#guard decide (Cert.InstrumentLagCheck 5 50 30 (125 / 1000))
#guard !decide (Cert.InstrumentLagCheck 5 50 30 (123 / 1000))

/- Froude: 2² = 0.04 × 10². -/
#guard decide (Cert.FroudeModelCheck (4 / 100) 10 2)
#guard !decide (Cert.FroudeModelCheck (4 / 100) 10 (5 / 2))

end Englib.Tests
