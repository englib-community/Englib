/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: Chemical processes (step response, combustion air, capture, treatment)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/- Step response: 1 − e^(−3) = 0.9502. -/
#guard decide (Cert.StepResponseCheck 2 5 120 360 (95 / 100))
#guard !decide (Cert.StepResponseCheck 2 5 120 360 (951 / 1000))

/- Methane needs 2 mol of O₂ per mol. -/
#guard Combustion.oxygen (1 : ℚ) 4 0 = 2
#guard decide (Cert.CombustionAirCheck 1 4 0 (23 / 10) (115 / 100))
#guard !decide (Cert.CombustionAirCheck 1 4 0 (23 / 10) (116 / 100))

/- Capture: 0.8 × 0.1 / 0.75 = 8 / 75 t/MWh. -/
#guard decide (Cert.CaptureIntensityCheck (8 / 10) (9 / 10) (1 / 4) (8 / 75))
#guard !decide (Cert.CaptureIntensityCheck (8 / 10) (9 / 10) (1 / 4) (7 / 75))

/- Treatment: 90 %, 99 %, 99.9 % pass 10⁻⁶. -/
#guard Treatment.passing ![(9 / 10 : ℚ), 99 / 100, 999 / 1000] = 1 / 1000000
#guard decide (Cert.TreatmentTrainCheck ![9 / 10, 99 / 100, 999 / 1000] (999999 / 1000000))
#guard !decide (Cert.TreatmentTrainCheck ![9 / 10, 99 / 100, 999 / 1000] (9999991 / 10000000))

end Englib.Tests
