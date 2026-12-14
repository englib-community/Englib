/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: Biomedical (stimulus, muscle, cardiac output, heart rate)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/- Stimulus: at the chronaxie the threshold is twice the rheobase. -/
#guard decide (Cert.StimulusCheck 2 (3 / 10) (3 / 10) 4)
#guard !decide (Cert.StimulusCheck 2 (3 / 10) (2 / 10) 4)

/- Muscle: 50 × 0.35 / 0.04 = 437.5 N. -/
#guard decide (Cert.MuscleCheck 50 (4 / 100) (35 / 100) (875 / 2))
#guard !decide (Cert.MuscleCheck 50 (4 / 100) (35 / 100) 437)

/- Fick: 250 / (200 − 150) = 5 L/min. -/
#guard decide (Cert.CardiacOutputCheck 250 200 150 5)
#guard !decide (Cert.CardiacOutputCheck 250 200 150 (501 / 100))

/- Heart rate: 0.8 s is 75 per minute. -/
#guard HeartRate.rate (8 / 10 : ℚ) = 75
#guard decide (Cert.HeartRateRangeCheck ![8 / 10, 3 / 4] 75 80)
#guard !decide (Cert.HeartRateRangeCheck ![8 / 10, 3 / 4] 75 79)

end Englib.Tests
