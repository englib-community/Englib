/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: Communications (queue delay, repetition code, ALOHA, quantisation)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/- Queue: 1 / (10 − 8) = 1/2; Little: L = 8 × 1/2 = 4. -/
#guard Queue.number (8 : ℚ) 10 = 4
#guard decide (Cert.QueueDelayCheck 8 10 (1 / 2))
#guard !decide (Cert.QueueDelayCheck 8 10 (49 / 100))
#guard !decide (Cert.QueueDelayCheck 10 10 100)

/- Repetition: p = 1/10 gives 3/100 − 2/1000 = 7/250. -/
#guard Repetition.error (1 / 10 : ℚ) = 7 / 250
#guard decide (Cert.RepetitionCodeCheck (1 / 10) (7 / 250))
#guard !decide (Cert.RepetitionCodeCheck (6 / 10) 1)

/- ALOHA: 0.5 e^(−1) ≈ 0.18394. -/
#guard decide (Cert.AlohaThroughputCheck (1 / 2) (1839 / 10000))
#guard !decide (Cert.AlohaThroughputCheck (1 / 2) (184 / 1000))

/- Quantise: a step of 0.01 errs by at most 0.005. -/
#guard decide (Cert.QuantiseErrorCheck (1 / 100) (5 / 1000))
#guard !decide (Cert.QuantiseErrorCheck (1 / 100) (4 / 1000))

end Englib.Tests
