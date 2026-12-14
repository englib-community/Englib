/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: Maritime (passage, ballast, cushion, brake power)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/- Passage: 240 / (12 + 1) h. -/
#guard decide (Cert.PassageTimeCheck 240 12 1 (240 / 13))
#guard !decide (Cert.PassageTimeCheck 240 12 1 18)

/- Ballast: 1025 × 10 − 9800 = 450 kg. -/
#guard Submersible.ballast (1025 : ℚ) 10 9800 = 450
#guard decide (Cert.BallastCheck 1025 10 9800 450)
#guard !decide (Cert.BallastCheck 1025 10 9800 449)
#guard !decide (Cert.BallastCheck 1025 10 11000 500)

/- Cushion: 40000 / 20 = 2000 Pa. -/
#guard decide (Cert.CushionCheck 40000 20 2000)
#guard !decide (Cert.CushionCheck 40000 20 1999)

/- Brake power: 100 × 1 / 0.5 = 200. -/
#guard decide (Cert.BrakePowerCheck 100 1 1 (1 / 2) 1 1 200)
#guard !decide (Cert.BrakePowerCheck 100 1 1 (1 / 2) 1 1 199)

end Englib.Tests
