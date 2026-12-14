/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: Mineral resources (cut-off grade, oxide reduction)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/- Cut-off: 20 / (8000 × 0.9) = 1 / 360. -/
#guard Cutoff.cutoff (20 : ℚ) 8000 (9 / 10) = 1 / 360
#guard decide (Cert.CutoffGradeCheck 20 8000 (9 / 10) (1 / 360))
#guard !decide (Cert.CutoffGradeCheck 20 8000 (9 / 10) (1 / 400))

/- Ellingham: 350000 / 280 = 1250 K. -/
#guard Ellingham.minTemp (350000 : ℚ) 280 = 1250
#guard decide (Cert.OxideReductionCheck 350000 280 1250)
#guard !decide (Cert.OxideReductionCheck 350000 280 1249)

end Englib.Tests
