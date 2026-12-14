/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: Resources (electrowinning, washing stages, dry slopes)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/- Faraday: 1 × 2 × 3 × 4 / (2 × 6) = 2. -/
#guard Electrowinning.mass (1 : ℚ) 2 3 4 2 6 = 2
/- With the exact Faraday constant: 965 A for 100 s, 2 g/mol, one electron: about 2.0003 g. -/
#guard decide (Cert.ElectrowinningMassCheck 1 965 100 2 1 2)
#guard !decide (Cert.ElectrowinningMassCheck 1 965 100 2 1 (2001 / 1000))

/- Washing: (1/(1+2))³ = 1/27. -/
#guard decide (Cert.WashStagesCheck 2 3 (1 / 27))
#guard !decide (Cert.WashStagesCheck 2 3 (1 / 28))

/- Dry slope: stands when the gradient is at most the friction. -/
#guard decide (Cert.DrySlopeCheck 18 3 (6 / 10) (5 / 10))
#guard !decide (Cert.DrySlopeCheck 18 3 (6 / 10) (7 / 10))

end Englib.Tests
