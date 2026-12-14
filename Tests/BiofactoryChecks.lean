/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: Industrial biotechnology (enzyme, yield, diafiltration, column capacity)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/- Enzyme: 100 e^(−0.24) ≈ 78.7. -/
#guard decide (Cert.EnzymeActivityCheck 100 (1 / 100) 24 75)
#guard !decide (Cert.EnzymeActivityCheck 100 (1 / 100) 24 80)

/- Yield: 1 + 1/2 × 40 = 21. -/
#guard YieldBalance.biomass (1 : ℚ) (1 / 2) 40 0 = 21
#guard decide (Cert.YieldBalanceCheck 1 (1 / 2) 40 21)
#guard !decide (Cert.YieldBalanceCheck 1 (1 / 2) 40 22)

/- Diafiltration: 100 e^(−7) ≈ 0.091. -/
#guard decide (Cert.DiafiltrationCheck 100 7 1 (1 / 10))
#guard !decide (Cert.DiafiltrationCheck 100 6 1 (1 / 10))

/- Column: 4/5 × 40 × 10 = 320. -/
#guard ColumnCapacity.load (4 / 5 : ℚ) 40 10 = 320
#guard decide (Cert.ColumnCapacityCheck (4 / 5) 40 10 320)
#guard !decide (Cert.ColumnCapacityCheck (4 / 5) 40 10 321)

end Englib.Tests
