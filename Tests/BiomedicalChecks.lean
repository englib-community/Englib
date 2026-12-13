/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: Biomedical (infusion dose, indicator dilution, ultrasound echo)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/- Infusion: 10 × 1 × 24 / 70 = 24/7 mg/kg; at 20 mL/h, 48/7. -/
#guard Infusion.dose (10 : ℚ) 1 70 24 = 24 / 7
#guard decide (Cert.InfusionCheck 10 1 70 24 3 4)
#guard !decide (Cert.InfusionCheck 20 1 70 24 3 4)

/- Dilution: 5 mg over 4 mg·s/L gives 1.25 L/s. -/
#guard Dilution.flow (n := 3) (5 : ℚ) 1 ![1, 2, 1] = 5 / 4
#guard decide (Cert.DilutionCheck (n := 3) 5 1 ![1, 2, 1] 1 2)
#guard !decide (Cert.DilutionCheck (n := 3) 5 1 ![1, 2, 1] (3 / 2) 2)

/- Echo: 1.70 against 1.38: (0.32 / 3.08)² ≈ 1.08%; equal impedances send nothing back. -/
#guard Imaging.echo (17 / 10 : ℚ) (138 / 100) = (32 / 308) ^ 2
#guard Imaging.echo (2 : ℚ) 2 = 0
#guard decide (Cert.EchoCheck (17 / 10) (138 / 100) (2 / 100))
#guard !decide (Cert.EchoCheck (163 / 100) (78 / 10) (2 / 100))

end Englib.Tests
