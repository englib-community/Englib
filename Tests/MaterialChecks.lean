/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: Materials (Weibull survival, creep, composite stiffness)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/- Weibull: 20 volumes at half the reference stress, modulus 10: exp(−20/1024), about 98.07%. -/
#guard decide (98 / 100 ≤ Cert.weibullLo 1 300 10 20 150)
#guard !decide (981 / 1000 ≤ Cert.weibullLo 1 300 10 20 150)
/- At the reference stress, one volume holds with chance 1/e, about 36.79%. -/
#guard decide (3678 / 10000 ≤ Cert.weibullLo 1 300 10 1 300)

/- Creep: 5/2000 (1 − e^(−2.5)), about 0.0022948. -/
#guard decide (Cert.creepHi 5 2000 400 1000 ≤ 22948 / 10000000)
#guard !decide (Cert.creepHi 5 2000 400 1000 ≤ 22947 / 10000000)

/- Composite: 60% at 230, 40% at 3.5: Reuss 1/(0.6/230 + 0.4/3.5), Voigt 139.4 exactly. -/
#guard Composite.voigt (F := ℚ) (ι := Fin 2) ![3 / 5, 2 / 5] ![230, 7 / 2] = 697 / 5
#guard decide (Cert.CompositeCheck (n := 2) ![3 / 5, 2 / 5] ![230, 7 / 2] (17 / 2) (some 140))
#guard !decide (Cert.CompositeCheck (n := 2) ![3 / 5, 2 / 5] ![230, 7 / 2] 9 none)
/- Fractions that do not add up to 1. -/
#guard !decide (Cert.CompositeCheck (n := 2) ![3 / 5, 3 / 5] ![230, 7 / 2] 1 none)

end Englib.Tests
