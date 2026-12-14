/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: Industrial biotechnology (Monod, binding, drug loading, harvest)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/- Monod: half the maximum at S = K_s. -/
#guard decide (Cert.MonodGrowthCheck 1 (2 / 10) (2 / 10) (1 / 2))
#guard !decide (Cert.MonodGrowthCheck 1 (2 / 10) (2 / 10) (51 / 100))

/- Binding: 18 / (2 + 18) = 0.9. -/
#guard decide (Cert.BindingCheck 2 18 (9 / 10))
#guard !decide (Cert.BindingCheck 2 10 (9 / 10))

/- Drug: 12 / 100. -/
#guard decide (Cert.DrugLoadingCheck 12 88 (12 / 100))
#guard !decide (Cert.DrugLoadingCheck 12 88 (13 / 100))

/- Harvest: r K / 4 = 0.2 × 1000 / 4 = 50. -/
#guard decide (Cert.HarvestCheck (2 / 10) 1000 50)
#guard !decide (Cert.HarvestCheck (2 / 10) 1000 51)

end Englib.Tests
