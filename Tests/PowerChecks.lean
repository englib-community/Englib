/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: Electrical power (transformer efficiency, hydro plant)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/- Transformer: 500 / (500 + 2 + 10 / 4) = 1000 / 1009. -/
#guard Transformer.efficiency (1000 : ℚ) 2 10 (1 / 2) = 1000 / 1009
#guard decide (Cert.TransformerEfficiencyCheck 1000 2 10 (1 / 2) (1000 / 1009))
#guard !decide (Cert.TransformerEfficiencyCheck 1000 2 10 (1 / 2) (99 / 100 + 1 / 1000))

/- Hydro: 0.8 × 1000 × 10 × 0.5 × (50 − 20 × 0.25) = 180 000 W. -/
#guard Hydro.power (8 / 10 : ℚ) 1000 10 (1 / 2) (Hydro.netHead 50 20 (1 / 2)) = 180000
#guard decide (Cert.HydroPowerCheck (8 / 10) 1000 10 (1 / 2) 50 20 180000)
#guard !decide (Cert.HydroPowerCheck (8 / 10) 1000 10 (1 / 2) 50 40 180000)

end Englib.Tests
