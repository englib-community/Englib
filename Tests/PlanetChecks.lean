/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: Environment (fuel CO₂, planet temperature, oxygen sag, recycling cap)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/- Pure carbon: 12 kg gives 44 kg of CO₂. -/
#guard Combustion.co2 (12 : ℚ) 1 44 12 = 44
#guard decide (Cert.FuelCo2Check 12 1 44 12 44)
#guard !decide (Cert.FuelCo2Check 12 1 44 12 43)

/- Balance: S (1 − a) / 4 = 1 W/m² with ε = 1 and the exact σ gives T ≈ 64.8 K. -/
#guard decide (Cert.PlanetTemperatureCheck 4 0 1 65)
#guard !decide (Cert.PlanetTemperatureCheck 4 0 1 64)

/- Oxygen sag: 0.23, 0.4, 20 mg/L, 1 mg/L, 2 d: about 5.37 mg/L. -/
#guard decide (Cert.OxygenSagCheck (23 / 100) (4 / 10) 20 1 2 (538 / 100))
#guard !decide (Cert.OxygenSagCheck (23 / 100) (4 / 10) 20 1 2 (537 / 100))

/- Recycling: 100 / (1 − 0.6) = 250. -/
#guard decide (Cert.RecyclingCapCheck 100 (6 / 10) 250)
#guard !decide (Cert.RecyclingCapCheck 100 (6 / 10) 249)

end Englib.Tests
