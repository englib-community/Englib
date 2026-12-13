/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: Fluids and heat (vortex shedding, pipe insulation, flowmeters)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/- Chimney: critical speed 2.5 × 1.2 / 0.2 = 15 m/s exactly. -/
#guard decide (Cert.VortexCheck (1 / 5) (6 / 5) (5 / 2) 12 (5 / 4))
#guard !decide (Cert.VortexCheck (1 / 5) (6 / 5) (5 / 2) 13 (5 / 4))
#guard decide (Cert.VortexCheck (1 / 5) (6 / 5) (5 / 2) 15 1)

/- Steam pipe: about 51.42 W/m. -/
#guard decide (Cert.InsulationCheck (4 / 100) 10 (5 / 100) (1 / 10) 150 (5143 / 100))
#guard !decide (Cert.InsulationCheck (4 / 100) 10 (5 / 100) (1 / 10) 150 (5141 / 100))
/- A thin wire: thicker insulation, up to the critical radius 0.02 m, loses more heat. -/
#guard decide (Cert.lossHi (2 / 10) 10 (2 / 1000) (3 / 1000) 50 <
  Cert.lossHi (2 / 10) 10 (2 / 1000) (10 / 1000) 50)

/- Venturi: about 12.569 L/s at 20 kPa. -/
#guard decide (Cert.VenturiCheck (98 / 100) (19635 / 10000000) (1 / 2) 1000 20000
  (125 / 10000) (127 / 10000))
#guard !decide (Cert.VenturiCheck (98 / 100) (19635 / 10000000) (1 / 2) 1000 20000
  (126 / 10000) (127 / 10000))
/- Four times the pressure difference, about twice the flow. -/
#guard decide (Cert.VenturiCheck (98 / 100) (19635 / 10000000) (1 / 2) 1000 80000
  (251 / 10000) (252 / 10000))

end Englib.Tests
