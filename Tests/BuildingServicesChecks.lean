/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: Building services (ventilation flow, egress width)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/- Ventilation: max (2 × 300, 30 × 25) = 750 m³/h. -/
#guard Ventilation.required (2 : ℚ) 300 30 25 = 750
#guard decide (Cert.VentilationCheck 2 300 30 25 750)
#guard !decide (Cert.VentilationCheck 2 300 30 30 800)

/- Egress: 2.4 m at 5 mm per person serves 480 people. -/
#guard Egress.capacity (24 / 10 : ℚ) (5 / 1000) = 480
#guard decide (Cert.EgressCheck (24 / 10) (5 / 1000) 480)
#guard !decide (Cert.EgressCheck (24 / 10) (5 / 1000) 481)

end Englib.Tests
