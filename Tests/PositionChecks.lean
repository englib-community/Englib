/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: Surveying (trilateration, clock bias, map area, slope reduction)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/- Trilateration: (30, 40) from (0, 0), (100, 0), (0, 100). -/
#guard decide (Cert.TrilaterationCheck 0 0 100 0 0 100 2500 6500 4500 30 40)
#guard !decide (Cert.TrilaterationCheck 0 0 100 0 0 100 2500 6500 4600 30 40)
#guard !decide (Cert.TrilaterationCheck 0 0 100 0 200 0 2500 6500 32500 30 40)

/- Clock: 300 m at the exact speed of light is about 1.0007 µs. -/
#guard decide (Cert.ClockBiasCheck 300 0 (1001 / 10 ^ 9))
#guard !decide (Cert.ClockBiasCheck 300 0 (1 / 10 ^ 6))

/- Map: 0.04 m × 0.02 m at 1:25 000 is 500 000 m². -/
#guard decide (Cert.MapAreaCheck 25000 (4 / 100) (2 / 100) 500000 500000)
#guard !decide (Cert.MapAreaCheck 50000 (4 / 100) (2 / 100) 490000 510000)

/- Slope: 5 m with 3 m of height is 4 m horizontal. -/
#guard decide (Cert.SlopeReductionCheck 5 3 4 4)
#guard !decide (Cert.SlopeReductionCheck 5 3 (41 / 10) 5)

end Englib.Tests
