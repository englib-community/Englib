/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: Communications (EIRP, far field, diffusion time, orbit period)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/- EIRP: 10 + 15 − 2 = 23 dBW. -/
#guard Antenna.eirp (10 : ℚ) 15 2 = 23
#guard decide (Cert.EirpCheck 10 15 2 23)
#guard !decide (Cert.EirpCheck 10 15 2 22)

/- Far field: 2 × 1.2² / 0.03 = 96 m. -/
#guard Antenna.farField (12 / 10 : ℚ) (3 / 100) = 96
#guard decide (Cert.FarFieldCheck (12 / 10) (3 / 100) 96)
#guard !decide (Cert.FarFieldCheck (12 / 10) (3 / 100) 95)

/- Diffusion: (10⁻⁵)² / (2 × 10⁻¹⁰) = 0.5 s. -/
#guard decide (Cert.DiffusionTimeCheck (1 / 100000) (1 / 10000000000) (1 / 2))
#guard !decide (Cert.DiffusionTimeCheck (1 / 100000) (1 / 10000000000) (49 / 100))

/- Orbit: μ = 4π²-free check with r = 1, μ = 1: T = 2π ≈ 6.2832. -/
#guard decide (Cert.OrbitPeriodCheck 1 1 (62832 / 10000))
#guard !decide (Cert.OrbitPeriodCheck 1 1 (62831 / 10000))

end Englib.Tests
