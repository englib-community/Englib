/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: Environmental biotechnology (screening, chemostat, pest, diffusion)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/- Screening: 1 − (1/2)² = 3/4. -/
#guard Screening.hit (1 / 2 : ℚ) 2 = 3 / 4
#guard decide (Cert.ScreeningHitsCheck (1 / 2) 2 (3 / 4))
#guard !decide (Cert.ScreeningHitsCheck (1 / 2) 1 (3 / 4))

/- Chemostat: S* = 0.1, X* = 0.5 × 9.9 = 4.95. -/
#guard decide (Cert.ChemostatBiomassCheck (6 / 10) (1 / 10) (1 / 2) (3 / 10) 10 (495 / 100))
#guard !decide (Cert.ChemostatBiomassCheck (6 / 10) (1 / 10) (1 / 2) (6 / 10) 10 0)

/- Pest: 0.1 / (0.1 × 0.02) = 50. -/
#guard decide (Cert.PestBalanceCheck (1 / 2) (2 / 100) (1 / 10) (1 / 10) 50)
#guard !decide (Cert.PestBalanceCheck (1 / 2) (2 / 100) (1 / 10) (1 / 10) 49)

/- Diffusion: k_B T = 6 π with η = r = 1 gives D = 1 (π below 3.1416). -/
#guard decide (Cert.ParticleDiffusionCheck (188496 / 10000) 1 1 1 1)
#guard !decide (Cert.ParticleDiffusionCheck (188495 / 10000) 1 1 1 1)

end Englib.Tests
