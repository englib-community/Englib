/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: Fluids (lapse stability, microchannel, Poiseuille, upwind step)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/- Lapse: g / cp = 9.81 / 1005 ≈ 0.00976 K/m. -/
#guard decide (Cert.LapseStabilityCheck (65 / 10000) (981 / 100) 1005)
#guard !decide (Cert.LapseStabilityCheck (1 / 100) (981 / 100) 1005)

/- Microchannel: 8 π / 8 = π ≈ 3.14159 with Δp = 8 and μ = L = r = 1. -/
#guard decide (Cert.MicrochannelFlowCheck 8 1 1 1 (314159 / 100000))
#guard !decide (Cert.MicrochannelFlowCheck 8 1 1 1 (31416 / 10000))

/- Poiseuille: π × 8 × 1 / 8 = π. -/
#guard decide (Cert.PoiseuilleFlowCheck 8 1 1 (314159 / 100000))
#guard !decide (Cert.PoiseuilleFlowCheck 8 1 1 (31416 / 10000))

/- Upwind: ν = 2 × 0.01 / 0.05 = 0.4; the step stays between neighbours. -/
#guard decide (Cert.UpwindCourantCheck 2 (1 / 100) (5 / 100))
#guard !decide (Cert.UpwindCourantCheck 2 (3 / 100) (5 / 100))
#guard Upwind.step (2 / 5 : ℚ) 0 1 = 3 / 5

end Englib.Tests
