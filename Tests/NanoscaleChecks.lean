/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: Nanotechnology (crystal size, box gap, specific surface, tunnel current)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/- Scherrer: 0.9 × 0.15 / (0.01 × 0.9) = 15. -/
#guard decide (Cert.CrystalSizeCheck (9 / 10) (15 / 100) (1 / 100) (9 / 10) 15)
#guard !decide (Cert.CrystalSizeCheck (9 / 10) (15 / 100) (1 / 100) (9 / 10) 14)

/- Box: gap above level 1 is 3 c / L². -/
#guard Box.level (1 : ℚ) 1 2 - Box.level 1 1 1 = 3
#guard decide (Cert.BoxGapCheck 1 1 1 3)
#guard !decide (Cert.BoxGapCheck 1 2 1 1)

/- Surface: 3 / (3 × 1) = 1. -/
#guard decide (Cert.SpecificSurfaceCheck 3 1 1)
#guard !decide (Cert.SpecificSurfaceCheck 3 1 (101 / 100))

/- Tunnel: 1000 e^(−10) ≈ 0.0454. -/
#guard decide (Cert.TunnelCurrentCheck 1000 10 (1 / 2) (455 / 10000))
#guard !decide (Cert.TunnelCurrentCheck 1000 10 (1 / 2) (453 / 10000))

end Englib.Tests
