/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: Geomatic (Mercator scale, curvature correction, horizon, photo overlap)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/- Mercator: at 9/10 rad the scale is about 1.609. -/
#guard decide (Cert.MercatorScaleCheck (9 / 10) (161 / 100))
#guard !decide (Cert.MercatorScaleCheck (9 / 10) (16 / 10))

/- Curvature: (1 − 0) × 10² / (2 × 50) = 1. -/
#guard Curvature.correction (0 : ℚ) 10 50 = 1
#guard decide (Cert.CurvatureCorrectionCheck 0 10 50 1)
#guard !decide (Cert.CurvatureCorrectionCheck 0 10 50 (99 / 100))

/- Horizon: 2 × 10 × 1 + 1 = 21. -/
#guard Horizon.reachSq (10 : ℚ) 1 = 21
#guard decide (Cert.HorizonRangeCheck 10 1 4)
#guard !decide (Cert.HorizonRangeCheck 10 1 5)

/- Overlap: 1 − 1 × 1 / (2 × 2) = 3/4. -/
#guard Overlap.overlap (1 : ℚ) 2 2 1 = 3 / 4
#guard decide (Cert.PhotoOverlapCheck 1 2 2 1 (3 / 4))
#guard !decide (Cert.PhotoOverlapCheck 1 2 2 1 (4 / 5))

end Englib.Tests
