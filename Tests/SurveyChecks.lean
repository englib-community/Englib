/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: Surveying (levelling loop, Helmert transformation, ground sample distance)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/- Levelling: -6.5 mm over 4 km; 12 mm √4 = 24 mm passes, 3 mm √4 = 6 mm does not. -/
#guard Levelling.misclosure (n := 4) ![1234 / 1000, -567 / 1000, 2101 / 1000, -27745 / 10000]
  = (-65 / 10000 : ℚ)
#guard decide (Cert.LevellingCheck (n := 2) ![1, -(10065 / 10000)] ![2, 2] (12 / 1000))
#guard !decide (Cert.LevellingCheck (n := 2) ![1, -(10065 / 10000)] ![2, 2] (3 / 1000))

/- Helmert: a rotation by a quarter turn and a shift maps (1, 0) to (5, 6). -/
#guard Helmert.transform (0 : ℚ) 1 5 5 (1, 0) = (5, 6)
#guard decide (Cert.HelmertCheck (n := 1) 0 1 5 5 ![(1, 0)] ![(5, 6)] 0)
#guard !decide (Cert.HelmertCheck (n := 1) 0 1 5 5 ![(1, 0)] ![(5, 7)] (1 / 2))

/- Ground sample: 120 × 3.3 µm / 8.8 mm = 4.5 cm; at 150 m, 5.625 cm. -/
#guard Photogrammetry.gsd (120 : ℚ) (33 / 10000000) (88 / 10000) = 45 / 1000
#guard Photogrammetry.gsd (150 : ℚ) (33 / 10000000) (88 / 10000) = 5625 / 100000

end Englib.Tests
