/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: Aircraft and spaceflight (glide, true airspeed, rocket, escape)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/- Glide: 1500 m × 10 = 15 km. -/
#guard decide (Cert.GlideReachCheck 1500 10 15000)
#guard !decide (Cert.GlideReachCheck 1500 10 15001)

/- True airspeed: 120² × 1.225 / 0.9 = 140². -/
#guard decide (Cert.TrueAirspeedCheck 120 (1225 / 1000) (9 / 10) 140)
#guard !decide (Cert.TrueAirspeedCheck 120 (1225 / 1000) (9 / 10) 139)

/- Rocket: ratio 10/3, ln = 1.204: 3500 m/s yes, 3700 m/s no. -/
#guard decide (Cert.RocketDeltaVCheck 3000 100000 30000 3500)
#guard !decide (Cert.RocketDeltaVCheck 3000 100000 30000 3700)

/- Escape: 2μ/r = 4 when μ = 2, r = 1. -/
#guard decide (Cert.EscapeCheck 2 1 2)
#guard !decide (Cert.EscapeCheck 2 1 (199 / 100))

end Englib.Tests
