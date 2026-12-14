/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: Wind (Betz limit)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/- Betz: 16/27 × (27 × 1 × 1 / 2) = 8. -/
#guard decide (Cert.BetzLimitCheck 27 1 1 8)
#guard !decide (Cert.BetzLimitCheck 27 1 1 (81 / 10))

end Englib.Tests
