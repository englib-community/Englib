/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: Communication links (radio, Nyquist, sliding window)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/- Radio: about 9.89e-10 W at 10 km; needed 1e-10 W. At 40 km, about 6.18e-11 W. -/
#guard decide (Cert.RadioCheck (1 / 10) 100 100 (1 / 8) 10000 (1 / 10 ^ 11) 10)
#guard !decide (Cert.RadioCheck (1 / 10) 100 100 (1 / 8) 40000 (1 / 10 ^ 11) 10)
#guard decide (Cert.RadioCheck (1 / 10) 100 100 (1 / 8) 31000 (1 / 10 ^ 11) 10)

/- Nyquist: 2 × 3100 × 4 = 24800 bit/s. -/
#guard Nyquist.rate (3100 : ℚ) 4 = 24800
#guard Nyquist.rate (3100 : ℚ) 3 = 18600

/- Window: a = 0.25 / 0.008 = 31.25; 64 frames are enough (63.5 needed), 7 give 7/63.5. -/
#guard Window.utilization (64 : ℚ) (1 / 4 / (8 / 1000)) = 1
#guard Window.utilization (7 : ℚ) (1 / 4 / (8 / 1000)) = 14 / 127

end Englib.Tests
