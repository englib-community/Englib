/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: Nanotechnology (chip yield, cantilever frequency, mass sensor)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/- Chip yield: e^(−0.1) ≈ 0.9048; e^(−0.2) ≈ 0.8187. -/
#guard decide (Cert.ChipYieldCheck (1 / 10) 1 (9 / 10))
#guard decide (Cert.ChipYieldCheck (1 / 10) 1 (9048 / 10000))
#guard !decide (Cert.ChipYieldCheck (1 / 10) 1 (9049 / 10000))
#guard !decide (Cert.ChipYieldCheck (1 / 10) 2 (9 / 10))

/- Cantilever: about 69.17 kHz at 200 µm; 44.27 kHz at 250 µm. -/
#guard decide (Cert.CantileverCheck (169 * 10 ^ 9) 2330 (24 / 100) (3 / 100000) (2 / 1000000)
  (2 / 10000) 69000)
#guard !decide (Cert.CantileverCheck (169 * 10 ^ 9) 2330 (24 / 100) (3 / 100000) (2 / 1000000)
  (2 / 10000) 69200)

/- Mass sensor: about 1.01336e-14 kg. -/
#guard decide (Cert.MassSensorCheck 20 100000 99990 (1013 / 10 ^ 17) (1014 / 10 ^ 17))
#guard !decide (Cert.MassSensorCheck 20 100000 99990 (1014 / 10 ^ 17) (1015 / 10 ^ 17))

end Englib.Tests
