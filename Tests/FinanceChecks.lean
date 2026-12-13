/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: Finance (bond price, capital ratio, endowment spending)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/- Bond: at par when the coupon equals the yield; 926.40 at 6% for 10 years. -/
#guard Bond.price (5 : ℚ) 100 (5 / 100) 3 = 100
#guard decide (Cert.BondCheck 50 1000 (6 / 100) 10 926)
#guard !decide (Cert.BondCheck 50 1000 (7 / 100) 10 926)

/- Capital: risk-weighted assets 260; 30 is 11.5%, 20 is 7.7%. -/
#guard CapitalRatio.rwa (n := 4) ![0, 2 / 10, 5 / 10, 1] ![500, 300, 200, (100 : ℚ)] = 260
#guard decide (Cert.CapitalRatioCheck (n := 4) 30 ![500, 300, 200, 100] ![0, 2 / 10, 5 / 10, 1]
  (8 / 100))
#guard !decide (Cert.CapitalRatioCheck (n := 4) 20 ![500, 300, 200, 100]
  ![0, 2 / 10, 5 / 10, 1] (8 / 100))

/- Endowment: 1.05 × 0.96 = 1.008 keeps; 1.05 × 0.95 = 0.9975 does not. -/
#guard decide (Cert.EndowmentCheck (5 / 100) (4 / 100))
#guard !decide (Cert.EndowmentCheck (5 / 100) (5 / 100))

end Englib.Tests
