/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: physical constants

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/- The values of the SI Brochure, Table 1, as fractions. -/
#guard Constants.planck = 6.62607015e-34
#guard Constants.elementaryCharge = 1.602176634e-19
#guard Constants.boltzmann = 1.380649e-23
#guard Constants.avogadro = 6.02214076e23

/- Derived constants. -/
#guard Constants.faraday = 96485.3321233100184
#guard Constants.molarGas = 8.31446261815324
#guard Constants.standardGravity = 9.80665

/- The bounds of σ are close: both round to 5.670 374 419 × 10⁻⁸. -/
#guard Constants.stefanLo < Constants.stefanHi
#guard Constants.stefanHi - Constants.stefanLo < 1 / 10 ^ 25
#guard 5.6703744185e-8 < Constants.stefanLo ∧ Constants.stefanHi < 5.6703744195e-8

end Englib.Tests
