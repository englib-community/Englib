/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: Industrial biotechnology (enzyme rate, fermenter productivity, recovery)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/- Enzyme: 10 × 2 / 2.5 = 8; at Km, half of Vmax. -/
#guard Enzyme.rate ⟨(10 : ℚ), 1 / 2⟩ 2 = 8
#guard Enzyme.rate ⟨(10 : ℚ), 1 / 2⟩ (1 / 2) = 5
#guard !decide (Cert.EnzymeCheck 10 (1 / 2) (1 / 5) (15 / 2))

/- Fermenter: 500 / 48 ≈ 10.42 kg/h; 500 / 52 ≈ 9.62. -/
#guard Fermenter.productivity (500 : ℚ) 40 8 = 125 / 12
#guard !decide (Cert.FermenterCheck 500 40 12 10)

/- Recovery: 0.95 × 0.9 × 0.85 × 0.97 = 0.7049475. -/
#guard Recovery.overall (n := 4) ![95 / 100, 9 / 10, 85 / 100, (97 / 100 : ℚ)] = 7049475 / 10 ^ 7
#guard decide (Cert.RecoveryCheck (n := 4) ![95 / 100, 9 / 10, 85 / 100, 97 / 100] (7 / 10))
#guard !decide (Cert.RecoveryCheck (n := 2) ![1, 11 / 10] 0)

end Englib.Tests
