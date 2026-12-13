/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: Chemical processes (flame temperature, reactor conversion, packed bed)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/-- Methane in the flame tests. -/
def ch4 : Flame.Fuel := ⟨Gas.methane, 1, 4, 0⟩

/- Methane with exactly the air needed, from 298.15 K: about 2326 K with these data (complete
combustion, no dissociation). -/
#guard decide (Flame.Bracket ch4 1 (376 / 100) (29815 / 100) 2320 2330)
#guard !decide (Flame.Bracket ch4 1 (376 / 100) (29815 / 100) 2330 2340)
#guard !decide (Flame.Bracket ch4 1 (376 / 100) (29815 / 100) 2310 2320)
/- More air, colder flame: about 1789 K with 50% excess air. -/
#guard decide (Flame.Bracket ch4 (3 / 2) (376 / 100) (29815 / 100) 1780 1800)

/- Three tanks: 1 − 1/(1 + 1)³ = 87.5% exactly; one tank: 75%; a tube: about 95.02%. -/
#guard Cert.tanksLeft 3 (1 / 100) 300 = 1 / 8
#guard Cert.tanksLeft 1 (1 / 100) 300 = 1 / 4
#guard decide (Cert.plugLeft (1 / 100) 300 ≤ 1 - 95 / 100)
#guard !decide (Cert.plugLeft (1 / 100) 300 ≤ 1 - 951 / 1000)

/- Ergun: air through 2 m of 3 mm particles at 0.5 m/s: 4968.75 Pa exactly. -/
#guard Cert.bedDrop (18 / 1000000) (12 / 10) (4 / 10) (3 / 1000) (1 / 2) 2 = 496875 / 100
#guard decide (Cert.PackedBedCheck (18 / 1000000) (12 / 10) (4 / 10) (3 / 1000) (1 / 2) 2 5000)
#guard !decide (Cert.PackedBedCheck (18 / 1000000) (12 / 10) (4 / 10) (2 / 1000) (1 / 2) 2 5000)

end Englib.Tests
