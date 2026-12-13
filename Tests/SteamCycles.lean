/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: Steam cycles

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.
-/

open Englib

namespace Englib.Tests

/-- A fraction in JSON. -/
def rkq (n d : Int) : String := s!"\{\"num\": {n}, \"den\": {d}}"

/-- A cycle from 6.9 MPa and 563.15 K to a condenser at 313.15 K, 500 kg/s, with the dryness
`x` (in tenths) at the turbine outlet, the feed temperature `tf` (in hundredths of a kelvin)
and the net power claimed `mp` (kW); efficiency claimed 0.26. -/
def rankineCert (x tf mp : Int) : String :=
  s!"\{\"kind\": \"rankine-cycle\", \"pressure\": {rkq 69 10}, " ++
  s!"\"steamTemperature\": {rkq 56315 100}, \"condenserTemperature\": {rkq 31315 100}, " ++
  s!"\"dryness\": {rkq x 10}, \"feedTemperature\": {rkq tf 100}, \"flow\": {rkq 500 1}, " ++
  s!"\"minPower\": {rkq mp 1}, \"minEfficiency\": {rkq 26 100}}"

/- About 348.6 MW and 26.6% can be proved: 340 MW and 26% are accepted. -/
#guard (Cert.verifyRankineJson (rankineCert 8 31415 340000)).toBool

/- 400 MW is refused. -/
#guard Cert.verifyRankineJson (rankineCert 8 31415 400000) matches .error _

/- 60% steam at the outlet: the entropy would fall in the turbine. -/
#guard Cert.verifyRankineJson (rankineCert 6 31415 0) matches
  .error "turbine: the entropy of the steam would fall (or is too close to call): no turbine \
    can give this outlet without exchanging heat. Raise the dryness at the outlet"

end Englib.Tests
