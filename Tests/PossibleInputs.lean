/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: inputs that no real thing can have, and claims about nothing

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`. Each certificate here was once accepted, with a theorem that was true of
Lean's functions and useless to an engineer.
-/

open Englib Englib.Run Englib.Cert

namespace Englib.Tests

/-- The certificate is accepted. -/
def accepted {α : Type} (r : Except String α) : Bool := r.toBool

/- `Possible`: no amount below 0, every share from 0 to 1. -/
#guard accepted (possible? [("mass", 3), ("length", 0)] [("efficiency", 1)])
#guard !accepted (possible? [("mass", 3), ("length", -1)] [])
#guard !accepted (possible? [] [("efficiency", 90)])

/- An efficiency written in percent, and one written as a fraction. -/
#guard !accepted (verifyChargeTimeJson
  "{\"kind\": \"charge-time\", \"energy\": 12, \"power\": 10, \"efficiency\": 90, \"maxTime\": 1}")
#guard accepted (verifyChargeTimeJson
  "{\"kind\": \"charge-time\", \"energy\": 9, \"power\": 10, \"efficiency\": 0.9, \"maxTime\": 1}")

/- A ramp down is as steep as the same ramp up. -/
#guard !accepted (verifyRampJson
  "{\"kind\": \"ramp\", \"rise\": -1, \"run\": 5, \"maxSlope\": \"1/12\"}")
#guard accepted (verifyRampJson
  "{\"kind\": \"ramp\", \"rise\": -1, \"run\": 12, \"maxSlope\": \"1/12\"}")

/- An unstable structure has no lowest frequency; a free one (`λ = 0`) is still accepted. -/
#guard !accepted (verifyFrequencyBandsJson
  "{\"kind\": \"frequency-bands\", \"K\": [[1000, 0], [0, -5000]], \"M\": [[1, 0], [0, 1]],
    \"bands\": [[20, 30]]}")
#guard accepted (verifyFrequencyBandsJson
  "{\"kind\": \"frequency-bands\", \"K\": [[1000, -1000], [-1000, 1000]], \"M\": [[1, 0], [0, 1]],
    \"bands\": [[20, 30]]}")
#guard !accepted (verifyModeFrequenciesJson
  "{\"kind\": \"mode-frequencies\", \"K\": [[1000, 0], [0, -5000]], \"M\": [[1, 0], [0, 1]],
    \"modes\": [{\"mode\": 2, \"lo\": 5, \"hi\": 5.1}]}")
#guard accepted (verifyModeFrequenciesJson
  "{\"kind\": \"mode-frequencies\", \"K\": [[1000, -1000], [-1000, 1000]],
    \"M\": [[1, 0], [0, 1]], \"modes\": [{\"mode\": 2, \"lo\": 7, \"hi\": 7.2}]}")

/- A parcel: corners out of order; the first corner given again at the end; a cut to a hole. -/
#guard !accepted (verifyParcelJson
  "{\"kind\": \"parcel-area\", \"x\": [0, 40, 40, 0], \"y\": [0, 30, 0, 20], \"area\": 200}")
#guard accepted (verifyParcelJson
  "{\"kind\": \"parcel-area\", \"x\": [0, 4, 4, 0, 0], \"y\": [0, 0, 3, 3, 0], \"area\": 12}")
#guard accepted (verifyParcelJson
  "{\"kind\": \"parcel-area\", \"x\": [0, 4, 4, 0, 0, 1, 1, 2, 2, 1, 0],
    \"y\": [0, 0, 4, 4, 0, 1, 2, 2, 1, 1, 0], \"area\": 15}")

/- A logarithm of a negative number, and an input that is not listed. -/
#guard !accepted (verifyUncertaintyJson
  "{\"kind\": \"measurement-uncertainty\", \"formula\": {\"op\": \"add\", \"args\": [{\"input\": 0},
    {\"op\": \"log\", \"args\": [{\"const\": -1}]}]}, \"inputs\": [{\"name\": \"a\",
    \"estimate\": 1, \"uncertainty\": 0.1, \"lo\": 0, \"hi\": 2}], \"uncertainty\": 0.1}")

/-- The verdict on a measurement is about a model that has a value at every point. -/
example (V : VerifiedUncertainty) {x : ℕ → ℝ} (hx : Formula.InBox V.box x) :
    Formula.Defined x V.f := V.defined hx

/-- No mode of an accepted structure grows faster than `slowGrowth`. -/
example (V : VerifiedModeFrequencies) (B : ModeCount.ModeBasis V.Kr V.Mr) (i : Fin V.n) :
    -(2 * (Modes.piHi : ℝ) * slowGrowth) ^ 2 < B.lam i := V.steady B i

end Englib.Tests
