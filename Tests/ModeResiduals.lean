/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: natural frequencies from computed modes (`mode-residuals`)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.

The case: two masses of 1 on springs, `K = [[2, −1], [−1, 2]]`, so `λ = 1` and `λ = 3`
(`ω = 1` and `√3` rad/s, `f = 0.159155…` and `0.275664…` Hz). The exact first shape `(1, 1)`
has no residual; the shape `(1, 1.01)` with its Rayleigh quotient has a small one.
-/

open Englib.Cert

namespace Englib.Tests.ModeResiduals

/-- Whether a `mode-residuals` certificate passes. -/
def passes (s : String) : Bool := (verifyModeResidualsJson s).toOption.isSome

/-- The two-mass model with one mode claim. -/
def twoMass (shape value lo hi : String) (mass : String := "[1,1]")
    (rows : String := "[0,0,1]") (cols : String := "[0,1,1]") : String :=
  s!"\{\"kind\":\"mode-residuals\",\"mass\":{mass},\
  \"stiffness\":\{\"rows\":{rows},\"cols\":{cols},\"values\":[2,-1,2]},\
  \"modes\":[\{\"shape\":{shape},\"value\":{value},\"lo\":{lo},\"hi\":{hi}}]}"

-- The exact shape: a tight range holds `f₁ = 1/2π`; a range just above or below does not.
#guard passes (twoMass "[1,1]" "1" "0.159154" "0.159156")
#guard !passes (twoMass "[1,1]" "1" "0.159156" "0.159158")
#guard !passes (twoMass "[1,1]" "1" "0.159152" "0.159154")
-- The second mode.
#guard passes (twoMass "[1,-1]" "3" "0.27566" "0.27567")
-- A perturbed shape: `μ = 20202/20201`, residual about `0.01`.
#guard passes (twoMass "[1,1.01]" "\"20202/20201\"" "0.157" "0.161")
#guard !passes (twoMass "[1,1.01]" "\"20202/20201\"" "0.159154" "0.159156")
-- Refused: a zero shape, a shape of the wrong length, lo > hi, a zero mass, an entry below the
-- diagonal.
#guard !passes (twoMass "[0,0]" "1" "0" "1")
#guard !passes (twoMass "[1]" "1" "0.15" "0.17")
#guard !passes (twoMass "[1,1]" "1" "0.17" "0.15")
#guard !passes (twoMass "[1,1]" "1" "0.15" "0.17" (mass := "[1,0]"))
#guard !passes (twoMass "[1,1]" "1" "0.15" "0.17" (rows := "[0,1,1]") (cols := "[0,0,1]"))

end Englib.Tests.ModeResiduals
