/-
Copyright (c) 2026 Alter Ego Engineering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Luca Dall'Olio
-/
import Englib

/-!
# Tests: explicit time step certificates (`explicit-step`)

Checked when `Tests` is built (`lake build Tests` or `lake test`): `#guard` fails the build if
its Boolean is `false`.

The case: a bar of three springs of stiffness 1 between four masses of 1, free at both ends
(`K` tridiagonal with `1, 2, 2, 1` on the diagonal and `−1` beside it). The row sums of
`|K|` are `2, 4, 4, 2`, so the row bound proves `Δt² · 4 < 4`, that is `Δt < 1`. The true limit
is `2 / ω_max` with `ω_max² = 2 + √2`, about `1.082`.
-/

open Englib.Cert

namespace Englib.Tests.ExplicitStep

/-- Whether an `explicit-step` certificate passes. -/
def passes (s : String) : Bool := (verifyExplicitStepJson s).toOption.isSome

/-- The bar of three springs with the given step and stiffness entries. -/
def bar (dt : String) (rows : String := "[0,0,1,1,2,2,3]") (cols : String := "[0,1,1,2,2,3,3]")
    (vals : String := "[1,-1,2,-1,2,-1,1]") (mass : String := "[1,1,1,1]") : String :=
  s!"\{\"kind\":\"explicit-step\",\"step\":{dt},\"mass\":{mass},\
  \"stiffness\":\{\"rows\":{rows},\"cols\":{cols},\"values\":{vals}}}"

-- The row bound: any step below 1 passes, 1 and above do not.
#guard passes (bar "0.999")
#guard passes (bar "\"1/2\"")
#guard !passes (bar "1")
#guard !passes (bar "1.05")
-- A heavier end mass allows nothing more: the middle rows decide.
#guard !passes (bar "1" (mass := "[2,1,1,2]"))
#guard passes (bar "0.999" (mass := "[2,1,1,2]"))
-- Refused: an entry below the diagonal, outside the unknowns, arrays of different lengths, a
-- zero mass, a zero step.
#guard !passes (bar "0.5" (rows := "[0,1,1,1,2,2,3]") (cols := "[0,0,1,2,2,3,3]"))
#guard !passes (bar "0.5" (cols := "[0,1,1,2,2,3,4]"))
#guard !passes (bar "0.5" (vals := "[1,-1,2,-1,2,-1]"))
#guard !passes (bar "0.5" (mass := "[1,0,1,1]"))
#guard !passes (bar "0")

end Englib.Tests.ExplicitStep
